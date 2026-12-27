import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s39750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303419363565) (lf 1062952873400696846) (lf 57349)) (node (lf 6509830173) (lf 3359035) (lf 8707800060372300988486) (lf 6509830173)) (node (lf 1126004373065261234) (lf 8265105198911463276568) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 103971162662587912732344344) (lf 891811143248035872) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 900812294652502150) (lf 2023655) (lf 8781587009179482718228) (lf 900812294652502150)) (node (lf 8486285992611741450374) (lf 3162479) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341567) (lf 9371756731943835041836) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862871) (lf 135804584968280) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1677910035) (lf 115457138711701987074490430) (lf 7674638256163890004000) (lf 1677910035)) (node (lf 26941189349391) (lf 1008892087766876188) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933166964745) (lf 9298239982621621616704) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 8191093033839028895752) (lf 16443613413) (lf 16443613413))) (node (node (lf 33537051025429) (lf 3293443) (lf 1153018270220419114) (lf 33537051025429)) (node (lf 103916265447573) (lf 1116994971498381370) (lf 103916265447573) (lf 103916265447573)) (node (lf 7583965261) (lf 936823497270362120) (lf 7583965261) (lf 7583965261)) (node (lf 62129722662957) (lf 990873288056143886) (lf 62129722662957) (lf 62129722662957)))) (node (node (node (lf 1204359) (lf 17248952497) (lf 120952453791758) (lf 1204359)) (node (lf 864779649745649816) (lf 3211591) (lf 9445795929609149972560) (lf 864779649745649816)) (node (lf 35738221977629) (lf 8855220867485170778140) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967070931) (lf 936847139790258212) (lf 14967070931) (lf 14967070931))) (node (node (lf 663567) (lf 8255135803) (lf 8781370839695903424538) (lf 663567)) (node (lf 97318121808009) (lf 3449251) (lf 97318121808009) (lf 97318121808009)) (node (lf 96718788228421268288241696) (lf 9298059827641410191404) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 53332690018385) (lf 999873890375286792) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13745439023113) (lf 70927023841401) (lf 8707755003485306273824) (lf 13745439023113)) (node (lf 130854635823270) (lf 900806796221415454) (lf 130854635823270) (lf 130854635823270)) (node (lf 745539) (lf 9371972920119112007752) (lf 745539) (lf 745539)) (node (lf 16040911075) (lf 8117360100739585015816) (lf 16040911075) (lf 16040911075))) (node (node (lf 103914654638235) (lf 3375377) (lf 7674692308155511570480) (lf 103914654638235)) (node (lf 1515699) (lf 1026937272601968724) (lf 1515699) (lf 1515699)) (node (lf 102157552558725185994768402) (lf 135800423710734) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104396091565) (lf 1153006175592333326) (lf 139104396091565) (lf 139104396091565)))) (node (node (node (lf 11074183301) (lf 2056403) (lf 6936669407425293664276) (lf 11074183301)) (node (lf 55528894308389) (lf 3342673) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021045) (lf 9298167905236374257692) (lf 139100906021045) (lf 139100906021045)) (node (lf 105181121531399715726983196) (lf 990890336124108848) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 5570256915) (lf 70926889492541) (lf 7674692296060883664922) (lf 5570256915)) (node (lf 10994736874783114616866) (lf 85771235647516) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 141300197630113) (lf 9371954891426951331886) (lf 141300197630113) (lf 141300197630113)) (node (lf 106390194929469984315408416) (lf 5903651732698609958920) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 101715094446217) (lf 70926621089889) (lf 936838887815594020) (lf 101715094446217)) (node (lf 62126769446953) (lf 1134999474403246120) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241787981) (lf 9150593984532266614870) (lf 6241787981) (lf 6241787981)) (node (lf 16175112361) (lf 8781541966586139164680) (lf 16175112361) (lf 16175112361))) (node (node (lf 18144022454287) (lf 3490077) (lf 8707800048277673082928) (lf 18144022454287)) (node (lf 4362543157) (lf 1135032459752079460) (lf 4362543157) (lf 4362543157)) (node (lf 1098999269653364884) (lf 120958292295694) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826438324271) (lf 891802890870751246) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1122313) (lf 16980582645) (lf 7305703368091958116372) (lf 1122313)) (node (lf 8412490009117514285188) (lf 3342687) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401697948) (lf 9371846801737359360040) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298154428528259072156) (lf 1153057306910392380) (lf 9298154428528259072156) (lf 9298154428528259072156))) (node (node (lf 83418980840614172431630340) (lf 141304224653501) (lf 738678302637850656) (lf 83418980840614172431630340)) (node (lf 4094042157) (lf 1116976279800709144) (lf 4094042157) (lf 4094042157)) (node (lf 125358554316932) (lf 9298167921729048674362) (lf 125358554316932) (lf 125358554316932)) (node (lf 6913040483) (lf 6936696422425988169736) (lf 6913040483) (lf 6913040483))) (node (node (lf 10404224882845128286226) (lf 141304224751841) (lf 8707755005684329529380) (lf 10404224882845128286226)) (node (lf 1080969475564880044) (lf 1008901983371526190) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5436465167) (lf 9372081032898448162936) (lf 5436465167) (lf 5436465167)) (node (lf 7315742763) (lf 9445723832432693313544) (lf 7315742763) (lf 7315742763))) (node (node (lf 999887088878043286) (lf 3309867) (lf 9445795912016963928112) (lf 999887088878043286)) (node (lf 16711688377) (lf 7379472332187444281368) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348809) (lf 135799618863124) (lf 53332287348809) (lf 53332287348809)) (node (lf 9372026984762365821102) (lf 130849266024462) (lf 9372026984762365821102) (lf 9372026984762365821102))))) (node (node (node (node (lf 155655) (lf 16175194321) (lf 108857557303310) (lf 155655)) (node (lf 53330676293657) (lf 3522875) (lf 990906273405534288) (lf 53330676293657)) (node (lf 1548349) (lf 9150593950447406153752) (lf 1548349) (lf 1548349)) (node (lf 6241869907) (lf 990890335050367008) (lf 6241869907) (lf 6241869907))) (node (node (lf 368645) (lf 13872528070710259515448) (lf 1153002877057957908) (lf 368645)) (node (lf 31338833158153) (lf 3342703) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819226783) (lf 9297996777246626889772) (lf 12819226783) (lf 12819226783)) (node (lf 140202699579551) (lf 1071977669606621276) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 5838725143) (lf 141304358985919) (lf 8707655924293503942688) (lf 5838725143)) (node (lf 61026049810471) (lf 1080949679992627228) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027399367) (lf 9372081002112122585152) (lf 14027399367) (lf 14027399367)) (node (lf 16443547813) (lf 792708304429465608) (lf 16443547813) (lf 16443547813))) (node (node (lf 51131384569883) (lf 3547567) (lf 936857579513495594) (lf 51131384569883)) (node (lf 6936804533563976614036) (lf 954868683447631936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 101553901350691461298487368) (lf 990890333439754248) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110016824881924623630630988) (lf 1153002877057400846) (lf 110016824881924623630630988) (lf 110016824881924623630630988)))) (node (node (node (lf 1335443) (lf 1007733) (lf 140746079010830) (lf 1335443)) (node (lf 1008911880453079192) (lf 3342663) (lf 1071977664975962200) (lf 1008911880453079192)) (node (lf 68723839311901) (lf 9371756723147742019612) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846119067) (lf 103366105989162) (lf 16846119067) (lf 16846119067))) (node (node (lf 270345) (lf 16980598971) (lf 792718200034115610) (lf 270345)) (node (lf 11342749833) (lf 3187075) (lf 11342749833) (lf 11342749833)) (node (lf 106115691421873) (lf 9150548925446248644652) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332689952801) (lf 5682263782215928414216) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 48929945329673) (lf 70927023808625) (lf 8117504229121800667168) (lf 48929945329673)) (node (lf 35737416622121) (lf 1026907585788018718) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695949) (lf 9372026963314640552008) (lf 1695949) (lf 1695949)) (node (lf 15503777959) (lf 9445525674049088651272) (lf 15503777959) (lf 15503777959))) (node (node (lf 121508719730843) (lf 3277077) (lf 8707709976285125509168) (lf 121508719730843)) (node (lf 2023609) (lf 1008923973604081750) (lf 2023609) (lf 2023609)) (node (lf 14698602707) (lf 135801497583630) (lf 14698602707) (lf 14698602707)) (node (lf 9298240007368016167084) (lf 846764694902669326) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 1543577607) (lf 1728691) (lf 6051252713483388846100) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 3227993) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557138605) (lf 7896107270340352737310) (lf 106115557138605) (lf 106115557138605)) (node (lf 123709890978005) (lf 1062947930162167856) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 10403111059) (lf 68726792364093) (lf 936833390794637338) (lf 10403111059)) (node (lf 26941055131685) (lf 702645114081869848) (lf 26941055131685) (lf 26941055131685)) (node (lf 9445602264933595480224) (lf 7896107282434980642868) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345490641) (lf 6936669400828223897608) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 828750302635278484) (lf 116061638510497148659695712) (lf 7305703376888051138596) (lf 828750302635278484)) (node (lf 106114751783085) (lf 837764098019508268) (lf 106114751783085) (lf 106114751783085)) (node (lf 761933) (lf 9372026971011221946454) (lf 761933) (lf 761933)) (node (lf 16712081609) (lf 8191291192222633558024) (lf 16712081609) (lf 16712081609))) (node (node (lf 52228882915343) (lf 3178789) (lf 999895880608448560) (lf 52228882915343)) (node (lf 4362543145) (lf 1135039055815114819) (lf 4362543145) (lf 4362543145)) (node (lf 52232775720983) (lf 129754385448974) (lf 52232775720983) (lf 52232775720983)) (node (lf 110621361578709332567638062) (lf 999889283538255886) (lf 110621361578709332567638062) (lf 110621361578709332567638062)))) (node (node (node (lf 1677795333) (lf 16980549861) (lf 8191147083631627206676) (lf 1677795333)) (node (lf 3154452519) (lf 3490145) (lf 3154452519) (lf 3154452519)) (node (lf 1564735) (lf 8855446054063609479208) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 1112518863621029958) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 117110136283283) (lf 139104664395965) (lf 7674584212968361459744) (lf 117110136283283)) (node (lf 7315234853) (lf 711654507528044572) (lf 7315234853) (lf 7315234853)) (node (lf 98530627489893313900199942) (lf 8265042170506912530496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930162520101) (lf 8117288043145546956808) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 102815008792731) (lf 141304224555201) (lf 8707800041680603316260) (lf 102815008792731)) (node (lf 434227) (lf 1116988374428614702) (lf 434227) (lf 434227)) (node (lf 7449862223) (lf 74774776758280) (lf 7449862223) (lf 7449862223)) (node (lf 16040960235) (lf 8781713103371979554824) (lf 16040960235) (lf 16040960235))) (node (node (lf 1318945) (lf 3375413) (lf 936852082492309564) (lf 1318945)) (node (lf 1531963) (lf 9371729699350954491928) (lf 1531963) (lf 1531963)) (node (lf 48934106505241) (lf 1112485875318915098) (lf 48934106505241) (lf 48934106505241)) (node (lf 62129856946257) (lf 936845484885409806) (lf 62129856946257) (lf 62129856946257))))) (node (node (node (node (lf 548883) (lf 132507191877809) (lf 1071965570347876366) (lf 548883)) (node (lf 123705863954589) (lf 3375425) (lf 1153035862406791248) (lf 123705863954589)) (node (lf 68723839311931) (lf 7895963154052764991516) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255168603) (lf 1062947929088426016) (lf 8255168603) (lf 8255168603))) (node (node (lf 2080497671) (lf 17249018101) (lf 6493974574551758274586) (lf 2080497671)) (node (lf 10920724719606218145800) (lf 3539313) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 738665108095483912) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 14429659287) (lf 140204578824415) (lf 846764696781946912) (lf 14429659287)) (node (lf 91277957943850287122137102) (lf 1144000076588236828) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399305) (lf 8412679177889687191624) (lf 14027399305) (lf 14027399305)) (node (lf 15906676901) (lf 990866690986557448) (lf 15906676901) (lf 15906676901))) (node (node (lf 6241394717) (lf 3195149) (lf 1062963868517138474) (lf 6241394717)) (node (lf 9002857884217955877012) (lf 1080969473014235200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353737) (lf 1112518859460280328) (lf 132506252353737) (lf 132506252353737)) (node (lf 110016824868412175078228012) (lf 846761396367736846) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))) (node (node (node (lf 1409359877) (lf 111830139851395718072385586) (lf 1153042459476590606) (lf 1409359877)) (node (lf 2886000675) (lf 3260747) (lf 1153043558988234840) (lf 2886000675)) (node (lf 95507501207548606221221916) (lf 8265006121918684200988) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68725718605853) (lf 130853897093162) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 663585) (lf 16846250171) (lf 6936768489915630878746) (lf 663585)) (node (lf 12416524425) (lf 3416479) (lf 12416524425) (lf 12416524425)) (node (lf 141300197744801) (lf 9150666019036560490540) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332555800609) (lf 6936642379230459625480) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 84628054252200188107210772) (lf 70927023743041) (lf 990879885126467616) (lf 84628054252200188107210772)) (node (lf 62126769446959) (lf 1134993976845107230) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794255) (lf 9150548947436481200212) (lf 1794255) (lf 1794255)) (node (lf 15504023753) (lf 8191201120230085984264) (lf 15504023753) (lf 15504023753))) (node (node (lf 121508719730837) (lf 3424537) (lf 891809489148756016) (lf 121508719730837)) (node (lf 1564839) (lf 1080987065200279648) (lf 1564839) (lf 1564839)) (node (lf 51133264076821) (lf 114354578415630) (lf 51133264076821) (lf 51133264076821)) (node (lf 9298240007367613317292) (lf 990879885126008846) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 2617368583) (lf 8121131109) (lf 720657310145576980) (lf 2617368583)) (node (lf 99517413531813) (lf 3244381) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472877) (lf 9371909846634584522782) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709890928797) (lf 1153057306105086000) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 29139004465171) (lf 114852675792886373586534460) (lf 9445669799132769419290) (lf 29139004465171)) (node (lf 33538124898341) (lf 774702708119928856) (lf 33538124898341) (lf 33538124898341)) (node (lf 680003) (lf 8855446060660679245876) (lf 680003) (lf 680003)) (node (lf 123709890896033) (lf 8117261021547782684680) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1269787) (lf 141304359002305) (lf 8191147092427720228900) (lf 1269787)) (node (lf 132504104607919) (lf 1008900883859898412) (lf 132504104607919) (lf 132504104607919)) (node (lf 15906513101) (lf 9298240000213807661152) (lf 15906513101) (lf 15906513101)) (node (lf 1117024664420122824) (lf 990866690986934280) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 86441664369572614550765582) (lf 3408169) (lf 8191345257408394657840) (lf 86441664369572614550765582)) (node (lf 8120639529) (lf 1144050654123114616) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951430) (lf 140749501890574) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140203907735783) (lf 96760244813838) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 79791760605869319544422404) (lf 16443547829) (lf 7674692292762348781588) (lf 79791760605869319544422404)) (node (lf 6912532487) (lf 3457381) (lf 6912532487) (lf 6912532487)) (node (lf 8523358271) (lf 7084333445201925619756) (lf 8523358271) (lf 8523358271)) (node (lf 52232909938719) (lf 990906279244038224) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 117110136348821) (lf 9445872513900345000124) (lf 8707601881097975398432) (lf 117110136348821)) (node (lf 130304812916909) (lf 810733704162213916) (lf 130304812916909) (lf 130304812916909)) (node (lf 127008023109831) (lf 8265105220901695832128) (lf 127008023109831) (lf 127008023109831)) (node (lf 1603345245797105700) (lf 9445453616455050592264) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 8043618171440365453450) (lf 9482770506747171700928) (lf 1062939679261392932) (lf 8043618171440365453450)) (node (lf 1466531) (lf 1008905281906409524) (lf 1466531) (lf 1466531)) (node (lf 14966989007) (lf 1112473779482869768) (lf 14966989007) (lf 14966989007)) (node (lf 16846282987) (lf 720657306387382286) (lf 16846282987) (lf 16846282987))) (node (node (lf 35736342749209) (lf 3506485) (lf 8781587031169715273788) (lf 35736342749209)) (node (lf 94902964506261946789871642) (lf 8265042148516679974936) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332287332377) (lf 990890334647713818) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926084186193) (lf 1062946276330831886) (lf 70926084186193) (lf 70926084186193))))) (node (node (node (node (lf 1138821) (lf 141303419347153) (lf 999913472794427406) (lf 1138821)) (node (lf 106113677893785) (lf 3506497) (lf 9445723872015111913552) (lf 106113677893785)) (node (lf 33539064438813) (lf 7895981168451274506268) (lf 33539064438813) (lf 33539064438813)) (node (lf 14967087323) (lf 1153057305031344160) (lf 14967087323) (lf 14967087323))) (node (node (lf 9961593105864873598982) (lf 2056315) (lf 720660608680460314) (lf 9961593105864873598982)) (node (lf 97318121824393) (lf 3252619) (lf 97318121824393) (lf 97318121824393)) (node (lf 70922862567457) (lf 8265042159511796252716) (lf 70922862567457) (lf 70922862567457)) (node (lf 53332690051161) (lf 891787497707782152) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 14429708439) (lf 9445881521099733975230) (lf 8781496943784004911136) (lf 14429708439)) (node (lf 1071961176731410598) (lf 783713205909569566) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 745549) (lf 8855446071655795523656) (lf 745549) (lf 745549)) (node (lf 61029808136231) (lf 6936768480020026228744) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 51131384569877) (lf 3326221) (lf 129749620555818) (lf 51131384569877)) (node (lf 516135) (lf 1144019867797536832) (lf 516135) (lf 516135)) (node (lf 1080987069898670284) (lf 98416625664014) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 130307900350637) (lf 990876586591076366) (lf 130307900350637) (lf 130307900350637)))) (node (node (node (lf 2483200005) (lf 2007251) (lf 1071986461069115406) (lf 2483200005)) (node (lf 1351717) (lf 3211601) (lf 9445804943405474496604) (lf 1351717)) (node (lf 106115557187741) (lf 8855401011470265925660) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057693) (lf 1112503468981616688) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 1204243) (lf 70926889607261) (lf 8191147086930162090010) (lf 1204243)) (node (lf 58827831877675) (lf 3383707) (lf 58827831877675) (lf 58827831877675)) (node (lf 141300197728417) (lf 9372062976718496792620) (lf 141300197728417) (lf 141300197728417)) (node (lf 70925010280481) (lf 8117233999950018412552) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 84122774184073) (lf 70926889590849) (lf 8191345248612301635616) (lf 84122774184073)) (node (lf 4362477613) (lf 900812293779554344) (lf 4362477613) (lf 4362477613)) (node (lf 1794187) (lf 9150666041026793046100) (lf 1794187) (lf 1794187)) (node (lf 16711999689) (lf 891787498916200456) (lf 16711999689) (lf 16711999689))) (node (node (lf 990895282651873428) (lf 3244315) (lf 9445624775231123537968) (lf 990895282651873428)) (node (lf 2023591) (lf 1144037459110920259) (lf 2023591) (lf 2023591)) (node (lf 16443482325) (lf 5905997838) (lf 16443482325) (lf 16443482325)) (node (lf 69826572574823) (lf 1153009474127265806) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 13355786375) (lf 8389566549) (lf 738671708655091732) (lf 13355786375)) (node (lf 125906229502117) (lf 3162463) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971869) (lf 7896071247040891846696) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298167940976811344076) (lf 1112503469786923068) (lf 9298167940976811344076) (lf 9298167940976811344076))) (node (node (lf 46732801187861) (lf 139105067049149) (lf 8191345245313766752282) (lf 46732801187861)) (node (lf 59927477723179) (lf 900803497686532120) (lf 59927477723179) (lf 59927477723179)) (node (lf 125358554317000) (lf 9372026952319524274228) (lf 125358554317000) (lf 125358554317000)) (node (lf 1013431976714698912) (lf 9445426594857286320136) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 32437673615379) (lf 141304358904033) (lf 7674692301558441803812) (lf 32437673615379)) (node (lf 132504104607913) (lf 1144008872681259052) (lf 132504104607913) (lf 132504104607913)) (node (lf 1695823) (lf 9372081019704308629600) (lf 1695823) (lf 1695823)) (node (lf 1117024664419893416) (lf 1152996279988191240) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 122606352326807) (lf 3162411) (lf 8707863098672456384560) (lf 122606352326807)) (node (lf 12416622745) (lf 8264843990133075312664) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 806241100255068180) (lf 53332287348821) (lf 53332287348821)) (node (lf 131407143362735) (lf 5905924110) (lf 131407143362735) (lf 131407143362735)))) (node (node (node (lf 756688309476966532) (lf 974951) (lf 8781541973183208931348) (lf 756688309476966532)) (node (lf 15503532199) (lf 3195245) (lf 15503532199) (lf 15503532199)) (node (lf 8523341871) (lf 8855220876281263800364) (lf 8523341871) (lf 8523341871)) (node (lf 105784551419033653416149022) (lf 1112519963803762768) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7822230218758660702340) (lf 2089087) (lf 87966836146208) (lf 7822230218758660702340)) (node (lf 129754989985965) (lf 864776894858919964) (lf 129754989985965) (lf 129754989985965)) (node (lf 1035945575462789254) (lf 9150593972437638709312) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15369789605) (lf 7305649318299359805448) (lf 15369789605) (lf 15369789605))) (node (node (lf 2214830107) (lf 9482761497348356702400) (lf 96762929217578) (lf 2214830107)) (node (lf 33538661720085) (lf 864793392365174842) (lf 33538661720085) (lf 33538661720085)) (node (lf 16040845519) (lf 806241099449761800) (lf 16040845519) (lf 16040845519)) (node (lf 68727060930667) (lf 846758097832804366) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 53330676293663) (lf 3424567) (lf 1071960072789884988) (lf 53330676293663)) (node (lf 105016045559963) (lf 7896161310237346398232) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769417) (lf 1112479278651703328) (lf 66526963769417) (lf 66526963769417)) (node (lf 111225898279995991998988336) (lf 936852081955274766) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))))) (node (node (node (node (node (lf 155653) (lf 132507192107217) (lf 1071960072789655566) (lf 155653)) (node (lf 53330676293661) (lf 3391803) (lf 8781587036667273412678) (lf 53330676293661)) (node (lf 9224227824150620029082) (lf 8855401009271242670104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103972048137830297584173080) (lf 936847139521822752) (lf 103972048137830297584173080) (lf 103972048137830297584173080))) (node (node (lf 900812294652502148) (lf 2023639) (lf 990873288056700948) (lf 900812294652502148)) (node (lf 1384489) (lf 3211631) (lf 1384489) (lf 1384489)) (node (lf 12819325103) (lf 7084387488397454164012) (lf 12819325103) (lf 12819325103)) (node (lf 123710025162911) (lf 130853897093208) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 2080579607) (lf 115457101795695841518534718) (lf 792721501253402656) (lf 2080579607)) (node (lf 61026184060971) (lf 1008892084880957468) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027399367) (lf 9372026958916594040896) (lf 14027399367) (lf 14027399367)) (node (lf 1941733) (lf 8707601867903835865096) (lf 1941733) (lf 1941733))) (node (node (lf 51129237069845) (lf 3318163) (lf 936852081955274794) (lf 51129237069845)) (node (lf 101716973625493) (lf 1135009370007896122) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 1112503466297262088) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930637) (lf 999880487445102606) (lf 68727060930637) (lf 68727060930637)))) (node (node (node (lf 1335431) (lf 16174948529) (lf 122052099637262) (lf 1335431)) (node (lf 1008894837821505688) (lf 3227975) (lf 9445804936808404729936) (lf 1008894837821505688)) (node (lf 68723839311925) (lf 7896017197248293535772) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846151899) (lf 1112503468176310308) (lf 16846151899) (lf 16846151899))) (node (node (lf 2214715401) (lf 17114833147) (lf 9445453626350655242266) (lf 2214715401)) (node (lf 11879653541) (lf 3473785) (lf 11879653541) (lf 11879653541)) (node (lf 96718788228421268288176160) (lf 9371846803936382615596) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70925010329689) (lf 1062924286097997832) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 18143619751945) (lf 70927023841393) (lf 8781541979780278698016) (lf 18143619751945)) (node (lf 1450033) (lf 954849991749959710) (lf 1450033) (lf 1450033)) (node (lf 876611) (lf 9371981927318366765128) (lf 876611) (lf 876611)) (node (lf 15504007367) (lf 8191147077034557440008) (lf 15504007367) (lf 15504007367))) (node (node (lf 121506840682651) (lf 3457297) (lf 846773492874969136) (lf 121506840682651)) (node (lf 1564857) (lf 1117009265149542484) (lf 1564857) (lf 1564857)) (node (lf 14430150867) (lf 98417296834574) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 738678302235164686) (lf 139104127590573) (lf 139104127590573)))) (node (node (node (lf 1220741) (lf 2056371) (lf 7674539170375017906196) (lf 1220741)) (node (lf 55528894341157) (lf 3342675) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399599773) (lf 9371954881531346681884) (lf 103916399599773) (lf 103916399599773)) (node (lf 105181121531399715726917660) (lf 990888683031461936) (lf 105181121531399715726917660) (lf 105181121531399715726917660))) (node (node (lf 10134659219) (lf 70926889361469) (lf 8117414153830718210074) (lf 10134659219)) (node (lf 10994736881380318609451) (lf 94567328669740) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 7121298999747529801888) (lf 9372026949020989390894) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025212113) (lf 6051225685288554807304) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 101715631349897) (lf 70926621089857) (lf 90165859401764) (lf 101715631349897)) (node (lf 7583703081) (lf 783720902490964012) (lf 7583703081) (lf 7583703081)) (node (lf 7315529805) (lf 9371954913417183887446) (lf 7315529805) (lf 7315529805)) (node (lf 16711983305) (lf 9445624753240890982408) (lf 16711983305) (lf 16711983305))) (node (node (lf 34636831121435) (lf 3359007) (lf 8781587024572645507120) (lf 34636831121435)) (node (lf 3825639465) (lf 1144039659006836836) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 135804450734094) (lf 1761367) (lf 1761367)) (node (lf 69826438291503) (lf 936838887815544846) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1677795335) (lf 16712114405) (lf 7674638249566820237332) (lf 1677795335)) (node (lf 8412526037914533249156) (lf 3375457) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298023808194401632412) (lf 7896161319033439420456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298167940976408625308) (lf 936857586157355078) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 83418980840616371454885892) (lf 141304224522429) (lf 6493992592248802672672) (lf 83418980840616371454885892)) (node (lf 59927477755949) (lf 1134990678310223896) (lf 59927477755949) (lf 59927477755949)) (node (lf 1630279) (lf 9371954898024021098554) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 7305631303900850290696) (lf 15504023779) (lf 15504023779))) (node (node (lf 10404368998033204142098) (lf 141304224751809) (lf 936838888352776228) (lf 10404368998033204142098)) (node (lf 1080969475564880040) (lf 1026916381881040942) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6375989319) (lf 98418102820912) (lf 6375989319) (lf 6375989319)) (node (lf 8255299691) (lf 8707863076682223829000) (lf 8255299691) (lf 8255299691))) (node (node (lf 999903581619609754) (lf 3326251) (lf 9445804919216218685488) (lf 999903581619609754)) (node (lf 12416524441) (lf 7895981166252251250712) (lf 12416524441) (lf 12416524441)) (node (lf 66526963769431) (lf 806232304564568090) (lf 66526963769431) (lf 66526963769431)) (node (lf 9372026984762097385646) (lf 140746078633998) (lf 9372026984762097385646) (lf 9372026984762097385646))))) (node (node (node (node (lf 286727) (lf 16175194289) (lf 990900775847247886) (lf 286727)) (node (lf 6510092321) (lf 3277117) (lf 999913472794493008) (lf 6510092321)) (node (lf 35738222026805) (lf 9371954879332323426328) (lf 35738222026805) (lf 35738222026805)) (node (lf 8255152219) (lf 1112510064977739808) (lf 8255152219) (lf 8255152219))) (node (node (lf 368669) (lf 113643749955258445950812216) (lf 8707854076080038838292) (lf 368669)) (node (lf 89462576903014139050622984) (lf 3441009) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 17114325167) (lf 7379562415175108132908) (lf 17114325167) (lf 17114325167)) (node (lf 9371954918371161194702) (lf 666607512983814152) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 10268893331) (lf 141304358887647) (lf 8781442900588476366880) (lf 10268893331)) (node (lf 61027123585067) (lf 1116978478823964700) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912455614601) (lf 8855392028460266979400) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876133) (lf 846751500763217928) (lf 1876133) (lf 1876133))) (node (node (lf 2214830101) (lf 3383707) (lf 1062958370958917674) (lf 2214830101)) (node (lf 9002857885867424759972) (lf 963875882702389312) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085573321) (lf 999897532694511624) (lf 123709085573321) (lf 123709085573321)) (node (lf 110016824881924623630630956) (lf 720660604922314766) (lf 110016824881924623630630956) (lf 110016824881924623630630956)))) (node (node (node (lf 729663413244969092) (lf 958563) (lf 999920069864292366) (lf 729663413244969092)) (node (lf 1008911880453062808) (lf 3162443) (lf 1153042459476590680) (lf 1008911880453062808)) (node (lf 68723570810925) (lf 8264979100320919928860) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810525) (lf 114361222430762) (lf 1810525) (lf 1810525))) (node (node (lf 401417) (lf 17114816747) (lf 936833390257455130) (lf 401417)) (node (lf 101716705222793) (lf 3219847) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115691421857) (lf 8855446056262632734764) (lf 106115691421857) (lf 106115691421857)) (node (lf 70925010329633) (lf 5903624711100845686792) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 48930482233353) (lf 70927023808609) (lf 8191291205416773091360) (lf 48930482233353)) (node (lf 3288719401) (lf 1080950781316562974) (lf 3288719401) (lf 3288719401)) (node (lf 1794253) (lf 9372062992111659581512) (lf 1794253) (lf 1794253)) (node (lf 9076870067985174806694) (lf 7674692286165279014920) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 103914654638229) (lf 3293461) (lf 8781496952580097933360) (lf 103914654638229)) (node (lf 1564851) (lf 1026938372113596502) (lf 1564851) (lf 1564851)) (node (lf 14430134419) (lf 103366105989134) (lf 14430134419) (lf 14430134419)) (node (lf 8855504637150434525356) (lf 891800691847462926) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 2617319431) (lf 9224480056518695862450) (lf 6493974571253223391252) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 3277145) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557138589) (lf 9371846796239801221150) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103322218715) (lf 1071955129416925232) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 14161240211) (lf 114852675792889672658419772) (lf 8117504225823265783834) (lf 14161240211)) (node (lf 33538393350187) (lf 702645109250031640) (lf 33538393350187) (lf 33538393350187)) (node (lf 9445602264933327044768) (lf 8265042163909842763828) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025113761) (lf 7305604282303086018568) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 828746454143238280) (lf 141304359002361) (lf 7674638258362913259556) (lf 828746454143238280)) (node (lf 132503030849709) (lf 864785695783780396) (lf 132503030849709) (lf 132503030849709)) (node (lf 893005) (lf 9372062999808240975958) (lf 893005) (lf 893005)) (node (lf 16712081577) (lf 8707800026287440527368) (lf 16712081577) (lf 16712081577))) (node (node (lf 52231030431759) (lf 3227941) (lf 1062946276331159600) (lf 52231030431759)) (node (lf 4362543129) (lf 1144046256076603504) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038939215151126) (lf 135805524606990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 110621361574202983892762670) (lf 1062939679260966926) (lf 110621361574202983892762670) (lf 110621361574202983892762670)))) (node (node (node (lf 2751668233) (lf 16980549845) (lf 8707655917696434176020) (lf 2751668233)) (node (lf 6912548903) (lf 3514795) (lf 6912548903) (lf 6912548903)) (node (lf 4362592315) (lf 9371954888128416448552) (lf 4362592315) (lf 4362592315)) (node (lf 53332690001951) (lf 1071965574978715718) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 99516339658901) (lf 139104127525053) (lf 738678305724858400) (lf 99516339658901)) (node (lf 7315365933) (lf 774704907143184412) (lf 7315365933) (lf 7315365933)) (node (lf 98531217785703672605851654) (lf 8855337980866691924032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603345246266892386) (lf 8191075019440519381000) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 6862900449933387776138) (lf 141303956250849) (lf 8781587017975575740452) (lf 6862900449933387776138)) (node (lf 483379) (lf 1135002772938129454) (lf 483379) (lf 483379)) (node (lf 6375989263) (lf 135798812950536) (lf 6375989263) (lf 6375989263)) (node (lf 15906726115) (lf 9445795890026731372552) (lf 15906726115) (lf 15906726115))) (node (node (lf 2214846493) (lf 3391797) (lf 8117504244514963456060) (lf 2214846493)) (node (lf 33539064422427) (lf 8264952076524132401176) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426882073) (lf 936847139119169562) (lf 66526426882073) (lf 66526426882073)) (node (lf 62129856946225) (lf 96762929217550) (lf 62129856946225) (lf 62129856946225))))) (node (node (node (node (lf 548899) (lf 17248952557) (lf 1153030364848504846) (lf 548899)) (node (lf 106113677910169) (lf 3408193) (lf 8191345275000580702288) (lf 106113677910169)) (node (lf 33539064504365) (lf 6420241642551826022428) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087579) (lf 1062937480976498720) (lf 6376087579) (lf 6376087579))) (node (node (lf 3154239495) (lf 16712114361) (lf 6936696432321592819738) (lf 3154239495)) (node (lf 10920724719606218129416) (lf 3359091) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 70922862583857) (lf 9298023798844391161900) (lf 70922862583857) (lf 70922862583857)) (node (lf 9371954918370892693662) (lf 74769609375752) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 10671546515) (lf 140203773386943) (lf 8117414157129253093408) (lf 10671546515)) (node (lf 131403519221927) (lf 1144000075715338268) (lf 131403519221927) (lf 131403519221927)) (node (lf 1646729) (lf 8855401035659521736776) (lf 1646729) (lf 1646729)) (node (lf 16443547813) (lf 1062924286098227208) (lf 16443547813) (lf 16443547813))) (node (node (lf 51131384602653) (lf 3244301) (lf 1071971067906097194) (lf 51131384602653)) (node (lf 516153) (lf 1080969471201927232) (lf 516153) (lf 516153)) (node (lf 8855446076609906966728) (lf 1071955126732570632) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 110016824881924623227781164) (lf 891797393312530446) (lf 110016824881924623227781164) (lf 110016824881924623227781164)))) (node (node (node (lf 2483101701) (lf 2023669) (lf 1062971565098647566) (lf 2483101701)) (node (lf 6644129827) (lf 3293515) (lf 1071986461069115480) (lf 6644129827)) (node (lf 95509714830349899919622172) (lf 9298059818845317169180) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 68725987057749) (lf 891811144321777712) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 663601) (lf 16846119099) (lf 7674638252865355120666) (lf 663601)) (node (lf 6789194545579406164104) (lf 3441021) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115557171361) (lf 9298239971626505338924) (lf 106115557171361) (lf 106115557171361)) (node (lf 70925010313297) (lf 7305577260705321746440) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 84628054252200188107210760) (lf 70927023611969) (lf 999887084515426336) (lf 84628054252200188107210760)) (node (lf 7583703087) (lf 1144001176099864606) (lf 7583703087) (lf 7583703087)) (node (lf 1925327) (lf 9371909876321398472788) (lf 1925327) (lf 1925327)) (node (lf 15504023721) (lf 8707709954294892953608) (lf 15504023721) (lf 15504023721))) (node (node (lf 846764701413228692) (lf 3490073) (lf 8117459201921619902512) (lf 846764701413228692)) (node (lf 1564823) (lf 1117015862219309152) (lf 1564823) (lf 1564823)) (node (lf 14832804051) (lf 114361222430734) (lf 14832804051) (lf 14832804051)) (node (lf 1957999) (lf 999887084514967566) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4764852231) (lf 8121131093) (lf 8117288049742616723476) (lf 4764852231)) (node (lf 125905692598437) (lf 3277149) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472861) (lf 8855446048566051340318) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218701) (lf 936852081955274803) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 29139004497941) (lf 141304224768221) (lf 990876586591584282) (lf 29139004497941)) (node (lf 3020251173) (lf 783709907374686232) (lf 3020251173) (lf 3020251173)) (node (lf 811075) (lf 9150593965840568942644) (lf 811075) (lf 811075)) (node (lf 141302345474209) (lf 8191047997842755108872) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 32437673631771) (lf 141304358969585) (lf 8707655926492527198244) (lf 32437673631771)) (node (lf 106114751766697) (lf 1026915282369413164) (lf 106114751766697) (lf 106114751766697)) (node (lf 1810637) (lf 9372026976508780085344) (lf 1810637) (lf 1810637)) (node (lf 1117024664420122792) (lf 999873890375893000) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 88521357615255) (lf 3424553) (lf 8707854091473201627184) (lf 88521357615255)) (node (lf 8120639513) (lf 1144050653250650179) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568553951382) (lf 140754065293326) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140203907735759) (lf 103358119886862) (lf 140203907735759) (lf 140203907735759)))) (node (node (node (lf 92919001325703) (lf 16443416757) (lf 8117414150532183326740) (lf 92919001325703)) (node (lf 11342766243) (lf 3359079) (lf 11342766243) (lf 11342766243)) (node (lf 4228341807) (lf 7379481350381815316524) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418591) (lf 1112510068198965328) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 6641530511650192507012) (lf 9445872513899808129212) (lf 792721498568998944) (lf 6641530511650192507012)) (node (lf 130304812884133) (lf 810733699330375708) (lf 130304812884133) (lf 130304812884133)) (node (lf 1035945575865450695) (lf 9150548936441364922432) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1603345246266892324) (lf 738665108498317320) (lf 1603345246266892324) (lf 1603345246266892324))) (node (node (lf 8043618172539877081226) (lf 9482770506747171569856) (lf 1153011673150980132) (lf 8043618172539877081226)) (node (lf 1466515) (lf 1026919680415924276) (lf 1466515) (lf 1466515)) (node (lf 16040730831) (lf 806232303356608520) (lf 16040730831) (lf 16040730831)) (node (lf 1126030764565946594) (lf 738671705165299726) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 53328528793625) (lf 3522869) (lf 9445669817824467091516) (lf 53328528793625)) (node (lf 94905178124558541550665770) (lf 8855337958876459368472) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865737) (lf 1112510064575086618) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926084186161) (lf 1071953475719790606) (lf 70926084186161) (lf 70926084186161))))) (node (node (node (node (lf 1204357) (lf 141303419347121) (lf 1062963868517138446) (lf 1204357)) (node (lf 123705863938201) (lf 3522881) (lf 8781650092559614853200) (lf 123705863938201)) (node (lf 68723570860077) (lf 8855211860285916020764) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853203) (lf 98417296883748) (lf 14832853203) (lf 14832853203))) (node (node (lf 122889) (lf 8523849851) (lf 8117288053041151606810) (lf 122889)) (node (lf 11879653543) (lf 3375481) (lf 11879653543) (lf 11879653543)) (node (lf 70922862469153) (lf 8486403088396713525292) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332690051153) (lf 936823494652575752) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 7895918115861830975622) (lf 9445881518900173848766) (lf 7674737335355692335136) (lf 7895918115861830975622)) (node (lf 130853696299174) (lf 810734803673841694) (lf 130853696299174) (lf 130853696299174)) (node (lf 876621) (lf 9150593976835685220424) (lf 876621) (lf 876621)) (node (lf 13208400242012121219142) (lf 7305703361494888349704) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 6241624093) (lf 3162383) (lf 130849266401322) (lf 6241624093)) (node (lf 516119) (lf 1026930675532202056) (lf 516119) (lf 516119)) (node (lf 1080987069898670280) (lf 135800021008398) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 139104127639725) (lf 999883785980035086) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 10000343173) (lf 2007219) (lf 1153051255569743886) (lf 10000343173)) (node (lf 29139809902627) (lf 3244369) (lf 9445804944504986124382) (lf 29139809902627)) (node (lf 139101174472891) (lf 9371909845535072895004) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556701) (lf 98418102566960) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1543675923) (lf 68727732019293) (lf 8707655920994969059354) (lf 1543675923)) (node (lf 32438747488291) (lf 3408255) (lf 32438747488291) (lf 32438747488291)) (node (lf 106115288670369) (lf 9372080991117006307372) (lf 106115288670369) (lf 106115288670369)) (node (lf 106389051217826615441096736) (lf 8191020976244990836744) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 88520954929289) (lf 70926889525345) (lf 792723697592254500) (lf 88520954929289)) (node (lf 62126769446957) (lf 1008898684836642856) (lf 62126769446957) (lf 62126769446957)) (node (lf 1925259) (lf 9372026969911710318676) (lf 1925259) (lf 1925259)) (node (lf 16711999657) (lf 8117459179931387346952) (lf 16711999657) (lf 16711999657))) (node (node (lf 990895282853224596) (lf 3277083) (lf 936845485422542896) (lf 990895282853224596)) (node (lf 2023575) (lf 1035953267949748324) (lf 2023575) (lf 2023575)) (node (lf 14832803989) (lf 12013207566) (lf 14832803989) (lf 14832803989)) (node (lf 62129856897071) (lf 90162772344846) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 13355901063) (lf 8389566517) (lf 936830091722571796) (lf 13355901063)) (node (lf 125906229436549) (lf 3211615) (lf 125906229436549) (lf 125906229436549)) (node (lf 139100905906333) (lf 8265006128515753967656) (lf 139100905906333) (lf 139100905906333)) (node (lf 8265136760400524181660) (lf 1112511166368432188) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 83417800140907063963435012) (lf 141304224719085) (lf 8707854079378573721626) (lf 83417800140907063963435012)) (node (lf 7315234859) (lf 963853892469833752) (lf 7315234859) (lf 7315234859)) (node (lf 116561924391044) (lf 8265006138411358617658) (lf 116561924391044) (lf 116561924391044)) (node (lf 1153045214564941984) (lf 6051252706886319079432) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 50029859659795) (lf 141304358904001) (lf 8707709969688055742500) (lf 50029859659795)) (node (lf 864788446912544936) (lf 810743599766863918) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5436465223) (lf 9298276037806919712880) (lf 5436465223) (lf 5436465223)) (node (lf 1117024664285675688) (lf 8191345235418162102280) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 122608365609119) (lf 3195179) (lf 8781650074967428808752) (lf 122608365609119)) (node (lf 16711622837) (lf 7895918115857467949080) (lf 16711622837) (lf 16711622837)) (node (lf 48934106603593) (lf 1112485874916261908) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372026984762366017742) (lf 120952453414926) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 900803497552822404) (lf 974935) (lf 936830092259754004) (lf 900803497552822404)) (node (lf 11745419427) (lf 3260781) (lf 11745419427) (lf 11745419427)) (node (lf 12953575611) (lf 7379508371979579588652) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424664121374) (lf 1153035865829670992) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 7822230220957683957892) (lf 70927023726687) (lf 1062937480237760544) (lf 7822230220957683957892)) (node (lf 129754989961380) (lf 900805696709787676) (lf 129754989961380) (lf 129754989961380)) (node (lf 1035945575865442438) (lf 9298167925027583557696) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906676963) (lf 7674584199774221926408) (lf 15906676963) (lf 15906676963))) (node (node (lf 33537319477275) (lf 3162371) (lf 990888681219162154) (lf 33537319477275)) (node (lf 93091568025198314593337380) (lf 1008908580441292858) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1071978771065200838) (lf 1112485874110955528) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 62129722712109) (lf 891794094777597966) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 2214830105) (lf 3473719) (lf 9445732868219250393148) (lf 2214830105)) (node (lf 138001528627387) (lf 8265096191712208519192) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332287234073) (lf 98417028448288) (lf 53332287234073) (lf 53332287234073)) (node (lf 13577380161132323012656) (lf 103359999082510) (lf 13577380161132323012656) (lf 13577380161132323012656)))))) (node (node (node (node (node (lf 286725) (lf 132507192107185) (lf 1153024867290284046) (lf 286725)) (node (lf 4362346521) (lf 3440955) (lf 1071965570348023878) (lf 4362346521)) (node (lf 1126003273486450842) (lf 9150548914451132366872) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1794139) (lf 1112503467907874848) (lf 1794139) (lf 1794139))) (node (node (lf 1269899) (lf 2039929) (lf 999880487445659668) (lf 1269899)) (node (lf 22542605918217) (lf 3285391) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819325087) (lf 8264979109117012951084) (lf 12819325087) (lf 12819325087)) (node (lf 123710025097375) (lf 135805658841176) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 5838675991) (lf 141304358985967) (lf 8117360113933724549152) (lf 5838675991)) (node (lf 61026184060943) (lf 1026906486276390940) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646791) (lf 9298276011418640646208) (lf 1646791) (lf 1646791)) (node (lf 15906676901) (lf 8781388844198808289288) (lf 15906676901) (lf 15906676901))) (node (node (lf 4093878299) (lf 3326211) (lf 1062952873400696874) (lf 4093878299)) (node (lf 103915996881045) (lf 1144016569262653498) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965257) (lf 98415418212360) (lf 7583965257) (lf 7583965257)) (node (lf 68727060930605) (lf 1062930883167813646) (lf 68727060930605) (lf 68727060930605)))) (node (node (node (lf 1204363) (lf 141303419117745) (lf 129749620555790) (lf 1204363)) (node (lf 8265006124671624773784) (lf 3260743) (lf 999920069864292440) (lf 8265006124671624773784)) (node (lf 35738221912093) (lf 8264952078723155656732) (lf 35738221912093) (lf 35738221912093)) (node (lf 14967070875) (lf 1062947929356861476) (lf 14967070875) (lf 14967070875))) (node (node (lf 3288457225) (lf 16980599019) (lf 7674584209669826576410) (lf 3288457225)) (node (lf 101716168319113) (lf 3506553) (lf 101716168319113) (lf 101716168319113)) (node (lf 96718788228421268019740704) (lf 8265105209906579554348) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 53332690018337) (lf 1071931485486956552) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 31338296188949) (lf 70927023841377) (lf 9445624766435030515744) (lf 31338296188949)) (node (lf 26941189365801) (lf 963857191004717086) (lf 26941189365801) (lf 26941189365801)) (node (lf 876635) (lf 9150666034429723279432) (lf 876635) (lf 876635)) (node (lf 16040911047) (lf 8707655911099364409352) (lf 16040911047) (lf 16040911047))) (node (node (lf 103914386186389) (lf 3178773) (lf 8117414165925346115632) (lf 103914386186389)) (node (lf 1515687) (lf 1135023663659057236) (lf 1515687) (lf 1515687)) (node (lf 14698586323) (lf 12012830734) (lf 14698586323) (lf 14698586323)) (node (lf 139104127393965) (lf 87963749056526) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 1351813) (lf 1859795) (lf 693635712381304852) (lf 1351813)) (node (lf 55528894275589) (lf 3424599) (lf 55528894275589) (lf 55528894275589)) (node (lf 139100906021037) (lf 9372026939125384740892) (lf 139100906021037) (lf 139100906021037)) (node (lf 105181121517887267174711324) (lf 999897535378866224) (lf 105181121517887267174711324) (lf 105181121517887267174711324))) (node (node (lf 10403094675) (lf 68727329366109) (lf 7674737332057157451802) (lf 10403094675)) (node (lf 10994736881380184383522) (lf 123154631229507) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 9445602264933595545776) (lf 8264979113515059462196) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490653) (lf 693629112224530440) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 6789122479188201341064) (lf 70926620958785) (lf 1062939679261016100) (lf 6789122479188201341064)) (node (lf 7583834161) (lf 783720897659125804) (lf 7583834161) (lf 7583834161)) (node (lf 663629) (lf 8855473100950141190230) (lf 663629) (lf 663629)) (node (lf 16711983273) (lf 936823495189987336) (lf 16711983273) (lf 16711983273))) (node (node (lf 52229017165851) (lf 3440927) (lf 9445669811227397324848) (lf 52229017165851)) (node (lf 3825639449) (lf 1117024658312331376) (lf 3825639449) (lf 3825639449)) (node (lf 48934106587207) (lf 122057803939854) (lf 48934106587207) (lf 48934106587207)) (node (lf 69826438094895) (lf 90165859352590) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 2751537159) (lf 16712114389) (lf 792714904183635988) (lf 2751537159)) (node (lf 8412526040113556504708) (lf 3440993) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298010295745849426076) (lf 8265105207707556298792) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1826911) (lf 1112503470458011718) (lf 1826911) (lf 1826911))) (node (node (lf 83418980840616371656237060) (lf 139104664527069) (lf 6936714450018637217824) (lf 83418980840616371656237060)) (node (lf 7315267629) (lf 1143997877564981272) (lf 7315267629) (lf 7315267629)) (node (lf 56630687899719) (lf 9372026955618059157562) (lf 56630687899719) (lf 56630687899719)) (node (lf 1053968771944571042) (lf 7674566185375712411656) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 10404369013426501156891) (lf 141304224686305) (lf 8117504231320823922724) (lf 10404369013426501156891)) (node (lf 1080969475564863656) (lf 1035923581135798318) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 7449731143) (lf 74770213355528) (lf 7449731143) (lf 7449731143)) (node (lf 7449960491) (lf 8781650052977196253192) (lf 7449960491) (lf 7449960491))) (node (node (lf 999903581619609750) (lf 3359023) (lf 7674737350748855124028) (lf 999903581619609750)) (node (lf 16711622825) (lf 9297933715856727310360) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348761) (lf 1112477079225761818) (lf 53332287348761) (lf 53332287348761)) (node (lf 1974385) (lf 846773490995822606) (lf 1974385) (lf 1974385))))) (node (node (node (node (lf 548871) (lf 141303419363537) (lf 999907975236206606) (lf 548871)) (node (lf 88521357631641) (lf 3309885) (lf 1062963868517204048) (lf 88521357631641)) (node (lf 35738222026797) (lf 9150666008041444212760) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241869851) (lf 999897534305124384) (lf 6241869851) (lf 6241869851))) (node (node (lf 630829) (lf 13872496543863466033208) (lf 8781641052375011262484) (lf 630829)) (node (lf 10920724719606218145828) (lf 3457393) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 17114325151) (lf 7896071249239915102252) (lf 17114325151) (lf 17114325151)) (node (lf 8265145767599913156766) (lf 693629111150690312) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 10671562903) (lf 141304358887615) (lf 9445525687243228184608) (lf 10671562903)) (node (lf 61026049810447) (lf 1134992877333479452) (lf 61026049810447) (lf 61026049810447)) (node (lf 13490512009) (lf 9371900862525073948744) (lf 13490512009) (lf 13490512009)) (node (lf 16443613413) (lf 936823494652805128) (lf 16443613413) (lf 16443613413))) (node (node (lf 51129505521685) (lf 3326217) (lf 114355115524138) (lf 51129505521685)) (node (lf 9002857885867424759956) (lf 1008911878976176192) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353743) (lf 1112511162878771208) (lf 132506252353743) (lf 132506252353743)) (node (lf 110016382146554406048989228) (lf 84665214124046) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 1089541) (lf 1007715) (lf 1062970465587003406) (lf 1089541)) (node (lf 1335331) (lf 3195211) (lf 1062971565098647640) (lf 1335331)) (node (lf 68723570810909) (lf 9150422815860589019164) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057755) (lf 135803645329450) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 663561) (lf 17114816731) (lf 84668301262874) (lf 663561)) (node (lf 12416589993) (lf 3375485) (lf 12416589993) (lf 12416589993)) (node (lf 106115691323553) (lf 9150593961442522431532) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332555800657) (lf 6051198663690790535176) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 84626873552489231146975240) (lf 70927023808577) (lf 8707800039481580060704) (lf 84626873552489231146975240)) (node (lf 62125695688745) (lf 1080950779504255006) (lf 62125695688745) (lf 62125695688745)) (node (lf 1925325) (lf 9372081006510169096264) (lf 1925325) (lf 1925325)) (node (lf 16175128805) (lf 846751502642413576) (lf 16175128805) (lf 16175128805))) (node (node (lf 121506840682645) (lf 3326229) (lf 9445579739234849751088) (lf 121506840682645)) (node (lf 1466535) (lf 1035945571368353878) (lf 1466535) (lf 1466535)) (node (lf 981902380739747986) (lf 108863664209934) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298240007368015970476) (lf 936836688792256526) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 4764803079) (lf 2007157) (lf 6936696429023057936404) (lf 4764803079)) (node (lf 99517413499043) (lf 3178845) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472885) (lf 8486466131094915432478) (lf 139101174472885) (lf 139101174472885)) (node (lf 123709890928845) (lf 1112519961656279088) (lf 123709890928845) (lf 123709890928845))) (node (node (lf 1220629) (lf 114852675792889672658288700) (lf 8707800036183045177370) (lf 1220629)) (node (lf 3288703019) (lf 711652313336627224) (lf 3288703019) (lf 3288703019)) (node (lf 9445602263833815416992) (lf 8855337974269622157364) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345490593) (lf 7674539163777948139528) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 828750302635278472) (lf 141304359002353) (lf 792723700276658212) (lf 828750302635278472)) (node (lf 106114751783081) (lf 954857688331354156) (lf 106114751783081) (lf 106114751783081)) (node (lf 1712333) (lf 9371972933313251541088) (lf 1712333) (lf 1712333)) (node (lf 16174882985) (lf 8781587002582412951560) (lf 16174882985) (lf 16174882985))) (node (node (lf 86440483642843358226989070) (lf 3309861) (lf 1071953475720118320) (lf 86440483642843358226989070)) (node (lf 8120705081) (lf 1144046255204073539) (lf 8120705081) (lf 8120705081)) (node (lf 122609976631495) (lf 130853897093134) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192090855) (lf 1071946878649925646) (lf 132507192090855) (lf 132507192090855)))) (node (node (node (lf 4899151881) (lf 16980549813) (lf 8781442893991406600212) (lf 4899151881)) (node (lf 6912532515) (lf 3391845) (lf 6912532515) (lf 6912532515)) (node (lf 4362592303) (lf 9372062974519473537064) (lf 4362592303) (lf 4362592303)) (node (lf 53332689936415) (lf 114361222496336) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 117108525703317) (lf 9445872513900345131228) (lf 8117306070738196004896) (lf 117108525703317)) (node (lf 103915728511141) (lf 783712106397941788) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768159698950) (lf 9150485886046581620800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418382426148) (lf 8707583853505326350344) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 8043492070650799079562) (lf 141303956250817) (lf 9445669804630327558180) (lf 8043492070650799079562)) (node (lf 1482931) (lf 1144009972192886830) (lf 1482931) (lf 1482931)) (node (lf 7449731087) (lf 806225706286743560) (lf 7449731087) (lf 7449731087)) (node (lf 16846266603) (lf 9445804897225986129928) (lf 16846266603) (lf 16846266603))) (node (node (lf 35736342749213) (lf 3424565) (lf 8191291220809935880252) (lf 35736342749213)) (node (lf 34638576050203) (lf 9371810764144247308312) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 936833392875012122) (lf 53332287332425) (lf 53332287332425)) (node (lf 70926084202577) (lf 990888681219162126) (lf 70926084202577) (lf 70926084202577))))) (node (node (node (node (lf 9518817198302440767492) (lf 16175177937) (lf 114355115524110) (lf 9518817198302440767492)) (node (lf 123705863954585) (lf 3440961) (lf 8707854109065387671632) (lf 123705863954585)) (node (lf 33539064504349) (lf 6641602571436743295004) (lf 33539064504349) (lf 33539064504349)) (node (lf 6107586587) (lf 1112518861070893088) (lf 6107586587) (lf 6107586587))) (node (node (lf 3154370575) (lf 17249018041) (lf 7305631313796454940698) (lf 3154370575)) (node (lf 97318121824421) (lf 3424627) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738221944865) (lf 9371810775139363586092) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371950412022486253726) (lf 792708304429236232) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 14429642899) (lf 9445881521099734106334) (lf 8191201133424225517600) (lf 14429642899)) (node (lf 131404458762415) (lf 756691608145297438) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027399305) (lf 9150548940839411433544) (lf 14027399305) (lf 14027399305)) (node (lf 1892455) (lf 1071931485487185928) (lf 1892455) (lf 1892455))) (node (node (lf 4093878293) (lf 3260685) (lf 1153035862406725674) (lf 4093878293)) (node (lf 466983) (lf 1116998270033264704) (lf 466983) (lf 466983)) (node (lf 1008921229322191048) (lf 1153019920025387016) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139104396091627) (lf 936833390257324046) (lf 139104396091627) (lf 139104396091627)))) (node (node (node (lf 172037) (lf 2056437) (lf 1071978764487606286) (lf 172037)) (node (lf 11208532131) (lf 3342667) (lf 1153051255569743960) (lf 11208532131)) (node (lf 106115557187765) (lf 9371846795140289593372) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332555767837) (lf 1112497971423395888) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 3288604681) (lf 9372081034554964132026) (lf 792718202718519322) (lf 3288604681)) (node (lf 32438747504683) (lf 3539325) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115557105825) (lf 9372026947921477763116) (lf 106115557105825) (lf 106115557105825)) (node (lf 70925010313249) (lf 7674512142180183867400) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 84628054252200188107194376) (lf 70926889590897) (lf 1071944679627096096) (lf 84628054252200188107194376)) (node (lf 35737416605737) (lf 774711504212951080) (lf 35737416605737) (lf 35737416605737)) (node (lf 1695883) (lf 9150593983432754987092) (lf 1695883) (lf 1695883)) (node (lf 16712081639) (lf 9445579717244617195528) (lf 16712081639) (lf 16712081639))) (node (node (lf 990879889489084564) (lf 3162395) (lf 8707755012281399296048) (lf 990879889489084564)) (node (lf 2023615) (lf 1135030260728823904) (lf 2023615) (lf 2023615)) (node (lf 121510330785941) (lf 114357195898894) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856929895) (lf 1062937480237678606) (lf 62129856929895) (lf 62129856929895)))) (node (node (node (lf 10134560903) (lf 8121131061) (lf 6493992585651732906004) (lf 10134560903)) (node (lf 125906229469349) (lf 3293533) (lf 125906229469349) (lf 125906229469349)) (node (lf 103915996946589) (lf 9372062969021915398174) (lf 103915996946589) (lf 103915996946589)) (node (lf 139103322218653) (lf 936852088599216188) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 46731190542357) (lf 141304224768189) (lf 999883785980543002) (lf 46731190542357)) (node (lf 59926403964965) (lf 837753102903230488) (lf 59926403964965) (lf 59926403964965)) (node (lf 15369674953) (lf 9298167918430513791028) (lf 15369674953) (lf 15369674953)) (node (lf 141302345375905) (lf 8707556831907562078216) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 32437539397651) (lf 141304358969569) (lf 8781442902787499622436) (lf 32437539397651)) (node (lf 132503030833321) (lf 1116987274916986924) (lf 132503030833321) (lf 132503030833321)) (node (lf 1941709) (lf 9298276029010826690656) (lf 1941709) (lf 1941709)) (node (lf 1080990369708572840) (lf 1062924286098604040) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 105014166282395) (lf 3457321) (lf 8781641067768174051376) (lf 105014166282395)) (node (lf 12953526453) (lf 1144052853146370172) (lf 12953526453) (lf 12953526453)) (node (lf 1108003719927611542) (lf 806229005626982420) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140203907735727) (lf 108856349114382) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 110512261111943) (lf 991351) (lf 7674737328758622568468) (lf 110512261111943)) (node (lf 11745435815) (lf 3424615) (lf 11745435815) (lf 11745435815)) (node (lf 4228341791) (lf 7895990184446622285868) (lf 4228341791) (lf 4228341791)) (node (lf 69825364353055) (lf 1062963873282097232) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 7822122132367603810436) (lf 9335178535360133824700) (lf 846764694902751264) (lf 7822122132367603810436)) (node (lf 103365905588388) (lf 837755301926486044) (lf 103365905588388) (lf 103365905588388)) (node (lf 963883583378350214) (lf 9371909865326282195008) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15906676963) (lf 6493992579054663139336) (lf 15906676963) (lf 15906676963))) (node (node (lf 1286173) (lf 9482770506746634698944) (lf 846773490995822634) (lf 1286173)) (node (lf 1482805) (lf 1135006071473012788) (lf 1482805) (lf 1482805)) (node (lf 14966972615) (lf 720650715156185096) (lf 14966972615) (lf 14966972615)) (node (lf 1941613) (lf 81366679191566) (lf 1941613) (lf 1941613))) (node (node (lf 4362346527) (lf 3359031) (lf 990895278289256508) (lf 4362346527)) (node (lf 94905178124558541550665754) (lf 9150485864056349065240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48933972287513) (lf 999897533902471194) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926083956785) (lf 1153018270220419086) (lf 70926083956785) (lf 70926083956785))))) (node (node (node (node (lf 1335429) (lf 132507057660081) (lf 1071971067906097166) (lf 1335429)) (node (lf 123708011454621) (lf 3547567) (lf 9445732879214366670928) (lf 123708011454621)) (node (lf 68723570860061) (lf 9371720694350722990108) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846135515) (lf 806241101328810020) (lf 16846135515) (lf 16846135515))) (node (node (lf 270351) (lf 8389615675) (lf 8191075029336124031002) (lf 270351)) (node (lf 11342766217) (lf 3408249) (lf 11342766217) (lf 11342766217)) (node (lf 96716463925156082222497824) (lf 8855337969871575646252) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 70925010329693) (lf 74772696383496) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 1253401) (lf 9408965512754617893054) (lf 8117459193125526880288) (lf 1253401)) (node (lf 130854635831471) (lf 837756401438113822) (lf 130854635831471) (lf 130854635831471)) (node (lf 745551) (lf 9298167929425630068808) (lf 745551) (lf 745551)) (node (lf 13208400242012121219110) (lf 7674638242969750470664) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 85837127663781805736280084) (lf 3211535) (lf 140746079010858) (lf 85837127663781805736280084)) (node (lf 319511) (lf 1144024265844047944) (lf 319511) (lf 319511)) (node (lf 1080987069898653896) (lf 98417028366350) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057823917) (lf 1062934181702746126) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 11074084997) (lf 2056439) (lf 1153052355081388046) (lf 11074084997)) (node (lf 29140078370853) (lf 3260753) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665325) (lf 8855446047466539712540) (lf 103916399665325) (lf 103916399665325)) (node (lf 105181121531399715726983244) (lf 135801497911344) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 1812111379) (lf 70926889558109) (lf 8781442897289941483546) (lf 1812111379)) (node (lf 58827831894059) (lf 3539327) (lf 58827831894059) (lf 58827831894059)) (node (lf 141300197695665) (lf 8855301942174068244526) (lf 141300197695665) (lf 141300197695665)) (node (lf 106390194929471084095471648) (lf 8707529810309797806088) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 88520954912905) (lf 70926889525313) (lf 846766893926006820) (lf 88520954912905)) (node (lf 7583703085) (lf 1026913083346157608) (lf 7583703085) (lf 7583703085)) (node (lf 1053962173398220938) (lf 8486511197877514797142) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 16712081637) (lf 8191246156226359771144) (lf 16712081637) (lf 16712081637))) (node (node (lf 1302559) (lf 3293467) (lf 8117504237917893689392) (lf 1302559)) (node (lf 9076653869361316282518) (lf 1080989264223535204) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 134705007206549) (lf 7986675726) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826572574767) (lf 792723697592205326) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 13356032135) (lf 7852564565) (lf 81369766379540) (lf 13356032135)) (node (lf 6641602578041397330052) (lf 3277151) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7084401006900703232156) (lf 9371810772940340330536) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9298167940976811344028) (lf 1062952878165819452) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 83418980732527781374738436) (lf 141304224719069) (lf 8781641055673546145818) (lf 83418980732527781374738436)) (node (lf 3288703013) (lf 1008889888743620632) (lf 3288703013) (lf 3288703013)) (node (lf 125358017413252) (lf 7896107285733515526202) (lf 125358017413252) (lf 125358017413252)) (node (lf 1153045214564843680) (lf 720650709988802568) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 50031738740763) (lf 141304358772929) (lf 8781496945983028166692) (lf 50031738740763)) (node (lf 8855301943827497320616) (lf 837765197531136046) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376005711) (lf 9372063014101892137072) (lf 6376005711) (lf 6376005711)) (node (lf 1925227) (lf 8707854069482969071624) (lf 1925227) (lf 1925227))) (node (node (lf 122608365592731) (lf 3244331) (lf 9445732861622180626480) (lf 122608365592731)) (node (lf 12953526441) (lf 6862963498122637312024) (lf 12953526441) (lf 12953526441)) (node (lf 66526426882133) (lf 936847138716516372) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372026984762366017710) (lf 122052099260430) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 900812293645844612) (lf 2040055) (lf 8117504222524730900500) (lf 900812293645844612)) (node (lf 11745419399) (lf 3309933) (lf 11745419399) (lf 11745419399)) (node (lf 12953575599) (lf 7896017206044386557996) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424395685918) (lf 1153057308252569680) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 7822230220957885309060) (lf 115457138711704186634747966) (lf 6936768493214165762080) (lf 7822230220957885309060)) (node (lf 1062952877965025444) (lf 954848892238331932) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1646665) (lf 9371954901322555981888) (lf 1646665) (lf 1646665)) (node (lf 130307497681061) (lf 738665111585325064) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 51129505521691) (lf 3195139) (lf 999895880608120874) (lf 51129505521691)) (node (lf 93091568025198314593337364) (lf 1026922978950807610) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 891811141637423112) (lf 1712209) (lf 1712209)) (node (lf 68727060930661) (lf 936830091722391566) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 35736342732825) (lf 3506487) (lf 8117504250012521594950) (lf 35736342732825)) (node (lf 138001394393243) (lf 8855392002071987912728) (lf 138001394393243) (lf 138001394393243)) (node (lf 66526963769369) (lf 806241101060374560) (lf 66526963769369) (lf 66526963769369)) (node (lf 13577380161132188794928) (lf 990895278289027086) (lf 13577380161132188794928) (lf 13577380161132188794928)))))) (node (node (node (node (node (lf 548869) (lf 17248952559) (lf 936857579513495566) (lf 548869)) (node (lf 6509830169) (lf 3506491) (lf 8781650087062056714310) (lf 6509830169)) (node (lf 1126004372998078618) (lf 9371909843336049639448) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6376104027) (lf 98417028825120) (lf 6376104027) (lf 6376104027))) (node (node (lf 237573) (lf 13872528070710259515480) (lf 1071938082557329428) (lf 237573)) (node (lf 26940786647049) (lf 3309935) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114325179) (lf 8855274919476792344620) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862815) (lf 999920075568562268) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 2080563219) (lf 141304358985951) (lf 8191147090228696973344) (lf 2080563219)) (node (lf 25841409253391) (lf 1080949681804935196) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490512009) (lf 9372062987713613070400) (lf 13490512009) (lf 13490512009)) (node (lf 2007269) (lf 9445471630853560107016) (lf 2007269) (lf 2007269))) (node (node (lf 6241361947) (lf 3514795) (lf 1071960072789655594) (lf 6241361947)) (node (lf 134702859460757) (lf 900825487919087680) (lf 134702859460757) (lf 134702859460757)) (node (lf 7584096337) (lf 135798813556744) (lf 7584096337) (lf 7584096337)) (node (lf 68726792429613) (lf 1071938082556772366) (lf 68726792429613) (lf 68726792429613)))) (node (node (node (lf 1335435) (lf 9445818464107209818288) (lf 130849266401294) (lf 1335435)) (node (lf 1008911880453079196) (lf 3293511) (lf 1062970465587003480) (lf 1008911880453079196)) (node (lf 68723839311917) (lf 8855247889082935050268) (lf 68723839311917) (lf 68723839311917)) (node (lf 14698569883) (lf 98418102239274) (lf 14698569883) (lf 14698569883))) (node (node (lf 5435940873) (lf 16980599003) (lf 8117306067439661121562) (lf 5435940873)) (node (lf 12416524453) (lf 3539321) (lf 12416524453) (lf 12416524453)) (node (lf 96718788228420168508112928) (lf 8855401020266358947884) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 70925010329681) (lf 1152996279987585032) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 48930482233365) (lf 70927023841345) (lf 936836689329520672) (lf 48930482233365)) (node (lf 3288719405) (lf 1008893187278503966) (lf 3288719405) (lf 3288719405)) (node (lf 12175328519692063703106) (lf 9298239987019668127816) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 16040911015) (lf 8781442887394336833544) (lf 16040911015) (lf 16040911015))) (node (node (lf 121506572230805) (lf 3227925) (lf 8191201142220318539824) (lf 121506572230805)) (node (lf 1515671) (lf 1144030862913814612) (lf 1515671) (lf 1515671)) (node (lf 14295916691) (lf 98418102239246) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167116) (lf 792721498568917006) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 1105927) (lf 1859763) (lf 8117261028144852451348) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 3178841) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100906021021) (lf 9372062967922403770396) (lf 139100906021021) (lf 139100906021021)) (node (lf 105181121531399715324264476) (lf 1112511165563125808) (lf 105181121531399715324264476) (lf 105181121531399715324264476))) (node (node (lf 14161191059) (lf 68727329366077) (lf 8781541976481743814682) (lf 14161191059)) (node (lf 1417261) (lf 125353654517827) (lf 1417261) (lf 1417261)) (node (lf 9445602264933595545760) (lf 8265006135112823734324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025212065) (lf 6493947543058389352456) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 720660063086346376) (lf 70926084087873) (lf 1071946878649974820) (lf 720660063086346376)) (node (lf 97318524526761) (lf 810742500255236140) (lf 97318524526761) (lf 97318524526761)) (node (lf 7315628109) (lf 9150666042126304673878) (lf 7315628109) (lf 7315628109)) (node (lf 15369576617) (lf 8117504215927661133832) (lf 15369576617) (lf 15369576617))) (node (node (lf 52229017165839) (lf 3490079) (lf 990888681219489840) (lf 52229017165839)) (node (lf 8120639541) (lf 1135039056821846128) (lf 8120639541) (lf 8120639541)) (node (lf 52232775721031) (lf 135804584968206) (lf 52232775721031) (lf 52232775721031)) (node (lf 110621361578709332567834702) (lf 990882084149297166) (lf 110621361578709332567834702) (lf 110621361578709332567834702)))) (node (node (node (lf 22541666164743) (lf 16712114357) (lf 8117360107336654782484) (lf 22541666164743)) (node (lf 8412526040113757855876) (lf 3473761) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808193998979228) (lf 9150548923247225389096) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690034719) (lf 990900781685899334) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 117108525670547) (lf 139104664527037) (lf 7305649331493499338784) (lf 117108525670547)) (node (lf 4094009381) (lf 711654512359882780) (lf 4094009381) (lf 4094009381)) (node (lf 98531217821735768226848834) (lf 7896107289032050409536) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 720650713075810312) (lf 1876069) (lf 1876069))) (node (node (lf 10404369013426366930962) (lf 141304224686273) (lf 8191291207615796346916) (lf 10404369013426366930962)) (node (lf 1466419) (lf 1080959577409585198) (lf 1466419) (lf 1466419)) (node (lf 5302181903) (lf 98415417606152) (lf 5302181903) (lf 5302181903)) (node (lf 8255266859) (lf 9445732839631948070920) (lf 8255266859) (lf 8255266859))) (node (node (lf 999903581552459926) (lf 3440943) (lf 891816086218522684) (lf 999903581552459926)) (node (lf 16711622809) (lf 9371720692151699734552) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882121) (lf 806241100657721370) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926084202605) (lf 891809487940616206) (lf 70926084202605) (lf 70926084202605))))) (node (node (node (node (lf 286739) (lf 141303419363505) (lf 1062958370958917646) (lf 286739)) (node (lf 106113677910173) (lf 3350935) (lf 1071971067906162768) (lf 106113677910173)) (node (lf 35738222026781) (lf 9372062965723380514840) (lf 35738222026781) (lf 35738222026781)) (node (lf 6376087635) (lf 1112511164489383968) (lf 6376087635) (lf 6376087635))) (node (node (lf 1207006484530167812) (lf 13872528070710259286072) (lf 9445804903823055896596) (lf 1207006484530167812)) (node (lf 10920724715757726105608) (lf 3482023) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 9371810785588751483038) (lf 8855301941074556616748) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9371954918371161194654) (lf 720650709317566472) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 10268893319) (lf 141304358756543) (lf 7674692299359418548256) (lf 10268893319)) (node (lf 91276186993368266130636814) (lf 1134992876326379548) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712329) (lf 8265105225299742343240) (lf 1712329) (lf 1712329)) (node (lf 134706081079461) (lf 74772696612872) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 4093911069) (lf 3178765) (lf 990906273405468714) (lf 4093911069)) (node (lf 9002839869819446395028) (lf 1026926277485690944) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353741) (lf 1062947927477813256) (lf 132506252353741) (lf 132506252353741)) (node (lf 110016824881924623630434348) (lf 792718200033984526) (lf 110016824881924623630434348) (lf 110016824881924623630434348)))) (node (node (node (lf 73733) (lf 1007667) (lf 1071977664975962126) (lf 73733)) (node (lf 2885984291) (lf 3244363) (lf 1071978764487606360) (lf 2885984291)) (node (lf 68723570745373) (lf 9371783744745506291740) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718605909) (lf 129754385449002) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 401441) (lf 17114816699) (lf 990876586591207450) (lf 401441)) (node (lf 11879653513) (lf 3391869) (lf 11879653513) (lf 11879653513)) (node (lf 141300197744817) (lf 9371954890327439704108) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010313305) (lf 6493920521460625080328) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 84628054144109948558278664) (lf 70927023743073) (lf 8781587015776552484896) (lf 84628054144109948558278664)) (node (lf 4362477615) (lf 1116979578335592478) (lf 4362477615) (lf 4362477615)) (node (lf 1679499) (lf 8265105231896812109908) (lf 1679499) (lf 1679499)) (node (lf 16711999717) (lf 8117414143935113560072) (lf 16711999717) (lf 16711999717))) (node (node (lf 121508719763613) (lf 3375385) (lf 7674737344151785357360) (lf 121508719763613)) (node (lf 1466519) (lf 1026943869671735392) (lf 1466519) (lf 1466519)) (node (lf 1744981) (lf 135802974158862) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 87966836064270) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1543626759) (lf 8389599349) (lf 7674566191972782178324) (lf 1543626759)) (node (lf 125906229436579) (lf 3195229) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557073053) (lf 8855401012569777553438) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103322218709) (lf 1153019922709741616) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 29138736029715) (lf 114852675792889672121417788) (lf 8781587012478017601562) (lf 29138736029715)) (node (lf 59926672416811) (lf 756688309610414104) (lf 59926672416811) (lf 59926672416811)) (node (lf 581699) (lf 9371846808334429126708) (lf 581699) (lf 581699)) (node (lf 141302345474257) (lf 693629115311538184) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 828750302635262088) (lf 141304359002337) (lf 8117360116132747804708) (lf 828750302635262088)) (node (lf 132503030849705) (lf 963864887586111532) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832771277) (lf 9150666047623862812768) (lf 14832771277) (lf 14832771277)) (node (lf 16711753897) (lf 9445669789237164769288) (lf 16711753897) (lf 16711753897))) (node (node (lf 86441664369572614550798358) (lf 3375401) (lf 1153018270220746800) (lf 86441664369572614550798358)) (node (lf 3825541145) (lf 1135043454868357240) (lf 3825541145) (lf 3825541145)) (node (lf 122609976533143) (lf 135805658841102) (lf 122609976533143) (lf 122609976533143)) (node (lf 140203907735787) (lf 1153011673150554126) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 4899282953) (lf 16443547861) (lf 9445525680646158417940) (lf 4899282953)) (node (lf 6912598055) (lf 3424613) (lf 6912598055) (lf 6912598055)) (node (lf 4362592287) (lf 9372080988917983051816) (lf 4362592287) (lf 4362592287)) (node (lf 69825498701855) (lf 135803645395024) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 117110136316053) (lf 9445872513900345131196) (lf 8191093047033168429088) (lf 117110136316053)) (node (lf 130304007577765) (lf 783712101566103580) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023060679) (lf 9371846814931498893376) (lf 127008023060679) (lf 127008023060679)) (node (lf 1603340847750594596) (lf 8781370829800298774536) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 8043618172539944263818) (lf 141303419248833) (lf 999889283538681892) (lf 8043618172539944263818)) (node (lf 1532083) (lf 837768496066019380) (lf 1532083) (lf 1532083)) (node (lf 14027448519) (lf 806229004821676040) (lf 14027448519) (lf 14027448519)) (node (lf 16040943843) (lf 693635708220506126) (lf 16040943843) (lf 16040943843))) (node (node (lf 2214846489) (lf 3473717) (lf 8707800054874742849596) (lf 2214846489)) (node (lf 67623924883483) (lf 7896107267041817853976) (lf 67623924883483) (lf 67623924883483)) (node (lf 66526963769429) (lf 1112503467505221658) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926084202545) (lf 999895880608120846) (lf 70926084202545) (lf 70926084202545))))) (node (node (node (node (lf 1106053) (lf 16175177905) (lf 990906273405468686) (lf 1106053)) (node (lf 123708011454623) (lf 3473729) (lf 8781641085360360095824) (lf 123708011454623)) (node (lf 68723570860085) (lf 6862963500321660567580) (lf 68723570860085) (lf 68723570860085)) (node (lf 8255135771) (lf 1071955128343183392) (lf 8255135771) (lf 8255135771))) (node (node (lf 5301854223) (lf 1153058410315284664) (lf 7674566195271317061658) (lf 5301854223)) (node (lf 92919941079177) (lf 3539315) (lf 92919941079177) (lf 92919941079177)) (node (lf 70922862567473) (lf 7896107278036934131756) (lf 70922862567473) (lf 70922862567473)) (node (lf 1843297) (lf 846751500762988552) (lf 1843297) (lf 1843297))) (node (node (lf 10671546503) (lf 9445881521099734106302) (lf 8707709967489032486944) (lf 10671546503)) (node (lf 104465417232550) (lf 774706006654812190) (lf 104465417232550) (lf 104465417232550)) (node (lf 647245) (lf 9371909869724328706120) (lf 647245) (lf 647245)) (node (lf 61029808365639) (lf 1152996279987814408) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 6241361941) (lf 3293453) (lf 122052099637290) (lf 6241361941)) (node (lf 466967) (lf 1135012668542779456) (lf 466967) (lf 466967)) (node (lf 1080978823360118984) (lf 98416222961678) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507057873069) (lf 84668301131790) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 303109) (lf 2007267) (lf 1153043558988234766) (lf 303109)) (node (lf 15235063971) (lf 3178833) (lf 9445732885811436437596) (lf 15235063971)) (node (lf 106115557187757) (lf 8265096193911231774748) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725987057741) (lf 936847140595564592) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 10035389090458612383752) (lf 2072701) (lf 8117360110635189665818) (lf 10035389090458612383752)) (node (lf 32438613270563) (lf 3359103) (lf 32438613270563) (lf 32438613270563)) (node (lf 141300197728433) (lf 9298276000423524368428) (lf 141300197728433) (lf 141300197728433)) (node (lf 70925010280529) (lf 666607517547266056) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 88520954929301) (lf 70926889590881) (lf 1153009474127724576) (lf 88520954929301)) (node (lf 3288703017) (lf 837761898996252712) (lf 3288703017) (lf 3288703017)) (node (lf 1925339) (lf 9371954912317672259668) (lf 1925339) (lf 1925339)) (node (lf 16175128745) (lf 7674737322161552801800) (lf 16175128745) (lf 16175128745))) (node (node (lf 990895282853224602) (lf 3195163) (lf 8781541988576371720240) (lf 990895282853224602)) (node (lf 1368215) (lf 1144037459983581280) (lf 1368215) (lf 1368215)) (node (lf 14295916693) (lf 135803645329422) (lf 14295916693) (lf 14295916693)) (node (lf 69826572574827) (lf 1071944679626637326) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 11208302727) (lf 8389566565) (lf 7674584206371291693076) (lf 11208302727)) (node (lf 99517413499013) (lf 3342685) (lf 99517413499013) (lf 99517413499013)) (node (lf 139100905971885) (lf 7379472340983537303592) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103053717661) (lf 936852084572684348) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 46732801155093) (lf 139105067180253) (lf 1153006175592841242) (lf 46732801155093)) (node (lf 4094009387) (lf 864774700667502616) (lf 4094009387) (lf 4094009387)) (node (lf 15369674957) (lf 9371954894725486215220) (lf 15369674957) (lf 15369674957)) (node (lf 1153045214564942032) (lf 8781343808202534502408) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 50031738724379) (lf 141304358969537) (lf 9445525689442251440164) (lf 50031738724379)) (node (lf 132504104607917) (lf 1135001673426501676) (lf 132504104607917) (lf 132504104607917)) (node (lf 15906611405) (lf 9372063005305799114848) (lf 15906611405) (lf 15906611405)) (node (lf 1117019166727536808) (lf 1071931485487562760) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 122606352326811) (lf 3522857) (lf 9445723854422925869104) (lf 122606352326811)) (node (lf 12416622761) (lf 6641530511643681980440) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568553853078) (lf 806232304161914900) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140203773452463) (lf 114354578341902) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 110512261243017) (lf 1040503) (lf 8707754996888236507156) (lf 110512261243017)) (node (lf 11342766215) (lf 3178861) (lf 11342766215) (lf 11342766215)) (node (lf 8523341883) (lf 8486285994806401679404) (lf 8523341883) (lf 8523341883)) (node (lf 105785658228184424664186958) (lf 1071971072536854608) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 7822230220957885309074) (lf 9445872510601273245884) (lf 936836688792338464) (lf 7822230220957885309074)) (node (lf 129754184655012) (lf 864776899690758172) (lf 129754184655012) (lf 129754184655012)) (node (lf 1035941177416278150) (lf 8855446067257749012544) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1876195) (lf 6936714436824497684488) (lf 1876195) (lf 1876195))) (node (node (lf 18143888236565) (lf 9482770504547611443392) (lf 936845484885409834) (lf 18143888236565)) (node (lf 31339638464533) (lf 1144013269854871604) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040714439) (lf 98415417835528) (lf 16040714439) (lf 16040714439)) (node (lf 62129722712165) (lf 792714901499052046) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 6509830175) (lf 3408183) (lf 999902477678215228) (lf 6509830175)) (node (lf 94905178124557991190806554) (lf 9371846792941266337816) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426865689) (lf 806234503990509600) (lf 66526426865689) (lf 66526426865689)) (node (lf 13577380161132323242032) (lf 891816085010481166) (lf 13577380161132323242032) (lf 13577380161132323242032))))) (node (node (node (node (lf 1138823) (lf 17248952529) (lf 1153035862406725646) (lf 1138823)) (node (lf 123708011454617) (lf 3162439) (lf 8781713142954398154832) (lf 123708011454617)) (node (lf 35738221977645) (lf 6862972507520915324956) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832853147) (lf 1112485875990003748) (lf 14832853147) (lf 14832853147))) (node (node (lf 401423) (lf 8523833403) (lf 8707583863400931000346) (lf 401423)) (node (lf 101716705222821) (lf 3424633) (lf 101716705222821) (lf 101716705222821)) (node (lf 96718788228421268288241712) (lf 9150485875051465343020) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 53332690051105) (lf 990866690986328072) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 18143619768341) (lf 2105473) (lf 8191246169420499304480) (lf 18143619768341)) (node (lf 1071961176731410598) (lf 864777999202385950) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 876623) (lf 9371954905720602493000) (lf 876623) (lf 876623)) (node (lf 13208400238163494748198) (lf 792708307113869320) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 88521223397525) (lf 3244303) (lf 7305757426680649449520) (lf 88521223397525)) (node (lf 93696104730989123072213014) (lf 1144024264971190339) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 5839167571) (lf 87968916439054) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091597) (lf 1071941381091704846) (lf 139104396091597) (lf 139104396091597)))) (node (node (node (lf 1122437) (lf 2023635) (lf 6493947549655459119124) (lf 1122437)) (node (lf 55528357437477) (lf 3293521) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399665309) (lf 9150593952646429409308) (lf 103916399665309) (lf 103916399665309)) (node (lf 105180088500219139439820828) (lf 990888681219186736) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 1812127763) (lf 70926889492573) (lf 9445525683944693301274) (lf 1812127763)) (node (lf 10994520702001000833058) (lf 3277185) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 141300197695649) (lf 9371846805035894243374) (lf 141300197695649) (lf 141300197695649)) (node (lf 106390194929471083827036192) (lf 9445399573259522048008) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 101715631349909) (lf 70926889394241) (lf 891802890870800420) (lf 101715631349909)) (node (lf 4362477609) (lf 1116985075893731368) (lf 4362477609) (lf 4362477609)) (node (lf 1679437) (lf 8855446079352376918102) (lf 1679437) (lf 1679437)) (node (lf 16175112393) (lf 8707754990291166740488) (lf 16175112393) (lf 16175112393))) (node (node (lf 18144022454295) (lf 3326235) (lf 8191291214212866113584) (lf 18144022454295)) (node (lf 1515577) (lf 1117018061242564708) (lf 1515577) (lf 1515577)) (node (lf 16443416725) (lf 16576610318) (lf 16443416725) (lf 16443416725)) (node (lf 69826438324327) (lf 846766893925957646) (lf 69826438324327) (lf 69826438324327)))) (node (node (node (lf 891803995751907463) (lf 7852564533) (lf 6936768486617095995412) (lf 891803995751907463)) (node (lf 8412526040113757855906) (lf 3318163) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808194401697964) (lf 7896107275837910876200) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298167940976811278492) (lf 1112518862949941308) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 83418980840616371656237074) (lf 141304224653533) (lf 9445723842328297963546) (lf 83418980840616371656237074)) (node (lf 59926672416805) (lf 1026904287253135384) (lf 59926672416805) (lf 59926672416805)) (node (lf 125358554284164) (lf 9371846811632964010042) (lf 125358554284164) (lf 125358554284164)) (node (lf 1153045214430625952) (lf 6493974564656153624584) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 50031738707987) (lf 141304224751857) (lf 7674737337554715590692) (lf 50031738707987)) (node (lf 1080961229026328744) (lf 864786795295408174) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 7449747535) (lf 9372081028500401651824) (lf 7449747535) (lf 7449747535)) (node (lf 7449976939) (lf 8781641045777941495816) (lf 7449976939) (lf 7449976939))) (node (node (lf 855771900802187414) (lf 3260715) (lf 8781713125362212110384) (lf 855771900802187414)) (node (lf 12953526425) (lf 7084324427007554584600) (lf 12953526425) (lf 12953526425)) (node (lf 48934106603545) (lf 1112503467102568468) (lf 48934106603545) (lf 48934106603545)) (node (lf 8855513644349823500462) (lf 129749620178958) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 7379454317793297612932) (lf 2089207) (lf 8707800032884510294036) (lf 7379454317793297612932)) (node (lf 15503581351) (lf 3342701) (lf 15503581351) (lf 15503581351)) (node (lf 12953575583) (lf 8264952087519248678956) (lf 12953575583) (lf 12953575583)) (node (lf 123710025162959) (lf 120958292295768) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1237015) (lf 115457138711704186634616894) (lf 7305703374689027883040) (lf 1237015)) (node (lf 1433647) (lf 963856091493089308) (lf 1433647) (lf 1433647)) (node (lf 48933703852103) (lf 9150666030031676768320) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789605) (lf 8117306057544056471560) (lf 15369789605) (lf 15369789605))) (node (node (lf 1946378261) (lf 3227907) (lf 1062946276330831914) (lf 1946378261)) (node (lf 93091568007182266614972436) (lf 1080966174479351866) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7583965263) (lf 936847137911209992) (lf 7583965263) (lf 7583965263)) (node (lf 62129722662989) (lf 81369766199310) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 4362346525) (lf 3522871) (lf 8191291226307494019142) (lf 4362346525)) (node (lf 855787295844221082) (lf 9150539907251877609496) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526426767385) (lf 1112485875721568288) (lf 66526426767385) (lf 66526426767385)) (node (lf 16175194349) (lf 999902477677985806) (lf 16175194349) (lf 16175194349)))))))
set_option maxRecDepth 524288 in
private def p39750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26c8e28f2926fb14442ca537b8b4617529bcc5fd15a14dde2448317076e077a9bac18723ad4dce04e8ff4a6e349349b7ca1b143a2ad29b6c1e9010a009c00c801f0a6a4dac0f08689091a077c5ff820504162b729b5c1f504162c9a9b4c1f5040a2b329b3caa113d94d9606b837c94032ae4500536383f22b329b0c1f104122c9a9afcbb504122b8a9aec46b08da2d729adc489062d4d2e9a58b58a6b32b844968ae4a6af3ddc0509062a6ab19549a9d35315ee07d4573535383d607fc58f5351810a4d3e22092a4a69b01ec959534b969624b45aa534984aa1eaa9a3c47d06992d963de87b916c91bd637a884aa68b4bc41be534388b606da1a6c275069a0c5a9a0d19105a645a299fc275062d4cf613a8320a603210447852d189161f7a5d8d2d117622f144a28b90a5a34b44980894117194c064a1894517614a1e1ee848106b21312931d301250d273e1cf9263139d4c5643692c6a6034c0498a533b960224dc586531f909e214c5d249f3890e4c7a4c4c98913e50df61b4837ca67321fc4518914974f2e9c4968b88a66f2bdc4a18b06a66b02140f0810d0d0e077c588847f125a2bda999c09b1f154cc6042819702fe3b42829c0cd0316414a997c085043a112c0d9532d8caa0874971532b86da11341ea886d07194b8e04292e2a6532c7c4a18b2aa64f02540e85325a64a24e449a8b90a64b2f1c4a18b96a5f70f4443a92fa93ab2a3c4ea532389960e9418b5321810a1a1c0f0531f810a0dbc4578406a63b2c3449a8b06a6372d9c49a8b6aa6330d5c17c802700320d5c3ce826305e94c5e3d088f2a62b2e644a28bb6a6272854988caa1153d4c3e9878bb712422ed2987c93712562f52986c35125fd4c2e013801f0fa21f541405309a6122ec449b8bc6a61324d44a08bb4a60f2e0c49a8b7e93cf02544f3530584c60bea0f9c1f3163d4c0e4c38aa487230db41c85301925624b45c652ff8faa0c6a975c08506de4baa97ec8a311dd4bee148888d13aa2a3c55152f986da0f541c652f78f420be2979c40f25e54bd63d088eea5e7054c8494b3b967624dc5a04b7196e224dc5ba52f193d62a7296fd2df176a24e45c652df926e25145cb52b781624b7a839c10d091a077a0f1c10d08fe077a0f0c1e10766078a829c19720a50c9695b8324847f123411f5041a082061c83952ef9312286a976c0a11d69414e042905302fe426a4d8caa113614bae23d83fe847f021408c823e952701ac099498b93162a4c4185299873e4a6424e52e9942627ae55889eaa5cf22bc48c49f5931627d41cf52e5942a274e55089d294e72ae45394a8d951e2a32971c453036d35fe6bf809b1b654b8643892c6a5bf028474752dd810a3a2c75d81c91d514b6e43f848b1232246c42192d986260ef296bcee5013a3a6a959d28b25654b5696a894712762e5a96acb8d127a2ed2969c8a311da0bc447852d1972a251c5d952cfa59e24f44918b98a59f2e5c4988bd4a59b046c1de52cb9046165a4c3c987136508fe34481e6847b4b2c11f823d16e54b2e5a98241168d4b261b6838aa58f0db41c752c5804e0064131826108ae0be2961ce951e120c3479352c1830e3b1a89dd13b05a60ba48bf52bf979e2f444938b94a57b45fc95dc2eb22e94ae644e85ca967f22741f9c36b07e50c965df8b3f004e00641308b55047e0c9489dd15305b644ea95bc02700320be417b82630892115c5ca92b5927e2f3a959d2b30166028474a528b81364a2a959ce9b013e3c72958c54b05b61d843c7431d863a133604d84cca55f228c48b52ad863a0ba41698f12863b3bcc16d8f0286370c6c1d8831ca55706b411552a987c64a9e088814a93532a144d448f78c3e05b21c4c36d071123ce47b883511e54a961b788a908094a8e44181110b46174a950c36f07fd4a7e43588f4a53b02a40568faca53711b4252839f2533498c50844cd815a3f0a0a7c835108217020a3c14f074e051a264c4cd0746132294bccfd1aa6250c6ab4d5b99fe356c4938d5ca52b06b42dd865aa52725742408918a5230534947c1db07794a3625e84af07794a2e05680ab1fd14a261d884c493cf0c441cf89e7154227e2943cbd1176624cc5ca5281a5020ecc48d528587ba0f8c1145283815602a47d3528190fe174c420891497ff0434085868d0a7200aa5fdcbfb17fe30142ec8c0897f72fe460085dd17f52fe62f185ef17f1276655489d8a4ff190c93ec99513c32a1452949839306278293dc13d01e549e640e8598939b297c4e649db9556276a4cec99d13b549de312853ca4eb15cc4048596a4e723243c85271902a1eaa937c76506060b02936c861112d49ae011801d24d30abc03e4a1f9552287a933c023003a01f2932c7eb0f19498e55c89f4a4c30a8403e525f93b22aa44c7525d855201f292dc551100649662b98596a4971234451924a93372aa44cd52578e221eaa92ac13b0779494e55489b4933b2aac4ce525194fa297c4cb49cb9326167654c89ca8b37166c294859ca49f0e5c1cd84a0a49b18cc42c88cc94d329ac53445cb88d60dac15a840d07e5167e2cf85caa49721fc343894f123149262bc87e2a48f220413c83bc92031ef44988900a48b11bc0fc84a4a48709fc39546ed8dc21bb2920c3c106d2090c20f837aa47f04442e9429b855a0a6c1de523d8782102c24f471d8dc21c72443c875110d) (ReplayFast.packedGroup 6 0x2cc458c8b1d056a195458b845b27551cd60f493550dbd1ae60f48669264221fc0f18b97163e07cc9cc93b5172a1a045c585e70bba2e1c5c485910c9e1b7a334caff11f207a433486b926da1cd45664669a6da2e320f9c3e724d9078e572866903c62e349b6866915ca078c5c6939d25062edc493881f15fd078e0f48ae5273a07cc941808525aa256c0f1866915ca14e429a8b270d224e6296ac1f307be07a49b0466983e607a433492d507be4d86265848127614b560f481f30cd22bfc49f89250e6a1ae4566d3b5163d1cd6042810d1642077c2468b988cd307cc9ce8ae5116e07a4042866903c204340ef890f08fe4d82334cae50a6a14e4334869103ee4e742978599101a4ecc18d8b19277a1a948ed830d1fdd19a60fb939d15ca14bc29a859926da256c58f41f3a73a2b9429785350cd21cd411f81f3159a2ea64ad8598959b2b343348ae50e6a08fc0f9848103d22bfc26589370d720f849da8b2e959b19a45728735047e2b740f78b268e6b19a49ce8ae5116e07a40428735091a077c1db831725aa2b745d48b6127722e345668b2112ae4ef42f58bb2a7732b949b68668a5ab19a439a81e9273a2b9445b820715b64db4246808503be0edc18b8ad315ae2b34590895715c34ef42f18ae0959b02140f0890b15fe2c8496a880917211cd657285390a6a1a349dc466995ca07a429c80850a6a1cd434581e127322c945938acd1666179433491c88e6b1cd457281e90a7214d49b1869127714ef68bc8feb061a47329b1c08508fe04640ef4735a73a2b9445b81e90a72021429a81f303c24e1c34581190e6a4d8640f89748e6b220c297801f0a6a2bfc93193751072175428484f70e6a164a0f9c1f3171a4d8456e41f383e64d8c56b41f3841207ca9ddd36d171a081c56b53b983d202140f09399164e081c56653b195ca07a429c853515fe2c843489399164e249459953938902256c26552838a5e14d42cc4bff8cbe4eba58ac0270032007c29a811117fd2b969ce9283162a4e649d88aff15ca22dc0f4853b0a5e021401380190d864ebc57b81b7036a4ed40f78ad701da03ac5c49393170e16449928b91172a4b3c3a789f30e86098c22f87a705ed4e4e297853509fa17cc2cb939317294ede0768b88a76b02147f581c121692f2e490893517954e965e8892317894a0e9d881e92506132c23d848107664c8c2648b1527324e749d981eb03de1b0c9d28149013a2bfc45b8fed117e3fc49da8b111246205458353b58a7614bc00c844f01da1eb42c884daa74b2b245698ad5089e0ad4568528383d24ec49918b150032007c1ef83dd03de01e4569809525063a5258ad3a503d24ec45728b1f26462c642648aff116e14e429793b3162a132c1d983b5090211ec5998b1d12420ad45978b17089e2b9c0fd93af159a198444b85bd02912c5600c801f07be0f745668b1500f201ac04e8e94a64711f499153b3813a3f429d8d3a515ca22dc0f4853b0a5e02149ce86c90d9e4e649d78b1f15ce25bc0db844f16562c5c3d68785013a3fc29d7c085275b05e40c890b6a75707a404281b7216205e457343f586d6054c1fa53a986d60fd29d2c1e9010a07849d293a78d924e729d2c1e926422b9445b8aff16422e64967892117222e549ce93938a5e00642c8873d09b94e1e04283a70746077a590c085270d2b960f4939315fe24f4493893916424c845e58bd1273a07a49908019003e16441028ae5021a0f9c0a693a18e9601f2590d39315fe24e4493893d03ea006400f939d16562ccc597859125fe2c8458c874b10122c5403e806f25854e4e0fa939303d2021448f939d0d9207849cb939f16664e849d1849f081210a40db8ae6a747021436481e10a5e14d41e483cd162a2cbc4b5874f0b2d4e8644d8877010a07a436481e1272e247c2488a1514222a8455c8a9f156e23f43d9831b16321ef4595896b0b222cbc9b4935316420f34427888b036a17cc0768b22a73f4e5c48f89f312aa2c74597841110ea0f34427849f142a2a8454f8888a72f11ac2388b1d13e62cca9cacab9156d4e4e9ca81f527254e569ca9399273a1b3c9cb539d813a4e6e0588fe8a73302149cc90b903823fba9ccc085038a071c7c7539783d22bfc49e892712722cac5998b2f10fe1b749b483e7112e202441a8914a7274e5400c801f0d861b1457f893d12724acc5959393165d4e560f480850032007c99081e10d861b1457f893d124e24e45e88bcb25664e4e3a593918e9201f29c7d2df17294e2e30981c902c54dfe5b082b516a14dd644b9262a67f02f40b14affa7163fd404290bf1ca2006400f80a1013602748e28f29221a2bfc9bf86d1239e475c0c39375042a122499f8078a6eb1b2c00c801f15ce086c566807900f61d3c13a850b165e0c5c2f583b30bae2c928c0c52f0a6a4df257fcff501363ca405091c50a5e14d49be91811fea4e2c9ba830d23c60274886809b1e5202848e28085217e006400f86d1239e475c0c38aff15ce086c9c6c51500f52bfe29d8019003e14d410a821100f201ec564874f0b222c2c3f085eb047e2bfa9bacff5013a443405091c5010a42fc58c937f04221b449ba8aeca7173fd404290bf0a5e14d40e081c9221a4774050809b238a3ca4365937ca71323ac32f538788fe132c1d381dea70b058c9c1d253131d4e0608c937aa6ff3fd429785350142)) (q (ReplayFast.packedGroup 6 0x10bc2ca859925d62e0c1298aff0402006400f89b307d606147e88b0d0136086478480790e9e4a1c9878bce936702147c7809b0a2a3b1a217d2eb17060804042821d0da2085c5868b3102a61066858819b216d094e10084b925d610bc1298b83153e1b5410084b9085e4bac1298b83153e14bc29a841916ae26cc17c4a9f810a19bc1f58f8f12bb0284859466f9fa202848bb4419840212e4975842f04a62e0c2588019003e10645868219041e2cc433792b300f20d345b58957812a0ad47e8466f8a5e14d42cc8819101a4af418d82b516d510be29785351fca45d405091a10daa166440c880d05f246a418d91ab05b6255a129c20109724bac29c852f0a6a094c1078217042610bc32f82f505f22a7c4d9842f0032007c01292b300f20944079935703022bd420b8af084a7080425c92eb0a7614bc00c801f0cde10bc17a82f912ba1b5410f896f25661e9c129807892bb080433784b925d614e4297865f153e06145738af507d62572217c42f15ea106c575442f883a10bc5a44acd95ce02545764a9f8a5e021429a8f8f216e028446490b3217626ce40c85988cdf12e429780850a6a087410c866f21523e3c05082d7216616644068819063642f417c8957861a2d0a337d2eb0a7214bc29a8a9f12ba0fac5bd89b3170225b44ab859916fe1a445c285870cde46fa4d9d2eb153e213c4d94a9f8032007c58e841708360fac58d8b171fa20bd4128809b00f23c224d9c87525d6247c0f1808512ba0fac5bd8ad5020617f41e9888b153e2a945508a6b14ca26cc0988133019a4a2c0dc857d0c561b024aec5390a5e14d47e881c9014245f48bb8ba90d210806100895d12de2b3256dc31704fe1f6a566c1e31f4e14bc29a80a10136440476f89678a2a165a4aec20112ba078c7d390f315fe2c8499180a12202259c5988b331632248c1868b2b1012442a4b3c1e31f4e02848808aff010a42440e48095220e2db45b586c3124644145b388bf102a44224aec1e31f4e12044ae84cb040e1cd604d8ede8403078c7d38085212214bc29a82010392441c4af80a10136440476f8599040e4e4a100c1e31bfe3e9c29c852f0a6a028404d91011dbe16642ca850b220643fc1008b27040e4e4c4af91070d32171c8828b250cb2168c2e842078032007c1ef83dd00f1080604281e1270e4e4c4af41e38a5e14d40f481e3040e2b3456d82010e6a2cc44af939d270e4e4c2cc42018402081c0f4845312ce1322100cadb159a081c0f48ae112ce2c84593820115cd259e56d82070a5e14d44b38b2295c32b6c0f185390a5e2ffc5864adb959a081c0f181e915b61cd4598939d0d922c8256dcacd040e07a44b48b2109924c8c228843b16324ecc56bcb17056a2c72566cad703d62b3256bd399040e078c0f48adb15ae4e9c9914adb83d2257c56d845312a2132256dc1f717692b5e10381e303d24cb45b5939d27661b24264844f08722d5c15a8b82959b081c0f181e9161a07dc9d98b0112d21324991845108762bb457582b515e9257e29c85350d224d8c345473583c607a404281e11599081e0f18adb040e2e5c1058bb48cd32aac53c42078cd207a439a938715b62b8457f895f12ee021429c81e10a6a1a2c08c81df090a2b4c9ce93b3101a081c5c68b7b03fe4dfc580845b25ed081e39a8539010a07a40f086690a6a2b6c345811915a64e1c105820704022d7c5ca8ad715ee4ef40a485ef276d257e33481e90e6a4e1c56d8ae115fe14d4297895f164716649ce4ae1923e2b949314adb95b6078c5708b23040a2b8a591cae115b61cd404281e903c24e1c3348b23274e2bfa591c91f15ca08149ac4ae590fa49b2570d39d03d21cd4042810d03be0ec41d583b515b64e1c0f0866903c6006400f86c915fe4a445708bd5259e24b45e38bcf0b224e82570c08503d21cd40f086c3275e1b2457f810d03be12141da8adb15a619a40f993b315c224b499a8b6d170a06dc15a845b16b12b860428b6917022c2c15a81b708b62d5256dc1e90e6a2b4c04281e103c62e5c5af8adb15ae04340ef848516f24e749d986c3056a4ebc5a5934315ed2b6e0f4873515a62d7c0f18b97010a07849ce93b303f61b0c57b81b708b6111c5a582b516f12b4e04293768e6b19a40f181e90a72021429a8ad315fe2b6c5708b97163e2e649cc8735276a1a543618883275e2bdc0da81ef15ae07cc0768b95174e24a42f98b910b222e1a570caff03c607d45998b31125a2cbc43e81f326d12b6e5698aff0cd214e429a869127322c9c58f893316652b4e33485390a6a2b4c348939926d62c7a569cad3163e4e9c9cc4ad3a6d24e7448f81e303d2021436486cf27324ebc9d18b31272e2b9c4b081b5036e2cbc06680ed01d610245918b1b093e214c4a6d2e906f91ae618d8add15b62b8456946698cd207a435c932127751ae635c8669a73a07a44a6932103c619a44a786c9159b4e645984669959a07a44a6932103c619a40fa8b308cd32bfc0f4894d264219a443f81f315ca4ca45974ae583ea2b360f4894d264221fc0f18085172e2c7c4a793990d021cd40f993b517161b0c5ca85dd275e2e2457b80ed036925363349283273919a60f181e9010a19a44a68959172e2ed40fc935f20e62cc2334c669277607a499086b9a6d22b5c0f78b1e8cd32bfc97f89f303d219a499086b909324d4c0f181f52766) (q (ReplayFast.packedGroup 6 0x2e5c4908b9887772b7419281750032009443e8897070e219407d434d95ba0e2c19281750402078c3a38b19069a2cec1c383bb076a2e1c5b68b8515fd2db65c3832515ba08040ba81e307161d1c58c834d16760e141dd848508c60bdc2468975042a2db25c3c32515ba08040ba81e307161d1c58c834d16760e141dd848508c60bdc4098201064a05d41dd848508c62b740f1838b0e8e2c641a68b3b070a0bdc3ce848d076a0e1c297801915fe4dd436b8b698b22137235cc92d12722f521ddc32515ba08040ba81e307161d1c58c834d16760e1c1c2808503ce0eec5b4846305ee1ae457f8b8504a62c8440a86d6970b225c9928b95179e24f45e24b718b6e212a35cc53b064a2b74100817503c60e2c3a38b19069a2cec1c28b6908c60bdc297808503ce046409b83b7062e2dc435c8b758e061e9a35cc95912a6200435c4b71864a2b74100817503c60e2c3a38b19069a2cec1c28b6908c60bdc04281e7026e204c5b6c2010a7614bc00c801f0f4e25c44ba86d50e864d325b4c20102ea0c9456e81e307161d1c58c834d167610f44f9838716d22bfc129808b26952da61008175064a2b740f1838b0e8e2c641a68b3b010a10f40f38137076e0c5c07f8385123e078c0c38fed1c8645ec71f914f05a62d2c5688b4307960c1c94d4b3b810a0064012846101e6121409b81e6869b078c1c5874716322b741928175040202140ed834d107620d41c3840708c11ae635c81871fda45ec8e391d5061a2da42fe8b60869b078c1c5874716322b740ba8201069a21f444b86cd045604f49598b258a5e14d4591c81f0b310d363a381e307162c6456e81750402061c7f6834d15fe1b34115813d15e10d36100834d16434e3c96f92b517650d367f686cb06992c660c391048e8f05d40f185390a5e197c3a386c70d862bee7d380a122011d1e297853902ea198456e85bd0cbe0c94100853b010a006400f802503c21b44369821501e60e1457d81e7090a118c17b92b300f201ec3a687470f4d2bee57f82010a7614bc00c801f0776225c959807900f61d343a387a7264a44ec17b8b54871f118c230825110e60e3a571c3a70746079a570cb1f166224e45974add871605d40f185390a5e061c0bf90672096197c3689356946b1b1c32f438b810a3e3c0f1909102ea006400f838b216e065c81f809b01423b1c859813d2719257651a8526871702147c781e3212214e4297895c864b05d40f185390a5e02141c590911f1e0c944aec65f0da22572217c999141e29021c5c1e30716061487e438b8a5e14e40ba838b0cbe1b440c284199fca02848d043ff890a0ffa1c5c187030a4692192c0850831094e43e889684030c941298aff0402021400c801f256619bc103842f043a087c10b807b00f21d3c9a3838b1f1e2b74570866f00320094045817f26ae03cc21a844915ae054c5a44ae196161d3498e4add810a3e3c9758fe5124b0fac0c28af487174d1c10b821f043a021449292eb098a0eac4ae8acd0cde0064012817f26ae03cc07a88730716094456e4925843a085c4928acc95bb2b5c04a815316b92b5e56b8b18924b085c10f821d010a006401280a1011642cc0bf818726ae46f407986c7089246fc0e48b16885f0c94959820704a614bc00c842f10fa225c432886309c110be19292b3040e19bc1298aff040214e4297842f261e4c244f9848125fe131456e8b8316d60ad45ab844f0892197c492821316620254570492596ea2c3400c802515c603cc4924add864a4acc103825315fe10bc9878481098a4c2497f89f30cde080400c8025126e2dec9bf844f08922bec5b88b23042603cc56e892581a64d5a217c3252566081c1298aff040214e42978bcf1766249449d8bd1178a27cc24092ff170213145b48b210cbe2bec31c8fed069b02848de432584a62bfc10085390a5e14d4217834d0b32165419282190426197c3a48afb16462cbc5d98ae1124a02545e892ff16d12c8e0428937261e2c9c4f992ff16f62d840a980951f1d2c86107844f165e255c5aa43258a5e14d41a685950b3210bc1298aff0e9214bc29a85950b32202428a88150e9a1cfc18d8325126e2cec56e8b6100d64b0a192cbb3064a2da257dd33b16152b860428f8f1fda3fac0c386af16010d36217825315fe080429d852f010a0874368821f042e2b841a68da91f1e3fb446188bf030e3f947f8931d161612cc3d38701112d0d361008253085e0874368821f042e2b8429a852f0b2e2bfc0428019003e026c57d8b21126a2f2c98e8b2b13e6120404a9307069a4c6a590c0850032007c9d28b0b165e27cc240809517022da41a6c153069a01e47634afb95fe14ec29785150e863c843d388bf1e492b8600c801f0b2201ec5708fed15e3026c7904ae18032007c03d8aff010a22fc5708f8f1d2a061c564806d15f52b860428ae1159a026c9604ae18636200c04d8f2493670c6c58c442f885e08040428019004a26cc10e821f042e2c345718b3101162d5c21b844917062dd4079815301a640fa4d9c42f04a614bc29a85990b2a26cc5708fd115e210e42278b8316ae0b6c15a8ff116d6200c18d4af18a7214bc586865f030e3fb2570c9b315fe1d245e78bb5040214e4297930f25fe2dac04a8b31041e084c586865f15c6061c2fe91c6885f14bc29a842f0b2a2b847f2809b0a2a3c62570c52f0a6a) (ReplayFast.packedGroup 6 0xf9c47a883710d2490c3a9535f97161e42158c2b107794d664c189bca6ab0de48b549ff873e28744ff529592ea4a544bb49b7955626da371c75b0eb21b8c395534d912225e29a5c94121a14d0e01e82a904cd4cee2a684daa227444c0bc81912185444e889818721254cd65558990a6530b941669184a647011426e4bd1810a2f42960c6190cb5484e0558ea6a2fb17c4322507391921e3a53ec03b00f1100e1b784850805145e28f851d0a2e23248394a538d6a190a505c36f080510061b78400936b26d42b3855b1ff245f44da85670ac6156c80c901b1416075c7ca81850ab6159c2b190190aca40740eb8f9503b206f41718db70ab2147c28b92130f1e22dc46088c9203e405c366890b0c321a2c2a9937b0cb1282e4da85670ab6282c0ba8185032a066c7ca8f7d17aa405a505c9b50ace156c80d8565203a158c80c917d05c60c8c28f851d0a2e4c8c80b88c901561e3c74d8a7b14fa2a1452f8a0b14a6265c321808f0d2e00d47be813d044608a40cf84911f2a4b0421953238ab2147c28b86c70c323c8494d901f11821e3c53e8a5f132e023c01a9323035a3df22eac8830ba929d65508a74a647089c11183df09894c762d1884aa0e741cc3c7530f821a12240ef51959d9a0fac78650d1a1a20fac8ca52df804609824e3ca6b138d4b061f58fd6a4a3144c599517d936a159c2ad917b815e3eb24dac9b525bd2cbe0868b2ea24b18fc890ca4f147129e653c8aab147126d696089b52241448e364838aa243027c8bd4b238a9a2c8a862c11d045126d64da90c50ab202bc89092bd0a2202ac79f511f8b7216cc8ff49b5a18a4b0446089b50da21b3c0579124936b4b0486289b51182448c057911ea24723042a78559257a1664891880d0a2202ac7a151238ab24af4288917d01563d0288fc54f0ab2447c89285690716448a863c04309c1390e4419380936b4b048628e43136a027c80750bd9012164a83cc68b110604642ea49b5918222dc361854f0c32196432f81750ab24c3c92881a30b664c740de8599136a203499149b58a2e41e486390bd136a2aa44c79325806a023a98ec6c30c320c8c2ac8bc70d1a17541d383b302224c742628228a647027c80949a79532269a863cf930ada431a98ec5590d8618643468bc7116e153c32c85a30baa044498e8690a0f33dec2b69078a63b16644ad8228a6374c44532530f835a4942522caa114894c2640f8592946b186451a5307a3fe14f2900c88326f547fe3b8876f1095431696090c50166480446491fca2f7403c464900aa18b4b048bd8553218a02cc8ff856b200d431672188b70a3a145c30c86c70cbe19640ba81ad034616bc0599075218a00d405e808f131e264c5548a99136a269c0b3841701c54bf625f83bd112a25e28bdc0b322f54b9e90392030ad247fa903c55f0aba481a960d2c125bf027c7fb52d58c323c8497e8690a58302cc9288e43256a027c96052c38a224af2960c5590a3e147428b900f0f1e02ac53d8e99150a294c28892bd2016066c3218697257f15342ca52bd8a9e1b442ca52b5813e401a5d4c6cd17514a6e4898690a52b218447a52838aa64a52936c8a908014946057809f1f55491e1ef84c2a46f1a7432152138a3a145c53b8a7d1552297c4da899702c6000c047517d8ad202ac79e517b815e446a879c6d5071542f628e933ea17704f403d50b18a222cca854c5af0c8926665078998949f2aac527507394f6278432150678c321a42790c61912163c8281fc6191e431b143484e4385c60b2c8c54e3f90d623ba5ffc1930c852f5604280c511ed2f46062862502d92f1e441887f0d292f16441887f0d152ede0d7822a976b0dd413149bb950a26ea5d9c80f0fc12ea64858690974f00fc03f4b9980b22e5628384f697172c6c52a44bf896212fc1de4b8786e60dc40154b85a4a21e3a5c0c7250a0a13da5b6cb6d17021a84356923697032db490c869924392db635186b70d5e484a59dd247077a13dc27c82730a6a15d401585ab0ba52cce02185530b76136a597c07d00f60f8c0a44b2b807e137258fc54b006a023c928878c9637297c53e4add808a137a349c3e302991a3e34985310d1d1f4e29985370d191f3e3e987cf0a792ade90580a12045286e08a85d293db21fc24392e6923321fc48c49b3888a22a44774735913621dc49187bd11f91ae61b680eb07b20e321ffc08507770dbc1ff438b901a16621a6c1af03561702192c1e3003200940ba832515ba0d341c080f3027e050439a8fa6869b0c94204820103c60d341dd891f0d72286c58f8b31272e2cbc2518a1115722adc1c5896b273e2cac5998877113623f43d987bd13650e2e100834d03c60e2c0ba85390a5e27b250dc3bb069a0e2c0ba820103c614e4297874713db197c1138b188d730eec1a6838b0402221450d86b9163e054c3a389ed16f1286e1dd834d0716080459881530e8e2e0c4f6c9f312e51ae61dd891f064a10240f183cd094e286c50e8ab5142a2a844f68885069a2b74066838b0402213c1be86b913e625cc3a38b1b16660e1421e889b162e232c44bc77522751d1e0f187471f4e2c640e486c5220d1d1e36686d3030e3fb40e491d08d730eec48f8add07160c9420481750402118c230838505ee1dd40c388d087770d341c5820115fe0eec57081530d7227cc5bc8b8312722e0235cd2bf0d72)))) (q (q (ReplayFast.packedGroup 6 0x184c555428193221f944cd91ef0a96395472c926d05021b4c8f987e70fe647c48d093811ff2026c79582af26f648f496a8143043e04ec94d52d584424a469cf8078a47b006c016803b11ee023c838817f21810a067fc8ba9247a47c42a58e551cb24e0404d8f2b0446089c09e8143027612b48389399077a0a6401a8313011e05fc39390c1050200a447b523d8fce1fac8f9923d234104fe09b813f077949b64c887e5133647bc4c78a3124da1b4c8f987e70fe647c48d08ff90d8e47b48f486971caa396494890c111ee006c01080c926da0abc03c937b0286087c94dc3bd06260d8a948c1c90c2619e42e185c723ca15dc39284f30a1a4db2936cff9013e49b2940c6f90e421b92936cff923de266c4c8926d2342395472c9281218223dc010802901924db41118227028612b41de829906261c9c14052819326269c4c7925326da088c08e813d20e200d40bf80bd01ba4e2c2d791ed0c324ed2936d1a123e21f9c8f9923d8982089a4c8cff9013e2642903c0c501e92e5630d861d0dfe212a55fc75f060a1f224cdd1ef0a96068c8608abf133614745ca87f305ca1fac8f993c923e206f450e91ed0ad63fe25cac5590a3a1f940d190c1035a41c42a58e551cb246847fc856d0ace15ac04d91f123ca47b47958b95037a076c10781d915560a64891c2c706c92e5630c86c700b21a4434685cf1729266e5fc899a9e431c9427b499b9ff246849e1817523de152c0d69071006a2afc9c0808f131e287c929899b132e260c54387e50346430405e8e551cb24e2c8f691830ec23c840de81db041e076414c836305fe0b0400580989e43186436391ef1e42448c34885c311f243cc8f280590b9e48f48f88b95a40e1f5c5ca523d80b21d8418687cb0e2a2e52903c6190d8e1f9472a8e59152e0a641b1821905571434040429985320aac1de51239e421a32879c7e500a613a427684fd0e2a0abc3aa87590102218c0a193a304a53c868f785290af247c43f393a123e52fe604f8ff8957f2afc7fc4bcb899e27ea55fcabf1753027c8d04b818aa62caa55fc175035a41c419189911ff2159c9b6937723c92ae69c091ee956315e496a4aaf821a4a42555c035270924062388900955315cc8794aa18af2448a54cc57917512a5e2bc929a952b2f2c9d24a8f90fe4a02542c5fd17f11c7643c871c8e3f21e438f471b90f21c6a1fbc36b07ed0fc61b583f08b3f21ec2cf488b90ea222a447c875111d222643a8888911b21d444648ff90ee23fa481c877120523f643b88fc89db133c27644e7899e139a275c4cf09d50dee1b4837a86ff0da41bf44e9899e13a2540c46b247929c61b7926c94df4b9c2ad920694d715dc5c04a1d8af23c82504ca1d1411275e50e89d6945f2a8451749f7954227da507caa114dd2616507898493c7283c4f149bf941e26fa4d6ca0f135928ae5558a2a802b2aac00a49c194d62702536ca8f14e1268e54789a294bf2ac45574a59956229b2501cab11405279655c89e493872ae44e14a0d94be2832525ca85157d29265428a4a92ff2a644bf4a4395322922511ca99144527ee55489fa92f72aa44bd4a3395522a02518caa914b120c654b8830945f2a5441845a194861682293ca310a4d28b65178526945728b429349fd9466149a4fdca2b0a4d0e7e4fe839e93f327ec1cf49f793f20e7a4bec9f7073d00564be8014930b261400a4981930200524bfc97f002925ee4bd8014a55f02140f041f390fa07ca39ac4790e69286e2d58a1aa50f21fc957495b92b64a1a949c87f252523de04288f682df02140b7416b810a05aa0b8c08502e105ce0428172922b21fc48a440786de101a202c36f0809247643f891c922f21fc48b416d810a05b248dc87f12350e361b6838ca4872204921472b91021caa920c85f248148fe441923e8ba3220c2e845d39106174a2ebc8830bad4e5e237939694bb2a1452e538582fe4e129e4c175035a41c401a9385817a4e140474991932247948d093c3278f0164283803f24d14f16283807ca7874db47fc53c1877a04fc1c180f2a77f1c8c42553bd808a154c2dc871309c14bf630e92fca777074c1de53b980b204f401d93b78a0e01ea9dac5530cb54dde8f785070aa64dda4c8c9911ff14ece2e3852709d228b45558a20a76314a4298865a950f297c54353af8dee1c1c42553ab8ec20b6c58f53a791f61f224c8c99123424db49d1c5532743130441082af0a260d94595870b05f54e3e09e938ea73f12ec9cc539d808209824c8d1ef132205d48d08e591caa4db401f8513166641c40bf90c1010a0abc040807d028600849cc81d511ed4e6602a939ea6f712b418a836293234dec7f290051ff24e642a18b331ef200d47fd84ff13214e669cc8ff893231adc2c48a39155626449ce808ea73313f42a180ad1d2e00fc7fd86b70b1228e45558991273a023c01a80371ef24e647df539d85b63f4a9bdd39d26f54e7e02b83bca71f4e3c07a539d8a264db29ccc1ad027a16ec07a82a1271f008403c538185b6460a4c6ca0f13194dee599855301424db4838937796561b9c385915905d22c7c9bac76123054db6050809b1e55020e15780818102005c041536b8a9e1b3c2cc42679192190a12fc267003a097a9b0c51300f923d643488f4a5fb186c42552e7a5ce158c2b2921aa50b1b3425f8229121e241c1de92fd250a) (q (ReplayFast.packedGroup 6 0x468414091eb2702152c7fc862f01364c94795907123d30abc09e926c8c5f265c58d8ff9005a47bc8f887eb23421f9c8f984c10ebe0a048f593810fca152c9d092850c5e1e44373809b1e56016415793d723ca0bfc9ee4a438a0a137a317c9931486263c3f591a10fce47cc260875f0fca152c04d8f2b00b2479426791e90c5e27ea942d3a1005a47bc8f887eb23421f9c8f984c105021f9472a8e5927b23cac02c93d700ae01542bd92850d9a1a3c94a93c5908217529d0c99716363fe401691ef23e21fac8d087e723e613043af828123d64e043f2854b278a1e4437393a101363cac15793d706ca0bfc9ee91e50a1a01f401e82faa7bb263c50f8997150e133c02989fb0c0a181c8f686cd0d221a3447c85c30f9613a49edc71509fa1d529e2c993148626647fc802d23de47c43f591a10fce47cc260875f050247ac3f2854b2742026c79582af23d218bc4ae84cf23ca00fc9e2462f916e1814303862d0c5e47b4366868d12f208a42e18885023a180a9d0d1ef005a3fe48f887eb23421f9c8f9852901364e8479553d981363fe29ebc2af06c54f4e18682c0805b00b47fc4bcba3da47943038bca805b0a048f591ef005a147c2b685670ad647c48f291ed27a62ea29eac17517a14f4e9c0854b276a1e3c53f8999264a026c83893b91e554ede02c93b6a76b22fc9da86cd23e500b60168ba8965b08d4015402da3de00b49c0854b165a4f3404d8f2b050247ac9929071027a00ec72a8e59279605d40c390c103ae07540e980c523da0a6407a807900ae01649cc918323ca480425d822b23d21b5c2e3880f05f6329a9e5c54b01363cac9929071027a00ec0de8e551cb2023c0018007006e456415080790042045c02b93cb218207540cf9182a79718349e58162a79b0a048f7898f279a2ea29e8c60d02c94f369b691eb0a964f340c390c126ea2ba29e6d36d0a964dd40e553778982203c1b14b2da3de00b41408b2d1752152c9c0809b1e5647ac9929071027a4f349bb817517a24f3e36b8222a6ef152c04d8f2b264a41c409e9376a79b152c9c0809b1e564c94838813d15f2130411482210d9a05d40cf91ed011e4304001800727164f2e4dd93750a4d4c960cb9324965b2cb45d453c98a4a190a903c19f240d1c4e37f871310954f063128a98965b00b414091eb23de152c9c0937516594ed645b88bf23e6130440793a5921625d272bc13b0531394e38a84ec965b0c8c4cb8b1b133207a47298e570f1a1e3c42b88bf117647cc260880f15f2257426984d1165a2e4c418846f26c34bbc2514af98c0a181c54c91ec805b0a048f591ef23e200b45d48e551cb22be496ac187032e430483881d503a6026c795813d053249b28c1c04127812be657c854b26da4e040478035006e41c48ac813d26c1072e0de81cb15d2430257cc1bd0ebe152c4c7809f23424db457490c1030e072a574ce551cb2075c0ea81d323da0a6430389fb099e479455cc03f14fb01649e241cba4a618349d28162805b2ea48f791f1050247ac72a8e5914fa2ae40e5802d030e065c8609071018a026c795813d0076088407a80f3095a12ec43992d505424b22016c54b1caa39649b69381011e00b401a803720e2456409e82a1044212b496a41cb86461d7c2a581e91ca6395c4cb898f1636260c9c0878d0f1e215c45f88bb23e6130436691ed0c0e27ec00984d309a220c497781cb030e065c8609071018a460c0b541cb95d22be40e584a2a74b00444fd53a38d2e1b348f991e9117e16c4323539f8c1a4e1605e8166957347bc2a5817504362ae49b6938126ef023c01b915926c30a849364ab982ea1a5c8f791f10ebe0a048f5854b132e263c4ca8b1b24a6278455c878f117e47cc36691e923da181c4fd863f002216c49c59071033e430291ec03d26c13106150836494fb0a048f591ef188247c453e91e523de152c0ba923d26da01649c0808f005a00d401b907122b204f49b0c2a100f148f60ba91f123de1d7c14091eb0a96265c4c789931636260c4d38ab90f1e22fc8f984c126da08a408e813d20e206e48f480350b62037405c800f002227ec302817323070fa4162918294fb47bc14091eb14fa310604d8f2b0446089c09e84c120e247a48f988f3032e22fc3578c4097a3061c0cb90c117a241c2879c0c502d929f62a58e551cb205d453e936d2702023c0168035006e41c48ac813d054208a403c8bf9895a4e7a53ec17500a6133c191875f0a9607a47298e57132e263c58d8a87143e27ec306860b0c12181c86091ed033e41c453e871727022c7c3c78857117e18b441891f325de13044108cf718a611bc2514a7d8f8e13b447c85c30d1d267e09e8a7c9337154c02185bb09c10a067fc8ba90502159c8f2809b278e3caa140c2811ff1264614d8362850347bc4c8899b0da647cc3f991a10d8e47b48f48281042e08540de87e517f2267c511809b1e560abc040850d23ca171c8794bf9a6da0abc1b1808105fe143404c805323c9266e4cd8bf92341266e7fc82811322266c8f79361013648f47955361850226443f2899b23de395472c91f10fce47cc260936d055e08ac1b18365028612249cc82fb007a4d82973c50516651f7e2bb87250fbd48f63f2854b270248f4109929b855e49b62898080a47b395472c822b021a04f40a19071247a0a6494d523d837a076c0ea91ed2182) (ReplayFast.packedGroup 6 0x196c3318605116e52f64fd8a770f1d1f4e29987d30d16123448b545da8ba43caa5dc48514e152e629b87aaa96f068c30f865a94b329644e854b5911252ce989849ea9631b148f74b718b7e2dc2a57c3e9295b187c0b854ab916e197a8f7c57923dd52a60c3860d0c7d529e293863d93c218f2a52c19f03ae43caa51c87d0ea5503e3d887ab114a503aa50c7031335527e1749184a92b52549b6d36d1d2d527615182ef06c9526e169822f011e25fc4c94bb583462ed2a4cc703279d525e27485d90bca0372a4ac0ad1ff1524e795860728ad5246022870b09c12ed60eb822681c32ed4070548f8eda1dac2dc948d8b66212aa45c22f0029522609480dca90f13041b2548593f628daa41c0bd0c1a2ea251dc22f0491288e5118a3aa9031834515462d8c5a1622a3fc02100fd51f631281e4a8f718140b854798ed21f82a36c87128d951de9fd8678941722a450554638ec225744df89e328c54ff62b293fca8c7518c0b154758ec20b3c3c69473963627f2a38c6230a7951be3b089fa945b288c516546d84b24b22a35c761145550662899418a8d31d8416782c0a8cf1d841605465930605cc1f482c4a8c7003c1605461917e1ad4323545f878e2222a1cc65f0cb621ac452884a915f02f4a1c4487915e121c48b545d890a05c2a2dca5f119529265248a24a8b30c3404c49ad935a2572a2bc9e10a4d4fa64db93e8965f2cbc03d45d98bda176427454558e16098aa29c5c71a25443e2838b329ff3443c7fc54519332023aa27c1190bad49963af926485630a74158544d8ad227eaa25c3d9071951264d68a56a88f120c2005445805202e4131837501b5510e2d585d4a7971a7c9e55441834e03140b8543f8c321962a1ec0c70b9a16b2a1dc0b9001e03ec1ba824a941328244185439838a184c0b154378eca0b02402c5551009443e9e1809d221d50d6117824aa867121c4578400a86305049cc542f81720372a16c02304c5509e2d89426a85701741de5429817a0372a13c12701b950962ab88e50b7a1982a11c7691cb3021472c53f3a7e6212a402c71110093c862bb8f20a8431a7431e541f93062602a0ec9a91329505e39484f8a78700b49e1941728314fd643393f4a837072455554198aaa1c0c59554178a264f0a8f8c03d23e15056079887301e9504e369865ea8231db4a07c76b1095503607980f510e64b22a05c8710721502605e817f2715501e16993d2a80b00fc2aa871105de0a84270825f04c221cc0118079027a050c1c6540394462942a00c5c709d14f4e3b2822f27a54ffe97e884b0eda14f29fec76514554fee5158a5aa7f3155429e539d8aaa4e729fbc2370e461b929fac3db04a54fce06385aca7e300a4130539d8e224c8a07ed39d071903de07e801b01ed4fbe313884aa7bb155c3d388e527b94fb62418a70a67f05fc99f48058ed20bbc40253eb930626aa9f4ca5b0cf14ede01f93b6a7cf155c46f87a6a5230bbc94853e587ae21cc1c653e3802e13729f0c0450e221382380c487115e247237ac7010de94f7e29485330f554f7697e853ca7b7168c2e953d98ed2201640287aaa7ab26ec29353cf8ed21ffc3d553cd8c1a059a948c03d100a0a841af937b06ca0c4c92a9290a797181c31f525582864952795c6071e554ed6256823506414e8e40b9256a74319e452e8a24a70303c41c6537590d623c296ac555102e1c0c3d552958f5e195c27051f1855201e28f7c90b0d1547b63c88b1b130147ae05e818302c547961de8113022e00aa4cec8b70f21026604c899d058145662a388bf0fe61e4a891c02100f5430611782c0a0e31c942794f2b8d3218fa72cc57924ed39562a388bf0fe61e3a5e8d2a309e92ea63b0822f15d326144ae4a998452047406e41cb83960b02317c9fb149a18fa140d39900f1072e4f1895c805b47bc14091eb005a072c54c8ff90c5e47c49c081bd0a3e14743f2854b0ace15ac8f291ed03ae43040c38aab20e245645748ba89533072c01687e5050247ac8f7854b0c5e47c49c08a991ff24c94838856b22b24f548f64a99a3de00b40e5828123d63fe431791f10ab2147c2b3856b23ca47b454c8ae923412a663f287f323e6242c54c87250a6e1f6a574c99716364e043f2854b276a1e44373936d055e1c9428687548c5f15b47fc41cb9ff247bc2a5828123d6072c9c08ae9264a41c4317802d0fca395472c809b22b23cac0ba8187218207540e980c5175204f401d829900f2015c9cc918309762be617d836495d318bc9e68ff883973fe48f881cb131e00b48f787eb23421f9c8f984c10c5e1f9414091eb1caa396496a936d27960abc89141cb805a47bc3f591a10ebe18bc14091eb0a964f0c0e58ae9030e4302317c62f23de0a048f5802d27021f942a58ff915f2026c9928f2b20e204f48ac817517a2027c8d09295279d4a0611b9280a52b1304110515981363cac09e803b1caa3964047809f006e46848ac82a126f601e4040802100464e641c1826309aa03e257cd1ef26ea2be2942c4c104512be63178ff915f247949b68bcb80b229aa57cd1ef0a960a048f5862f131e2f2c4ca89e1143e265c58d802d27021f94267805313f61814306860715f243048f691f3117e1fcc3c891a10dce49b483881972746026c3468f2b0b860abc27493db09d949b60cf90f2979715e42bb8bca8c5f00b48f791f10fd6))) (q (ReplayFast.packedGroup 6 0xf645d880850372115498592c7004e56b415495a500f92c865908b31263e2e8c3198bce96632e245988b57172e2e0c5e78b4108ea0ce41e4849d2626222aad8c68d2b5d4c2e297887109c12e263198b8917464e5ca6b4bb181d614e429783d9035e0e34a6f88730cb11cfe29c852f07b20db4ad895b32b5a1cfc32d865f10e61e4c995838d044e238c12993151762498c43f848d24aa4a1c14b930aa62b484405090288e7f56b4297802707b256dcadd8ba510da4c54995838d0552115c03e95b515d6098457b873f06720d945838587237556ee1ec87930e1655d2adcc25509aa01f2adbd20901424082adac63501162d32ad9c52f0a6a16642ca85112b652e96ada86350c722e92adacafd0c662c32ad9d5b10a7214bc1ec814b162a0434ad782272b524cac32f55b18a7214bc29a80ef027a196cad495ad0b3256c474e809f10463c7aad8c7e5010a026c01780ab1f2e3f647f58187103a2bf4812863305b61d845c255afab5a56bc04d80ab20463fac34e8825205156be74e8f53013e1a7478f88251eb156b6ad680ad01423a72ad6d01501363d12ad5cf570136409aad4cf51013640824a5c94b15c954b62b7952cab4f243c0ed8690ab4b1cfc13055a380f61d3403c526f845e49ba474c8e91095012e30c85712b450126024804aab471b0c34854fb8eca53eaad0c6cb0b29567e1ec83888cc71504331443183e210c2890d1210c855676173808ea90b52142c452df802e4b7a544c9e31511566e2b7850b2b33016427b55978ade4af25dbc4b5176d148e29080110a4656441f59595937a564e4c182c4ab230fac0c48166ab1f03240e9816cab1b0f5c1c4558b870a0972ac4c297046a09723e3c0c3027203e2387c7650f8d1bf638786fd109552e629594b8ab0f00fc26f437f878e0dfaac2c8c90ebe2e12ac1c3cf00d60a2aac0c3d901de052a38fc6e10e3d55fe22888f2912721944498ae50cb155f640a85510b2d4c8e2a69322aaf71d8416c83eb0a4e27f44dd898302ce003ca88557983261a7cabbc6070a8e099aabac513165555ce45b8788aae31b0c2ca556f88fa0c62ab6c7050f5155ae2a6850309b555a62958594aacf032c2d65565aa5e023aab1c86b0b810e5e47087a8826b1414991412f826a0e5c097542b878e222aa0bc05d282d016e02d942a8f8f23ec3e3404b809627d2838c57720e1558608885d4aabf005ca16555d8aa61382aadc485080155660148262aaaf154c01f84e089d3159c27455558aa61362aa9c5f710a6222aaa8c64f10d623b2aa7c6872a9b123448d4a858ba62a12aa0cf9501363b3295dc2eb25754e0e05e803502ce4e0c047553f86de0db4aa0482faa7e3004417534da69a32ac2c28c98a69b160c2c38c9c91bb23749a6554b835e118aaa4c2e905b644f295dc2d705ce4512600c2db25751e4e0778c00821f043c085802a8f171e2c28d8792aa8f027c0598db6aa8b06b42dd804301f5550e0d788e30cb955060d784b911c61182604cc05181154fe172882eaa7b02847c2553b81424002a87c0a11f7d53fe9458d1ba9fe028478e4d1594020fca604ce370142369a602c09f016636ca600c873258d2fd65fa91c101423fc25fac0b3013e406a417c82f23520b9c8a9482f85c20b748ad4479a72a21dc23c9501105e27d25f8c46d065209a4a874bef98022fbc6028bf10bc62fd2602c5eb0bca346a5f7cc011a1e2fbc2fe8d1498033024a9d8c010bf23012a9dc5ff0bf63502604c5e10bce17a4604545f8aba1a842c4522da45a07248124ab590aa517a4c4c85b085a0df44688989156934d642d88ca9a6315847f34d2f80b613da5fdc04101e52a165fd8a851a5e17942ef8d349a5f34c42f88d40950b17dc54285eb1a5d54e69cc807eaa6f15cc4068592aa6b1d7c2af89faaa671b9c26f4bb392162ecaa98c2e50fd61e3aa97d27d0c7d54b602c84f48cc7181c2ae8a2a8cbb19742958662822f045c086807aaa5722a4a6e552982e252ec0b6552791f619ea5c2c54b170a023aa92c4b506c1548e0ed81d9053154860d188f6aa3f171c274c05309d1547631281d70d19546e2e385491e561a643038a4d143e28c44fd84ed0f7e19da8f5c60d23d554662d88f2aaa2f26fc52b5515931e023aa89c3a502950e060a0838101e554463b082c4aa1f0f24a83550d8c0e529aa85c26b051d221e48d8915074620d412947b190a2221a3d4c7a90a5a1ec2949c8a30d024a4aa84c62502dd09ee0158b8704f60ef2a83c29125cb4b942525505914a229c29e550387ce0532a80c47911f953fe9458e9501663a6aa7ec01700460992a7dc303058553e6303854113f953de2a9853ca9eb228c4a788eca9e7153c3688598a9e3227c9d454ef90b218ec46654eda43240c40538f60a9d7226c47e536590b20f2c2119364a607214c2fb81312606222aa74c92708e21282a73c46f09411f3e3e78916a9cb153459554e388b21ae2a59c8530bee24b4a59888a9dc301ac1028ee0a9c317bc44554df90da1ae206bc1030bee035c09854dd82d2100aa6dc79f0ca623caa6cc46f29af24e41e6888b26261282a6ac7690f59534e4518918a9a315bc28484d909b61cb400b84f6a99f2054a66c5510b2548de3039236a99718642bc853ca9931a6c2c4524992164922a63c9851451531635987ed0b11530e163808ea9831d7445b87aca97f) (q (ReplayFast.packedGroup 6 0x1d0c4d6c96702fe3e5c05090c892cf3dfc050907a870f021482e817f21590ade15b838712ce26b2566c53b0a5e2b0640d88e10f5926b6ad6813d1641259e5988387810a0e1c7cb8967010a0e1c7cb82b7027a2b021c3cad7159a0e1c15b80eb01de061c4d6813d0e8656a24d6c08503c226b48984ad7959a0e1c08682b701d603bc0428afd15ae07840ef8bb1135a123423f8b0d22622c4457b8633124e2c04364913695af0adc0758215179d2b361c382b701d603bc04281e903c226b4985809d20420e1c042810d03d2077c23f82b701d6123407781e102f22bdc588809d171a2c345d2892716021b2481449ad8a7214bc45ec6c30cb50e1e45e89ad159a2d8415b80eb07b22ba40bc8ad715ce44cc36186c9204240a45c68b0d11863fec1c3838504a63f1458582d312723a025c6c2b701d64d4457a83eb1ff60e1422b8b8d1f8922f64d68acd16c20adc07580ef0a7214bc87c88bd030a061c8889131070a1b0c33090eb2266115c1698b16917b26b487c8acd16c20adc07583d915ce44cc36186c9226244dc5d88b0d118622f48888387070a094c8758b0b05a65364740caeb08922bda5d8d0f9056e03ac5d84b61856e03ac07785390a5e196c5b090f92262061c5808ba517634d4457a83eb22220e1422b90eb171b0b4c5754b618a7214bc32d853502f22b5c5808ae7204207e435a8ba522662bdc81489510d212b360428f9712ce26b615b8085027a26b47cb8ac181363b3a4d6c2b701de03ac3a1813d2b521cfc3068549030e2f3c57386970daa1b2c56089ad15d62b1474e8feb205200bc047899513c2190c46188bf1ff60bc49164ac58392026c7a94ac19fb207248cb49ad85a60b5c4d683851ff607248fb49ad9f8a07248b747438a7214bc368865a8e7f027c0558e9c8d53120c95042b7935a02143a190451f2e0adc39f86a907b22d848698197179e1b54365821f159a027c04d90d715ee42d4767813b25b62c44496892716162b9458649ad856e1aa41ec852f0a6a043410a937d02951d0e15b873f0e863dfc0bf8bcf042a1d0c7bf817f023a0dd401a80bd01b6269c52889a9132a26949298fd9056e1cfc3548bcf16c21b54365821f204240a4811860d0a924e7c99292372b220fa416388b708c63fea3a1c2b70e7e1aa41ec811d06ea1d0c1d9814b17621b2c3688215171a2b045738ac503922b3404b8315232e4214912922f006a02f430685490eca26b406d4bb1a3021aa23a1c2b70d520f6429785350e86052c5d8821526f92ec635482b707b21d0c0a5873f06da006400f8b61171a2b9c5e78ac503922b3436a86cb043e4b6c9188e8115ee2c4414c893100fa16445834b8d82fe061c8414b618a7214bc368865f2656089a562c2b70e7e1aa45738bcf0392027c36591c88e870adc09d874302fe026c75b4743821a0adc09d873f0d522b9c5e781c901361b2c7a942b78e7e1aa41ec811d06ea14e429a8149022204345628ae90e862b5c8288035017a05fc06d8ac115ce26944d491330122265434a929112f627cc8988af50a920adc99247438d520dd408e873f07b205241d983b7021a2b143a18ae90a7614bc7bf8faf006a02f40bf935301b62b9c99589a92266265458a8b890d924094263881d05e21eb23a1cae9062e1d0c7d780af1fd52ba687c8ad71fb11d0e56b9051220605fc3a14ad782f207045734ac5810a259c7cb474386022bb239fc08503721cfc7cb874312cf027484c4743810a06e439f8f970d523104411809f216906e604281b88e7f1aa41ec896715ae1cfc0a483b3076e0c5c40883208e7f2b5c4b38455087e112c10d820d17621cfc0ae81590a6a14bc35485950a72006400f8743158a2e345a88339011a022459381c90136024404b82b9232e45e478786910d1a2094408850b09165584420891685730adc15c8ae8964f3f647f582db103a409256bc455087e1aa41ec8019003e2b5c10d820d17621cfc3a18b2726fe3f62593c6a90032007c3a1809516c11cfe00c801f0e7e2c9a56bc085029206d4086929122662b5c87c930b813a3f62948c6c31629259e3548c4112ce051a899d1331f5e0714811513383920704899519985ca46624b3c52f0a6a259a620c52f0a6a086c2cc4bcf9602006400f873e9763006400f873f16f506e60d9821b176206e25d1c8eb0f592e5e0d793888d5304741ba836d010a006400f95ad0d522cc45908b971efe3e5c7ec8dbf202a00d405e817f0166151406d8feb1352265451e8b89011e409416382d705a63fec7e284b505424a44620807d204e1f9427e855f0b112e5e5988b210d5204741ba80850142027c83d90c9237600d405e817f01b626944d49253132a502455b8b970a9248243638bb116012e5e8c68b89241a56b40138019011e0b1c169916305421c441304b8985b62d062a5808e9663027405890148d530f6400c801f0d2e1cfc0a48b15156e2c84354809d20292c867d780a1224d1d0e39f9181028d1cfe29c852f010a14d439f80eb041a2ec40dc84550e8621cc2e085a30d1a2c84ad695a92b5e1662590c3d90f2614bc01395b9165601dc13047438e7e02140758bb1037210fc22a84590812083410c81e90a5e14d41ec930b258e2cc42cc95ad2b6e4974013807704c21d0c5904b318e7e03ac1ec820d176214e429785351662165428892a72b6256a2598c73f01d6) (ReplayFast.packedGroup 6 0xdec1be8039025202dc048949aa1ab40140e491fa885b07a43d98bbd1b7a2f04042842d27ea2efc86a8b8f042e0d24224843516522d8c5be809502a610747c850d5909e24d421483cd094e434e50a9045a6222222216cbc1177a07a45b9842d215a2e3c1e0908325d24112856c02700320d4c25a9304a10724f4253504597822dcc216885b02ea14ec042853506f60df411c80cd01b20bec5d084b5029e11844f984071d03120c3f04dbd966e55fc4798b7d171e102422b845b08d62dcc58283c1093a28545089367272a36f41be8829109a4b4c5e1893111f936f606680d917422e360a7955095872bfc19e874f177e250c49a8b8f2afe2f0219ec2f705f2009c00c8263258a11541928b04866f14bc554833d10222b0a193c32706720cdc5b4cb63171e4d1c59e4ac396a614bc01380190a6a022c5828b69175e16545c68b8f0e9208645df8adf0bfa0484561826522752e365a9802700320ce489d8aff04c225145c64b698a5e00645b4433d96a614bc55487b30afa07a429a85990b2e2ef419e8db9171e2e9457f83650e9e2efc1e6808b160a08449cb84a5142e2a343fd4db9843a2f3e0458b04974b2d4c5de833d004e00645c78ba5128644ec5df93f504c92ec68ce82db24692e965de8b8f06ca250c5c6c74f177d2dbe2978aa903d22b1c29a82c705ee0bec40884b50b32165ca798bbd171e1b2c5b0836305fe2dbc4a1893d12622efc5e08bc310c24b4a5b7c085233a48d481492312456435c2a5856b0c2607240c3946296c304845b983c106461d3c1a38bbf16c621544a1846d094a4c4ca154b1d916e105c58e4b39813a44d259bc085088a4a92598ca11272a23f2593c03929052c765bc8b6f08462e0a15fc9d924a60b0c15f8525001e059a588cabd25de129257ed311111d2b9ea9180789397272c1254ae1909e535a56cc08503c214e429a936312d225443454ad591c6197a566c3b706412b2644f88fe958b071c86a41b78caa06da561c2cd233101461eb887104aa4b1a027c04f00a227da4d6c3c925ca0a3239fc3db07190e1e0da862b11990ade1ed88672591048615b801f158a2b347ec81210e7e0e1c16682d31fd648f47e2473f806a00dc7bf83851f890e1e5668121056e006400f807b0e7e01e41418fd9070e0dd40478997139a144480a80b31fd648f47e2822f048d1cfe2a28511202904865668fd9158a26b41c382b706ea1cfc74e8feb005e04847e2822f05a62b0c22a82f1159240940358b891396091a561cfd905a602a47d7802f15d62b4456181af0356018c8108f7f0a9202f4a4d4121958a2b3439f8feb1d3a02a47d784b5005e36f47ec8db9081226b41c382b705da0e147bf80bd15aa2d2c5758ad115860f2c21f81af00c604845a4902108d61524992849d131e28544bd823113ed2b56566873f1fd62b141768e9d01523ebc25a95ad1fb20b6c5938ae720492b365628387056e027404f809b01422b541638ad905b60b4c56695ad1e3e3b9c7aa8efd096a20745734acd856e006400f807b15c2006415b801f00f201ec29d852f247a45c48759163159a20743d684b50e9e45cc22c933716152b6600c801f15b12b56050809b056e006400f8ad90136027c04e8ac5070e0dd429a8ad52b5a3c7c7738afd1dfa00dc5888997011e2e242a48f552b522074a794b11806e08bc04d809f1e3e027477384b52b5a27344c18247280e0a0cad5881106ca0d8c17882ff28ce3d5257ecac50136027c78f809d1dce12d4ad689ad070e0adc176838515d63adc0d795a90c1a1524a0d8aab1ea606f457e4ad58142027c15b8019003e01ec56a8ae18a2246ea56ac019056e007c03c828300f60284562838706ea48f456a851122c52b56050809d045e00dc12389c9139a27644cb808f1712146c2a482c507d2144459095b7241a12d447582f12a952b3e40894f2958b0adc00c801f158a3fec04d80a11e5a4e347fc4ac5856e007c56282d705ce0b847ec91792286026c91e8f0e958b26b41c382b7010a006400f8acf013a026c0508ad5161a01e478795ad1dce0fac58892eb26a20ffc950840504520e8c41a86d50d96094c7ac8ac515c12c4604d809f1e3e56b4787852f0a6a2bd45888599069620445ae830d2b552c4604d809d1dce56b410886cb158a2c7256ac2b70032007c56a8b4907d62b66787938d23192b5604283ff25422c5c241809516852b3e4d682b7010a007c7ec83eb159e0f5c5868b4913e64bac9a883ff254210145ac8b4b16ae4da42418835124e3ebc5a192c9205208a419786d51fd648f4ad64acf810a006400f80790e7e3a74ad68feb01523ebc567806b00de2b6456a92eb07fe4a84114848316212b3e0428b37159e4bac1ff92a100da08a42418b39162316441b14b0d8a7614bc1eb825105ea0bec964835510e221b43d34afd8d9608a2574c2ff06c52b9e29d852f26920d924d6c08513592b5e43980f125f10e1e0428387135b3e5c15b8019003e026c0508ecf271a43221c3c387056e006400f81872b524e34adb438795ae16ec1c34435886a4baa1c3cad710e605d415b85390a5e02141c38ae7135a4cac97c865f089212d421a8217064a0b345a48b17013e054c7cb49ad810a2b9c0ba822b0da226b256bc175056e021400c802501ea2b5c573cae702f205fc8284ae7a08a062c84c4ad782ea009400c80f5010a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c14110846129de08fc1b683d717422eac1c78105019a04b21f7c45b249608821cec7bd1262227ca80436193e611145e187351781021e5c78bbd068a0224163806d03d2006400f8b3d067a0f241b1808715be01e403582b908120bb41b08b7d13e61114221843d17862f045828b7329d2034c42d894c86c307a415c840907920d14235849d142e268c5089395142a0bfc563809106c20fbc1ce8ea3016e1fc43f495071d4a23f41358bc30fae2eea1cec36b01423d2c6c08efb009e08bc01b946713ba260c4bf899702aa2e221b0c08503990ae6042808d16fa02449b683eb039b3a3404bc0a12a81024674980a11e19021e17f8b8f011201b4042821504362ca49cb8b05010e0bb40468b7d081e054c01680a11f21023604286a8810f2e3c1e4834503d20bec204849d142a284450989d3272a270c52f8087011a054c0c38b7d13e6111421e8bc317824b3c5b9889b10b62332046c085039a3e541ce80ad0521021e04382fb058e2b1c042809b0122028404690ab219a3b34852813d045e410ca3389dd0b3a25fc068824a811b054c0e48b7d13e611145e1859117810226013801916a60c9c23c808904c236f489d821f06c902265a98db900da2d4c19384790cde0d8403684790f822e3c9cb8b29177a2d4c19381e904ea02245e18931011a2eec04b83210f661d341e6873b177d025e19381e90032007c1d9848316fa10342518a1114024e54a788ac902a619943398b051756086c2eb85d315be13bc2d18b9b00f62e842fa95ac811b2ef45e189310a7614d438a87b90fb60c842418b7d081a227c59884a281132e3c24583210fae2eec04483c1079a2dcc5df895527e902265a98479177a01b404490d515bd02260f48b8f13e62df42069397064e127450a931110f20dac5948ac7023a040c11089f704e202243c28bc10caa53d4430886b177e2e844a19552811328444e180892a763fe2044c089011a07a404281af03561f0c80d921520fe464486680970c1a02f415c47c381120234050857f2a7a07340e88fdf017a184c15c47c196a608445e7474d810a11c449884a514224e5447e8899113e101c5be447996a60c9c03684790cdf19bc16d8bf488f32d4c23c90d51b791a1e44e93a88c5f122c48d4479866e2d4c1a78b6321aa2e3c236832700da07a456f83cb08f22ca41088b05084a12745088a01272a18bc3438bc10e9a2f0c4f992b916f91d36236892729d61f0c39b8bba8d0f0f2c4b2874b24961b5c5df8bc30c9e52cc5d0462f8d0e1b343418bc317561d2c5df892d0bd64c522c8c927113623fa23ccb8f15be0f2c236832700da07a40de8103012a08840ba84790b221b5c33281d1138e286424e8409084e23cc5e045918a5e006432884e088f3040c1e5846d0d2e2b1c48f896b12ca25642528bbf17822f0c5088a13109e109c44d93951386297ca59950111fe073446688cb0f8a1f0430985470c5d0cde1ac8b2480db11e45c7874d043a2c146208479171e1d3410b8b29043e2b7c10e86d50da21b2c19b852f0032007c29a957f178201b42cb8bbd06662b0c1a48353095a42b45b18b3d00f2246c9fa809500d62a54753406d95be2c1400c801f004a16441ab8b9b00f60be417b806d08922fec99892dc8e9b11e45c7852f0a6a16542cc8749177e1d341ab82f905ee12e4228842d04011d363a68b2596a636f410c8bce88f30cdc297853508f20c6c59288230b312c9619b847906360bfc3c1849103d202140138019003e1b2c36886d516ca2b7c1e58ba5058e0d1c1a58b3d00f22ef40358bb1164a2efc9fa888716e6098c5e1836910ee24c42528ea71ece3db478b8ed91e0e2854027856d03921edc11d8098976311a4238891b17852e9656f831b0a5e14d45a98dbd069e09d42cb83210e9e2e941d98bbf176217dc2f58ba127b62eaa6decb5315be009c00c801f167a098403c806b25592d9636a86d1066e11e418d878303d2085410d9397160a2d94620c08b16a52d962488085004e00641a3834b167a2ef45928bbf27ea07cc1f3826304a60bec41a846116c3120c2034b258792250c2528a1526222ad44448b73109e2f0422b88f288f30cdc3c1849103d214bc042853516c611b45928dbd21ae16642cb94f3177a0d8436586d50e9e2d845df83cd1286129450a8a11262211e456f8c41042a2c1459480951f42061c818447996c6554c2f58ba11756168c2e88a8f0ba613bc5e180ff16ca2eec1378478a1af2d8c4118b24a1ab086c5e74dbd96c62c94248882306c52c9623683370f06009c00c8b69164a0cf41304b25866e1e0c6de86d5164936f60f48aff16de4fd45df8939125a25145e08bc3175e1b2c99c4b6f96d208e4013801916e60f04426826505f2102424e92e906f52da689d82f716a521364268855177e0f94129478386460cbc18d8b62866f0cdc1998809177910b611c84090a7214bc0138019089e11242288437160a2dcc1318bc116fa216c1e39347113a0dec5b189e908e628049d483f302a60c045948217175e197c49b863920610cce199834506862da219bc3370a5e2aa43d9857d03d22b1c29a88090b32165ca798bbd0d962b0c6de8bc1085a2c14620821d04222b7c5c78b29272e0f2c49e84a5142a284450b936714024e544d18a8d29d61fe45e1878313e62df4208889d27520fcc0ac90d505da11545b78b7310b6) (ReplayFast.packedGroup 6 0x3461f384b5171e2cf41e4840906462ebc0f4891f1042129c5de8363142a285c2c39367151a1fec3d980d1044e116c0d589750296122c56640d18f660f9c086848902960c84066827f06fa2eec42d87b91782252c5e14089971e10245d781e908ae10f422a93f507b62f045be822b123e1e4c44e84a726e22e82016c06d010e4acc0318baf004e00641768089177e0a8c59e826327ea219c2608b8f10422ef41b1858705720234016806b16fa2b7c20786b91609022695995ad004e00642fe85e30bde2b7c5d58ba1022256041518262810f02245c7833d01a2021c17b40d1867a018c5d780270032007c06882ed054248f41318143027a04841c688730d51034619e82fb08120c8c1638089171e01840318baf03d22b1c00c801f01a215142c380a1177a0d541a58b3d00f22d8c1e4813d08da09a424e8a151422274c50089e505160c4418780370eca08bc3de8b0507de1e3453b89d92a6a5444450815727510fbe0428f8502fe3e72068c33d05f60c8c0448b8f00c62ebc03683ef006e03441f8845b035e2f0490a86370f7a1d1a1f8c085219a2c14115817f027a41fa068c03708120c8c1638b8f00c22ebc0f48ac7010a152c3a3813d0f7a2c143e088b7166e115c5be8b7308d60f0424e8a151422285c9b38a01134602dc068837d208621540c38bbf20fa238c0f940d186d6152c01b808502fe03441f88ded0ec208bc02791ec8f832c145d785390a5e02145e0865f0c72432c0bf907c8f7b047420482c703d205d422a845b088608340478b7317822df49cb8993078224fc42d889d093a269c50a8a1114264d9c5008a5f06fa4ea492694288e8f00dc2048323058e2e3c0f48019003e2b7c1158079079605d422d844305060d1c1aa808f17822df49ae8bbd132e420c44e89cd142228ec68a43ef85f60b1c5d78085214a45a42a583ef045608a45db81ab037a459482b860d15550fbe04290a52282047409e905702fe02f401a8b051712116c0d78993178245944d3863301b90cf60368b53067a0fbc3a393410e9b0ba416d91408e8f2d4c045806d00c62ebc19e83ef0b0e02841578b3d1b7a050c09e8747047a3dcc7e593ab1f751d1e29780190f261382354cba110ce17bc5df466f835e2b52277c5fd085b2154a1543ef804e00641c7c2a104c10cf65a983270cdd0226036820701122d4c193866f066f2d4c0318baf00da021419b84c1096a2ef4975858716fa3fe420d90d1178225045728bbe8113018c0368019003e02245948213071d02265d780850032007c0de808906ae0d241a990ad177a2d8c03c84350b0e025410c8b7d1f2a054c5824089804e006417c82f71812112422884ab089e098c1008223052e551c92a406380da006400f808900c6087410f8217160a2ca419e838f80f201ec1a984ef05ee12e4228874f040210b45df433da5660d248568b63086a05545be4063811201b40f48b8f00c60af45b1846d065e0cf459e83c9071e0fbc48f896b12ca12945df8bc1142a213c82243ef967a0fbc35480951652085456f806b01423d3a354cea7015a407a1f7cb8f167a0f24197846d03d2009c00c83ef178224e44938bbf17864fd44f98b7304c62c7417d849d08c206bc508821b04221b5c4e18adf16521994081932687df2cdc5be83ef160a116c32a88f287df09a41e4832f08da07a4207849d142a274c0aa8b29042a2b7c035829082ab021404a815302aa3a321c7c1e900da02245c78063057a2d8c19e8b3d0032007c0308079042a086c09e8b29160a02541c78b7307de4fd45df8479125a24e45e18bc11146115c43688ee88f302147d0817f1f110fbe0f4891f17e10e3e13483c9065e11b4210849d06c328544e98290867b0d5417b82a925650af65c7834b05ee4acc043c2a900d32cf419f833c80c72e3c044806d03d202145de8345010e018c10a821b16524e5c5828069057a2d8c1a382f72566094403b8b6f17361d1c2c290b2857b0af45c78345010a025415d8b7d02a63a347ca80770b0a2e6a15dc40905762e3a15ec409171e0d14945834716c605540a98b7d057727cc2228361259e4d8455e415580c20214056954080d30be458684ef068e2dcc5b18421012a00b40568e9680c7021c1418bbd011201b415e928b068e2d8c03182a305f5018e5c7846d15be018c034928b07960d1416381e9158e1024176849d099a2844500939506c22df41ce8bc307de2f0444e93a907e60aec51d89c912f605540ac8b0504222ca215ecb8f15be0f2c0438bbd068a022403681e908f213bc20482bd16c60d1c13a82f706364d6c18b82510f664e5c110848b16de127422d8bc3123e28445e0939529d50af62048b8f15be0f2c1a281e9158e11b424e8a151422285c5099367136228049ca89c31346297c1b08b7d073a2f0c1f78bc1127a22741c793a907e605d41088455057a2ca45b98103012a05749b2885b026602dc0e888cd0a8a15fca2b8f2a89df0be415082fa88f32e3c5de83450a7614d4a7f834716c611e45868b7309de2df44f983ff166e1f845e18b2917821ef404a8423200513be205936c88f32e3c2368adf07960d140f48409093a28449ca836116fa0e745e183ef1782227449e83ef03d22e3c2368adf0796102424e8a1314be28544d89311071e084422a8b2916e602547538955156a2efa1c7cbc108122e3c56f83cb03d2)) (q (ReplayFast.packedGroup 6 0xb4027806d171e08e402482f716d20ce45a94049805a013c0368b8f055e0ab402481f5040a2ca456f810d02990126016804f00d22dcc1b4806d171e0f041918239055e02245a98355068e2d8c03b846d177a0bec2048ac7010a0aec24e8b7d14224e541ce8bc3010e2ca404a8fa51b3e3e2c747815302b2152c01b80492935021e29780850a6a4abc11f848d26422eac0ef8baf0b322c5459085e515bd01de236823916a60bec2048283158e021401b807721f6384c7da909f093a28ec1178093060e28544e489f7017e25ea03bc52f0a6a081405880a9013a2b7c751901b00ee165a036c069004e00640438b5304ca0c9c89d806d055e022617482d3255a02a487d408780d2021c204934716c60f745b9835308a210dc22782f7178208045be8b05047222741998473177a4e4c5e1808913d228049ca83f327520c0c0a989031652199495740899782216c1bd83c70e962efa043d34716c64bac5be808706a60be2043cb73004e00645a98265056a104ca4f913c80d30f5c0348b8f268e10d45b18b7d010e2c340ab8b5316520ad423f84c3098e0d6456c8bbd17821e1420d9184810f11242258bcf16a501a61eb812100d210240438089160a033c5a9825108ae10f417b8bc116fa0c8c1a3835508d622745b18bbd127a128c5088a1314024e5452f93a90e6a53bc0a98bc317422ca411f879326422eac56f85e5175d033e5e7808987ae021c03484090242115421f845916a62df45e08327011203ac0788adf174217dc2fa8bbf0e9e2e6a044c89d08d605d404281b50c56022456f83cb093a28445098a0114be172c1f98b63019e2ef41a791092756412a067c785127a233a044c085036a0f5c0908147029201dc0888b9b175617842ed8baf0ca22e82043c1f5040a07fc5948adf160a0434075814880d302145868b53010e01a410281ff15be2c1407581b2810f109c2068bc126a22df2034d11705b643d2027c02d010a2cf404380d1171e0cfc1e4808916524e5c0fa804f019e2f040808069019a06cc582842902fe424a080c409087a115424e8b7d160a284444e815314024ea2034c08701a22e3c0678bc103ea01a459e83c9067e0bec11c810116fa27cc0468bc316c60d8c4938269012a12947dc8a15104a274c94e828a820307d404280ff0822424c826815301d62c12067c1f5010a2cdc22b8b7d01fe537c9798b04809f00b404380d1171e022459481f5272e2cf41e4833f004e00645b98263009e0bec204849d142a284450993671402297c0678101178604b41be885510b62efc5e083e7129504b65b98b8f03ea006400f80cd028e01f409681ef178224f449c8bbd0e922efa0f7c91f08b607cc5828bbf01b2414c4a28ba10c9e2eba096c0cd16fa0214096845b160a054c82988e3214504b65be840916e602145e0846110b622741c34101819e2df42048085113e53c40a98b0508b62f0442d892706fa2334066862b0369033e20489f3088a110c5e18bc1160a216c44d892706fa23343159052811300b404380d1171e02140f7808916fa27cc2428bc303be11c4086804e811300b404380d1171e07bc5b99387167a0f2419f808508d6013c086808903be05345b1848d00c209a45e183611502247c4968927177e07cc5e0404f810e009c00c826305f610245b98369167a03445c783c9067e2b1c00f802515be01e4102806b093a3b6c6ba8eed1d1e3b742a58037142a013c4d880cf025a3aac08080f302ea526a067c03701a6033ca4d41efa55e199459e83c9067e021409081ef0812115c21e845517822df4582846b03fe127450893950b222f0c990823f091a2ebc5d581df0bca043456f41efa70e4abc29c852f010a0ffc5be80ff021a052407580ef160a07fc20781fb0142444c45e8ff881ff2cf40428019003e2b7c03c820500d63b8476083eb1db9034659e8085004e0064068823904c6112421a82f916fa0c8c1a4836b16c609a4239815716524d8c23f81df175603fc086887b15be0f3c4e7958282af10d45be809503f607bc0fb81eb02ae2b7a0fdc0851f4a3ea41f58f8a81a3021417b82fb0692112421b84a9089e2d8c5b98b7d160a09a423980d1165202540f581531f1503461e18369010a4d8c0ef8bab01fe043443d89f515be26bc03581fb01a604b2043cb3d004e0064130808716a601b45a980d10479055e5d78b0501d64cba068c08b25760ba41698b0508964612043cb53064e00640138261227636f45c7835b010e022459481f505d20b4c87d4089810a4c3a043cb530032009c130806d80c602747e582db1f75018e87882db21c100b60168063177e01b41f383e51b7901b60318bbf005a01b404392b30a5e006419b80d1256614bc00c83650e921372031c02d16a601b404395ad00c62ebc01380190bfa178c2f78adf17562e84088958104ca022459e823d063902260318baf010e01b401695ad0bfa2b7c2f18bab0bde2e845a992a901da2f3a016c06d010e4acc19195ad00c62ebc0f4802d05f6102425a8b8f01122efc2fe85e30bde0f344a28adf17562e842538111142a56049888ab516e502262978019011203463a784dc811356b495984b502ae2e3c1918b3d01a20f240448b7282af2ebc56f822b0bca17c45d58ba10b4621941a640d1a56612d45c78baf0a7214bc1f380d115ca094c4498bc110ca24fc5d0863329d9) (q (ReplayFast.packedGroup 6 0x2fc5be92a510261e9a05fc0bf103220043c18100817f14ec29787a712c20342036c04f177e018c024802d0a7614bc013801927ea01b43d387ab15ca0bd41f28262811b013c5df802d0a7614bc03b80ce809f018c024802d0a7614bc05f87a717821ebc090808d16fa04b45c7804f1006206418d8b6306562cf44ad83dd161a2f0c2628b73124211fc20b8b29012a4012027c02d00c614ec29780bf0f4e2f040248121025a2e3c0468b7d2566081c4098085098a120423f847d17862ca45b18921012a013c7d083eb1fc504b60468b7d12721e0c20888031002013a046d2eb011a2e3c1978b6282432f0429d852f0f4e08045c7893910262bfa05fc063009200b404292a516fa02fc3d08b53064e2054080ca9f083103fe0508fe4817f02149528b7d177a0ccc0f180bf15fe03444b4894f171e2f0c1e6846b113e12945089395073a23f45b187b3063503465de83330a5e14d45d785990b0e2a7c8d040bf923e250c4a08929171e2ebc5e184c90902534c36584c5040e4aca031c049005a14ec2978063017e2efc07f80d1177a1e9c199845115fe250c5c740d18eea1e845e08101171e24e43ff80d082031e845e0884f01fe10243ba8201086e113c2248b7d160a2dcc44e83c70202200c95982070242232c8228ab282432dcc582808500320094490893717862ebc9869393042e2d8c10f8b2915be03cc04a815301a63dba080c3c7109e006400f831b16c60cac59e83dd0202248449b8bc3175e1204aa7891b27262ca4365821f2b460552080c473113a232c5598aad26ce28041be83f3019a0c0423c40ff8eea14ec29c852f123e23843d38bc1100203445c7844f12de112425c8b050cbe2ebc5b990530c720f1c4c440d186362d8c5e0884f08120f343c1846d093e0c945098b0514be110c465889d16f902fe0318409009200b43ba853b0a5e02fc48f88e10f4e2f044b6896b1002254c5c78baf17861e0c105847111360c942518b051426115452f8d3516e502fe016853b0a5e02fc067c7a700db1d2c00c801f27220124036802c817f4fd45b98063009200b400c801f004a1e8422d845115ca07cc5de8b0501e62e3c1f28adf00f20d140698b3d00d63aba031c049005a14ec2978019003e1eac3d788e100c62efc3a581f300f201b640a92b280c72d4c1938049005a14ec29787af11c22bfc3d5806300da2e3a031c327128a24b45d78bc313e64bfc9258b7d16c6255c5944049805a14ec297804900c5022642a837a80db114c5e74049805a14ec2978049102e1e9a027c0691ff1012601682ef05e2012459e83230f422cdc5be804f171e0d245b18077177e01b40498b73082a2c14996808911be1304971409387aa021a044cbbd0a5e021429a8baf0b32161c9a5408790da4b2203bc96307c22b92036c47304d20dac5de887507a201b47fc8587175e25a403489290fda2f0c949924b17562ca408489e680db2ef429785350b32165c9968969160a01b44948bc30902492ca698b290d9607ac04a81fa80db401428a809b1e69013e59b8b7d005a1e845de82ef05e2012459e83230eea0f24235806d009e15f403b8bbf12861ff424f92ef1521013e01682f105de2cdc5be806d009e3fe203bc861005a1e84024849106c62cdc5be82f10a7614bc29a85990b2e258457281f3074a0e8c07f8739064253cc96987da80db102c5b9886d056e01b45df404f805a1e84024849106c60bfc59b8b7d08d62cf41e4836b177a0bbc17882c706462b1c2c3857f0b022ebc0278bc31262227c03b88db12c22efc036950f093e2844500939529e20fcc56488fd0c2608bc3db81ca80db102c2078b73160a04841c894df00d901de98a80690816103c5b98b0510da0adc1c894df177e01b60788adf0bee2e82034c0a12009013e2c38baf0792122c925894f29a64a1c59486650d021f5c0fa8bab177621ec084826b073e27e44e389d503a2029c1484049864600b429d852f010a0124027806906a60d1c1aa82f1171e2d8c5de87a7161a4a942368b7316fa0f04205849d1422285c9ca8a8d073a2f0c03693c3015a4f5c9b6406d8a7600b429787a7177a1dd429a857d0b32165c36586d50e9e4ce45df87b312861fe2034c52f0a76018c016404f805a14ec297804f00c7205c3d5404f809200b429d852f010a14d41a9834706aa0bc45c78b630f4e2c349528b7316fa102c0fd90f5012a0c345949119010e1f82024c02d0a7614bc04281e900920d4c1aa82f1171e1e9c10581ff175e06dc582404983d200b429d852f0f561ebc40d881d06b22e3c10581ff175e2c1432a86de805b00b4027806d171e01dc02481f5040a2ca456f810d055e1a4a024c07706460124016804f00d22dcc0368b8f0782018c1a3835501122d8c5de8b2908da4abc0438665178621dc4988b11120102261a38b63012a3e8c1768fa903f6108c5be8b371781018e013801916a609940314077805a013c0368b8f158e02140448333065e1e0c5de8b630faa09d4569831717862ca424181f516fa01dc04f8fb51f4a3e2c7d9854b02ba19d4a3a4077805a013c0368b8f01120cbc5b18333177a1e0c3ea8bc304ea0c5c2418b7d113e2b4c9cb87b300d201dc17c840900922dcc1e0852f0cca240c15e8abb154227ac426837a811301a403b82f703c63e9c04d82a91dbd01de013801916a60994193913a8093) (ReplayFast.packedGroup 6 0x20e42d180c30f8e06ac964518182fe4604a8a524d8e2a1d5a070c00f045a038223cc69f08f1492e1f582bea0cf1b1c833523d83363fe25eac1a317a948d60d6865ca45b024c07b51fb832e22fc5c251f78ac62d4a8f9c17f163d32061bc8c80a3db08dc01540f986da03e28d6c61f02e546863db8676a33b06bc32e519987aa0ef28cbc235046e1caa8a2c2dd059a45128c0c56916a545e6094818301b945ce3638619152d45c61f594faa2df22dc230515d8eca3c4a8a3ca790b11450e51081faa27b094407b511985624954040459fa656098a0c4c8c90312190a082c1050b3d444e2ae94c8a1f725449434b29807a050c59450f594f21e2a870c04d03f5435e3af8306a1ab00a45fd50d18ebe15944fd50cd8ebe15945154e1385c6232470950bd8902246a85dc8b1080905ee0bd83eb166142b63b082cf0f1d428e3af878e95671a5c2c4414182822aca55fc60d157d36066c08588a127242c3628976a107108c13750738c1a2afc53b505386da0dc4131504d84a20f5c22a8388854b4bc41bf40c3807604e406180f4852f0a9414b83bca00b06940b84f6d870a0be279ac10d07792ace1c18bfa823704e4061811a919b2acc4664f178ec20b548604ee18c1a0624abd4e6189060c6269ac03d054a34d272bc2e320e5367e3068d9e9c271d7c3f594bc9bdb0e1422f4dbd86ea038a6dcc00f01c5367e0be863e9b032afc51b4d758c3e198269ac38304b9345658d87909883071430986789803280c4be4bf1818a06945fd4bd58c3e05ba5e7c1a902dd2f0e30f94409783097c9958364977f006c9f84bbd85ae0b9c8a04bbba4fa023a5d8c60d030e190a5d7c38503562eae25a8466974b06140ca8ea89747157c3f686b70b1112ee25d915d05ae451a5d0c60d0c0e3b4a5cdc55f0ab63d0225dc2e705a6461a156c4bb055a0d925c7c2f116fb23ac3d44b73910213ea481c2f112052dbe117943696d3155c9ff4b6583224f2a5b1c5570f4e14dc32c4b538c2627ea59ec6070eca513259bc8172ad92cc630981c502c92cb61b9836f02e1044e089810d17f52ca61528078964b03140d28041070a03ea58ec62927dd2c5629585370f5d29064f18a40962311ec5384b0d90e24b22582c88302320ef257fc88129452b7e2ab88eb035e28d256dc569274d2b66086814895af0e1412f4ad385d65612566c037293507ae99c81ea809f0d04027404992720122387c5690e1d2b262a59530958f184ca0d4ac382fe4e0a55fc5432a692af61e9930281af0f1406b4abb909e5362556c55d29f12a862af94c4953f1fac55f4a958a2a49a2137c3c704dd04be42b812e95231834ac84a3b8d9a569a291c0130a45286e2b3951e94330b94600438180760e024fcc2eb2a9127d640b949c93cf1534a6849e590a653824e7c2ef2745168626885a09393145493549c38a9a10d23e3c03b0f8d02261e38088935f00f4ac4447788ee2b221bfc85506fd2626369954292df2594a6d496d8222540a4b4c5492649258e0eb93c092bf060c9cf444b88962b5a049c44d012525664b081f28f270f643c9495790da538a4aac1112401254e3b79280929b220c50d494b8eca0b12481c5571745240625a836481fb03f412f436180b2142c1b048ff8a1215bcabe48fd81423fe246dc5710d96131a45ec56f0a16165a457c61f0346197a450c2152a41226e475874691271454192487b8da2166a43cc13d10ef0aa404048638c0e19e2426c2d30395200601d813d240d1fe696887da871f00f41c744ad83aa12b411347e38ade142c95e47e18c321f76363865a8faf0104ac547c58e162b723e1c1a717a91f062838b2a8f7b1444a7247838c3a1bd23a3c61f0352198239cc1a107f207540b54299853201ec72b807c8533015c02a92550532020239ac1d70c4a06840b6433d8aa20cf2354c03b21750d8601e926080d301a41b091ac8d2700f492e4361813e4012034ce6106c23cd4034864b23e519d6129883710c61cac3aa464b8a2a0abc0408823007e1534a72859126760af421a886f0c93015c371863787ce094a2c8c03f0a2649a22c0c03b271d15fe2b784f48a7716c431f44c78aa249e2261c64b0a7911e6303864288e315cc85e417782ee22ba21bc177285110d62b785030b2d10ae2d98649260d0fc6373926487df143c3859322879f204492c43c3899e181c2b189fa873f143c93a439d8dce13621c3c62529490da62aa850f0e0613721b0c09b20090d363038644867b20742cb43378aaa4f82199c03f0a0e136a193c5710b310c96411859a863b19dc27683118f721e32187c5a30ba10c1e303944c857b2044288854d24b10aee2b895a0857311149f6428b8fc614cc3ee426f81124bc455a423d8d3654d45269576842f03140b5420780ba2cb20fdc563280107be0cb81951e5d07ae48d89ed0902118a0f1c89d1199074642b889d0efa232a0dcc85f06f904b642f84130259048642b8120836f21cc077944a836b03ac0dc415d84de1eec38e41578a7214d44af82130d210556428814d87a22222097c42b025b090c1bd41218f0e227420d88ca82030f4caa940d180d604ba067c08508764a9205fc1f529cd0236427888a80db14ec29a8adb0635018e0828130809f0f2442a8943296901261e6884f08222274250936f119500b629d852f010a00b40248063009e2efc0468b8f00da)))) (q (q (ReplayFast.packedGroup 6 0x187c596554981ea0f6407d536385ae4d8aaa1c2f105461c1459b845904bd54f62ab940f11ca1ea24cec6e7133a1962802c0c507fa4012a6dc19329b537b61768decaa6b1414a935531a7b61982a46c6f70e0e5232a93c70b2a01548e57f9410aa3f15540218703102e13842db88e6aa2b14c43304a0586162812a87c2a30e162b5aa83c70b1335444e2a086631472444aa81c2d7011d5406022855309b9271698889c48c5b065c01a854512d22e144c7933513f628e4316442f8a8a10baa7fc6e72ae52a862a18aa114f24d6a3c1c61b0f0553ee4108703072d53e605e8acc936f07140bb8613136d53d62a49214885f1ab42178968a9e31c0c26c4b7d85e21c0c5be54ed8dce5552a75c5650b8e438447d94e9944a297433b54e385a2538aa72c0c52009538e1f594b8a9c3133c3038a2d21c110ce4608432a6b7151c9ad5337917e4cda593c547164d537e1e8828c83330664a6dc8c90c8d11e659e8a4d08f14fa64368390940b28149d453c1806a4f02530ca6102ed4cfe30993e9267d53660cb896924fa5462a6bc2d3232519f62b288fb0d46171c33e54d1830a4d6601b959c98834d649c2484d8eca08bc42647b589ce1ed4a2f4a61988226fc53054c98aa6197aa62c5c71a7d52f608885d6a97713044108af8a97308bc4a554b58c2606041f5822f0eca0b44aca938484970de412549cb832a0de44e5808ea6fb0b649be54b3807a4e7a4dbc9b714b619ea860d35921815296acf8080a18705fc861530190724c02823c4c10da608aa820d041030a066c8234e159c5e0b4c7124e119c2238541de53a385e2206c9d15279a4be3c5a8c5c8e324f1456e3af8b1e91d32364474443982e605b421c844306c944fe8c582e905b644fa4fcc9f922b5528e1ef8148a93f06ac1c2845ca88351047d8818f1ff93b262da80c701e92e965d28ec902fe3ac20b2c08f25160fac4cb898f012a260c929816182c20594007949d8a4a0b129e8d28b07d64aee04a93d0886712642194bbfa93a2efa8c2d47d02e1456e95d918505a6456aa4ec29f052a0ef2827c1d507f22f5220dc41b0c8915fe02c850b0afd2e3e0d784b505e223ac2338b8f00a224025e0c3b7074a05225dec0a1013a413a13ec2ef178109ee5de8ff8848f032c0b8406784f609f41de4009848e002403380da9def237c3698b629de73bdc16b82e71de52f0640b82a30e0a2f0459b549b831606547d45475874a51d2976c09b25d94c9e12f8bbf29724c9a9ecc0590a161aa2921c8170f521eac9ec836506be1dac03b92430ea5520e0f98077045551d61d18320a84b03140cf8170a7e7155ca12866111ae4fca28ec51d0a3e518e0b3800f05895136157881705e22402473c2f10f52239ca0747dd8c3206b43ee54418322066c7d44bbb83362eeca1b543f835612d41155437918648daa18c5c728571a8c47d8d42872f0bc41cb54298a6e198233ac59b274e153c36792750cea1b8aa0dc2ff218150064618646a5831b0c9604f0b833e03ca77bcef705a63c2a9ffc09b1db5110622080faa7e3143427a518ba3160b4c8b0529d813a07a4058929d1d354fbe04d80a11dc94fb604d8eeca7c302849f044cd899a3a429f0c09b1e954f5640b93de98d315b430981c92a4d316e6348c6b1262316a5bec81716f94f2e01d807d286202029b0c3e702912e8e9b08a7917454e4e0589392a7870abc53e539381423ea2189c313272503e61b980f8a783062c04750f3834a43ca9d3c88110fa1d629d1c4b706c94e7e1b6837104b94e5e04e80b11fad4e4e18a83bca723028487b538f85d60b6c785538d8196212a9c4cae504a621943305387a51a0d8a6bac7c3178652ec6ba519986da46629c1ca1f131d4dfe17687d6a6fb0faca88800f02c14dc625b835ca5cb028497252b7815a4ada9b7c09b25394db6260882127ad4bce97993d6a6d713044108362a6d3066c0c290caa6c72cf40cd9514a307067c8c153619182428a9aec72520e234bc3ed87f90ba6210448c535b917e428a9a9c09b200d4d464f08644a697184c9ea9408a693016427c52db81424b6a974c0a125d14d1e02d85cf09f54d062fb888ca66f1d7c3f38788a6631b442a7865e851721fc145532f9f2a05fc7be4acf8ae62b3a996c2e905d63efa991c38526454c9e2208170803b00a400e80faa63f00ec98f53258a6214ac2cb5183818a460a991d0d50fad4c863f3875f26154c7e0d6938ea61f1b2c2cd530d827a020a985c8c1032a2e12984c6b70fe21622217c42f0b11428e3f390a2a60f075493653058da253cc0d693b0a607028404d8efaa5e70d7c25a82faa5e30654047465d845601dc32e52e981363d3256bc2ed15ad4a4e25a9292a5cb02b475352e382ea2c7a96ec87d10fe25da969d2d304554b6e04d8f0ca5b34dec96c52d3821a089a968c82525592ebe1768baea59f02b475252918b8e218a02ec8210aee1c9402e8d2f25220a6a962c75f0fd21e3a95cc75f0fd21e3202ec82100b94abe3738790a55b1b542cd468d8a521a32955c13d25554a4e176836495a7066c56947098e1221b412f4f21860e406202ec5770e4a3c843ac8d2f00ba22541de9291862a2434145528b87d6061415f951494a722fc5295281903e4daa93cc61f0352197a5f8c38517e149a62a786cf261135d60d38d74a4c3153c361943ea4bb0b6c8bb47c78ba2) (q (ReplayFast.packedGroup 6 0x4e2c85f85492a36065c315803f2b7e0334a0491c51ffe14443de933b23ba3fd4437860727fa15ac34c95190b82455c52685a70b4a168c518816d037a19e42e3952d23714e2e9c59517a81247129c5d1cf0a92546c0cb95bf1ffe47749c595172a31500ea019518ab7f4dcc886542da3fe50b2adec6c32b4f15c42c9557185d22c7aab6c0bd030203729c5c0bd27163fd2a97c5510b3150260508ff4a2af152431581751fea027488691cf2a3229349299409217e0684034956d05ce54bc8ab556da3ae01a4aea93fd239d54ee3148627275d546e794809b1fe9536653a8a8a938b090484148d187ae021a467c8cf10522342253c1090bc6073c4e2888a8947115c12882b68727129c1c984a2a98f24c46ac5227a44e028c45f91f4a44f23044619226999314042e38cc8a8bb133c02694c70c9522d6298853311694d1642a9345156948269898ab496db19945b692089ab734046ad95cb1a054d2602c8507007e4edc03e92a30e664d225b4c6fb16d151562a995bea88b00fcaf54d0191f23402a09c5572825510e1e595a6a87b154cade517585ba45d22ccc5730b314cde2a39336a7fb1524a6c51f7899e47da95cc54325714b162a192c496cb15245b2404988d60122937c4cf27f92a7e2b68a9e85930b24937543b818a5172a1cc18b2ad946a60229454a2e7153cab84dd7831e375a88bc62128790e5e40d8396a1c3076c8b9411b80aa046a59bc2ef166d39d608c95d6822b0454a214e03ab06380a326d5a51ce910ae326842a847b150411e50018ad2546a59dc05b16753cce001943a9cbf006ca224e5d8a6e50e257cc8ab0a79192e28090e081474004051809f2351028eaf391170c963ccc05190008c9754ec7fc8e5f1cba00fc325882307de2a54157805700aa4a3457c55ef8b6e4ebaaf3d0012bce026c79955e7aa763fe472f95e68a771504356853aabdb21bc2e055c18c3e010c2dd87c32506085490354e18a025382868c4cf21a12ece2bc8bb29fff1534ae04e5b9cb63fe40508ffe97a3141c02c82a90e162e9c3e095870a522f4202ec50500b951ce53580172b11396e72d809f1ffd49963af947324c957ae28887bd0ade570a1c5c5730715577628a9274aa6f1b54a9b449b893601a2564c75f1591469e595803f0dce136c3c885af2b09445629987a69cb7469c72d95dd222957a602b805501024d843714f31904615342878596906f211441b85c09cb73ffc72d809b1e62579e28892d10c9557962878470abc715bc28192bcabc316ec32ec0432ad5030e368854f035a196c30d813d0186197454255df8a1e2ccaaeec09d1ffd576e2798d2f9a5e4f6aaecc223044e0f7c0a555d78d064f6a956c5151a73207c9564bfd9a162ff42ff8d38a247006c891514585ca4512aeac2eb05c24782ae9c13d0356088293fc19724fe25a2ae8c5eb17e5394e72987daab9f066c9ac53a183924e82ae6c01b004201f26b0d5cb1ab63416ae58d609a0334146ad95cb1a0134164948931124634126b0c93d1ac1572e4a1892d2b95340649489211a01572e49c8d5eab930ebc42485d2a00b18a4802444188821d1aa09c8df2825571e2d184f4ab8b15d4ae1c05909ee1ccc03e45ad909616dc2d655c18a220aeaadfc5bb0fb956f62889570ab771d7c2a387eb1cad55c62b89570ab73075ca9055b59022270a9d2c6cd2749447e88f942cab671b24a9b4599900616625d8c549176111060d880c508822f0a98fc5bb263d4e862b585c7274213a23e3c7c70bad56c643285a30b8156be1be819d138227c2ad6c0d306fd420e49c9082ab4f07c4a73552f8e221ef2a89c185032a3dbaa31d4632a2633e44988d56a2eb0b9c1699174aa2724bc4a38d06a8c7250c4a0892919f948c6020838504c9484604f80ab1d194826904922b0d364842912d1bb01423faa904c69d0d4e4822905cb6d2462482c3599224a3df1dac37243b7876e544a721c61923de390c50e542d8aa6532a8f9c03d285a01fa6d1c86504a526fe4df89e328c503e607c80a11b46365e02282a328a903e605080f88c5b16bc07140f9ab4a18b43f887e505d208e4ac187751ba213046d2822f015a359c07c82af26da365c1b282ff05f6519ca9f89831b82265c4b4462d8142569cad282e9014254bcac1803f01f20abc53e8d971b5a133c2ad862d1b82154caa5957b23e63662a97c7611b4903e6ac1837306da55146e08043006e56941748543027a3c2c07c952f01e53c2e01d8f0aab570db4ad055a5ab4a56a605095a7815a359aad1c0bd045e568aad2d41901423722ad1c97f13722a42a97c5af02ea36ec6cc860d011e1ab4a974f0b86da0dcc09e8f0aa577494c95d82bea4f700ec93d55a185de0a8c382825eab3b23ac8ce5595861a389aaa5c1a32a9556463b48557299503e609e80f89c630dbc1b98e30ab170c841ad55898aaa1c0c28284dc8013002c0044e31834205aa6f1cde31c3a0b4c7134de385ba0b3470d430186020c0c1828da496eb15545ba43019b9a0c047184dd786de55b40cd81851bae38245e18de2ab070284ac155858a4a1912ac1c0b11b3955ee3739574a8fb0dbc1b991ac849700e41254b2d87560ebc1b7837302d651f4596557785de52caa2ac37106da5152ab9c1c91bc552ce15094b2aadb05d40cb817f1c12552c6f154f18aaa1414a7855538352552aaa7c6512a97) (ReplayFast.packedGroup 6 0x272c6f3955300e50c7e3de8c7286030dc422e831f1c920c0416d8e26863f0dc418f445d88ba0dc46f1830088bb0c0422e87752b4a20541668e2a88bb117418082e518e9117618082c7007a0aa49cf43718602375c40e837104720ba470a43719bae0e8441283ab103a0c0416383ad075e0dc471294b31b1e38bc16b80a308ba02a4708437186e20c041638e1b2966375c63b8301058e2074412845d1c5235dc0548dfa9c530b6c180437186020b1c1b7836d1cd60dc41ac845f05b60bac714437186e20db4022825c9cd7386c1804dd7902e375c32683011cd6386e16d8e1a9cd70c04174864c88bb12d422e4dd7ab56375c3268301058e52cc16d8d769baf02b4326830105b638aa63bc8431076207441288ee88bb210c41d836f06da117c22e81af11d90c061808823235236cc63b8e6b06021f941b68e2b061a375c7108037280e260c4ec899714ee45bca14864d1cf602745c492b11ff2380c0ba88b7175550a640b8300a2df46a46d98e6b1c561f941808c77061a375c710940713b229dc4c18997006e0d5c8b788170c9945be1b7836d0eea2e2495882fb02ea45ba6ebc7652aee0a84a59864d20a60bb42a586e71ff21e3453b8a7f13b2266416082c3000a0fac569808f1bd639c4aa58dd69cf700dc735875f06021f941b6837315a639c404e8e032a8a37749858e7a98ef46a463b8d7e9cf7208473d51a9ab520c04741d3c701f202846d684ff1b7539ae18094291d06364c1578e6a9d0750a46e6942918ee029c73b4e6ba85231dc73b830101f213f401f8e8300fa13fc02c8e6a9c2f027470b4c7790460c0263ac0ab1b1d13968fb898e86030c046d384e518e7026c6bc44e5a8525654a1483011c960c7c6d395bf18121f9440f80c31c921d7c8d48e1d09ca2a0c56d8e451ffe02746fe44e593b62dbc713431f902a3022180c30118121cb404f87bd0156359a180d51528520c04ae28c092b360eb41d59429063e21241d78515102a175417b8c7318ee31d42729516ab8b0fbc60455958602392caca8da6ab7f30243a083ef075a0e843de82b2aa3714d45c35053807a414a93dc36d06e649eaa8bc09f1b595456055809f1acd540604d8da6a9cb38dc0568d78a9c30aa48d454d789fe1622a14c809101630220afca6b002e1414838852d0ee2136c26e85a3275d005600a815f2a214e5e054809b1f454e5602b807ca7234e445decbbd1ee14e465de80b11ef94e2e2b88596a6371894a7250dba03e02c47dc483fa9ae45aa3d8c83f0b811b063d8931b0d81422e845817f21b54dce9b98ee901363ec29b9c09d01523a7a9a5cfbd013a438a9a4c0a11fd94b5e9cb9145a7223e9289dd145227514e629785390cc14a2e1ec80ef029148ae2b5934aa41700f496f807ca35b027c7cc51ab816202cc0508fa6a34b155427043f588ea0fd220ec41d03c5431e2aa90c688ef4e5423b519f87a209a414751858a525452797ced1030a3cba8bcc5ef126e48aa87ec5290a561a42861c2d725152db65b6920aa08308d41304add95ba41040cb90c2a0bf4dbc95b92d69fcb21f444087569e3314b4a144d818e0a1d6a617c21315b130b631a912883bf05ac0ef41b3837646b40d94add832a410247ecc2b185a24ac617416ba30a05aa20cc09b1e4509de04d8f9884e709dc13940ff8a86360203ac0310b6245e2039c07327163c62039d37321fa01cc07f8fff1ff101ce7f280730a221062039d37321fa01cc8d188fd20be01d40348e5b0d4600fc040807d027601642eb919f0142171c7fc941915ba0bf44178ca527fa1b448d248fd80e64dcc87e813d0102144447e407588324dcc95690fc80e70aa420c937321fa4ab4034851100e6396c01f87bd06d2475c99d807b0e82028c17e882f23564a8c9a491a30fce467c2e38ca680e73f9402c919f00ea01cc02a8e5b2346175c05085c71ff2506417e882f192e2f8c2ff8ca90e8a1ef2a30d5c52691516e2a394608fab434453b43198faa0c6256ec6930e160aa456e8023036e098aa2cc6c9164545f6306854922fa2ec2a04c6af117e2ec291bc8bf246d4e2e04d8fe4a6e702747f252bf8a263cb293ac25111a1018e2f5806284e709cc01551e390a22222455c8ab1229477680b95011f85475e287854d24e944ce48784890d212b168999099158a3e5a8e7c3e12711471642a8ab528b62a728dcc8150869455e3b29458a21b18340e54cd599aa102c67d506f8ac653827fac50f0b3539464df8a568f2b1e5429e429783b2076c14b40c3a6e64434a8b80c323ba3ffca8d40c39fea030c05091c481871994728906f0db6030c8dc856f0a064afa837c0c32372455c83793d92a3542fe02186f509b93ca602195889ca3030c8dc915720de3944af091c49ca3030c8dc915720de02b48878f289c9f26fc4ae40c3aa36473c8ab906f2b7e04f401d9409238a133c7278e510186475c2a685110f7a136c35480810b5e011c02a92750e820ac48f19325200205d40c3943b217d030eadf9409238a19948ab906f0b76030a8f0c47f0989455ea8d91570a22545a8abd51b283247842a595bf2a364e2c8ab91d7007e154c26d85b3281247143f185d10da2473c595859b0e7a2fbc0a192bd0ae6478c8dc84cf0ab23fd48ee8e4f1ca247843af8741269601f4ae690bf27320754a90552d83924cfa9c5d51b2b7e3ffca8b5157a39e))) (q (ReplayFast.packedGroup 6 0x190a505c91f04dd01d605e807493c7291c5058ff913c6020c7964a4794163fe44f192be9447282c5114a3d90160abc9bd831e941728f47968a0b2832028a505ca3d1e5a0af48fc875f0eea14443de854d007e136c50191e7099e3fec2b685af0a96282c7ff92d11cb601a419286970da247d4913950c9417282c7fd4a3d81363fea1cec5af0739288e7fc80a11ff5282e04e9110940700fca3049e3814e3fea3efc15f0fbd25f6021926d0a5654ec26e494f913a0fd22dac2750565031e9cd8fa68083031c02081b1070a16d407d491d8ae2188429e4919859a027c7d2489f913e311c4998c3e913f24b44a28c4290cb1504892858890c7156c2e386a10cf118f6303854722b222fc34e863d14f5180e3019091013e3e2a301cf8b0c06028484b4847821e0522421c5132a4d1eb625b89708c07143c3da9095099e1eb484f8de526663b042a582bd0a9a00fc99d90a10b5e1d7c4218b332132426c41182af0b22166c2cb808100ae1a5c2b8811d0dc6427444283070b8e291c3014843a6663b043da8de5057a208c15795e90b2110ae2dc842a907715342cb47b59046270a3d6d33328323b02329c54d0a1e1372064c0c9177d130e32984c28e7f0f34398c1ed29cd19362f581fd15c118de44e93a923d6078a06ac1fd01aa17dc49c8ae107362af22ccc48923c9147e2448f348a37219431b4273807e09cc5d3445d892225c46b08068888f219c39f43bb82d20eea1fbc86707b64b1a1d6c44714150eae45593390f590e8616894b886e7208c21a43678b8e149428d851f09fe1a841b38a5d0cee1edc3df945f1446139a1b3c4ff0b8e146c28f8a25147a1ed218fc31f00ae015488c431f80f601f414e925485131a8c2cc428589824e920f3c7650aca25720e0c75f0ada25720adc2a304bd017e019830100be056c07c82bd0a22270c98681e70382385c6e641e79b5a027470041c181f20af40ad830113861444599854d0b2e15c401f933b0b5e14d45c38047261a0704142828907ee079c267809d200236ea144ce070b8e3832142c37306de03e41808511264a15342cb8571075e0eac0ad82bd13864c340f281731086247442485d5075a211c395823b050a3674ab98e0c850b0ebc42480f90602270c0ad85d5075a211c15e872b0a220dcc1b793250a9a165c2b883ab166600fc99d85af0a6a2e1c023930d03ca05cc421891d04762b1426781c107ee40040f3c09d1b8907061d783ab03ca210c48e88490baa0eb4423872b060238247448e67050a070411d40f982b6079cac180f909fa4c320f3c15b1b660a24738854903ce3884abb94b30542414c32682c705da1b9c7158ff90ec2066c464879114ee29fc92989991712000c04e8a911c063c2c6f541e782b6079c6f5831f1c55079e6d98f0b03cd0c7e01b82d302b636cc1448e71030e1524047898f24a60274701927b03564f447fc428986da0dccaa281e7813a380a0adc1e71d06377401a803f1b2e144ca0c82af1c421934174854b0102056c08e8ff906f206540478993134e036c072800f0b5e54cc4e5415b83ce5064326854b1d06365c71082e9055e144c6ee80351b660e841d78591278e02040238e63029238ac2678567051208bc3b082ff28ce02640e589dd037a25fc718815b1bd50a26157830125e5079e01f83010a22270c99d830110760eb41d08849055e19d42e0405f851200cc287836703ce010c2a68301075a0ebc4e1805f0b2d079e287854d06024e2c1d783a1029636146b68d670a1e0eac6c595c90ad611746be85c7063e079c6b781c9267e31242fd8bda88bb0c044e1431f9b1636142e3831f2b92362c6c28d6d0a1e210c41d83ab10924b44aa591d71b2a24646c485c11b2616c447d8d3286cf0a24019850f0a9a0c0418f92d10b36270c19391d70da21a5c1b3845d013637146e68dad1ba2181c2ccc50129d5117604d8dba87ef05d40c8943902f22cb46f88b331ba90d9e04d8dc0838307040e381c51b8251f46cc41c19b8a3a1c0e0947d1be90c9e3658326863f0c7c04e809b1ae50c7e6ce80a91acd017e02f951a851356a46bf42859cfe171c743423b989e31443dc8c4c806700cca808d78806700cca708e1c806700cc11d8c090a1615bc142957d1c910a1618f82390eea0bda11dc23b1c9638cc2b28033063e0b1c180836f06e6369c0298c090a9a14442cb93250ae23914713822f22ae06f40e481731bcd08ee60483010ae608ec2a885970a2200ca11dc31f02b308e417b403380665392083cd011ac23422019c31f04720c040198e33086a154417b40338a1e0c042a6803327163912019c3af1092138c2ea8e3b1af21404267850f00660eb411c83a10566358c1b3836f06da192c66485630b8e28845128cdd18be2974142828904760904a2e8d110e06392422e8e410d32181c43185470cee51ac23a8159020e227c4be8a0307ed11762718301075a0e8433a43718a9e56f218fc31f0eea569471b85510602210c1d594191af20dc42b9876924b64f3c2cc94d50e6202a43ed8dfd129e1b2c48c4371875a08e41d0831f28320acc3ba95a51c6e15448dc8301108e1cac28787030ea90c7e6048e490a1e0eb41d583171b4e152c7138761045e0b54180831f0dce0dc472091d71c9656545b7856d168a278c4ae8607013a39149878dfc86e3153401b83012b7a2ccc7228dd9158e) (q (ReplayFast.packedGroup 6 0x48e23e82411a561b9c141875b0eae0c041a8888104fe199c26590e302462fda333c241094e2fdc1ef821f027e495468f914d254e178c68b42a588fa333c1208d2b054a129c5fb83df043e0dfc68f840908a209bc49b8d2c894f090442883d100d60a4c4e889d713d62a9cad68d63186a087468f437f80e607a4120885107a2131448f815515462a744ea89eb29be0a4c1bf839900c203340358bf70432087c10992a7186a347c6258d17030219ac25342a59a561b9c141834908fa333c12084cb17ee048c33391f300d63b7a091c24110a20f44091829313a2275c4f58aa706fe049c44641238256048c152888c89970f7c92384cb0812282a333d0e306a21d6a1cac269197e0e541cc89c5093a34b4205841f19be0ae465143cb872a0e64252931302a90f2669086970b36082c6948587128e0d1424881bd0f96274c1e58c610792491450b8a8d0cce2fdc114808100d63b921e5c1bd1a4234a42c38947068a0f2c9228a17151a1ff43be87811a5a1ddc65143cb9a52251c6908587068a1cec6918d77197e0f9410587cb14ea06f434b859b09220e541e083cb0e3e333c5fb84e310ce35e4347956112aa094c2d48d0d12ea1a444ab93b1186a089c61647cb928e28545458393248a1ff420483bf07820f243c08ccf18c2328c3bfc86704a24b22333cd210d2e166c6948587128e0d1424887fd0efa1e046968ca30eee31843aa8d890e2a089c333868f21fa2cac4b647778d2e166c1058d290b0e251c1a284910e76128c6918ccf1aee32fc15c834719be4404205822708b635ca336c3cd094a4c4c8f146678d2e166c6948587128e312c0fa846f09222e7c63083c9094a285450b89d3151a1ff43fd877d0f021ddc3bf8d2d19463624113912b220219b4333836313fa0bfc54387ca9b130f244ab845b199e3fe4120840b1aff2b846beccdf057232fa6bccd210d2e166c6948587128e312c0fa84910eaa1d441f282751af2017c1138d7d1a2e19ac90e91bf12ea0d1c15189571946459c1218cce9afb21f469489470d2e1244088923f077a20e4241825319be25d44ab8ccf1502102c50a8d7326ce116c9208ca29af344ac880866b055e25b468b4d778f760574a6c87fa9ae734a468f859b0b0e3fe26b8c7450f5135be30c865e8f9f2be43e741cf82a6073a6b6d4c9029d358e2fe888c88930f5422484c49ac3220413f83bc9a13251419f8d2b0e96318265dc55524ad2f6e35a94009057013409480708ddf1bbc41586f2972b027c8ef4a63813e442223bc47714c5248601f933a8fab24845ed46498a6255a213bc17502fe3aa46848ecd0c9209dc5ca8d611daa32ec3ea8ed90daa3fd23eaced11daa15342a4850f1d1a027c76383cf064e270c76b8ba11d961f549ad451f84ea147a6b0cd091d9a05fc7548d3380860da25cacd091d9a3a3404f88231d8d2da6021850f267509de6b88d6f0da2153c5ca8ec31a661f942dd95e128aa2da47658ed31daa133c2b1854b05d209dca5f4d338b764c125b4c6d1133616ec941870d0e864ec430d8b68972b35bc6b886d115bb266c94193bd17291926301809d1d1909de3b08ec482ff05fc13b8add0c920732688cd4f1aa224e467b4d0981423a3265dc2db1d892b563698ad48c9319240bf8add197642cc04f8f949977065456e86491ff232ec0c5817f0c0612d46f78deb02ea154c01f85132aea342404195270532136c37b87070f2616cc4258cc987f61182324ccbb031605fc301819502ea1514664832300be02847c88d9b0c921b1c66e4649807e154c7cb8d9b02ea3e6c9e38f931a220abc289957519ba164451e80830e0e1b4c3244d118fca13fca2f8a37143e07ec02385909a1300fc2a9851319ba193c26d4cdd8aa600fc289957509b61bdc38385b325fa23a432f4cc982fe02840598f8e9977065c56e817f1927432c0508f9895bb09dc0bf819719263b4465d90b71126065c649817f197642dc0c58603019a09dc76886d50d96437c86c851115ba12d46f98df110460abc041944d27ae4a4c09d814321160bfc85390af25b23c5c3b090dd13b61f9c5418ada9977065c649817f2359325636888929927062c0bf860304ee03340ba8c95174a3a342a780cd197628d464986d1096a2edc11392d315c6052a65dc54f0da2238c46c8cbb013e3b1c25a8bb7044e4b4c0a595e307462b8c48b86190ae24b044aa868a99772b3c6494c95831605fc30186d1032a05d428a92bd0a624ec499885150b36208c1808c950f7a16cc37b809f00e637a44744c959f22366c46c948d0f79324e9088ec69923145440a859a84ef026c13b4b159106220427947838f062c5213bc0ad019a4cbc13b818b02fe180c36880ab1f1e31de4118ff498eb186c30e86f50f4d09de0bf819704ed31ce2a9861b0c3a4ebc26c85b90a6214dc97e872318a31b9401184f6989f4bf42d991ff29ed31362a8927083cb0e9c1d181e4989303641be458f914e22942c789278b1a14f2490c927192624846484927925a249c65b4bdb9976325449c8cb88883010c2a985bb0881142e2b7850b2b852efe1ea83dd04c52e9e1799230970f181c45f9420968b21b41c64b2daa0a38fa196c269065a537a503c5050b6655524e3c0eb2b3d073e23a93a9039e271c5034ae184d20ca41464ac58c0e15a4a534a918a9a1362337c6190cdd291e5278a2b2982) (ReplayFast.packedGroup 6 0x285422c9311011a34b2045c42702d234b2044c1211a56057465180c119de07a40448d210116086c1088bf718960744204841f081a109c6678cdf1a5a0f5c436838d033e4d3a0e8c10308de0f3424e8a1526ce26c49208ccf07ae04c40dc8abb1a5a11645a241b98bee3434439865104d104c606680f1026217dc686408999de0484695815d194603040dc81d1142a4c44044826d199d022e0ae808b194509b63a08ab5128634a2044c1211a5633bc0ae8ca3037203040e88a1526ce02241eb8b0d00a206ac045c08b186903fe2af80fe811308e412a8089199d07460f4839312861d0469441b9884e09c4696412182ba030467781b903a2328c13f8d2d084e0f940f488570f0e04846868da3123e1cec1c98d23142a1b8450786ea8243328c13f8d2d0f0e1b9c21381e90e9634a43d4893d01460e4c50a8a1326ce297c1368121119e333c66f863b087e30d213fc3e512c22b920dcc15d1946030467781e91a3e06e43a587451a420f24625827f02d310342128cdf186a05a424283ac84ff34a43c08d1f0b0e33bc4a380c103d20e4c50b8a8d0ff909c6204841f199e095446841b99a3e0f946518cef1a5a24fc2138393142a284c9b38a5f037207463a28d208373109c49f924102421e1c6678cdf119e219c31c8633186a343421f938082bb030467781b91a5209c4695815d1a3e166c4a3858704fe34b44ba81d101861d146b982f11a421df4910427f837234a467780c104e234ac0ae8d1f0b0e251c1f2887d00be07a42518ccf0782091450b8a8d04fe35cc22d822b044e147c65f873b0ff61eec691427f8946333c2108c3506a2312c3a283c882bb0f940ae891f127a2b94696415d83d209fc69681d10726057450a426d90b60f049b2826c83a30f9420484230efe333a0aec7451a421df442b873b1a4629d4507815d0dda32fc11c8275068e07441c9840908460adc66741d18efa285c5098a8d14be1fdc3d98e6119be10440e8427f894625644b08ccf17ee030c3a283c5068e1cec6908245197e348c50a8a7502b909c60dc8d29018233bc0f483cd128609c40ac8245199e285442a904484e333bc6948943079a22140f48d2d12e2213c0618347197e434c1ab41b9818233bc0f483550372347c3a58d2b079a25140618973048a285498884a6848b0d5c1ca8d7c837333bc1ee8355018233bc0f481b9199e0f5c12881591a5a1d2c695893901861b4c1228d0d04e22fdc10d8215186a312c214873f00e6284421e8a01129e337a138c939020217dc55391c725de18ec1ca84a5186a337c237837f1895091667788730f264b245fb8409087a115466f8c35044211ac73a864d1a2d06e60dc885507a506e60608cef03d20d540dc8d2d0846091448f896b1a5648241c9426d98922fdc10d8c34848b030c49c83d2837325943d081b90812116c2228c3519be11ac14641b991e601cc32a84211869030667783451a520cfc630833919460f741e88d091a3e125c19180c1153a27ac48f874b0e8234ac690893910a234b43d08159199e0dec0dc8239019a0bf422d8c35189209fa060ccef068a34a419f8c61065e32fc19c8ca307ba0f446848d1f0926125c48f83230e961d0439b8d2b1a4624e469682b919be0304667815988ae49d2060c36b1a42214444687a10dc221d45cf81591a1a193caa88899029e010c066865306fa209c4f489ef0f6629cc500898b14da1c7438d93a901821854378827104da171412289850b410566428934117ee086c61a8c4913de29b40ac86f087a30f4450a931119de0cfc63083451a52129e3a587411a5611f68f18d2087a333bc1978cbf067e318413a833919460d14694832303d20f441eec3cd07a71d2c69543d1872a337c2418316872b11ac25084090816104466792751a590dfe22183ba869f347c6958cef128a07a42fe83d312ee25cc1a78ccf09de2a9c977835109420e4c235833919be328c222952a86af0cbc23684a4869f251422c886d2a56337c235834f197e0cbc2528a1514224c4450089e511163434414885101e2172c690839104b2328a1a7c4592a56337c235834f18c20cfc2528afd14290d3e22c9275069e328c19c835686a310241a8435788b249d4a9580731946103466f4351841e33bc205842319be54ac696433584a25632152c3dd06a61312149cd2110d222dc6518d290f3a2e7434b896504de26cc2058cde851b127450a936706fa3124066827f9a1a193c5c6426f91de25bc05195050f1615642c68b1b1ff228fc2a1858884d317ac097c5c10b46345a096c46d093d048e66782411a5621441e8812f025a0dec137812313de250c65189d51a522b8465f834b067e01ca097cd2b199e2714696824110a20f44204837b13de27ac4ea8a1315c232fc0918ca30572116c66f8c3508d60cfc0ff849c82470cd40918cef199e0904695885107a209a4204812e84d3048c6778ccf048234ac42883d1025a04be1bd89ef13d6275450994df052602a41ca412d938a34b412083d10842102c20f8c3519be328c15c8cbf15c2275c5538155123e25144a18d1f1a52195498b4123999e090469583d1024632fc134828d13a2275c4f58aa701120554204891f04fe0a94651812d025e337c5888d2c854b1b9c14183570eb509fe20484c9094e2fdc1ef821906fe30d423d841519bd048e66786e70506048c12f83490549)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14f2024cc35010e01445ce89650f42022c0468d0d0c9e21acaa889b31132337c2c781032a0a1b7c67784d71a42048c0248c6082071b7c0f486d70cca1a1433f8c4b1a2e04240e7408d9a5633bc02880870116333c42a8c35079a31244f58a9d011a11144468cdf08d6022c6678855186a0f3462489eb142627c44e089ef14da27a450080d90f4225940818c4b03da0fd40a9849d105a22640ce83230c5623b417b886904721bc469041038bba345c2fb8bf70206085434185ab0b5205c40f041038bee17745fb8d170d0648fa046ccef00a2021c0458ccf0f421f941638293024631841aa82f881171e844b287e5116e0b1c34b8b9d10da115c068826f0c9e53b2043c05119de34ac204808b1a5a023461a840f0842337c66788a910da040c3278d0d10a6021c694896525e9021e2078cdf057232fc2108ccf02b23184194846d079a250c0a68aa3154e27549778087094a07f45fb4103811634b42078cdf057232fc2108ccf02b23184194846d115210241e680d7018234848f1866d154607f44ea808717ed02366958cef00a2022c69684090caa035c0468957199e102c66f82b9115254ac65f8c4b08da030469080d11a520cc40fa866c81a3259498b40c18f4623d2046cd2b19de1024028808b1a5a195406b8bf7011a337c235840b199e21b40ac8c610182312c08181f101a203340788abd1a1903461c8823904b2348419f83cb135903060458d2d17ee023466f840b199e195420482110376056463080d7019a03c468685f702022a944c3820501a10236204808b1a5a195406b836f057222a4a958cbf189603046678159011a318206bc91f128623cc3d08d288183022c6968409018204042168d0d0bd64a7c4358d170f4a09a444185a3217d03060f8846d079a2a94553898725de035c2528d0d06624dd44b28d28811710241e689390852108c2088c35199e337c0458bf7011a31841eb833504a203c49648d0d106a0404a6e8aa51896261c087408d88120f340468d2110e209641c880f11a1a04045528aa7130e4bbc0608cbf025e312c087c10303e204c2046c409079a055455392ef011a0e941d180c1197e04bc625846f03e212941918316818311b419484a503e20eec625408d82aa2a9c9778aa5130e2a8c4ea8409079a023465f846d06522b84252823903e24b24625883529b9023620483cd025e120c6258401020607c441a811081170db45ce821b07b203ac4e3946d066a08e412b824d1a4231840878155028a2a8c03089d52a16467c6918cbf09063582028cd2b19de0f340468ccf00a22a8c4ea808b0182328c0908409010e34b42148411186a337c07586b9209a271c41a8c6104722b84a238cbe810f0f6420483cd12ae05640438c3518c208e42078d7e82430304651808d199e022c1ec8d2b00a22a9c9778aa313aa33bc68f8945079a04844ab815908ae30d463081b728da021c1018d0d1a4208e425085ef0c6a1b041cc80ad051d04860608ca31a5602346678051153a297c6778d1f128a34b44b9884f00d210f422a8cdf186a18e40f140c1811634ac0468ccf00a22a9c9778a9d14be2a6c5008cef1a3e25141e680c1024234b44b9884f00d204cc61a843f19be11ac44e8b3f093e0b3c4654133840618e41c982e5119d04860608957186a080c09040c1884e109469689571869022e0458c611a3e33bc5fb82091a5617f40468ccf00a22a9c9778aa5130e25141e6833f018104be15c837f1a5a10a461a40c1894a0e6c549408b9a3e33bc5fb82091a5602346678051154e4bbc5528987128a0f5c06082511946022c090c3390725022e1e68409084e10940458d2d186a312c4368103022304c41c640c1811a333c1eb8d1f19de2fdc1048d2b0bfa014455392ef154a261c4a283cd011210241c492c9010e21cc69689731a1a18cc8bc9235226d02262508393249e11b41918133197e01842da405199de347c4a283cd00a22fdc2fe888e80a333bc1e68d1f128a27946868b9d07b21e4c077805118c20554690824f04b6043c04483cd111d014667783cd128a279468680ef00a23484428888b0bc6345c1f1811100920522046cd2b19de347c4a28ab51a5633bc68f812117ee02344a283cd154e4bbc0978c3504061cc41c984a1189611a4236846b021a32fc66f836f01820cfc19c8c611946091413a83e312e638641de412f954e4bbc695808d128a04bc1058392825f34ac1e6808d154e4bbc4a2820b29ce1284625846b19be0dfc19c8ca28243023442a8945079a17f42778209153a2a9455389eb130e4bbc1bd837d0726539c250924f01a6312c2358133186a337c143837f18c2328c19d92411a521d04690408d928a0f34204841f0842108c2058ca3186a34b466f82b92a5632fc62581f9011a2a9c9778356811b13bc4f2842d17ee34342f180ed0cae21ac09740898bc6052c68b807d00b22552024c0c119de07a40ae8ca3024234ac1e680891a3e25140468ccf009230d411584250726285498889e51a1a1e4c12a847c811b25141e68855083e0e4c50a9367262249041be89e509de222c69080cd1a1a2fdc2f18d172552280c4aa4049824234ac67780891a3e25140ae8ca303d202344ab80eb1a5a25cc02884271a4201a43c3843f0092337a046c1211a5633bc0448d1f128a0f340ae8ca3018207a45fb82290bfa0d3c045839300d2) (ReplayFast.packedGroup 6 0x23245ff440d860651a21fac76714550f8e00d947e87bb0de4001419383262f6a1ebc72123dd0f4e24a849a825f04bc0508faa87a30ff445a43478aa60bbc19b87110b66523c3d788d7068d0c561769370825f46ac2ad95830afa04bc40592b7055e506428993a7014216441e580811f463ed402381dd27323ebc1f383df09fe1d641b1871505fe13ac96b8a2113b63c5a0eec31506be0d8c25482fa825f46acac1857d256e00fc15794190a2649ac2c895cd0102011c02a81b701423ed47db8da11f461fa43af803705d23ebc0978fb10aa649445c084db2af64e440a487070dee16cc58f949b0746212c0b5c17502fe0ff40b5412f89fe1d7c3f480a11b42151415795cd0ab6133cac1857d0d5a0d44569842f154252147d99393272204bc302860d2796208430181dd087106de28982af007e1c2c130958704c60bb40db43cd830e180a1e5c03f0a261c2c15483cb10ee561c933801f2abe03bc1ec88468797144c34943c9ab1a52921e2d0f30c050f0630993a08777181c34d8642875f148c77043ad90264f9a1d2c6e71a290a2e440828a8737186c2d9956687331864a5842678336099a1cac8c90a861e3c28b9146871b0bbc2aa87110546490a1bfc553034619821a3c26104be08dc439884a842f067c10b42b384ea0d1c159437b934e36e21b7c86f26390aae2bf959b0f7a08f439992a3055503966a0892d1a85037e06f80e519f2178467940e58bf2179c67840df99da33a42f18ce68007039400180de86db02847dd436b890e56444f6425587ae09545864357806a05fc0474351899e181c9d941038c32040a1a7d3ad1632180a1a5c0a11fcd0d06158875a86770e941eb81ec8673027c78f43358156026c7f54331915211ec21d840083bf11fc08681de8653551c6d480a11c710c662be92b2860b02847de42cf90fa21fc4b842cb813a440215cc2b91fd20c0c7eb42b9860a0c348bb41198baa046434842939122212a102c03904090a4629b87d284070bac10141f5875e07d2147c48b06310a361659170850b06bc56a427f8a8e2e1a138c80f050909be1788ac084db1b1433741e7899e079a135cc0500bd09a62a3923683c724c40f141c9806a072212dc57128b1095e37c93f6826b1c2c09a425187be30ba127c54f258109362aa9498848b288c8d1423d8a222482004c48121f500060008008842315dc9ae420b806a4602104c6070479081617389ca840700d498541ff8a924d8a0fec03523f507e62a18ba283eb0e9c9a341f18a5a39720f6d3a70dc5078e3f28d0483c3152493f418d831a509a0e8c6c51c85073e2a394da83930bac99041b98a8e294a0cec5471cad05a626790cc82bb07243014159874e4b1a0aac54926b21834090414d891a4a1a0a2c3e515c904ce1d29288825f15f4097413184f21caa097c0a121b504b643983908247027c80f4121a4fa1912088c05900aa1752087c05927e104265248600820700fc2958621165657b426d41019932325c2f18c9e81d706549ac40d78c1a060c29d40d58342075ca8440d38d665002068c3a5071a26ba060c0c101a232bc4948cac81a324bc4a08cb8818332c465a892b195502fe04f9212811b0c545d9408b8a0a41c2044d0f705b644b2043cd3500520502031c939125a31ba028d063035a46f2027d3fb0cf501260288d2b19de0f340438049009e333c0448d2d08b6195403180d71a522ad455392ef068a2a040968d7c8113013c6678049010e34ac67783cd12722ad455392ef0112337c22183bb017e312a044c939156a2a9c9778a9d14be2a6c5009083079a4d1442a82c708d6227459f8a81094247143b081f5065e430431b40638caa0342027c04908aa021c0288d2b19de0f34027808b1a5a213c49c8889154a2a9c4c392ef00c631841eb833504a203ac0788bf71a1a17dc102808880c70f3422a808b1a5a24e419f8073025a0d2c65f404f8092115404380511a5633bc1e68d2908ba250c0ac895718c22fdc1a0804f142a4c444478101037203c4686404fa886127c625846b2a56337a024c08700a234ac67780491a5a013c6678939109e0f344448939109e30d41e68a9d154e297c97787311896018c5fb8215021a4a2c686863b29de107444c8cdf087a556a031c939079a2a9c977873118962a944c381fd01aa12841c98d0d08d639d466f8d17087a018c0668335067e3182027cd2b19de01246968939109e30d40438051079a0dd40278d2911124d145518aa7019a034c4ea92ef17ee1cc4625808d042a31840a3812300c234843968d2304d60cfc148408d819a034c5fb821507c62b62027ccef1272013c62592090e7d013e49c884f156a0f345518a9d13aa27ac1be80cd01a62fdc10a814715b201840274049986a021c0288d2b19de0f340248d2912860304686808d0206333c9a28ab501a62a9c5fb92ef042a1cc4625410383d2250c1e6815908ae06dc630806917ee0d04366839300e628544f193110bd6478c68b8d2127b60e9ca3640c192860f344298889153a2a9c4f592ef1892333c0ac8c61068207fc1c9408d99de34ac6948943010e01441e6864f011a333c9a28ab5019a034c5518aa717ee275497781470e6201846258ad9009f0f8c6308341009e0e64148408d9a562e740ac8457036e2fdc0fe91110eb21d6c2f5946d0182345c1d38841114a229c26b85d509e2)) (q (ReplayFast.packedGroup 6 0x1fee2a193088fef00c4415427380ae09ca398c4d514050ee62b6915685170ee4145431784360202145c3b5062e0a2a153d3f515ca0a9c12f453b85961cc2249d55f165103a629d80e909251f4e097911a8f9714ec5fd478381861e0c09147bb9fd246fc85990630ad654b23bbc7771ff11ebe6458c7b084632823d2d4331d024a823d1cd110f4635544a18cfa8f4724f449d893519f11e76491893b19f91e1e11191e104551e0e05980c28f03220c5b9477f8efe3354670477f8efe108c20b8cda8eff33142088cc6818f46ac063477da6d23fe23bbc19b032a41f23b3d463252e353c4968cf683c730fc4948c42820f34040838d5b03c624d4683473f9166100239dc0c30d661adc8e3471d927e10440344001939a269c000448d891a534a090c1210e3a51cca0c8731a6a63cda393c6ad1d391c76a39871c8e4306f4862471f86464aca38ed41902420b2e05080ad1d31031e165917b018d046e9d1874512e1045e01d811702351c6e058812e8dff027c7be46f9813e4052376c6ed1cc91bc61a592b5235d0d2e059834a8ac315742b0900c8ddb02846d746eb8142402a35cc6a30185133626680b3015a35ea266ce390156360a1ebc19b26b249f4795437b870e3e5212ac13d133616ec0d6931f04aa03da102c37901d608141bd8992877705fca898f788753068c30f866f184d0ace1fe846082ab0e1c3068f9482430484a0c88052565048636086b5049a1ae4a0c84cd02aa048415987690ffe2dd445b85551cb202b474f8e971d4215240cd935924fa0eea159c1210d6a0c8c02f94190ffe1da496a870316ea0f5c1d48aff05660a2a090c1550ed21ad43ff94190d721bac96a8b75058e22dc05687031d3e3a34748845504ee15243068037218e023c2d781208dd71ad40aa876928321ae496a94a1058e19b605684559d263a347488e97174a3a2c2a2822f006e023c92f86e082ab1da435a87ff0646017ca0c86b9099e3f0c6db8e9b009a155496a870316ea3f5c17888b71ff205547ca8e5920320f5c80b8549033640549ac93830c950f5e3ff87690346187c33683d72a510556381818508aa3df486394a10b5e055480b46e58a9218340c395648dc702cc0568eae8dc30faca4e8ac28cdb155c0d1861f0cda1e9a35cc6b909c650641c692b2804f007c01391f12896098a22ac039045e0fac168843d017a115235cc0a10d721ad4126c2f104991b7e0bf94f8814b452c0528efa8d731b0435c8ff90ffe1da404d86df0dc20e1ca0c8efb1e8e3d243818b75218e15240cd8607116e16bc09093588dc3026c35c8ff904f6506477d8f472a8209dc786854907d64d6495d898e8dbf026c35c8ff90ed21b7ca0c8efb1e8e3ad417385551e8a39649fe8f488dbf19fc04d86b91ff2014c26794191df63d1c75a95412b463c3235cc6b90d83506482f46b9a9421ad42ab8ff90ffe1da404d86b929964384a11801925425064aa08ba51e1a1c0c5ba955d07d6195c57a46b98136155c7fc85670ffe1da4a0c8eb51df63d241bc81950e062dd41d688e51e8a3d3c1c885c70d4654b4aa081a309963092165c09f05951ad6a0c92b28d0b027c8df8ac721650d362a4834c89b3187c26e84d90036195ca944683a4aa020a33fc037006a415a337c557072221cc4728660838f02e4a57415d838e0572336c8e511ae4e34a94466b82fe061482146678d6a22e43214651830e45f2326ce6f1cda212a31cc387216518de062819f281918d60ed8a968c67500c50d4621832243a230dceb103363ae22eec0850bb918469de832300be1c442c782ef0546205ca9192d48bbb0314191805f008a0bb41c285dd23da1bfca7e427784ee061c7974465830e09da1fdc8e910960ef41fd84648c03144c385920a8bfb0e140d58bfa88f7170cad8847a8bdf3e140cb902c803b0bb400e45dda00a2dc459245cb83562e9c1c2813d21a9171644f8c30892b04f424a45b585c20b348c345ab827a2fc21fac557113500763eb81b1070a00721ccc61107e90c4e87084c125ba0e6450e909303b222541898b050e4e109a0c4c60d031116a62c88513004606dc04145a183420ff40b7458f8b660cda2c0c817139e410457f876d0ed61cac5b8875327ea0e5c223453b8036556228fc76d28e113c60be860d037113be56f846b834611aa275c7830cc1135e05e818101c5132e30f95290c9e006c27043ad8da60eb2254c6d30aa6068c30f94b70cbe0a142d988d323fe4ebc42587210dca00a4a9444a7a4aa4b32252c3812731128e178952489431cbc45b8970893f047424d449d8c3e0a1224dc379032a000a24cc80b0646017c157803f274e28f21d6c703102e0c8c02f84c11dee0eb496e948e892b0e6450e81ad1d9207642ea449390e61702245c3e92a2111f60cd943688f74934276446f8a5618849d7957488db574469243d780520f5a235d5b90d8e075ca84811528661a3a234c7031d4511761fe817088b322dc51a8ea088ab26042929592888700e4a45443f9042521a21ec181017a08bc1f5897f13724e1221dc13d227a160221cc1bd058a0fa410b442dab1e460a214c9631d41109e4079248884b08b401540e1800a0382210ccdd11d20ff436e890511690f4e1e980c3093201ca00ac22f05aa1d844ed80151455107e44a8846883b16dc80293ae8497003c12541cf8b5e1b9c9af81ce881f) (q (ReplayFast.packedGroup 6 0x3d34068920f020e3fe498084970b96174490185c71a8634fc678892900ee3502083c91f02420bcc228916b109e0a1c57283e518b5034609087030aaa18bc3d54093923e2db438187a916ea0004090891f087a029c04988fb1aa635642488365126a230c6ab8ff907c2113c6d18c430c7634da049c75d0242163c90b40018242247c21e9419014e024c5be94a11ff2034446b88e5020e1aac351920f1e8a4634893907b11f600bc16b819504820bbc1c8916306f22ddc26180012191090683d8ff9082a0e446409162820f024c05380d111ca2df47fc94a10242247c21e870328321dd408382ef0722078c47d8d531a9a335c1218d57109e0d4c1a48c6b198209041968a590ddd090e03b8ae519fa0e8c2058a7119c5078e48f8f4d241e42048b5812906f22fac66b8cd103e624a466941078126029c06888e516fa3fe4a50832300be048448f843d0e0615543ba810711f6353437e82a7109e0cc49958412820f3fe42aa81211cf2420406c842309764d541ea40d18646017c3818b750f522d8c3b6876b0b7216cca47864d10fa2bfc35183530f45024e48f8b6d014e041c47d8121123e10f43819419099a35345dc80d105e20bbc7fc81e306a6024c6358cd7048245948a08efb005e07fa0f1c91f109e33f443082b711e2335c454840b19c5034605387030242247c21e84cd020e23ec2aa86fd01a209ec3818d4d1aa6247c3ba82a7109e114c22684b503c6335c121862122c90a9e03b93f519fa335c920885f048627bc53686f281a31c0c48f95a101a20a9c226884e820f048490b810725aa18be3ae858fa41e0484a0c8f4d0aaa152483792031e5204d4840883f27f9133659b87a905e23fe408388fb1aa635346ac8365126a230c1a98d5722ca31ac15b824119ad041e0908107242d10562c78cbb0ed61932083c54902420bc41778ff901fa45aa06cc5550e22163ca0740a7923e04840838415099a4ce4a0c862f014e23ec33688eb2942239432a864f0dc6311419b8d3b01b20e4466c462fa832048448f84cd26721054083862e8b973ca4ab194f0899b105408387752b4a247c09094190e0610f45ba86a70dba1b5c266948f066e172a353d4190c5f1a9c6a988fb014d172e78c81af05ea1ea2053c0b3014d105608381210fea1fb420a44cb832a172a20ad419014f3c9c0538ff2820f1a9c48f8121020e10f436e84151aa623ec1d54423995654f42c784ba882b041c09087ed07550ab638687a6820f0ab435387752b4a155448f81210c5e23ec3f694190e0610f46a981070cda528447286550c9e31142658337254a0e44a4a8ce5082a3362083c121123e10f43818555166e2dd43d485370dae041c5ba85371abe50642aa887d056e523c66c880f1a06108ca4a47098e222c32317c1210c5d19b648f86d68c5f5064249c0a1259d0d76050866c820f041c1a9835d101d10f6455933916e90d963ce94c719f50d7657f948e855b1a9c48f812105e20d94156843d11f61b741ae443d855a04841d5c0b101423eda156c4b50242124c2aa891f05e20eac38182ad0f522b94409436596fa1fb4058812106ca506421e43658aaa247c09082f107561b5c25a82f10d4e1d9c1b285850e9e20aa2e5c91f187a078c61b851b17b1104e671841319ad124690b87ef23790d7648f85cb1aa6124499c862f0f4635c41ae46fd875632ba339c8ab122a22b429e43d5923e0eac1ea8c7e887b02b477742d186460c0c339862f1a0604cc168443b860610ea168c323060655bc661400186f20b44309843d07d606049c289bd000226e235ac09f203119ce66190bd197910ee3b2843b0591172e6a990bd19ed0f561c482b707aa518a2cfd41d0935130e0d1861f0cde30a2249c91f11d6240c0d782f1096a2eac45593f5020d11fe3b2830d280e10ee54487c881fb00dc1738bba81a30cdc65d88a526e9009e07e87830e1200f407e86b5004e04f406888d711d623940d68ec90652212c37e82372a7a10ec32792ab177e1e1a068c709004e04f435a849301fa048499c88350e0a172c98080d107061b5c262847f07661e1c2258a8516da174c9128ab709861fbc059920e8987354c62986731a7d034609e82a92abe47c2013c6b50e12124c01e8121267221442ab88eb11ca1c44154875315fe29f42bd80d10f36009c26193dd109e08dc2cf4027855200f401348518d6a1c2438882a9092600f409093390ea629f4409932b232e098a41ac6b50e1220d4249c70505522b949fa849281a303443d5876b0e55213ea318767109e25144998d5c909f1d9ca318d03125633fa384c0fd2565091e0d0824681fb048407e86b486bf02840568d6a81fb0bbc38282a3055a27d4384929306be4ed407e483582424ce4409482d834205ba415cd1919d224c468f482999d634944968d2883c7078c4a0892f188d204e5b686d70ecd1ad659b86b4901f196410e86608f4b027c80e473f8e7e4a84042853c8ccf14a488a461ba1761e92305c60b0ccd07be0f7861a88df027c8bd440f8c4611ba1edc547081d099e2a38266875f151c1d742138a8e3b820efc21303bd0cee1ed833a8f3b24f43ce46018552180223ec54908f906262a381888933144c24c436f91060dba1bfc61f06fd1fde28087f683eb15d40fa45618ab615821b5c9f306d51ffe2a391a681ff1fa407f40d38a82034a3fec50518e5) (ReplayFast.packedGroup 6 0x27c15c84cd832e061c1bdc37b1ef90ae604f901d0fd612e417286cd0572163c30d42b983420c6c3d282b9184105562a582e51ff2027c80e9007099a133c2b289691c2605547be45cb97ea0d9c2e58bcb0bfa12e49d288e3099517f62a582e512c63fe42fe809f202e3e5450e81bd092a3df42098997131e260c929937d1fad17f67fc89630cd61df424ac03b0929172e1b38bf50b96027c25c93a5116e0b942a489630d9a3e5430681871fae17f430dc9691efa130e09e84c28bfb1d844cb8995163627843c886450dce16bc28995868b973fe4464862b12c61df417285490af2027c80a8f950c1a0be430d8fd70ec20fac56189bf1efa295c09e865117b9163e5fa8997150e2c6c4c78549159222dc4ba88f9153e401c7ca855d8c1a4342266c997163656ec5fa44cb869246f225dc6ff20c5129e52393352985078e35081e286cf506402842cf806e0b7404741e38b8e13fc1b384cf0c0e444c3318a2114b6139c3dc867681b31b9c102405180a22fd203fc21322ed014606392b301b212ec028807f0186017c0f184b911c60b3c24841e383c6129c05085430aba1bc47f69357099e181c34d8197244a13fc2d893fd10ca1e143bd94a6894f028425c95d3037a150c2ae86f11fda4894267860710c6296ca358fd083c74edc02c8507007e062429481e309e909ce0d5813d010a16ac06283650e720e0413993992776129a25dc0c709764aca262c98f1681130e0d5822a80b7016c39484f6897701fc71c805100be030c06c80f5237a124636981af19b903d68dd80f50a0e016435481d5a0c649749fe40f5a37600fc06184b90a9638e402f91af0ac6171c289831f01ea418c9fe82c705d218048a540f58d32181c09e81ab2ba6448c0de81d501ea19e485985af14b6061c5278f2a88df14a4298828480a301fc06180d900a246ac959846f0da60144199ca191086144c17e934c80a311bc06392b30da628642a5807323760ccc8d785c700a206547f486d30aa61a140d194b7061e0be460c40519c7218ac02f906300a216ec9559235027a2b749164413806a4bc2199c6d30aa638e402f910f06661f048318fe90b5e16cc3738035158e0814859914b082622ba237c0c72566286423780730142150c7f685130c0e232434d819b04ce078452b9357133204f49ac88771f7911be03991bd0a96181c464819b143211bc0cd86070a2646ec34c93fd04ce418c52b813d133221dc9ac914a88df3c74017808f132a278432186992375071674781c51d19114e2b18a2d0c950cb636992ab065a267a227c5af0409110e02b81ec887b13fc889442d806e081405144238bf232aa20ac8330f61104e469871280ff02cc03f43e589fe514a0f1d5c303c508460af821087c350ec21643d5859a464203fc07f17e90dbe2a581871682263c4ca83c313c21de45d843658bae0e9c3e3434597de1be21a1c1d507f220b2168c5e71819071e4ed822f0886071ca8842b185a2405203fc07f256504c63a881310eb50a9e80a85c7200d01fe28982a70e160aa401f80d905ca0f2c15886f927fa1bfc09e807f23e63db496f42b18472027c8ee42a7854e1fac1588bcb0f4908160ca820485630a9c01f851301b211bc604954705e60ac4378809f068a0d0c18f901f202a12c42e38c58856311bc1b7813d0276036415382e506ca551c6048513053a0ac404f901f202a0b4425f86d3121a2e043a2897686df551c604851301020364172846f05e60a74153803f0a261bc404f834500f6407c80a8055097e171c17b8c8c86cb1fac3d2432d80ae015425f42a781b211bc15385132a4e0b941b2813d065a1be21b2c2e50a261c2cac38bd1061e0aa4a9391f307c61be404f8239200e477416885c70bfa03c491e8c3886a700fc19984df0a521cbc5cc42a7854e0d4c087852903110d4e153803f0a260d4c951833309be14a4ae14353a76e0a9a1a4c09f202d0cb604f82d19efa4ff480b42a785a221f4172846f01b20bcc37c82a70de10bce01f85132b92175c1d9831e85a30b94237803f0a260364168813d297a1bc404f901f202a3df42e393fd1a26351c80b85f90da634fa168c07b00aa175c378809f202a171c15acd13180617fc6a342a78b8e0bdc65341e3a546561a06cc0d903c602847f7428785ee327213dc5532a7e0a1425c92dd0ff9090e28287250aee34bc04541f3829e0dba0f1c0b301b10626aba87310665041e0c485d90c8903f64cb8995163627843ff40d98d6a46fa053c32300be0bbc9de80d88127152407e4001814e247c0909419087a000404994a103c623ec08388eb1ff207cc12186a323761fbc24b82d12319090e6a98c0b0fde3c748dd812920c507ce48f81f3109e0f7c26283b30295041e47d870316ea2d8c3b6876b0b7216cc32686a31aa61fbc02f8e39020d078e04994a10242247c21e9419014e39dc73c8f4d241e42043518129020e23ac4728ff903c60cdc2d786570995078e7fc839103c5041e3818b7501a3523c5b14093923e2db404980010242247c21e9419014e034447d8d530fde124478e8607020e0b1c8dd8289235e3ca49fe90628483078483141078c0e506405380010242247c21e88fb1aa61fbc78e8bb90e0635342b485550eea1bf415391772376213c1448331235e338c09a82b52296152442640d181260004090891f087a506405391c3242e)))) (q (q (ReplayFast.packedGroup 6 0x6721b3c8c9132e265458d89e12b0a06721a4c03504090d062a594f48667156c698432d9182230c8e9430585c24ca2168c2e507a9084e09e821285730de40ca80da853b0204ae688a0852714646204273a4be25a2136c8fb0875090617282dd22d1087e0508ff280f7506403d8bf480ff061c0cb819b2166418c2d58ff880f701fc03d891f01fb144c154870b0f8a1d6c9fa851b23e503de2a183950a2e1494890858880f703dc2a9818901fa028403f807b01fa03dc10f85530fe200cc01f86f1244a0ca427f8513063e136c68c83b324021b1c1f28fee843f1adc7f540f781fa01ec03f80f7060a141c02c87f105d202847f68bcb0d523fcc10f935681ef03f403d830501fa01ec0508fe701fa01ec0508fed00f603f403f87f1123e0ba405088bf04da144c2ad807f1fd613fc2178c9d1a4e4d5c22d813d01ed03f603d807f01fa09cc12082878aa60622139c7e71796470a120c07f00f6452c07e91bd0a0e01641748bcb0d52470c831821f8ebe07f207ec07b0a96452c01b8e39006600fc8d780fd0aa646ec28992512aea1bdc26d90630dce16bc2d982051ff206bc4748cdd146a1a5c8df85c70f76413c18f40fd80f646bc2a5914b006e0ba471c8033007e01fc8de88bf043e1f9c8e18513063e3fa42b380530482088c20781db0af2244c04780fd0d2a263c29685c3143e394a120c51323761abc8d7803705d238e401991bf06de024c9fe90b31ff209cc831421f80f6452c03f803705d200fc149821f0a2638e4019831e843f01fc8de91bb0d5e22fc48f83b30956087c11181db170a574c2928240843f46ec8d7829d237d06862ad94d680f702cc28982e500fe1fcc03d8286828b06bc01f855309b616cc10f8b8080f700fc0a2855309b601ec3c9807f0df2068413581af007e154c26d85b317020ca410fc6f719ba4ebc18f88e9043e332203dc14500fe00fc2a984db0fe61be42d98b8100f602040888745056b0ad42f482d083430b943f98ff905fa068424b88c1196601dc6474145828a0d2214ec6d70bae53120d0cff905fa23046598cb10c9e108a0a2c51300fe051417281838a8e1fcc11289690b5e265cac38b1b0dce45620a2c1a1030601fc3f982e50c560a4c25d88bf0c560b943f981ab0a2603de01f891f193a349cabf845701e603dc1f185bf11da228c0a288288307060c0d0c13d0975060e27e807f0fe60b943158293117e00fc135832900f6448c02b805509760a7448f81ab0306574c1c0928f03410a4e48f8ff9118209b617e88f3196508960cb88bf12d207f44ca852526a1084e1c287ca834306ac48f8b6d0dae35446558225091a115c57188131b4603da0c1c1ab070e03148028b6d0dae50544768d5080ff506403f40d98b5e036203fc07f17e9040e51d831e80ff0d9c1098293065200cc061803f00fe15d49db85071572050c09d810314762cea03fc367052601fc109922501424d5c19480c30d9a1bc42ad84ff05723fcc3f481831fda154c13683328307065c356842f030630f450c81a11f1d0ae601f86cd0066144c2078635063d060e35685b10c1a060c432421380fe0d9c149945526920d9c14980c304f22fd41498367070e01fc09e93b70de2156c267807301423e3c1098fd0853b12cc25583bc852702cc03f416393320702091c723052501fea0c83670246030c03f8223237a058c30d8ff884f312e436684c282c706140ca81628447065c0c381638c72418a03fc3670246030c8e0807f02c6186c13c8575044509e650c8ff90c32470c3af854b01861b3413c9063006a104c4cb89931636269c01f858f216602f414b85af01c60de4421914a852f154c4ce955c84f3186414b80c282c7470436691bb1c7200cc8de81630aea0a7425c84c30a0e2e640818a3b276e2ae413c9254853b15d48e091c30ebe152c71c80331ff2286446493b920c616c42098997132a2c6c4f0850d021e1e4432295990b9e1b9c302872914760ef444a834082c746f47f491c30ada1d7c2a586cd237646bc267805302c612e42619063006a16c40e890b30c1a520405e89fb1442269452680dd0c7e17eca4b41d189721b3431041639fd246bc02991bd238615b43af854b23763fe450c88c9007e041c859838720c6104c4cb898f132a2c6c50f89e10a261e443ff86e70a52137ca8e883708f656c414e872b0ea1041e46484cf0c1a52044fd8a21149a041a03fcbcb00fe46f44b190b32382152c7f481d1092a26248318ff9143200d40b2917680ff2f2c4b190b30c1a47042a586cd237601fc25c93a5116e130c83180350b6202f43228a4d14a2494c4d381630e42037203fcfe9235e159c26789632166470403f8ff8852f1b349414223807e141cae18b808247048c5fa85cb06ce0ae4266809f202e407430d8ff906f61d7c3f58db300b215d43c082e504463df458f86e70bf9088e366813d035a0cb41118c1b052e0bf22fec5071701133604f90150bfa13347fc84b90a960b9436686211f2a18342618f7d006a25a42d880bd1556264c0de89a7153118860eb81a1044d17f604f901d0fd62b4c01a93b91ef90ae615c85fd1ff2027c80b861b8aa609b22fec09f202e17f41bdc185032a0dea2fed01d0ebe1fac30c82e50d9a4a0c2a98f7d2af62c7a2c7c6cd03ae56e40d1858f022a089c4a8868e8b1f18640eb95b9115e045434642b982aa) (q (ReplayFast.packedGroup 6 0x52541af905f0a820d947508e9d0b623a4c16b808f132a2784069812325c90d960508e8b006a150434d8607030718ac0f7850529e2205c0c18ef30b5e55921a2c5af1b790d060918ea6866715f482f857d06661fa4a4a88c9068202841758ad31d1a4b14003907286830e1c0cf80a103363a8434d88c90fd218ac2be820916122c0c58789650dad081e10383e086673ca4194c0a11d4503ee02190c72a921c2407d42f3880222c439f42d18b6e445a091c1d702450a9e40b85050aaa53c4ac48f290e060bc420a801727aa571c47342799042262c5c98a110725095e53c81a08197239c065873482bf04d429682570e160a8c2828fe50f8a14a4176950f02b64b7c0a784f510e64c72091c6cd0aea208428286252a3a28ec34885cf0b9a0a6c48393af0eb6048c3aa405d82be15dc2828b1500b9057e40585790a0a022c3928b150b9e17340af87db0ff2244414d93af0ea909060eb86250e6a2f1c10fc5a101961c4c064c2ed0c4a0d0c064873484230d7c2be876105aa1e3c53b8b1b13b228fc78b81a105fe1f7c29d405d9016141402e821083c307841ed42139b3e512421b41e187d639420e0c2d9075d06761fc813e83070a8c6c084472b41044e3f48ad28207550c1768b37102e1c14151932681e30e1404390f3287626bc08983bc80f701ec18080f100fe154c2898b810e8200fc26d88430652020407ac793028902ce25c88e3050a1b4c4b9887f25f901fea0c80b3030601fc07a80c317ea4d2438595750a7e144c3e285af01e20aa4109807b0fca4d5c30082c7044903d60c1870b2aea14a403d830101ea144c1548fe5081e00fc081407f83061c2caba853f01e20aa410980b301ea0674a0c807b0fca46bc8e091bd1fd201fc8bb9063099e159c3b082db006a023c0fe898f018651bc0e8860d2165060e05981832692060c05980f5033a5064078807b0382209c0e881e10de2133c0508bf526ae087c7de8f8f006a065c111c2e9157e13120f0c0f501e201eca0c81c104f2209a0e0c0b30306506403d87e5100e030c35981c101422fd49ab8fbd117e00d40cb82e9170a14940f041c180f603d428980f1007e0c04194831f0956076cae94183816603d40ce8513283203c401f807b0fca452c1a091af238246f47f4803705d2133c1118b41132e26544cc8b1b13c2060c45f80c3100e07448e190b30c1a07020c1c78b0f1e1b9c29290a909bd02ce0598183033a1bc20c1c0f50a2600fc03d830103060aa43858fe52aea103c294810301e250640c182a90e160b4428982130665060ea0c834101ea144c078807b0482060ca0c834101ea01ec1c3809f202a406c7e190171f2a061c30682cf131e265486889e1203a5024403901e8307027c80d901703063df440381d112d240747ca81d58aba263a07ac2a703aa03c407a82a90e16084c050922526ae18047f68fef05630b1c9fe42a781660756078941901ea0aa438584cb04260a9c8e091bf03aa46ea153c2d10561084e0d5821281eb03d40ce82f300f650643f280b317ea087c05086f1244a1d7c7f68fef099e10f207ac07b28320bcc413891f01e20a9c8e080f523790a9ea0c8241033a1bc415382b1813e0ac480c42a7a8320d04078807b05e6209c25c819d14de133c04f87a517ea130cae99019202e1d7c34b81bd054e181ca3b42f3833a0bcc2b0941901e201ec40386d70a2600fc3f280b317ea028437892251fda3ef427f834505d210bc9ab4345827a06ac1b2836e85e701ec40386d7033a144ca0c80f1007e0d1471c91c1229646f48df91bb05d20bcc9fe9063027a06ac1b7c36f17dd0d1612083330dae00fc09e81ab06ca0d141b7c74b27ea0f8c0794333813e060e7be901b202e060c80f432d85b64ff207ac0f5237d0b8ea37898f171105562a9849c81ef17c407140f1833a01ec17180f12832209c2a9803f0a26136c2d986d300f655d439e86f70e0e0c04194831f109612c4469890912e503c60aa807305c60cb403d94190fca2fd437880f126ae48940ca84ff05d603dc9a440f1827a01ec180815505c650644138073065a144c01f8329244a0c7c43b8081224613fc1d983a309620bf4a06874b0e82137c078920117de44ec4b287ae865b46f48e194192382144c03d87e515a600d401b906310f2452a171c15500e600fc09082e30aa6144c42192512aea136c37385af065a2fd419986e700f6201c06181210fca230491286f109fe1fec89d90f4865b4704831914b0a960d22171c12102aa01cc03d8807018623cc196836f0e76144c0aa8073244a1bc417184ff027a34749ab821b032a30ca171c51302aa01ec9128877105e0b8a1b7c073065a46f48dd91c10a8e144c03d87e514320b8c09e90630b620892171c08110ee1d2c17e8cb717ca17fc650415582aa067603d8ab90e6e1d045cc85290f8105560598513283200fc7fc809f2036055480b8553108649445c084db1f8619fc1b78f7c82ab506404f901b1ff2067480e95bb14ee151c80384cf0ebe0554790419d816601ec40387e5283226d4289803f1ff2027c803901b203e40540ce8f7d05c6154c4218b8109b63f0c33f836f8dce152c22742e39efa0b8c0c19016833b506480d8513027a494480b854b03361aa443b80471f8606749ac43678a96081207bc8c90d5a03da0cec8c9132e263c4ca83671636287c4f085d92792) (ReplayFast.packedGroup 6 0x14720a8c76102f9002e0058318815b154c535808b0a0a005c00f888309b6447c1214067835e1f82005c067015a05641a3805f00164adc2be81210652150c40582cb0ab60d7c05082bf1d4208447458e930ec20b6c0a881a30c3e563c15392e50fe2080c74b84b5209e0a6c1b1929305fe3a747488f1709fe29043fd42a790160a9a0a8c1511d1908462be81210652028415f8ea106be202c2a185530b76266ca8381ad0dee1c1c7488e9d25fa1a8494186610da622dc97287f104223a4a15fc0a11016154c363945506263a2c9728e93066200d43f8876105b605fc1018b851d2e22dc0d78d6e854f1b4c26088dd0951002e03380ad02b2002c1a3415189ca0d5a005c57d20be124c02f800b065215f430894a1075a2df440b92e5292a1fb40508ef31d223a2c22a8379032a0ea2005c49317360b2c1af84cf0ebe1fa42a18553054e0afc0a88331014235a46b28e931d163a7475082db09fe171ca2f86a1147228dc07f93350cd2276c1cc8a1f0c1e104c95892b903f6139c42b800b0e2e28bc1608a0512950cc60d186c703ae542451a8331044d0afe267875f0fd2150c2a982bf035e02847498e8d1d160b6c01a833285ab08bc16a93d30072507a15fc75f0fd2150c2be949501422e949c78e931d1a3a2c209845507d6080c4c782a3057e3a9c17f936a866705fc105845917090a9e59984fd054d088e19994d082b3017c02e805f00ce02b41a380a102b24b9c2a985052a6a1c0c5be88171de6088c26c845482b34adc0ac8ea284f30bac2094159a5ce1414a9a8e911d163a946b58e9d05d21fa43fe8e9306823a843508279096a06bc13d8ea711f605640bf958f209e0a6c1ae88b711b24ac453b8a7b13b228cc52594b90e1e25241f48715110a091c9d7875686bb09ec827891b0ffa06bcac7829b096a14142a9837f2a6216e42d9941706420d8c1ae83d1275e212c26e8723002e13e21aec5052bb613d439693e282b31d7c17480372a6a14142a98b8927562e144cb86e7116e2a1c4c18a072aaa137438794b90b72005c38a83e909f211840ac85d286834b9c7458e9d1d4a54d42a986c7068212d40d7827b0c4228d4a4182271d4e05fc0a686b70b890d0674882e91ad63a2c74b835d03920d0213ccea50ebe3a4417480371d2e07240ca8ea704f22e121b2d4f1102e193c11141238eca048a1acc6fb01f64bf44a693f2868f028474f41c785aa071a199d25f29c50426094864b0b8e0422153c54313360a9c37b870716364bf451f8ab325050a9e4cd81ad0dee1c1c97e82a6856f154c17888eb035e13aa0adc1af05da2edc25a92d32b02056a14fc90712e90a560eb8bd484571b1c022855305de0cdc3888347014e523c94a8359052a0a7c1138aaf045509e645b882104f10a9e2a985bb133653fc330427b8da6208413d427da0721fb481d427989821b4c4ba89790e020adc3bf426f8e0207ac470846284832bfc9df875484471c0ca78850516ea199c58a948e83c300145a0417d82fa183416c81e083cf25342e9862702d9019e033831881972f3499c8bc880cf02b403380ca83c700dc0c3822283a713fc2174183806a3dca069c1870c1a034a065c5410afa032c09081d30596133c2ad905f03061acc2c3869b25ca02847468ea31d4218341388e93116e51bc53b92b0830715f482f855b099e04842a080a11d1a3a8c30681870306525425a8e9305b61d84a37895d131e29344df835717122ec41f48e8b006e22dc6f68e9083a7032c2be805f0596417c05081d30d661a6c21492e483a715f409080a11d46417c2ad84cf0a82202c0e98ea1070e15e44b18e8b25ca1fc445f81e3292a09047498e9104223a720f1c1830a4a080a0e9c57d02420284751835f20be156c26785410c0e060ca4a8e9305b61d84a37946b155a263c52d898312d23a2c2ee8e9d1d224a4411784388307099c526946f1d25032e2be80cb0926060c29d80a11d1a3a8c39384cf157e28dc3f480a10a82068474e41838a8215f429d80a11d1a18340c3838d1d263a440f382d3006e5142065c57d00be417c0c1857d070e124c0508e8b006a032c75187e90ebe044ca4a84b50c423a4c36682db03a5032e1c380a11d16065c1af857d03c6265c4c98983134e15543ba83871d1600d40eb862508d2205c13e8e9301963a4474b8ef329720de41f48173003602e431691a483c70e1c74589691d260b5c16994951d221c4406441838afa2e6c249853b01423a840f18e9c82470c3456d4067815a019a069c76505ae0fac2918e4e80cf019c02f805d0925019e315857d00be034c204905f06be028425a8d691aca019c153815f1d463a443af87e905d2060c746838702463a2c0e9c1fd25c9019e2be805f014235946b480d320be12d4204862b00ce3a341538ea30306057c74841838fd21d7c0c380b10a8200dc1748b85011e22fc46288bb131e4b940c18abe80cf0284069862b0a0a0a9c751806705b63a4a033c0a11d42019c74593fd1d39019e04286070d3615f482f84b506be157c3d98043018a25f439c81bd03a60a6c033836310424b9447d935b0cf628c453b4067a8ea019a0f7c26f072e1c34a0841c582ba07120c1c4d309a209e2069c5410afa0ccca4a80d301423a34745860d006a044c7518e9d0d5a060a069c57d292a0ccc0508e8b006a044c75180a11d1600d431581ef0afa))) (q (ReplayFast.packedGroup 6 0x12760059214892b002c90c4493801644aa246c00b1e9111ee005905a88d3002c840445b801641f222cc00b1d69115e0058dde88ab002c907444f8016486a21ec00b242d10ee00592228873002c894442f801638b2216c00b208510a600590aa8847002c7ca441f8016433a209c00b2149100e005918c8803002c8c743fb801646221fcc00b1fad0f96005919287c7002c90143e1801641d21efc00b1e6d0f6e005915e87ab002c8fe43d18016458a1dec00b1e8d0ebe0058f4e8757002c77243a980163d121ccc00b22cd0e56005916c8727002c77d4391801643a21c6c00b22810e06005916486ff002c82b437b801645aa1b7c00b1c410db60058e22816f002c05b435f80163df21aec00b20390d2e0058fac868f002c80c434180163f0a199c00b20290cc600590168653002c6d94319801636c2189c00b200d0b660058e9a85ab002c80d42cb8016407a153c00b1fd10a1e15184c11042411c1b19475029509f636386190346563c0eb95d882030bf4417810081f315b435180f884af15d430c853c842f3ffc15541f3906e07ca108c0850c3e1e544574209890e100c83341f98ebe1f9c33e809515b5078e005807b220101061c2804103620fea0c0c761283503c60d280f081f3184c10840b38b62066202cc6c71769002e2be800b00b202ca06cc09f2209035e25a95d3035604f40ed80d715cd0166005805917961c6c005849900b1035e01084a48163144c157880b274e154caba8707007e136c37b9251093216449358081003e01544238c4f07460f9c1ef87590fb2085a02cc57d00b2035a050c81b27cd016605883ab01b2002c2be80f9016201642a9803f0142373c421812f8a26136c07a808281b3036405883aa81b3002c02c884300b2002c12a800b016201642a9803f0a8a02847c390031f9a00d4289957501b2136a075c07b018d02c60059419016215f406bc00b016701ec8d540b180160164928800b00b2210c059800b01ae138c02c81d301d61fa42c38585014602c4050812f04fa3f2c7c283790a261b4c66540f7817a060407b80da83a7502c1c885b92aad03ae059800b01ae138c02c8553007e018428982af2aea1bdc2c884db0792020402b872b016204bc075858309c6255419182fb13f210fc63d8c9b18ae325c28d8719193e178c42a92fa81d7028400585530a261644aba86e70afa03e40758fbf06da3f2c7b98195275503ae01b84e3016204bc05085450016015c15795cd05f627e40758bf90d060d6c17f84892a420eec04789971636260c95c8b6f1fbd02ce00580591086002c2be80f901ae138c02c80b30fca03fe2a9803f0a260abc2c8926b09b602049d3801f00ae1e4c0f68145083e146a059c0ff0016035c02c8553007e144c15784db01021e4c00585532aea1c1c28982af01021bdc2be80f909c602c4050812f028a21f46df80b30d6e374a0d0c0bd05a903fe06b84e300b2002c058812f096a15f407c8553007e144c15795750b22020c26d86e700ae1e4c0a283b506420d6c16380eb8a8a02846e58dbf04ae4ae206bc0ff01d6035c1a54113823a4a12075c0d7001615f407c80590aa600fc42185132aea494426d86e70b5e02c409780830f2603ac734916120ee05142a2842c81d7002c01f85530a26136c42180830f2616bcaba86e724a215f407c85430dda05140508fc11ef60d247fb40d780160a1c02c407f8e164d0a02cc0d7022603ac02c80d700160284805871b00fe060ea0c902c80ff002c2be807f034208e47fe800b0afa01fc17587e90a264c3481083c91f0213fc0fc8379206220846664113814240ba075c00b01d6035c08980a10afa01fc0c181a18b523f1a0c1cfdb00161514267857d00fe03e46e1803f0b22144c986831f0042011c7c0873902fe53e47cc411380b21bac06bc00b2832035a07fd419001503ae02c871a81af035c07580a1207103ae06b800b0afa0164058812f00fe150407580a12006066c2d4851301064c348138fcd023a3e1c089935881d7002c2be80f901424044267855b1b9e00fc2c885a90a264c3418f8021008e3f347c387391fc22c9c7cf40d780b202c4097800b0afa01fc2a080d7014203fc05185a90a26020c98690251f9604747c280eb022716c42cf40ff8afa002c02c80b1025e01fc06b80a10a82403c26780f91b9600fc2c885a90a264c3418f8021008e3f2c2f78f850e723f7ca7c8f9c81af028402c80b1025e002c2be807f01ae03fc3f4855f0646002c2d48513261a4cb40d08113006e060a0d0c24503a63de207fcff71192044c175819b000e00d496282091ef629dc8068387157e3e4a06bc0a100b202c4097800b0afa01fc06b84cf001615f407c803f0b2216a4289930d004203fc0058fc51b7e078c18f87391f2d03fe26787e90abe150427f86ad034203fc51c93350cd20a9c7b9836d05b610ba153c541006e0ba4153808e81af36bc005857d01f200fc2c885a90a264c3418f900900423dec39c913f12d23e4c4ca89e101ad0166165800b00b215f42c8807e8597002c02c859123550afe02180ed09b50a9e31892c48117022cae480ac80a3201c028426f88a20be2005c57d0e3e002a121c79b191d05f6518817c842f202c4c8419d833a085a08dc2f104de238440d811b072d08463af93fb18d105f630391a1060d009e40b8b3711be009a0acc3eb05b2) (q (ReplayFast.packedGroup 6 0x1ce4186822f099e443421641d588b615241b28389132d011e191805f0ab600041ca804703aa0f521eed27d07690f5613992da83ab506413983c9055e1524289803f1572573421784b307f60a64174873912d2075421443c98b6215241b28993134e05bc08e929a808f00042ad832300be0e5419d9419008d068608e8082808f0abc286849d0a26164401f8ab92b9a011c14c83d5099e0f2439c84010342324a1e4c49d055e141c0e494bb09290e561c0930328320abc2a4836d0972144c01f8ab9063e57341ed83950e72150420981d506ad0e5625c82af0a0e072456983950fca0beca4343b58c8e146432043899306501c23d43658aba4d64283427385a609cca03433b81360ef20b7c55d07ba141a000c0012bbe05ba13dc8230a9e00ec54a82af0a2a163c02b83e70101008604d802082df00040b7824b818e081603d92b282df266c191805f24a2528497386f70e0e026c2a985bb0756145c25d83df035a1f74ae092fd0a96133c32d848d039a03e436983ae8043027c76f400180020084317809b02de0004010862d0a1e1ecc04f85cb22e63b7c7928f230da2578c2a582e90c92166c78d8ac7103e171c76380c30346563c47d86a3029a175c6a1416f8002008495940018042000404d816e83c7126c1ce824a82df208c287887b1db605bc2e58eec82df143c411887b06e23bac2b6859b0d9e3bc43f388fb08fe3b72000c02125da0c8c02f802102de4c0c9f7809b075a2df42838195102e15b404883af280e277c4c189bb14ba265c9ac851903c6123400088fb0d460d9433b85c707bd078e0ca827d06ce14fc2a2816682df0c8c02f80212606417c9f0820502de0cec04d81e28497092c15c41e385d2152c2a98517091a078c56386d304f6073445794b711a6523426c433b8aa60ba42a587b3013614ec2468ac70b8e073430f81a32b1e175c1da833b050a078e0f187e7075d0cee283819506f2308c19d8388876b1f9441081e2853b065414e4367817202f4adc81cc853b0de415c85f501c508162a984fd0a0a4f842a582e902de026c1ef848d00a62b1c0fd81cd1442289c512861f266a2a1c52e827903f2141c14283ae83c715b424683af11f611fc048416f84fa0ba42a58357132e260ca0392da81ff0de415c85df01c5008607f81e3004205bc04f904a82df1454368859b102a0c042a782bb255a183c3de823d0e820c3c040879302de027c3078ddb20c2030c834906b028a171c35182e905fa32920b7c09f20a9008607f81e3040a50643de86e70bfa08f42d985af0b1214548b9829d013e1c1c37b9419007e00cc87f91091bfe441c267875f0a960ba49d792fd0416180c0d483fd02de05c40108b2e853b17f404f803500e60d9c8844205840a1454368859b102a0c04324854f05764ab430787b30f7a08f43a0873d061e02043c98101035e05140a6809f018638d4a188e46820345d417e8101013e15f403942058a2a1b442cd881506024ab43de823d0e8202043c98205028a027c70f4205813e030c8a981c900e5078e04f81e281ff1ecc191805f087e04ec07f8bbd2832115c15784a90a9600fc28985530b22136c14c80832b9a2fe43c9814505f611ec283835b04461224a90842c82770abc31840ffa83210fc191805f027612c428980fe82d7260ca03914481ff00fc9e1855316561b9c01b854b007e136c2d782050a0e0c8c02f84d10b664ebc174875f0f66154c59586e7007e0abc93580812b9a164407f801f00aa1f944238b1f074605aa09dd3c7055e04ec25a81af079200fc289855309b6020414e87930c9e051423083b5107a101a1e4c13b035e12d415787b30792021430f86210a2615ecae6817107fa154c59594f70dee1dca1e4c4b5035e1ecc0bf85130aa62cac07f8cdd07921cf444180de8793154c59580ff19ba208439e887f113e139a09dc2af0a0e0b9c0ca83790276144c1e4831705f6305209dc50706f20b9c157851301020f2409d803f0aa6136c17d92010aee31ea21fc43f209232541bf443fa8320abc3d9843f0c6314542a788230b1e02042cd83e70da22f0221fc32300be0abc1b68391097200fc289855309b6020c3c9814505f6141c21f81c9072918be04d809f1d5d18b604f8ef4857300dc15c46118a9609e2307c7e300f517f604f90e28bdf209419345e985d62d022f1c573024110465f28bdf08222f72095c12b024e3a2a2f0c5710ba7143cabe44f78ade13dcaed80172ad5173e4b0848311691736367918a8b972054287957d0b361c0c2e2864f0ccd171628787031521170e40f86cf1a7d16ae689858d1a1d16863618d6e87cf07b41f386748b3f1454986458f904622f22c4c50f0a9e1ef4155959b0d861cb4ad345878a1e0abc41185910102161602b805526c207b22c1c6a3194915f61bc857798fe178463e45618a1e45ca0a6c6d12662053400482268abf1b4463b400b80161df22aec00b0eed029600580a48ab7002c33f454580164652044c00b0111150e005932e8a83002c3a6453f80165502291c00b0d751476005921e8a2f002c6c1450d801639ca283c00b1ff113fe005912e89f3002c73b44eb801636d2273c00b1cf913960058e7889a7002c73744d180163812266c00b1b6d132e00586bc898b002c35f44bb80163d2a25cc00b22d112ce00591908963002c89644a9801641fa252c00b2419) (ReplayFast.packedGroup 6 0x263c04d8091039a0c349254021aa0e0cea006d519149a29440068b3c8027189410f8734801b269c00880dc80030084009800d000209a406c815d06d25064021809b1d5609cc76e415d80020034009802101b2143c2a6815d0ade10d42ca881f0db50576134815d063a4fb434c86070a920ba49fe809b0ebe15b47718eab00a6171c0b490d10086288452d8a770ca613b433b86e7062105763d987bd047a07540ae8a630b5e0b9c2a4875f05d2027c9fe805f00e637fc87f904b083a0f0c1a78a4d1e55057611e830f0f7a1bdc01f850f0646208c79882af0b0e2a5402f859b022e4e9c0ae41d5847a0c3c3de86f7007e143c3d98e0d1c1e027c88388231e620abc2c38a950b36045c0aed3cb16e2015c36d928d121207b42e7836281b3036415581d481b3036489c8e0b1c1244742e381d51046143c2a687b30f7a08f401f8f3113920abc2c386f7061e2a54992859b022e14d49e5808116e2015c36d928d07460afc484872b06c61664a1d815d047509a6876826921e250649ff4269a1de09a41a643658086194c20e956a869b1d7c34c86070a9237dc6fc856d0f66439c0b490d120de296c5268edb013e4a4413387bd047a438c0ae90e5083a161a18ec09b1dd50b9e2a483d684d30aac9ff40218002003400982690042143c2a68571259509a612d85710f7a08f4a0c8f310bfa036404f8549006e16bc02f8dff2212030c3af82e90fce22fc1128b8515a6412c1a7841d00e5075604d8ee881331bd4626403b8aa220641934013813e0034000809903aa017c00982e708322bc401d856f04d223fc04d80c3012601cc287856f162a00dc792875f05d21f9c45f93fd170a270c757846513ce010c20e8652807700ec1b4804301363abc1398f088077181c287809b0a923c6c79282e921a229dc9ad8d390185004e10b87bd047a506495686e70b5e030c01d831d069a0d9400991b486cb181c2a480c311f61a8c2b685c70cee296c0b4926f22fd0d368d991d30ebe152c17487e70f1a29dc5188a3303f10c7601b85af23a2391c8ec85490ebe0ba43f388bf044a2b4c5c2906900e6061c20e90b88077453c8a8914922a6152434c84cf00750b9e04d8ef484d31b5459141d5801a03e62a6850f05750266191805f001a00042a68099008603e4411859f0a1e10d41b48653064e4b4426d86e70b5e075404d8f3f1e86004c79e422197164cda0eac8230a1e166c34b854d064e10d402184db061e4c942cb92d10b3e026c267854d0086143c26d85af0ca61b9c1b485490f6607541108037063a09a417385c711f6221c6a4431d899e16bc2a4856d0fce36447b185c7012605f40518a4d083a119479542e7899e1534021850f09b6194c1b487b304d2171c47d85ab1a920ad438082bf284a119461c42698b5e15242b68f631b1a1d7c45f8ad3294e396c20e8ba084433c0401d8f0283ab014c26785490ada3dac7838f670ebe0ba430385c7078628ac53b8a2114b60c7209bc70d0b7e431a01dc75f007503e6021854d1046167c287843506d20c9c96884db264a0c3c04d87b31e763d6c7ae8f61099e171c2a588fb0fce03e46a48ed1260e246a04cc54d0f660884411850f086a0c9c968859b0b2e14cc09b804704d2026c34b856d01320b9c75e81d51d7d0b9e2d8827305ce4ff41748f1285cf15247b18f6705d21f9c11240998a9215b404c8eb31d7a3aec029875f06a102662a481970b6202649fe863305d23cfa04ccf6301323d9a134c09b0a923ab47808f031df23c1c0cb860704d2434452641d59d760ba447d81d526b508862a681e71046143c19392d10b2e14cc09b809b0ada3bfc7ae8f5b1ec21f9c11041379046171496a813716e9088647d847f1e21079e3d9804683ab181c53b8a7b1462278433b85db04fd004e0099336833b143c38185c502d74b44abe866727aa04de0a780a585e24dd204cc7e7117e342c5c68d26808f085c288823d007e4b440418a9510460abc28d8442807722fc5624013971609fa006c00d018e0034009941927dd004e0068001008e10e49f78391096200ec00993c30fa5004e02984cf05d21d7c2a4856d0026141c8a2830d045e213404c86050c1a06f41e2401383de05ac4cb400d840a0754052804706ca3ca4191805f05ce026c0d584b52772152401b851709760db428282e90026003404894070772260c0de89970442023c09b8465070e06740f3941685cf4ee401b850705ce07bc4cb89951636278404d819b0086152425d85050ebe23243c886e709be16bc1a68645091a14841c3816286cb0c8c02f836506de47a404d83de86df47a41b7809b0a2e547a1b7c4cf01360db62a480370ada12ec1748163070e12340488607061a21320b1c549039a11943068163011d0d9628381ef132e260ca0391e925b507be2a495ce83ab011c00091e90675046e2aa81ee81af19142ec8642814b011c00080d700f6029206bd303070215241b7836d0ada1ecc01d813d03aa12d40d580d7287e574c1cc86970dae06f4303811b09721d7c9db83db099e4fec94841d5827a00ec1c085490ada1ecc283819b071a0c343b280d30826067c40083870c6e16bc1cc94751e56181c5779456808f011c0008439177a0e441399144808f0814000832300be011c1bf92ed08b6152422b856d055e0754a2684a90ebe0ba4289803f1572573418f847b07c2))))) (q (q (q (ReplayFast.packedGroup 6 0x22dc3b0860d2902149c51080c681671264191827707be133c28b857928aa154c3638459016600d40bf836701220d5c566898f13260e4c4bd89a7008a1c2c1519491045a0d14131401383ae0c8c02f801280bb026c8eb805d010e12ec0f9c49900f5017604d805d013e021c8eb81cb80f6346a0adc21700f502ceaa580fc812f00fc9ec81f30afd01768eb80b3010e126404b80870932056c04d86990c0e15ac04384990646017c02e831107be133c13383930122025626786990c0e15ac2a3876128d608bc52d81cb012a0752133c5472a1e0244283946f149a099a0adc09b06224ff422c40b3a3ae021c0598499067502ce043832300be02b424c80b30136021c1ef8517091a1164599899b2b8213f438386f7039a4bf41e08697250502ce04d80cd010e1264405832300be02b42a583df0a2e1234188856700a6171c56381cd0c3e068cac785d7073602cc1c9815b143613b427e871505f6187c0d1958f0646017c25a904f05361d643aa83f70dee4ebc47482b285f7141c17d81951831056e02984cf1442071c04840b3810e0a8c0ad8a1b14424cd430880b286230b6c04840fd8aa60214a5b815f0ede03a2044d27d04cd021e04e808900020cb404e8001011213fc04381110639035e64b8be10bd6327a044d1d70111031e4f080d6811b295458d8e548113417c0638089013a03f2044d05f018e02745de8089010e10e409084b109a2380c289808d10160abc2c8808107220154a5182e906c625a417f92792289022682f80c7013a021c21c849301122ef407ec12109a2380c28983cb01f90226090808927f9021e000809d010e0c44196c09b1ddd0c46000809d010e0c4418ec09f22150c46000809d010e0aa427f4087810e026c04e91d70755021e04e941924a2210c5e5808723ae180c2588bbd07221f4c2a5817f017a133c0298acd2289021e01f85530a26136c2d985af2aea1c1c37b86e710864944a0c8085010e380c26884b1177a0e44a16884b01d2152c1a48507035210820afc0850c3e14f2036c06d02bd0ab62d282ac8583475c09042bf813e4752156d563055a1702145c54f0b9909ee2b9859504f64962005c55300150a1e1f5850684f315342b989c30a060a1a0b2c9c30f9a059209cc6c30c3241e402540878a9e09e411e80852a9e0a2a020c18b0fe64eaa00ec1b1003a0e1417693230b7a021c4d781390081077629687710ede2dc427040fd855e202c0ee408d854215e401f851310161f14207870b01fa55d43ad890b0a5a56c444a808d0d2a2b64a9c42b58086153428786532bde136a154c54f2bba04ea145c2bd047a15342b9880904f20a2c21542878b2a09ee40686da84f3145423841dd83ba4f2a13bc05f00b9002e2dd800a836f15bc2848b1506c9002e2208d748003027c005809d036e00041f78afa84d314549344131902a143c2e985c50e0615bc33385cb0b3620dc36d8961026109960c5957081df144c38587c505521a4c43b80ef2abd09862b89276836f02740db4111855e0c8c02f81111572161a09dc27b027507ce281854d2ad607cc26e4247833623241ee8b88836f026c00083ef00160eac00082470a2649ac0db42478002144c43b423b86c20a8401e823a8223143c021854d09b616dc32986f70e0e208c79882af152a22f4992859b0ae20204ae693a700ae015408885ad0db64f2c0f68909251a256445a848306c5073e46485132aea073c26d423b8a2a208c54a858510ed084610894f2843f563caec400b83d2002a108c5570421081e267845283f300c4a4440d38a92034a0fac4fd056907562b19290833315b423f41658a0613da0b1c627048d057e2f1947882bb0ecc0fa4135aa5e0482089c803024103a62dc8c4e81c30b5c37040d98aa61362064c79f0f2902ce9498506801700041f7800a804309849f28264801708140008045001616a401095890a750086191805f013616a406c862b05461c2c022851709760f7c09a85050a5e14ac3e280b30b6e0084074819f040d02ce28287c50b5e16a4048830d05b6152431582a30e16011422c80c9006a065c4b4815f132e264c4ca850702ca260c4d389e103920734a3380b3075e075c07081078d2e044a06cc09b07be54d41de40c981221164196848c804315b40488465039a0c3416d81c10a0e0bb425a81ab175e527c60988a916c1002e191805f000201143d984e30e160a8c00582ef066e15542c095a0801716a401093e10a9216a4267875f001613f428087c5012216bc16d80c9091a1a649fe8ac508b22324a878506819313f43e285af0b521404048870b05463f943af85490c56014c26780450ada032422c950f070e141c13b81070399032616d830d0ebe152401a896902c6265c4c989950192260c4d389e10a0e0b040cc85fb01c1002e3af85490b52014c2b683510016025e04d848c80171d7c2a4862b0b520a8c3858053008a15b406c92ed2a1e0e1c283800b020e025a06cc75f0a92133c01a809b0b62065c28b809117120c3416d8997131e264c4ca81631306287c4d389e101920b04274850701c217940cc40218b524f842d4815b09c6008406c92ed01360ef42a5875f099e1ecc2468a1b2456289c51281cd150e29740d1861f2b1e07e414383ae82b713f42809527077903662d492ed067616a438580452aba1b1c0ad854b0a0e11ac0ca827905d6) (ReplayFast.packedGroup 6 0x108c2838035032e16c42a480d706820bbc02283370e220fe4010876505ae0034014822d12d20d1c4cb862503ae519206bc50703de50740b740838a0e00d42d8808300ea135c16c8379280a0d02041c60d032e15244d289a9134e494c4ca8a5112be106c4b4405b8662152412584cd06ba0ccc02d834b0d62064406b80830a0e17740d2834107f200dc3b282d3011e265c4c7898329720fa498d83470db22c0c183408381ae0cc402d834b04960d74199808305aa1d7c82f80ed85d6232435880430a920ca42668513055e073c29580ef279602041a0943b03de03b44cb83a52b0d035e198805b06960ccc358824b06ba108c82f80d7026e0b543af83310c1a0d2c0c880430a92144ca878341006e0ba4372808f0b5e265c4c784db2b0e2c6c86885290dce4d6c3c883131732043c16588b706a61cb425b89790f5a1a0436c413781ae0c7412540d78666016c211833106961ac4283808305aa05441fc40838d82016e125805b23d20b6202dc35d01060e1c1a383310c0e0ccc34c85490652133401780d705aa1d7c103831301f6141c0628739200a010c282805b16e2107439184dd0a5214b4628405b8a0a067c0628043240e136caa4813f0a52016a07dc19b0111035e198833301060e1c1a3819f018a092c19484cd2a3e181c34c85490a0e03ec0cd85af0c7e295c4cc950307f1020e125835d066647a41988423030e183402185490652133416c802f026e0b5417b8507096a06aca87832d068216bc17486e5011e1a5c34c86af131e0d1c16590d110420c4c041850501ad0cb602182f70a0e1d7c0c3860d0a92543c1a082e9011e265c4c78b1b139a494c86883130a0a137c37387911e6622dc9e683e908c20dd4a1a83f885ef1d7c0c3860d0a92232417585e9132e263c4ca8b1b21a227843c8831305ee191209bc137063b1334194951e826f155409b84230652133419685b728220c744e78340863b141c198854906390cb628383310a920cdc1a0831d84460fe2188c613040d0bde2d786e71485022604485e885930b2492f82ce857f1524a54422b85ca0ba48a6420585ee000415f8205054608aa17bd1d705ed062604d818885ef0bdc00082fb81360ea217bc499057f0afc0ae42d1813e472215fc2b3057a0902159c00100a50a8e2a695dc853f141c17586190a96048402293bd052e2ac42928761037a10a4555847a84cf152c267856705c5077695781dc8457027c11542418002027404d8ee68457026c78f41cb813e072a112c18f0865087e0c883cc838311dc262415982b207020d0c2e50341074600d84452959073600084a483431fcc112418980020ce20b5c09f2395057604f8087800202748814053813a2c82000c001010e34cc029408780a6021ca0c82668203206436a94cc810f00040298087103a1c0c2e2850f0b9605aa04ad529115d017609b94550b76266c0d682b706b1000602e8001012a4ba2013c22b004d0256a0c805380ba0004029809501363da204ac1010a9a021c28782bb0136014c133810107de014c000805d1e0a0ba47b2850f0a9a021c411887b086a3d7c7a080951e29041e368861f043d0406029805d00024ba206bc82100860b442ba93af09ba137c29585bf16e228ec120872302ba0a6a041c8d5053d014e02e8001020e2e54083808700ba014c7ff80010566014c3de8511010e000402e86e7047a16bc041810702024ab40d0813d01021d141f782171ffe0c3c17b913b0312035c2e38be30bfe32a20d0d08d20da423c172863c8203041c02e8001172a04040298083020e021c7ff8a1900ba000415993fd03990406029823d0f7a21bc04180cd0b8221240a78415020e021c2888fff00ba00fc00081a1255a0c7c4768915074612ac12982f722761f5408041a187de014a083c08700ba011c0294101a4724ff491d408380ba014c00090b101060aa404f906c8107021c02985110da2166c858805d042e3ffc11e830f0f7a0004041810707de074c39e8101013e45520c4c05d00020a8a083c08700a61444368859b0602017400081af19ba027c72640838552014a02cc54b06ad014e02e8087000201ec02c800100ba020c1bd80370a3a0ba4029843d010e01ec0668969131e264c4ca9253134e2784083841f03120f22083c5b1032e152c03d860d017a50248f5863f01ba10ec0de8106831301ec25a93fd089e18840e88697087603fe45f80c68107021c2d4807a80a7021c03d805d0002014c02cd1e908d1014e02e8001010e01ec2a9818907c61474421837b05d2014c2838611132e263c4c989cd143e269c02c84fd0342078a02cc195006a0174043800109d2286c07f844f017202f4adc841e80a7000402e837b019a021c03d84f909ca00fc02984fd17020a6438383a301064b1c0a24053810e06bc03d84b500ba00042a9818907c6014c1f284cf0a96016436f841e80b3133c02c81c72286113a159c09f23b50a8e04f91b684cf0174000809f01363c9a0e6c05d00020afa02ec2c100b90246287812080a3247c028405d8122017404386cb01671534af2409181222fd4048808709324f82048c087040a017404d832304ee021c24c83df0a960c44267856700a602cc1de8091075e22fc35780c708b20e1c0e684650c1a50241338a570726266401b8b40818f065c2d883dd12d10246267854b12c609c404881cd08ca)) (q (ReplayFast.packedGroup 6 0x1b440d18c42822b00047f78fe70b8e3e9c264812707a62fb4a5e8cf4812f00043e18f770c3e3f9c2e388fb123e1ecc0d48bcf11ee121c08a942b18761b440c58fa6808f000404b80471fd9048e0008fec808f04643d980010662011c088411980023a7a04bc001012e3a7a08bc5c729d207ea04bc0bb00021fac06a80af1b823ec4956903107de025c7ff8fc7201640ac2b2826d1fb5040e395873327290356191824a817700040c1409b813614f204fc22128b5026e148809b0d150276420862301360464345409b8c462be2043c8450ee6247203fc7ef092e32f203dca4d14ee4cdc1ce827e80a7401415a40458ebe02ea009cb0f27d22bca000c01300020bec029801301f20112029c24100270004029807b00fe0af459c800100f6014c03f82bd0026167c843405380f6004c000808712ce47a40008053010f1ecc03d809b010e42c4088409b810e167c03d40878026000482e800100260fbc82c8037007e01ec3d987bd0a1608f443786e70a223784191805f045e0b4ca03809d13ba276c828859d15063ffc14c92d1049242141d883a32112094c14181230fca07b203dc15d010e000403d809f0205021e00980010cca03ac04f90650a221ef411e90b10dce471c043860702b61aa48d8830f022e015c04d94192395026e0008205239a152400990651c7a017c8688a77266e035406182450daa12fc26140458002026c1d481890f6a3ce404d80011e1e01141868f5302763d443038549075215b4267884d07de3bf209dc00100263adcaef83a880b70bc440e8901267a05aa022c09b0089004e04d809d00260004773801302ba05bc02d82bd013a004c0668001047604ec875913104e643e20b7c05b057a02740098001226903562a4875f05d649ca05dc7e715b5016e15980138136016c00980bb01aa0664000816f0312154446d8f531eae20145678aa91dfa3d440498f588333035405d8013006a0624000881d11b6270c7a98f3914463c3c26781ff0b963d420b7c0011e5905ae40e84a281ab004c0c482f125aa00040098d851b0e03540c480bb103a043c7a8854913863ce426784a305e2240413a88db1ea61d7429b876924560c841a18ece821f523c48140d58176171400940bb80020ea402dd4190027000402d80bb039603541d4810f262a004c15785a92975004e00084d3027e56dc00085a900260f4209fc32300be1242087c00109a61d7c191805f0fce0724283810f02d607f4adb81af027e193c66e416b85b6100a09fc1c90a0e1f9c0008553108606bc1e88a35156e23ec0cc8402821f072428387e70ebe000408788b7117e56dc2a988432aae1d1c1e886e702fe55c2087c1c90a0e1f9c01f800109a61d7c191805f006a0abc2d48513063e57342a0873902fe2e1206ac05b039902ee02d807f8002081422a405b840a016c0008f570a22043c05d405b8002016c7aa8511027e05aa02dc00101aa027c78f850f00fe016a06ac75f0a9600d400081e70a22035410b809f0206471c8d883c3032e263c5a082c70c0208aa09fc1e7021f000408782bd2465043e191805f0002081474287bd007e1b9c14c810f0da221ec3f2919b275605d4256817e821f00041028217240a3ffc91780352452065c30382672335040e7ff91c881ab00048b982d1257a15cc368859b01aa00040b5860f0a961d7c081809f000246c485a84cf2455040e2a583010fca1b442a78001034622bc45b809f1c7a1ef4373878914fe26643088cdd0489035600080bb813e473203fc001013e3c7c368832480b700047a892d1000201147aa80010ebe3d641f787e703fa0ba477e4045800208147ab401384e6100a006c24b06620d74199805b06be16c4006804500260d2c09380d505aa02ec1a082ed00fe031e16d83f880ff065c4b48993134e000c1ba807e817700d42a485b10d62049c1098409032e13ac18c82e912d2031c4cb89931306269c0c6800301760ddc1fc8f1729720c241858c010d0d0356a0c804480270114006805b06be092c266833106ba0ccc08182d5021e181c30683470846004c06a8340821f00fc08781378b520d02087c54905d225a49e1898f21a20c4a081c24b008a513400640d78b62152430682bf149a02dc92989fb134247ac4af87650ec6280423a83f2808b417c16c800d0662016c1af8197066616c42a4824b099a0d7402282d50ebe035c21180d50682004c1a385692a32524c5288011134e07e206ac2e927fa25a41a3899701aa260c1f494b907f1035e16c835f006a065c03a89a9132a2e241fc404580b60d7c19982d9001a0cc4125804508460bc440b870329f6040c3d482cb07f20d04041c8b70d5e0b4c063404585e212d41af81970b6215243068075134a269c9298a5123d6257c15f8645037a0fa434b86af116e117c11482cb07b20e5c38892e0801b016c1af824b06620d741998507001a0d2c358804505aa232417580c6808b092c02d833306ba1b04006c50706be0cc40cb85b10a920ca4266800d05aa1d7c46482eb0c22072406393fd132e26541658697068e2c6c4f087910c8a1b9c3028045007e144c9b69575063e14a4899404586620d7c28382d505d64ff41a388c90a9216c40cb8611132a2784322860d0846075c3028993134e265c4c182d903f202e400781730043122c1fc400d86be0034094941905b10036198835f0106) (q (ReplayFast.packedGroup 6 0xcc42d88332805700040068341003a031400786e707f200e41af854b2782264c4d3898f24a600d45068983004200f4150838f04c60bb41ba8507005a00ac0428423017a0fac9be843101b500b60008039003a0d7c2a580c52782264c4d3800f0dce00d4006834100420a840738e5e801f000458d800d068202c42a58791001e0b2c45f802390860cc2007c00107f2000400e835f001a0d040588021163e2c6c2a58791018e038c283833100721f944c1803d054207a42668329001e00a41168023046a0384162946708460fa417f94ad03660d8c03c810d2519003e000801d06be00341a080b100422c7c58d854b0f22031c0718331116e00f4150802d04c60154078800e80ab00040068341007a0a8401c81e9099a0ca425784bd273201f414084d52946211c56c810b0a724bac0d9400f80021f944c1800d06820a8402a800f025d01560008507007200741af854b2782264c4d387e5006a260c00683410162008415080db082e2ba4161402d800200341a0801d06be02c40108b1f0fca2c6c2a58791116e031c07180ed00724f044c989a7006a260c01e82a1099a0ca41ba8259005a03c406d8e5f001e00aca33805700aa0bfc9c340f18002039c01c40ed8002141c1af803d054200e41c7825d10e2111ca2592f912e250cc20880e7824e0cca071c0010662247c01c801d06be152c9e08993134e22dc3f28035130600341a080b1004200f415084eb063210241768315096e0bfc1fc94670586003c116823107d2227412e846306ea06a406d80e30846047c092885907da27dc46640c7800200341a080b11636152c3c8801d06be008458f88c90a0e0fe400087e5001a0d04150831505fe00e400e835f0a964f044c989a7006a260ca33800f031a0cca00ec00113062c6c006834101620a842a580c5003a0cc41fc80c70a0e0bb456b87d70dce08b43c8878d28ce22fc3f282ff062a0b2a063c001018a007419883f9000202c401c83330d6205440768422818b0004063401d8002260c0628423141a00341a080b100420a8401c84cd0652039c1d983b107f20074078937f068e141c1f5815d058608940b082ff059606f494686c5121e40fc247868f0aea4f1420240f180020314211800d068202c401082a1007200749bf80f70a0d039e0008983018a108c00683410162008401c80f101ce06c430c8507068e0fe407bc17b07d60572073c00113060314211800d0682039c00e83f881cf000407881b10a0e260c0628423141a2c6c006834100420a842a58039099a13ac18c832907f24a841f5815d16620b141128161068e003c1188233059606fc0e186c502ce185430b80f701ce4e641df838313fe557c41886e7118e1e42073c001001a0d0401e854b0056039c14b40f783ee2dea078c001130603142118a0d001a0d0401082a100720fe43b0801d26fe141c95083eb02ba2cc41128161068e0b2c36281f71855007600082a1099a0ca41168237058a007414340c5800200341a0803d099a0ca4042861f034e2f0c062943b07f20fa40a093990ec20b6c21282c48043000401c84cd0652062c0bc818f03220d7c21185070662187c17680f0801b0004289803705d2152c01c803f001a0cc45998b810aa60d7c19986e709b6049c0c593c10b5e265c4c983491306269c283843701ba108c05c800f03520084a56400d8002144c01b82e90a9600e40c88b41132e265458d898313c203dc28388c92af21ffc1a3852d001a0d7409b82cb032606e42d78525255e561a09bc001176606041fc400d800218ac3d9800c81ef000431580f7001904be574946681ef00041fc800117960c4c20482e9006e00e40c88b41132a27844cb89831636263c289854b09d60c643b0822f28ce0f0ca8882ff068e11cc07b82cb117e13c40dc860b28b61e449d4860910ba1ba450440f7901612dc5d98427121614b459584a10ffd02c6000876107f100e6000813700020d2c01c8001016202dea0c82d4816302c400081f3001902c600082cb065202dc283825506be0724058835c816f000411c84cd065200fc2a9812e807300041a584cd02de02dc16a813f02de47a411c850703a600e205bc001069647a41af881b016d00e6000816f0666154c36991e906be18444c989a70072108c0d194b7208e16bc24f40398c22264c4d38379007202f407b829d0a26332a0b7c0010932003205bc0010696130448f812106ba08e41918061019a05bc31585570da62e3c46f83f90a0e25d44bc88af28660fdc211877f296a132c05b89a314cd05ce000800c82df0004090800c82d7000416c415d937a26ec4c1899503c254420a4c1f508da344a09dc5d7297a174418783a71072094c5fe813b1a4a17dc5f9413b8be617d46064131812e011c3f2859b00021fac3f786cf283240ea04bc001008e1ecc04b87e506e221ec858859b0d9e030c3f381311fe1025e8b980011fde025c0618feb04d24ab42b78fa71fce1a942e385c3022b0c3c11e409780023fac15580011fde1a8c47d85691fce171c08a80971f1e184c33b8a5b02763e9c3688c911fe2152c0b4413b80023fbc2e38a6124a23dda08ac0011fde3f9c2e388fb123e1eccaa6944f1a9250ac36881e524a22e0456c87410101025e000861f1fde1a8c47d891f0f661f0c7bb809700e6065408a891b0e020ecc1d1817317aa05248914115822a) (ReplayFast.packedGroup 6 0x224c09280c305ca1d7c2a5820b066254840d1825127120cfc06f403d8132063428a84cf01d615c40cc85c7007a02dc04080d307de08f401f94191126050428d831f024a030c16f833f194a037c25582fc81a7020409e82ef2b9a03ac2b881990a621564368858d062e0854116816d0b620cc40bf8549057e30e40be8a4c8133063407585710332171c298809918ca162c04095cd062e04f410a8c1105de05b40bf4099831a03ac2b881990b8e14540408c5f0bda17e4631851b18cd003e0868329034e003c0c14093899e158ca494001800217840d3405b87d6065401a8303051a0a4c86140018aaa1994000805b0a6215cc2b7832904d2024c08c86d1034622bca5b810b28264ce418785c728560432049c10b00b614cc699818327fa0b1c3818c4c80b7000402d861f0c52189c29b8d330306046412a80e702164ff4163809880b7000404293f90ed2016c0858d3303064ff408c86d10421016e0bd82cd05ae0c0412c834300b5000600080e704aa0a7412c809301a604642e283ef0e06523c17a8c4c81a7034c160832881a7000412c829d0ad2034a053c10b27fa060a049c81d138609a42b180a70232024c0698328812715544028aa904a6024c08640d381a605ea053c81d04aa039c56780a700ba0ca41298183296a05ea000c2ad00be000418082550232207408782b680030ab40008301049a0ca2000c2ad081207a42b48301053a20744e1810b04d21a6426780011a66060a156c55505820ab41ae82c906c50d763688b9685930b04232835d0a920ca4164817a855b205412a85370aaa0dfc31585c51a660ab21bfc55501ce04644758c7486df0b9499a866916822b240ba94aa86db02bc12043678c0e151c868807a82cb058c34b854d0a1e16520b1c1650d32058c075816306ce0db40b2869906de0dfc956810a86ff059434c833486f70cd4085437781560cb21b7c37501d505961b6836702ca058c0cc836f06eb143c968436f82ca06e41b3816502c606641b680ab255a069a1b6c16506da06cc35881be86db1a6434f823486cf05940d5869901e10d7e001929c82cb15c42bc835e82c7058c34e86af037d058e357857101e1057e267815f053a060c8fb9455034d057e961943d216215641688b530595039633286d10a9e22bca5b81a302ca138c0af8205056612b42288bb702aa23642d989172ac2146c0ff81f50d46171c0728cf082bf1b442a788af296e21ac042857307162b3c0af8b2d13660bdc0b191fe82cb153c1b28573159e057c0b2819286cb578c15a41178ac6045a1b1c0471ebd0d8609081ee86bf18ac0b9435d87de094a05ac0b503c10d662a68aa886a70b9416d81ce86a32c7422e40e981d2154c3b7815e869f000c0b5434d87d609d21a5c00320bd035e1fa85068003000406b412b800204aa1a3c00107750d160009440868300042a1433b8002372219cc0011b950cce0008dc4866300047d0432d80023a8a194c0011d490c86000902c863b000427543198002133218ac001201d0c4e0008ff0861b00047da430180023a5217dc0011fd50bde0008da885df00047c442d980023e1216ac0011f010b460008f82859700047b742c580023dc2161c0011eed0ad600090108567000480142af80023e32153c0011f3d0a860008f8e853b000474642998002108a14bc0011b310a1e0008f9a850300047e9427f80023f6a13ac00107f109ce0008f7a84db00046d6426980023a62133c0012011098e000900a84bf00046d7425d80023ef212cc0011d2d09560008d6a84a70004748424980023f12122c0011ee509060008e8e847700047dc423780023e9a11ac0011f5d08ce0008f9c84630004810422d800240c2115c0011f0d0896000835e844300047bf4213800240d2102c0011fe507fe000903c83f700047f041f780023eda0fac001204d07ce000902e83df00041ae41ed80023fea0f3c0011fed07960008fa883c300047d841d380020d2a0e7c0011fa107360008fa4839700047ea41c380023dd20dfc001204506e60008fee836700047d941b180023f720d5c001068d069e0008ea0834b0004815419f800240ca0ccc001206d064e0008fe6831f00047d5418d8002404a0c4c0012071060e0008e8a830300047f1417b80023a4a0bcc0011fb105be000834082c300047e6415d80023f2a0a8c0011f4505060008fce827f00047e0412f80024092092c0012075047e0008fde821b0004753410b80023a7207bc0011f9103c6000833281df000419840ed800236aa075c0012051039e0008d6681c700046e740e18002371a063c0011b7d03160008da0816f00046e9407d80020c6202bc0010625015600082d4807b00046e8403980020b2a016c0011b9900ae0008da4805300046ce4023800236ea010c001054d00762b487ef04d9000e0758001000602da007c8fb0ad21aac4db400d831e4d62001c0010006265c00683410a9600e41fc82db278203bc1af4003800200341a080210542152c01c801d06be03149e0800f13261b9c4d3802d0046557c1ba80e70005008e000802d001a0d0400e80c5001e1b9c1fc803906be152c9e0899513c2264c4d38035130602c401082a103d200ac014822d058a0fa407884370006108c1ba825f05da141c20b80230c5619140dd947a804700040118340805b000400e80c5001e1b9c1af85af2aae)))) (q (q (ReplayFast.packedGroup 6 0x143c1a740018002094c007c3ef069d00060b580010a66174a000c36900320b0402c832902f6000412087031a66143c40a855116ea4b5445b82f100260dc405080d9001e0a72009c18304b20de4120818b047204640dd85490026088c23c829d04c2069a02dc0af06010166180800106d900ee09f82d3039500ae11a80af05f500960548236804302a40c7401f859a047a004c0f900064acc00f8299070e089413a80090c5605cc078812112c6015401c82db01a5007e001816b001209d400f8225030e00bc315817301e2048403a8055135226545c4401f808600240c3800302d600bc2a4827504d60c64315817301e2048402a876105b62e244cb898f132a2c6c4c1925313c20564a0485070072543c138816f116e077409b40098076007c00480590056009402a83ad0041009601d801f0012153c2f7802506250166004804ba55a000a015c01f001200ac2b892808057012c00f800902d600bc2a994550c36089428386110252264c4d3827d00560a64a4880bd057205ba025c03b01e2007c004854f0bde0bea01dc00904b60352015c225000605ac2d780f104fa04a4ab68298804b00ec004c009003f03e4077400980b2153c06f80590ae253cc02d802b00121b1c1a98025035e050c17c8b511692007c5a5871d16ae195c5a68067041a06d40258b4725fe102c5a1832f00e5019e5a58b5103d219941148ad10be2148c5328a45020a2d3c344806716b1007e0d7857129e6006400f820f043204cc0258ad1051e256c5a18079166a01ac1958300804b00ac1a9805922e615c4a79805b010a006401280090c321b1c5e281e90cca4cc43a1886b0e9201a41378b5115d62d540bf806d068e23bc09988a30096055c0ec81db233203ca036c0cf16922bac0128409089a2d1c1e3885506fa56bc4f8815314d22c5c29181df26f101a602c857129e645cc02d87490c324cc445b802b06a61f9404286c700d200d40bf8b8516022bdc5858761128a0602034c05922e6016c36382270ae253cc3a48619266222dc01587e5010a007c2a5806924c6053411f87d109f651540e182c304e61d8485680ab02be29da034c0c3017e4aac17740679266070202dc6c700b602cc02c405b801201642a786c70576140c2a785710c32026c04e808701fd00ae00480590a9e00ac06f83128057002402c8fff06ed0026004802b00da07ea015c02b15be002414080590ae21b1c26381cf05c2016c14a82af030a060424b86190fde019c0348815172101a600c801f039e15c41078219009653cc4ad8079015605ea033d331160e1e84575402b95be002414080590ae21b1c26381cf05c2060424b802b0c322f142a7853d2b22147c148876b03f61fbc033807f049e168c0f840678ae2153c30c853d00562f1408a80c90485002602c8adf00b60a542b886c7098e153c004806700d2564428f81ff040a0acc2da82a7122e0fac240807680d3002456f86c700d204d4159406980b21b1c2b884c715be016c14a800900ce04d4034406d8d8e04d2034c2d703fe0814153849707d62de45a48481054a112498c94f280cf002402c8adf00b60a542b886c7098e012c0ed806700da01a4159406d822601b2034c1ff040a0a9c24b892507d6083c5bc40678012016456f805b052a15c436384c70c32153cac881ff040a0acc2da82a707d6061403b807f239e23f202dc54f0ae20dac17984850095002656f80590ae21b1c263854f0f660c6c07e851f00b600241b5820903ae012a02dc5710a9e186407e853d15be1b1c263807300d21fbc166830300b6205463c405b81da18642b88bc50f2e1e643cd80d080130a5402c85710d8e131c3d9831b00120cc406183eb030a0c0c02d8067183d002616b829500b215c42a786190d8e131c3d9831b01fa14f400483eb030a01dc03f93310f36305a03fc54f0ae2186410794f3009612043e740778c321b1c02c857100ee32146418947127e321c0648c8880ef01642a785710c3214f43cb832680130b5c2b8854f0c3214f43d986c7098e0a841818497001201fc3cb8c70801315c42a786190a7a1b1c09c80c900121e6c03b80c082730a5c30c86c70ae22f1408ad48f24c103f656f85710d8e131c2a78619010a03f408a82d7028606b415087ef0606125c09c8b6716862d7c97b880f0b422dac225841716b506b616b84c707d604e45a48b7b035a2de410087a129e506b64a3893f16fe4bdc5c1414387fe27cc02541398606125c5ae92eb16bd045603987ef060620545b340fd810a0cc403480c3030a0c0c02d8aed00cf06b4177405984ea0164033805515be141c13a826b0632515411281150532016c07e8020822b155c363808509de52dca47825681fb515456f850701b70fac11280bd05ae000c0b5826b063203c4013812902de52e49f582b880cf09d402c8765000605ac01780390d8e18643f382db0aa6515411281c90a0e06bc32f88b7170a09f41a0405986c207bc02a82db01e215e4001816b005e09ac18c86c70c32515411281290aa603f414c8059068202f44cb89931636269c06d81f90b5e1964033829f0a0e0de40b7410f81560c4a07fc5d502720ecc48b40df90460c9a069c6af01fd02de08681a711f60ca204cc72d0ca500f62b78571022a15bc0c684cf01d615c40cc85310a52026401e869702c608b428880812b9a050c09e82ef1922) (q (ReplayFast.packedGroup 6 0x151c078906f04ee015a034c6a311f650ac68f85e71aad011e02381f280bf0184010c0210b96014e0108001015202ac00281e102462074699819c804300040028021015602a402987b50245014e2a795e306e608da010c001015602a40078005001a00840298237061a08d40c785011046577c2878147058a166c09486cf17e61f9c11d4053804202ac368805318ee064a029c0210da202ac0298c770625014e368854f01561d7c2a5855f03720bec18885c70a020a84a5b830f0a1e34e435c8d0e804302ac05481a503c20c84091823104c6208c2e385010a9a143c96883250b2e08b434b87e7027616aa009c00920bd003e004905f00120014000800f0ac202d4091400f801200149b986c318ed001600280130002003c0d583ef01ed003e004939707de4dba002c00500260034007875f000200bc1748069117e1f9c0fe935b15a62e140548a77030e017c01089d900d652e41f480530012087c98d82c480a703840d5828700a60b42035c1b100120732034c005002600040548067035606640d983750371019e00481d304b608ea02dc16f01ee096c0a0405981ee00240a840219cb600240f24013800202ac0068607001e1d7c2a48001005e18ac0b9801300660bec34c820701f6064c03983ef04ba0ba49fe82c30cba06dc00dc5af0dca0a82009c62b02e6006c010862b02e615242878059002603aa010c7e701d6143c009d2d10025006e31581730c0e1d7c2a4820700421f9c00d40218a9218ac0b9802100b323ec45f891f0a9a19943af850f104601ec065830680431d7c3038549040e18ac0b9801b8a1e1ed40c692d1004100660f3827303920632009c0a90469003e3158173001e205400986650a920004006850f1a6617142d7801909c6133c187801b0442016434b8163299d01660cb86070a9218fc027ca4d167a05e200dc04d0c0e1a642e3850120de344c3db8116803334cc381850f102a006447f957d04e60ac49ef401991fe099a009c00f0002004c05481b303562054315850f0e0634cc2e2814f015606e419e92d10cce02949ef4013801e000400485e126dd003e0028313001a0004007819f0c0e0154411812f0a1e270c18a80a905120c349688124801f000400480a906190036000800d001e07cc00985cb03dd004e00781f303de004caef822a80270024109800103ea07bc002800f03e608141b2864b14522634510933503121b4401680cd0fee184414182b3096a2edc0d783b7044e4b4c0a583a315c60394ac5400f83ea001410280010a92003c0c480a903ee00241098013056a41bc3b081fa80271ed40f7400f83ea00141028001001e0acc0cd800d03de20742a88549005e002410989c30c0e1a6415a84cf0ac6192c2538a20801f001410282f103de20740fa80e3005a547c38183ef29f607ec11587a902c2020c0ff400d815207da002c0ab000305ec000832d001a0c041728013034e1d840278259000a0464007810d011a11f2007c001001e0904196800d060205ac36a80190fd602cc19440198002001408c800f0482013c12c832d001a0c041728013034e006c00c8328800b013c12c8001065a1d84006830102d601640c18611132e2c6c02d810d0d9e0004196800d06020b942a5816b000a143c0598a9107e20ca202dc7f30405013e000832d0ec2003418082e50a9605ac002800f0482013c08687f300ce04642a786d1296e467445b878f14fe26641ab805a80cf0004196800d0602013c08687f30ec20b940fe805a809f003c120800513120464000832d0ec2013c02dc18300b305ac0028b68809f0004196800d06020b942a58013034e25a44c783c304d20004196800d06020b9400981a702d6001432e80a6803723243af854915a61e3c02c8a76800b0d3c002854b009d001600d8001000a016c8ae8f6880b7001400d875f065100162878013034e0014027c0010659001600d8329009e0b9400285bb0a9e016c267800f04821b440858183006a082c14e861f03460dbc52d859b020e207c0de867d0219016e134834f001e09042819597000901662a3800721ad001600d836302d60014232819b00b20954073805304b1016602c8362800b006c1b1854902d6013c2d78013000200147b18f551e56295c4cc82cf07de3c0a002c04f05ca006c1b185490b5e0014047899513c2016c795810a80b7004c0d3400580b6006c1b185490026001400381a70ebe013c2d786070ad227f4a498983081a3c3a02dc01b065101660cb8182809f0034180401ba3ae0d3a00cc359069d004e0048241001f016c006c001065a00640d380e704aa0d3c411800d0026003c08c854f10f609041f795df04a6060c174803703162d044cb898f1306494c0bb829d010a187c14581a902f6042c0a3822f0256544456583e9009e05c42b980e90036136a027c241034e0434355854b065202dc3af85690fce013c30f81a9188a1c04aa68bce809f0a740e28613009d003e007824103220d3c00c81a70a9a0fbc12982e9006e2d044ca89e116ca16bc26d8043014d003e1a788230032069c2a6850f086a0f3c968826906520d9c086400d8032069c1a78259001e094c01b800d0232181c0cd8165011100361a78823001a0904287887a801b0d3c2a7800f04a60964175854b001a265c4c989cd134e143caef818303c604ac0854019869e15c42a692cb0027) (ReplayFast.packedGroup 6 0x67c0c583ef05521d7c07b801102620b7458f401980061444030800d002e002c315801903660fbc1548151046e04c42e1823b003a073200cc0030a2218ac009c2a90025003600b800b000600340fb822b01c600b410982ab047a1ef415a85af0b6616e437381f50ac6171c09386a514c20a9c0c58035283206241f782a90dee4ebc2a58161040a0b3c1a489930566269c0d4942f06a1005e0018023002e003410b82b4802f008c00186d10016005c11c80212bc608f43de851110f6506412f826d04ce0c3c39e8315103e2fbc07a8018802f008c001801707de04fa00bc02700061b440f4800b0a9e056c2b785030002164c4f383ef24d2005c124824500b2050409486a311f62a3c9518c0a802f140c2b784f509e6005c04c40238006143c01c8003008a008400183ef018e008c11087bd007e4b0c43d831f28324ab40978741074600f404092e1039205140f640458072138c00186d10016011419980e105a20fbc00a823d0f7a00fc961887b28320c7c956830f0e7a1d040cf83a3007a2fbc97081c9028a396a022c003004200e427180270006002c11e830f0b96000c368864910f64b0c31580110f7a171c02283050f7a0fbc69c874105fa160c01e40458da206bc237814d0e8250c401e403989c6000c368800b001a08ac071802d047a1ef428881f50b5e0c3c373887b283206241f7873d0a9605845f783490f260514159402780060aa400ac0210005004e057801180c2000c04b820480171584001c0030026000c95980f100220d2c03580ef04d60c64001802704ea05bc0228225069e04a400581ef0356012401c88fb002a00441a5806b01de0b4c02684b5035e0bc4475846703d61e4c5f3404d82de06ac02480390d460114112834f025200542d7834b001607bc03580ef0a0e04b40ca8379093652d44d582991306068c1d08bd7184a0fa410a8bd48093011400a806b01de00442ab834b001607bc135831911be1b4c4578299049609d406d85b30236141a022c01500d616ec077401580d603bc008834b04d60c64125801500ba089200ac06b01de00442ab834b001607bc0d5801502de0114ace94b70a0e0a64a5a8274808b014400a816f019a092c03580ef0022155c1a5800b03de06ac369803911f60114178850704ea0de4a5a82990c3e068c330866f267230a2022c00b03de06ac03580ef06961b4c01c88fb00a203c41a781290022155c022804d00910146066801100d603bc1a0819501ad013636981af0436087432a850717ce0dac2084049983a2bac0284045802a05bc1698274802b0cdc008c0032566002c0f780550ebe0d2c1a7802f00d603bc022850705d6012400880390fce23040e48b85044a061400a401180d603bc2a9834b0da652dc14c834f001607bc01781850bd2263c92981ab0c2615a42a5875f16a600441a681668093002c0f7850700d603bc2a9834b069e00bc2d785bb01e208940e481950c2204a401c89930da6269c0fc956d01720a6430f81a30129011603580ef0aa6002c0f780550a961d7c1a5834f035609ac18c804502aa0a1414c80f106221ff402b404580d603bc1a581af096a154c00581ef00aa152c1a781ab04d60c6401c80f1009a187cac7834304ea0b6c0248747116e428c53b8a1f1466192c022805705fe141414d84db03a20d6a024c0f1069e0d2c03580ef2b820894094800b0c3e0d0c48d8275035e563c0f781ab007223ec25a84090646154c0f4807d063a4f6c02493890a360efca3a8be917da301c184830b0b924a62024c06b01de187c1a581af2b1e4f6c078834f2b820894094800b0686246c0d580390d4607bc03280490c9e50c4034850500ad012603580ef0c3e0d2c0d7958f04d60c641a1829b001607bc13a82db2b8208940d588fb096a0d3c3ea82ed02de01c402b8505009201bc0318c5c80cb002c0f7834b00d603bc13a82db035623ec3f3854b069e00bc2b48d5d181e2f4c6ab8cb91a96085417683552a4231540b78c6d00ca02e43388ba8809b03c400581ef035600e447d806b01de0d2c0d780550a961d7c1a7802f0ad20a6402685af0b7608941a080bd025203744d289a916a626545898b41058e07aa026c00b03de03c41a781ab00aa152c3af82990622015c03580ef25ce0132028c67326724612026c00b03de03c41a781ab00aa152c3af82990622015c01c87e700d603bc2a9822506820134a48816e809b1d7c03580ef05d22c7c28294ec80170144112800b02de01aca8380ee802b570414c400b8242015402882250a960d3c01781ab00d603bc045805701e2002c267804d0ac6192c14c8a21002a09d2028c12100aa06ac03580ef04ea1d8416d805100da022c02b80f100e30d3c02684cf00d603bc32580a91442074c0d181c680a3014401c81ab00d603bc1a7816f0aa6022ca93949100ae03c427e85af0d460422036c12100aa152c03580ef04d60a641ab898f23ee02b402b4051824201440d5806b01de0d7c0e9808b00ae01b40b780f102420154174834f009a00bc03580ef0c9614045108a29266a276c4c68b4102ea411c08e807105064ddc17f8f1704e901b603580ef024201541af81d30aa6201c36984c111ba152c1358319069e02c44a98add29224bf407885b30622212c14c88d3034635b2035c34f26de000c95982750006001409080550ec20c8c00481ab069e))) (q (ReplayFast.packedGroup 5 0xc2a685110f7a0af4ad986e7024608b413f80410175004e00180070012004c00b8823102a005200bc007002e000c28a85711075004e0098003002e14540cb80070ae2199400c854d07de096c11e87bd1e6216bc373859700061f94404801d015e027c102401d80b6030c00e81fe8033005c00980070a92000c2b88009047a3cc403385af034208da00bc003000e003e8eb800e8027005c00080070012000c2b8825b047a506479882ef0b5e0b6400982c2802f001c00480a90589001e0058003000e003400c4007801a001a008c353003e0c4a003c00704260014168819700060aac3de86e70a2250640cf875f07de03dc1748b1f0fce1fac0cc81b925a2161a003c005000e0044a0c82d88023005c00380110006001411e800b0f7a21bc2e085a5106e00140cb80030f7a0aac11e830f0b5e00fc288854d0a924ff40818023062a4e7401d40239e56293451885690d32181c26785c7012605f433b875d0f7e351469e8bad124d005e003801100060014288822b03124e740b093fd05a607ea003c6070006001411e8011055616bc2a3800704560ad42678563032e3cac00b8a4c800f151c00886990c0e000c002823d00161ef443785c10b4e1694155800702ea065c0c38273059605a40b68a5b037a0752003c0030ebe15a42a38005047a00442d782ab1e56524c0498a57000e26645c481ca804302ac012401980be011a00bd46f03f5005618680af062500460df800b046200440018015000a0aac13340158006005400582790022099a00ac01104ce004400a80170032000cada83348033000c0008267057a056a00bc003000a085c1334015801608c2009c549015e068416240118026000419a84cf0ac600440098001044200c400582310c0e000c2a6881102f249642a4819705c60244097401380220a8c0014011802216bc26780030a9a002c11881f5044200143038511002604bc2a48197002a18fc5b281630d3a08d408080ea802b152402740138c0e000c2a3819721ae293431f869702c61652008c003001608f40068005046100368eb80028017000c2a7839f0006002c00682ab0041003600a800d002e18ac00180610f7a14443738011031e09cca0c831507de0aa43af813f02620992008c00b000608f418780030f7a1b9c2888061001a005c3158013003208d4a0c83ef055204bc12480110262062c00ec2dd22b5004e0018511002e18ac00982c48033003400187bd0dce08f42d9851100c2005c005854f0c5600742e380190d2e1a9435180c50052506411d93af061a0fbc15488d30c3a1d7c0a882370262197c16e92e2803b000c3de86e70a22018431581b32832) (q (ReplayFast.packedGroup 4 0x4aee80468017003403080530005002600395df00050016004800b000e47a4002400b800600243158005057a0442002c00d0009002600183ef0016000c0078001000e08f40088013061a00543de85af0012067c34c83390676057401b82e70dca028c20e8232801f043c005c0170002005400780ab005e00240dc86990c0e03ec03982f70066001c021800307de2da4329841d0016006a00bc0150006004c3158007047a1ef42d786e7002e22fc3578019005208dc062891922b229ec4f083b5068a107410f4019800608f43de85110a9a001c004813d27b2020418780190372064c1b395dd040900663a287f30e82052200bc0030f7a1b9c00380130a92005c061823b05ca00249ec8199031a181c267856324ca0a8c0ff4017800614442a68013009608dc00b85710d92165200bc0030096005ca22818e802f06cc303891900061ef437385110a9a152431584cf0ac6499413d81f6802b000c2a680130a92001c11a812f05f6002417281bf0c0e0dec9ec8511047a1ef413385af0dce133c2b1863d24ca03aca9b81f4802707a4015800307de000c0f4802100021ef411e85af015e0c4c0e782f7006600443588007269600dc12386e500e61074150400f80420002005c2e5112d001e0018007001e004c0058061008e001c00481e105aa) (ReplayFast.packedGroup 0 0x3000234cc00340018012000c2a680050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39750 : (runProg 6 (evenMask 217) (s39750,get4 s39750 0) p39750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h52 h70 h71 h85 h98 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s39750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2887,(R Z7125 u71 71),(R u1 Z3 1)⟩,⟨(R u8 Z792 8),Z3589,Z7773,(R u8 Z792 8)⟩,⟨(R Z1495 u85 85),Z5029,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2245,Z6314,Z2245,Z2245⟩⟩,⟨⟨(R Z192 u72 72),(R u121 (R u91 Z3040 91) 121),Z7270,(R Z192 u72 72)⟩,⟨Z985,Z3818,Z985,Z985⟩,⟨(R u91 Z1586 91),Z5442,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2414,(R Z6636 u108 108),Z2414,Z2414⟩⟩,⟨⟨(R u27 Z515 27),Z3236,Z7426,(R u27 Z515 27)⟩,⟨Z1151,Z4162,Z1151,Z1151⟩,⟨Z1827,Z5748,Z1827,Z1827⟩,⟨(R u116 Z2578 116),Z6801,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z677,Z3325,(R Z7577 u85 85),Z677⟩,⟨Z1345,Z4502,Z1345,Z1345⟩,⟨(R u8 Z2027 8),Z5999,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2766,(R Z7047 u71 71),Z2766,Z2766⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u116 Z2903 116),(R (R Z7152 u71 71) u108 108),(R u65 Z25 65)⟩,⟨(R Z824 u72 72),Z3644,Z7816,(R Z824 u72 72)⟩,⟨Z1512,Z5111,Z1512,Z1512⟩,⟨(R u101 Z2313 101),Z6370,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨(R u8 (R u6 Z357 6) 8),(R u57 Z3124 57),Z7305,(R u8 (R u6 Z357 6) 8)⟩,⟨Z1027,Z3861,Z1027,Z1027⟩,⟨Z1629,Z5471,Z1629,Z1629⟩,⟨Z2440,(R Z6743 u71 71),Z2440,Z2440⟩⟩,⟨⟨Z567,Z3265,Z7458,Z567⟩,⟨(R (R Z1200 u71 71) u85 85),Z4214,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z1882 37),Z5778,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u116 Z2621 116),Z6823,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z700,Z3392,Z7635,Z700⟩,⟨(R u91 Z1378 91),Z4598,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2086,(R Z6112 u71 71),Z2086,Z2086⟩,⟨Z2794,(R Z7067 u71 71),Z2794,Z2794⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z2940 121),Z7177,(R u65 Z69 65)⟩,⟨Z898,Z3696,Z898,Z898⟩,⟨Z1533,Z5176,Z1533,Z1533⟩,⟨Z2352,Z6470,Z2352,Z2352⟩⟩,⟨⟨(R u1 Z424 1),Z3173,Z7345,(R u1 Z424 1)⟩,⟨(R Z1065 u5 5),Z3903,(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨Z1652,Z5571,Z1652,Z1652⟩,⟨Z2461,Z6764,Z2461,Z2461⟩⟩,⟨⟨Z605,Z3281,(R Z7493 u85 85),Z605⟩,⟨Z1219,Z4306,Z1219,Z1219⟩,⟨(R u37 Z1907 37),Z5820,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u116 Z2686 116),Z6854,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z726,Z3456,Z7664,Z726⟩,⟨(R u27 Z1395 27),Z4686,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2166 u108 108),(R Z6146 u71 71),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨Z2821,(R Z7086 u71 71),Z2821,Z2821⟩⟩⟩,⟨⟨⟨Z141,(R u121 Z2973 121),Z7229,Z141⟩,⟨Z932,Z3757,Z932,Z932⟩,⟨Z1549,Z5381,Z1549,Z1549⟩,⟨Z2380,Z6532,Z2380,Z2380⟩⟩,⟨⟨Z483,Z3199,(R Z7398 u85 85),Z483⟩,⟨(R u6 Z1109 6),Z4110,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5691,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u57 Z2490 57),Z6782,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z639 u5 5),Z3302,Z7536,(R Z639 u5 5)⟩,⟨(R Z1251 u72 72),Z4394,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z1962 37),Z5872,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2710 37),Z6873,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R Z772 u71 71),Z3524,Z7686,(R Z772 u71 71)⟩,⟨(R u91 Z1427 91),Z4956,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2228,(R Z6208 u108 108),Z2228,Z2228⟩,⟨Z2856,(R (R Z7105 u71 71) u85 85),Z2856,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u116 Z2891 116),(R (R Z7138 u71 71) u108 108),(R u1 Z9 1)⟩,⟨Z796,Z3596,(R Z7797 u108 108),Z796⟩,⟨Z1500,Z5039,Z1500,Z1500⟩,⟨(R u37 Z2281 37),Z6326,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨(R u8 (R u6 Z259 6) 8),(R Z3074 u52 52),(R Z7277 u108 108),(R u8 (R u6 Z259 6) 8)⟩,⟨Z1003,Z3825,Z1003,Z1003⟩,⟨(R u91 Z1596 91),Z5452,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2427,Z6666,Z2427,Z2427⟩⟩,⟨⟨(R u27 Z531 27),Z3241,Z7431,(R u27 Z531 27)⟩,⟨Z1161,Z4175,Z1161,Z1161⟩,⟨(R u116 Z1850 116),Z5752,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2582 116),(R Z6806 u85 85),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z681,Z3339,(R Z7597 u85 85),Z681⟩,⟨Z1354,Z4518,Z1354,Z1354⟩,⟨Z2032,Z6006,Z2032,Z2032⟩,⟨Z2774,(R Z7052 u71 71),Z2774,Z2774⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2915 57),(R (R Z7157 u71 71) u108 108),(R u65 Z31 65)⟩,⟨(R Z828 u72 72),Z3651,(R Z7821 u108 108),(R Z828 u72 72)⟩,⟨Z1516,Z5126,Z1516,Z1516⟩,⟨(R u101 Z2322 101),(R Z6406 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R u8 (R u6 Z364 6) 8),(R u121 Z3138 121),(R Z7320 u85 85),(R u8 (R u6 Z364 6) 8)⟩,⟨(R u116 Z1031 116),Z3866,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1634,Z5485,Z1634,Z1634⟩,⟨Z2444,Z6748,Z2444,Z2444⟩⟩,⟨⟨Z580,Z3269,Z7462,Z580⟩,⟨Z1206,Z4230,Z1206,Z1206⟩,⟨(R u101 Z1889 101),Z5785,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u116 Z2630 116),Z6828,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z707,Z3417,Z7640,Z707⟩,⟨(R u91 Z1382 91),Z4622,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2102 121),(R Z6124 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2801,(R Z7071 u71 71),Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u121 Z2944 121),Z7188,(R u1 Z90 1)⟩,⟨Z906,Z3727,Z906,Z906⟩,⟨Z1537,Z5269,Z1537,Z1537⟩,⟨Z2356,Z6482,Z2356,Z2356⟩⟩,⟨⟨(R u65 Z443 65),Z3178,(R Z7370 u108 108),(R u65 Z443 65)⟩,⟨Z1096,Z4050,Z1096,Z1096⟩,⟨Z1656,Z5609,Z1656,Z1656⟩,⟨Z2469,Z6768,Z2469,Z2469⟩⟩,⟨⟨(R Z614 u108 108),Z3285,Z7503,(R Z614 u108 108)⟩,⟨Z1229,Z4322,Z1229,Z1229⟩,⟨(R u37 (R u6 Z1914 6) 37),Z5834,(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨(R u116 Z2690 116),Z6858,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z739,Z3488,(R Z7668 u108 108),Z739⟩,⟨(R u27 Z1399 27),Z4715,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2177,(R Z6158 u71 71),Z2177,Z2177⟩,⟨Z2830,(R Z7090 u71 71),Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(R u121 Z2977 121),Z7233,(R u8 Z152 8)⟩,⟨(R u27 Z941 27),Z3762,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1553,Z5399,Z1553,Z1553⟩,⟨Z2388,Z6592,Z2388,Z2388⟩⟩,⟨⟨Z495,Z3203,Z7403,Z495⟩,⟨(R u6 Z1114 6),Z4123,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1787,Z5710,Z1787,Z1787⟩,⟨Z2548,Z6787,Z2548,Z2548⟩⟩,⟨⟨Z647,Z3306,Z7543,Z647⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4410,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z1972 37),(R Z5959 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2729 101),Z6881,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z777,Z3563,(R Z7705 u108 108),Z777⟩,⟨Z1447,Z4978,Z1447,Z1447⟩,⟨Z2232,Z6248,Z2232,Z2232⟩,⟨Z2862,(R Z7110 u71 71),Z2862,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2895,(R Z7143 u71 71),(R u1 Z16 1)⟩,⟨Z807,Z3614,(R Z7802 u108 108),Z807⟩,⟨Z1504,Z5080,Z1504,Z1504⟩,⟨(R u37 Z2290 37),Z6338,(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨(R u8 Z305 8),(R u116 Z3089 116),Z7295,(R u8 Z305 8)⟩,⟨(R Z1014 u52 52),Z3832,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1606,Z5461,Z1606,Z1606⟩,⟨Z2432,(R Z6734 u71 71),Z2432,Z2432⟩⟩,⟨⟨(R u91 Z548 91),Z3251,(R Z7437 u108 108),(R u91 Z548 91)⟩,⟨Z1173,Z4186,Z1173,Z1173⟩,⟨(R u98 Z1857 98),Z5762,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u98 Z2586 98),(R Z6812 u85 85),(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨(R u6 Z686 6),Z3373,(R Z7609 u85 85),(R u6 Z686 6)⟩,⟨Z1358,Z4538,Z1358,Z1358⟩,⟨Z2054,Z6020,Z2054,Z2054⟩,⟨Z2778,(R Z7057 u71 71),Z2778,Z2778⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z2929 57),(R Z7162 u71 71),(R u1 Z37 1)⟩,⟨(R u1 Z842 1),Z3666,(R Z7826 u108 108),(R u1 Z842 1)⟩,⟨Z1521,Z5141,Z1521,Z1521⟩,⟨Z2339,(R Z6442 u85 85),Z2339,Z2339⟩⟩,⟨⟨(R u8 (R u6 Z368 6) 8),(R u121 Z3149 121),Z7332,(R u8 (R u6 Z368 6) 8)⟩,⟨(R u116 Z1035 116),Z3875,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1642,Z5503,Z1642,Z1642⟩,⟨Z2448,Z6753,Z2448,Z2448⟩⟩,⟨⟨Z588,Z3273,(R Z7468 u108 108),Z588⟩,⟨Z1210,Z4246,Z1210,Z1210⟩,⟨(R u101 Z1895 101),Z5793,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u116 Z2676 116),Z6834,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z716,Z3434,(R Z7653 u108 108),Z716⟩,⟨(R u91 Z1387 91),Z4658,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2130,(R Z6137 u71 71),Z2130,Z2130⟩,⟨Z2805,(R Z7076 u71 71),Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u57 Z2948 57),(R Z7195 u108 108),(R u1 Z100 1)⟩,⟨Z920,Z3745,Z920,Z920⟩,⟨Z1541,Z5291,Z1541,Z1541⟩,⟨Z2368,Z6492,Z2368,Z2368⟩⟩,⟨⟨Z465,Z3184,Z7376,Z465⟩,⟨Z1100,Z4062,Z1100,Z1100⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5634,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2476,Z6773,Z2476,Z2476⟩⟩,⟨⟨Z618,Z3294,Z7507,Z618⟩,⟨Z1236,Z4342,Z1236,Z1236⟩,⟨(R u101 Z1934 101),Z5848,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u116 Z2694 116),(R Z6863 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z749,Z3509,Z7673,Z749⟩,⟨(R u27 Z1403 27),Z4726,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2217 u108 108),(R Z6166 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2837,(R (R Z7095 u71 71) u85 85),Z2837,Z2837⟩⟩⟩,⟨⟨⟨Z165,(R u121 Z2981 121),Z7240,Z165⟩,⟨(R u27 Z956 27),Z3780,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u27 Z1560 27),Z5420,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2395,Z6606,Z2395,Z2395⟩⟩,⟨⟨Z504,Z3207,Z7408,Z504⟩,⟨Z1136,Z4138,Z1136,Z1136⟩,⟨Z1808,Z5725,Z1808,Z1808⟩,⟨(R (R Z2565 u34 34) u52 52),Z6792,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨Z669,Z3312,(R Z7549 u108 108),Z669⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4442,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z1986 101),Z5968,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u101 Z2740 101),(R Z7038 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z783,Z3569,Z7710,Z783⟩,⟨Z1468,Z5014,Z1468,Z1468⟩,⟨Z2236,Z6270,Z2236,Z2236⟩,⟨Z2873,(R Z7115 u71 71),Z2873,Z2873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2899,(R Z7147 u71 71),(R u65 Z20 65)⟩,⟨Z815,Z3618,Z7807,Z815⟩,⟨Z1508,Z5094,Z1508,Z1508⟩,⟨(R u101 Z2304 101),Z6348,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R Z326 u5 5),Z3105,(R Z7300 u108 108),(R Z326 u5 5)⟩,⟨Z1021,Z3854,Z1021,Z1021⟩,⟨Z1622,Z5466,Z1622,Z1622⟩,⟨Z2436,(R Z6739 u71 71),Z2436,Z2436⟩⟩,⟨⟨(R u91 Z557 91),Z3260,Z7442,(R u91 Z557 91)⟩,⟨(R Z1196 u85 85),Z4198,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1875 37),Z5770,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2613,Z6818,Z2613,Z2613⟩⟩,⟨⟨Z690,Z3380,(R (R Z7615 u85 85) u108 108),Z690⟩,⟨(R u27 Z1371 27),Z4550,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2061 u72 72),(R Z6106 u71 71),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2786,(R Z7062 u71 71),Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z2933 121),(R Z7170 u71 71),(R u1 Z43 1)⟩,⟨Z883,Z3690,Z7842,Z883⟩,⟨Z1529,Z5168,Z1529,Z1529⟩,⟨Z2345,Z6464,Z2345,Z2345⟩⟩,⟨⟨Z406,Z3161,Z7338,Z406⟩,⟨Z1051,Z3881,Z1051,Z1051⟩,⟨Z1648,Z5507,Z1648,Z1648⟩,⟨Z2454,Z6758,Z2454,Z2454⟩⟩,⟨⟨Z593,Z3277,Z7474,Z593⟩,⟨(R u8 Z1215 8),Z4274,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z1902 101),Z5811,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u116 Z2681 116),(R Z6849 u108 108),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R Z722 u70 70),Z3445,Z7659,(R Z722 u70 70)⟩,⟨(R u91 Z1391 91),Z4671,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u98 Z2160 98),(R (R Z6141 u71 71) u108 108),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨Z2811,(R Z7081 u71 71),Z2811,Z2811⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u57 Z2952 57),(R Z7208 u108 108),(R u65 Z118 65)⟩,⟨Z927,Z3750,Z927,Z927⟩,⟨Z1545,Z5365,Z1545,Z1545⟩,⟨Z2376,Z6504,Z2376,Z2376⟩⟩,⟨⟨Z478,Z3194,Z7383,Z478⟩,⟨Z1104,Z4082,Z1104,Z1104⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5649,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R Z2483 u108 108),Z6778,(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨Z630,Z3298,Z7514,Z630⟩,⟨Z1245,Z4366,Z1245,Z1245⟩,⟨Z1958,Z5852,Z1958,Z1958⟩,⟨(R u116 Z2698 116),(R Z6868 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z757,Z3517,Z7679,Z757⟩,⟨(R u91 Z1423 91),Z4914,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2224,Z6186,Z2224,Z2224⟩,⟨Z2851,(R (R (R Z7100 u71 71) u85 85) u108 108),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R u57 (R u27 Z3014 27) 57),Z7263,(R Z188 u72 72)⟩,⟨(R u91 Z971 91),Z3811,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1571 27),Z5427,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2404,Z6624,Z2404,Z2404⟩⟩,⟨⟨Z509,Z3211,(R (R Z7416 u85 85) u108 108),Z509⟩,⟨(R (R Z1145 u70 70) u85 85),Z4147,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R Z1815 u97 97),Z5735,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u116 Z2571 116),Z6797,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u6 Z673 6),Z3316,(R (R Z7571 u85 85) u108 108),(R u6 Z673 6)⟩,⟨Z1324,Z4470,Z1324,Z1324⟩,⟨(R u101 Z1998 101),Z5982,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2755,(R Z7042 u71 71),Z2755,Z2755⟩⟩,⟨⟨Z787,Z3575,(R Z7716 u108 108),Z787⟩,⟨Z1476,Z5021,Z1476,Z1476⟩,⟨Z2240,Z6296,Z2240,Z2240⟩,⟨Z2883,(R Z7120 u71 71),Z2883,Z2883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2888,(R Z7126 u71 71),(R u1 Z5 1)⟩,⟨Z793,Z3591,Z7774,Z793⟩,⟨Z1496,Z5032,Z1496,Z1496⟩,⟨Z2246,Z6318,Z2246,Z2246⟩⟩,⟨⟨(R Z193 u72 72),(R u121 (R u91 Z3041 91) 121),(R Z7272 u108 108),(R Z193 u72 72)⟩,⟨Z989,Z3820,Z989,Z989⟩,⟨(R u91 Z1590 91),Z5443,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2415,(R Z6646 u108 108),Z2415,Z2415⟩⟩,⟨⟨(R u27 Z518 27),Z3237,(R Z7427 u108 108),(R u27 Z518 27)⟩,⟨Z1152,Z4163,Z1152,Z1152⟩,⟨(R u98 Z1845 98),Z5749,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 (R u98 Z2579 98) 116),Z6803,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩⟩,⟨⟨Z678,Z3326,(R Z7580 u85 85),Z678⟩,⟨Z1347,Z4506,Z1347,Z1347⟩,⟨(R u8 Z2029 8),Z6000,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2767,(R Z7048 u71 71),Z2767,Z2767⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u116 Z2904 116),(R (R Z7153 u71 71) u108 108),(R u65 Z26 65)⟩,⟨(R Z825 u72 72),Z3645,Z7817,(R Z825 u72 72)⟩,⟨Z1513,Z5119,Z1513,Z1513⟩,⟨(R u101 Z2316 101),Z6372,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨(R u8 Z358 8),(R u121 Z3132 121),Z7306,(R u8 Z358 8)⟩,⟨(R u116 Z1028 116),Z3862,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1630,Z5472,Z1630,Z1630⟩,⟨Z2441,(R Z6745 u71 71),Z2441,Z2441⟩⟩,⟨⟨Z576,Z3266,Z7459,Z576⟩,⟨Z1201,Z4218,Z1201,Z1201⟩,⟨(R u37 Z1883 37),Z5782,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u116 Z2623 116),Z6824,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z701,Z3395,(R Z7636 u108 108),Z701⟩,⟨(R u91 Z1379 91),Z4610,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2093 121),(R Z6114 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2797,(R Z7068 u71 71),Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R u121 Z2941 121),Z7180,(R u98 (R u65 Z70 65) 98)⟩,⟨Z901,Z3706,Z901,Z901⟩,⟨Z1534,Z5177,Z1534,Z1534⟩,⟨Z2353,Z6471,Z2353,Z2353⟩⟩,⟨⟨(R u65 Z434 65),Z3174,Z7347,(R u65 Z434 65)⟩,⟨(R Z1066 u5 5),Z3915,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨Z1653,Z5583,Z1653,Z1653⟩,⟨Z2463,Z6765,Z2463,Z2463⟩⟩,⟨⟨Z608,Z3282,(R (R Z7494 u85 85) u108 108),Z608⟩,⟨(R u8 Z1220 8),Z4314,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u37 Z1908 37),Z5822,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u116 Z2687 116),Z6855,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z727,Z3460,Z7665,Z727⟩,⟨(R u27 Z1396 27),Z4690,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2170,(R Z6148 u71 71),Z2170,Z2170⟩,⟨Z2824,(R Z7087 u71 71),Z2824,Z2824⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R u121 Z2974 121),Z7230,(R u8 Z146 8)⟩,⟨Z933,Z3758,Z933,Z933⟩,⟨Z1550,Z5382,Z1550,Z1550⟩,⟨Z2381,Z6570,Z2381,Z2381⟩⟩,⟨⟨Z484,Z3200,Z7399,Z484⟩,⟨Z1110,Z4114,Z1110,Z1110⟩,⟨Z1765,Z5692,Z1765,Z1765⟩,⟨(R u121 Z2516 121),Z6784,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z640 u5 5),Z3303,(R Z7539 u108 108),(R Z640 u5 5)⟩,⟨(R Z1252 u72 72),Z4398,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z1969 37),Z5907,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2714 37),Z6875,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z774 u71 71),Z3525,Z7687,(R Z774 u71 71)⟩,⟨(R u91 Z1428 91),Z4958,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2229,Z6234,Z2229,Z2229⟩,⟨Z2857,(R (R Z7106 u71 71) u85 85),Z2857,Z2857⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u116 Z2892 116),(R Z7139 u71 71),(R u1 Z10 1)⟩,⟨(R u8 Z797 8),Z3602,(R Z7798 u108 108),(R u8 Z797 8)⟩,⟨Z1501,Z5041,Z1501,Z1501⟩,⟨(R u37 Z2284 37),Z6328,(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨(R u8 (R u6 Z261 6) 8),Z3075,Z7280,(R u8 (R u6 Z261 6) 8)⟩,⟨Z1010,Z3828,Z1010,Z1010⟩,⟨(R u91 Z1597 91),Z5454,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2429,(R Z6731 u71 71),Z2429,Z2429⟩⟩,⟨⟨(R u91 Z541 91),Z3245,Z7432,(R u91 Z541 91)⟩,⟨Z1163,Z4178,Z1163,Z1163⟩,⟨Z1851,Z5757,Z1851,Z1851⟩,⟨(R u116 (R u98 Z2583 98) 116),(R Z6807 u85 85),(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩⟩,⟨⟨(R u6 Z682 6),Z3341,(R Z7602 u85 85),(R u6 Z682 6)⟩,⟨Z1355,Z4522,Z1355,Z1355⟩,⟨Z2042,Z6010,Z2042,Z2042⟩,⟨Z2775,(R Z7053 u71 71),Z2775,Z2775⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u57 Z2916 57),(R Z7158 u71 71),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z829 u72 72),Z3661,(R Z7822 u108 108),(R Z829 u72 72)⟩,⟨Z1518,Z5131,Z1518,Z1518⟩,⟨Z2329,(R Z6418 u85 85),Z2329,Z2329⟩⟩,⟨⟨(R u8 (R u6 Z365 6) 8),(R u121 Z3142 121),(R Z7324 u85 85),(R u8 (R u6 Z365 6) 8)⟩,⟨Z1032,Z3868,Z1032,Z1032⟩,⟨Z1635,Z5490,Z1635,Z1635⟩,⟨Z2445,Z6749,Z2445,Z2445⟩⟩,⟨⟨Z583,Z3270,Z7463,Z583⟩,⟨(R u8 Z1207 8),Z4238,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1891 101),Z5787,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2646,Z6831,Z2646,Z2646⟩⟩,⟨⟨Z709,Z3418,Z7641,Z709⟩,⟨(R u91 Z1383 91),Z4626,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2106 121),(R Z6126 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2802,(R Z7073 u71 71),Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u121 Z2945 121),Z7190,(R u1 Z91 1)⟩,⟨Z908,Z3729,Z908,Z908⟩,⟨Z1538,Z5276,Z1538,Z1538⟩,⟨Z2358,Z6486,Z2358,Z2358⟩⟩,⟨⟨(R u65 Z450 65),Z3180,Z7371,(R u65 Z450 65)⟩,⟨Z1097,Z4051,Z1097,Z1097⟩,⟨Z1657,Z5610,Z1657,Z1657⟩,⟨Z2470,Z6770,Z2470,Z2470⟩⟩,⟨⟨(R Z615 u108 108),Z3291,Z7504,(R Z615 u108 108)⟩,⟨Z1231,Z4326,Z1231,Z1231⟩,⟨(R u37 (R u6 Z1915 6) 37),Z5836,(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨(R u116 Z2691 116),Z6860,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z744,Z3491,(R Z7670 u108 108),Z744⟩,⟨(R u27 Z1400 27),Z4718,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2193,(R Z6160 u71 71),Z2193,Z2193⟩,⟨Z2832,(R Z7092 u71 71),Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R u121 Z2978 121),Z7235,(R u8 Z158 8)⟩,⟨(R u27 Z945 27),Z3763,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1554 27),Z5402,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2389,Z6594,Z2389,Z2389⟩⟩,⟨⟨Z497,Z3204,(R Z7404 u108 108),Z497⟩,⟨(R u6 Z1115 6),Z4130,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z1788,Z5713,Z1788,Z1788⟩,⟨(R (R Z2562 u34 34) u52 52),Z6788,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩⟩,⟨⟨Z665,Z3307,Z7544,Z665⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4414,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z1973 37),(R Z5960 u71 71),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2732 101),Z6882,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u8 Z779 8),Z3564,Z7706,(R u8 Z779 8)⟩,⟨Z1455,Z4984,Z1455,Z1455⟩,⟨Z2233,Z6262,Z2233,Z2233⟩,⟨Z2863,(R (R Z7111 u71 71) u108 108),Z2863,Z2863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u116 Z2896 116),(R Z7144 u71 71),(R u1 Z17 1)⟩,⟨Z809,Z3615,Z7803,Z809⟩,⟨Z1505,Z5088,Z1505,Z1505⟩,⟨(R u37 Z2291 37),Z6339,(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨(R u8 Z306 8),(R u116 Z3093 116),Z7296,(R u8 Z306 8)⟩,⟨(R Z1015 u52 52),Z3833,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1615,Z5462,Z1615,Z1615⟩,⟨Z2433,(R (R Z6735 u71 71) u85 85),Z2433,Z2433⟩⟩,⟨⟨(R u91 Z550 91),Z3257,Z7438,(R u91 Z550 91)⟩,⟨Z1181,Z4187,Z1181,Z1181⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5764,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u98 Z2587 98),(R Z6815 u85 85),(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z687,Z3375,(R Z7610 u85 85),Z687⟩,⟨(R u27 Z1363 27),Z4539,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2058,Z6022,Z2058,Z2058⟩,⟨Z2779,(R Z7059 u71 71),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z2930 121),(R Z7164 u71 71),(R u1 Z38 1)⟩,⟨(R u1 Z849 1),Z3668,(R Z7830 u108 108),(R u1 Z849 1)⟩,⟨Z1524,Z5155,Z1524,Z1524⟩,⟨Z2341,Z6458,Z2341,Z2341⟩⟩,⟨⟨(R u8 (R u6 Z369 6) 8),(R u121 Z3150 121),Z7335,(R u8 (R u6 Z369 6) 8)⟩,⟨Z1036,Z3876,Z1036,Z1036⟩,⟨Z1644,Z5504,Z1644,Z1644⟩,⟨Z2449,Z6755,Z2449,Z2449⟩⟩,⟨⟨Z590,Z3274,(R Z7469 u108 108),Z590⟩,⟨(R u8 Z1211 8),Z4250,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1896 101),Z5795,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u116 Z2677 116),Z6836,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z718 u70 70),Z3437,Z7654,(R Z718 u70 70)⟩,⟨(R u91 Z1388 91),Z4662,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u98 Z2148 98),(R Z6138 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨Z2806,(R Z7077 u71 71),Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u57 Z2949 57),Z7196,(R u1 Z101 1)⟩,⟨Z922,Z3746,Z922,Z922⟩,⟨Z1542,Z5294,Z1542,Z1542⟩,⟨Z2369,Z6501,Z2369,Z2369⟩⟩,⟨⟨Z471,Z3187,(R Z7377 u108 108),Z471⟩,⟨(R u6 Z1101 6),Z4066,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5635,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2477,Z6774,Z2477,Z2477⟩⟩,⟨⟨Z621,Z3295,Z7509,Z621⟩,⟨Z1238,Z4346,Z1238,Z1238⟩,⟨(R u101 (R u98 Z1936 98) 101),Z5849,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u116 Z2695 116),(R Z6864 u108 108),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z751,Z3510,Z7675,Z751⟩,⟨(R u27 Z1404 27),Z4727,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2219 u108 108),(R Z6168 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2840,(R (R Z7096 u71 71) u85 85),Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z175,(R u121 Z2982 121),Z7242,Z175⟩,⟨(R u91 Z964 91),Z3784,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1564 27),Z5421,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2401,Z6608,Z2401,Z2401⟩⟩,⟨⟨Z506,Z3208,(R Z7411 u85 85),Z506⟩,⟨Z1139,Z4139,Z1139,Z1139⟩,⟨(R Z1812 u97 97),Z5729,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R Z2567 u34 34) u52 52),(R Z6793 u85 85),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩⟩,⟨⟨Z670,Z3313,(R Z7551 u108 108),Z670⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4446,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z1987 101),Z5970,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2748 u85 85),(R Z7039 u71 71),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z784,Z3570,Z7711,Z784⟩,⟨Z1469,Z5017,Z1469,Z1469⟩,⟨Z2237,Z6272,Z2237,Z2237⟩,⟨Z2874,(R Z7116 u71 71),Z2874,Z2874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2900,(R Z7149 u71 71),(R u65 Z21 65)⟩,⟨Z816,Z3619,Z7810,Z816⟩,⟨Z1509,Z5098,Z1509,Z1509⟩,⟨(R u101 Z2307 101),(R Z6350 u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R u8 (R u6 Z354 6) 8),(R u57 Z3106 57),Z7301,(R u8 (R u6 Z354 6) 8)⟩,⟨(R u116 Z1022 116),Z3858,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1626,Z5468,Z1626,Z1626⟩,⟨Z2437,(R Z6740 u71 71),Z2437,Z2437⟩⟩,⟨⟨Z560,Z3262,Z7453,Z560⟩,⟨(R (R Z1197 u71 71) u85 85),Z4202,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u37 Z1876 37),Z5771,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R Z2615 u52 52),Z6820,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R u6 Z691 6),Z3382,(R (R Z7616 u85 85) u108 108),(R u6 Z691 6)⟩,⟨(R u27 Z1372 27),Z4566,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2062 u72 72),(R Z6108 u71 71),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2788,(R Z7063 u71 71),Z2788,Z2788⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z2934 121),(R Z7171 u71 71),(R u65 Z63 65)⟩,⟨Z885,Z3691,Z7848,Z885⟩,⟨Z1530,Z5171,Z1530,Z1530⟩,⟨Z2348,(R Z6466 u108 108),Z2348,Z2348⟩⟩,⟨⟨(R u1 Z408 1),Z3166,Z7340,(R u1 Z408 1)⟩,⟨Z1053,Z3882,Z1053,Z1053⟩,⟨Z1649,Z5508,Z1649,Z1649⟩,⟨Z2457,Z6759,Z2457,Z2457⟩⟩,⟨⟨Z596,Z3278,(R Z7489 u85 85),Z596⟩,⟨Z1216,Z4286,Z1216,Z1216⟩,⟨(R u101 Z1903 101),Z5813,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u116 Z2682 116),Z6850,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z723 u70 70),Z3446,(R Z7660 u108 108),(R Z723 u70 70)⟩,⟨(R u91 Z1392 91),Z4674,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u98 Z2161 98),(R (R Z6142 u71 71) u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨Z2813,(R (R Z7082 u71 71) u85 85),Z2813,Z2813⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u57 Z2953 57),(R Z7219 u85 85),(R u65 Z129 65)⟩,⟨Z929,Z3752,Z929,Z929⟩,⟨Z1546,Z5366,Z1546,Z1546⟩,⟨Z2377,Z6516,Z2377,Z2377⟩⟩,⟨⟨Z480,Z3195,Z7385,Z480⟩,⟨(R u6 Z1105 6),Z4090,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5656,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R Z2484 u108 108),Z6779,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨Z631,Z3299,Z7519,Z631⟩,⟨(R Z1248 u72 72),Z4370,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1959 37),Z5869,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u116 Z2699 116),Z6869,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z760,Z3519,Z7680,Z760⟩,⟨(R u91 Z1424 91),Z4929,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2225,Z6188,Z2225,Z2225⟩,⟨Z2853,(R (R Z7101 u71 71) u85 85),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R u57 (R u27 Z3015 27) 57),(R Z7265 u108 108),(R Z189 u72 72)⟩,⟨(R u91 Z973 91),Z3814,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1580 91),Z5433,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2406,Z6626,Z2406,Z2406⟩⟩,⟨⟨Z510,Z3219,(R Z7420 u85 85),Z510⟩,⟨(R (R Z1146 u70 70) u85 85),Z4150,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R Z1817 u97 97),Z5736,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u98 Z2573 98),Z6798,(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨Z674,Z3317,(R Z7572 u85 85),Z674⟩,⟨Z1329,Z4486,Z1329,Z1329⟩,⟨(R Z2009 u71 71),Z5984,(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨Z2757,(R Z7044 u71 71),Z2757,Z2757⟩⟩,⟨⟨(R u8 Z788 8),Z3577,Z7726,(R u8 Z788 8)⟩,⟨Z1477,Z5022,Z1477,Z1477⟩,⟨Z2241,(R Z6298 u85 85),Z2241,Z2241⟩,⟨(R Z2884 u52 52),(R (R Z7121 u71 71) u108 108),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2889,(R Z7127 u71 71),(R u1 Z6 1)⟩,⟨(R u8 Z794 8),Z3593,(R Z7780 u108 108),(R u8 Z794 8)⟩,⟨(R Z1498 u85 85),Z5033,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2276,Z6320,Z2276,Z2276⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3052,(R Z7273 u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z992,Z3823,Z992,Z992⟩,⟨(R u91 Z1591 91),Z5447,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2417,(R Z6648 u108 108),Z2417,Z2417⟩⟩,⟨⟨(R u27 Z522 27),Z3239,Z7428,(R u27 Z522 27)⟩,⟨Z1158,Z4166,Z1158,Z1158⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5750,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 Z2580 116),Z6804,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u6 Z679 6),Z3327,(R Z7585 u85 85),(R u6 Z679 6)⟩,⟨Z1350,Z4510,Z1350,Z1350⟩,⟨(R u8 Z2030 8),(R Z6002 u108 108),(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2768,(R Z7050 u71 71),Z2768,Z2768⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2905,(R (R Z7155 u71 71) u108 108),(R u65 Z28 65)⟩,⟨Z826,Z3647,(R Z7818 u108 108),Z826⟩,⟨Z1514,Z5120,Z1514,Z1514⟩,⟨(R u101 Z2317 101),Z6390,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨(R u8 Z359 8),(R u121 Z3136 121),Z7312,(R u8 Z359 8)⟩,⟨Z1029,Z3863,Z1029,Z1029⟩,⟨Z1631,Z5481,Z1631,Z1631⟩,⟨Z2442,(R Z6746 u71 71),Z2442,Z2442⟩⟩,⟨⟨Z577,Z3267,Z7460,Z577⟩,⟨Z1202,Z4222,Z1202,Z1202⟩,⟨(R u37 Z1885 37),Z5783,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 Z2626 116),Z6826,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z703,Z3412,Z7637,Z703⟩,⟨(R u91 Z1380 91),Z4614,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2096 121),(R (R Z6118 u71 71) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2799,(R (R Z7069 u71 71) u85 85),Z2799,Z2799⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R u121 Z2942 121),(R Z7181 u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨Z903,Z3719,Z903,Z903⟩,⟨Z1535,Z5189,Z1535,Z1535⟩,⟨Z2354,Z6474,Z2354,Z2354⟩⟩,⟨⟨(R u65 Z437 65),Z3175,Z7362,(R u65 Z437 65)⟩,⟨(R Z1067 u5 5),Z3947,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨Z1654,Z5591,Z1654,Z1654⟩,⟨Z2464,(R Z6766 u85 85),Z2464,Z2464⟩⟩,⟨⟨Z612,Z3283,(R Z7498 u85 85),Z612⟩,⟨(R u8 Z1221 8),Z4315,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u37 (R u6 Z1909 6) 37),Z5828,(R u37 (R u6 Z1909 6) 37),(R u37 (R u6 Z1909 6) 37)⟩,⟨(R u116 Z2688 116),(R Z6856 u108 108),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z728,Z3463,Z7666,Z728⟩,⟨(R u27 Z1397 27),Z4710,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2172,(R Z6150 u71 71),Z2172,Z2172⟩,⟨Z2826,(R (R Z7088 u71 71) u108 108),Z2826,Z2826⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),(R u121 Z2975 121),(R Z7231 u108 108),(R u8 Z147 8)⟩,⟨Z934,Z3760,Z934,Z934⟩,⟨Z1551,Z5390,Z1551,Z1551⟩,⟨Z2382,Z6572,Z2382,Z2382⟩⟩,⟨⟨Z485,Z3201,Z7400,Z485⟩,⟨(R u6 Z1111 6),Z4118,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z1773,Z5704,Z1773,Z1773⟩,⟨(R Z2537 u97 97),Z6785,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R Z642 u5 5),Z3304,Z7540,(R Z642 u5 5)⟩,⟨(R Z1253 u72 72),Z4402,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z1970 37),(R Z5957 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 Z2716 37),Z6876,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R Z775 u71 71),Z3536,Z7697,(R Z775 u71 71)⟩,⟨(R u91 Z1429 91),Z4964,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2230,Z6236,Z2230,Z2230⟩,⟨Z2859,(R Z7107 u71 71),Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2893,(R Z7140 u71 71),(R u1 Z11 1)⟩,⟨Z804,Z3603,(R Z7800 u108 108),Z804⟩,⟨Z1502,Z5051,Z1502,Z1502⟩,⟨(R u37 Z2285 37),Z6330,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R u8 (R u6 Z263 6) 8),(R Z3076 u52 52),Z7281,(R u8 (R u6 Z263 6) 8)⟩,⟨(R Z1011 u52 52),Z3829,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u91 Z1598 91),Z5456,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2430,(R Z6732 u71 71),Z2430,Z2430⟩⟩,⟨⟨(R u91 Z544 91),Z3246,Z7433,(R u91 Z544 91)⟩,⟨Z1164,Z4182,Z1164,Z1164⟩,⟨(R u116 Z1854 116),Z5760,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u98 Z2584 98),(R Z6810 u85 85),(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨Z684,Z3359,(R (R Z7605 u85 85) u108 108),Z684⟩,⟨Z1356,Z4526,Z1356,Z1356⟩,⟨Z2045,Z6012,Z2045,Z2045⟩,⟨Z2776,(R (R Z7055 u71 71) u85 85),Z2776,Z2776⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z2923 57),(R Z7160 u71 71),Z35⟩,⟨Z830,Z3663,(R Z7824 u108 108),Z830⟩,⟨Z1519,Z5135,Z1519,Z1519⟩,⟨Z2332,(R Z6420 u85 85),Z2332,Z2332⟩⟩,⟨⟨(R u8 (R u6 Z366 6) 8),(R u121 Z3143 121),(R (R Z7325 u85 85) u108 108),(R u8 (R u6 Z366 6) 8)⟩,⟨(R u116 Z1033 116),Z3873,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1640,Z5491,Z1640,Z1640⟩,⟨Z2446,Z6750,Z2446,Z2446⟩⟩,⟨⟨Z586,Z3271,Z7465,Z586⟩,⟨Z1208,Z4239,Z1208,Z1208⟩,⟨(R u101 Z1892 101),Z5788,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2674 116),(R Z6832 u108 108),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z710,Z3420,Z7642,Z710⟩,⟨(R u91 Z1384 91),Z4630,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2112 u97 97),(R Z6134 u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2803,(R Z7074 u71 71),Z2803,Z2803⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2946,Z7191,(R u1 Z92 1)⟩,⟨Z914,Z3742,Z914,Z914⟩,⟨Z1539,Z5287,Z1539,Z1539⟩,⟨Z2366,Z6488,Z2366,Z2366⟩⟩,⟨⟨Z459,Z3181,Z7374,Z459⟩,⟨(R u6 Z1098 6),Z4054,(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨Z1658,Z5613,Z1658,Z1658⟩,⟨Z2471,Z6771,Z2471,Z2471⟩⟩,⟨⟨(R Z616 u108 108),Z3292,(R Z7505 u108 108),(R Z616 u108 108)⟩,⟨Z1232,Z4334,Z1232,Z1232⟩,⟨(R u101 (R u98 Z1932 98) 101),Z5842,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R u116 Z2692 116),Z6861,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z745,Z3495,(R Z7671 u108 108),Z745⟩,⟨(R u27 Z1401 27),Z4719,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2207,(R Z6162 u71 71),Z2207,Z2207⟩,⟨Z2833,(R Z7093 u71 71),Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u121 Z2979 121),Z7236,(R u8 Z159 8)⟩,⟨(R u27 Z951 27),Z3776,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u27 Z1558 27),Z5416,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2391,(R Z6602 u108 108),Z2391,Z2391⟩⟩,⟨⟨Z498,Z3205,Z7405,Z498⟩,⟨Z1132,Z4134,Z1132,Z1132⟩,⟨Z1791,Z5714,Z1791,Z1791⟩,⟨(R Z2563 u52 52),Z6790,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z666,Z3308,Z7545,Z666⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4418,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z1974 37),Z5962,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2734 101),Z6883,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z780,Z3566,Z7707,Z780⟩,⟨Z1461,Z5011,Z1461,Z1461⟩,⟨Z2234,Z6263,Z2234,Z2234⟩,⟨Z2867,(R Z7112 u71 71),Z2867,Z2867⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u116 Z2897 116),(R (R Z7145 u71 71) u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨Z810,Z3616,Z7805,Z810⟩,⟨Z1506,Z5089,Z1506,Z1506⟩,⟨(R u37 Z2294 37),Z6340,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨(R u8 Z308 8),(R u116 Z3096 116),Z7298,(R u8 Z308 8)⟩,⟨Z1016,Z3837,Z1016,Z1016⟩,⟨Z1620,Z5463,Z1620,Z1620⟩,⟨Z2434,(R Z6736 u71 71),Z2434,Z2434⟩⟩,⟨⟨(R u91 Z554 91),Z3258,Z7439,(R u91 Z554 91)⟩,⟨Z1183,Z4190,Z1183,Z1183⟩,⟨(R u116 Z1863 116),Z5765,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2594,(R Z6816 u85 85),Z2594,Z2594⟩⟩,⟨⟨(R u6 Z688 6),Z3376,(R Z7611 u85 85),(R u6 Z688 6)⟩,⟨(R u27 Z1364 27),Z4542,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2059 u72 72),Z6026,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2781,(R Z7060 u71 71),Z2781,Z2781⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2931 121),(R Z7165 u71 71),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z859 65),Z3670,(R Z7831 u108 108),(R u65 Z859 65)⟩,⟨Z1527,Z5156,Z1527,Z1527⟩,⟨Z2342,Z6460,Z2342,Z2342⟩⟩,⟨⟨(R u8 Z370 8),Z3155,(R Z7336 u108 108),(R u8 Z370 8)⟩,⟨Z1044,Z3879,Z1044,Z1044⟩,⟨Z1646,Z5505,Z1646,Z1646⟩,⟨Z2451,Z6756,Z2451,Z2451⟩⟩,⟨⟨Z591,Z3275,(R Z7472 u108 108),Z591⟩,⟨Z1212,Z4254,Z1212,Z1212⟩,⟨(R u101 Z1897 101),Z5799,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u116 Z2678 116),Z6838,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z719 u70 70),Z3441,Z7657,(R Z719 u70 70)⟩,⟨(R u91 Z1389 91),Z4666,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2150,(R Z6139 u71 71),Z2150,Z2150⟩,⟨Z2807,(R Z7079 u71 71),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u57 Z2950 57),Z7203,(R u65 Z116 65)⟩,⟨Z924,Z3747,Z924,Z924⟩,⟨Z1543,Z5311,Z1543,Z1543⟩,⟨Z2371,Z6502,Z2371,Z2371⟩⟩,⟨⟨Z472,Z3188,(R Z7378 u108 108),Z472⟩,⟨Z1102,Z4074,Z1102,Z1102⟩,⟨(R u98 Z1752 98),Z5636,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2481,Z6776,Z2481,Z2481⟩⟩,⟨⟨Z624,Z3296,Z7510,Z624⟩,⟨Z1240,Z4358,Z1240,Z1240⟩,⟨(R u101 (R u98 Z1937 98) 101),Z5850,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨(R u116 Z2696 116),(R Z6866 u108 108),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z753,Z3512,Z7676,Z753⟩,⟨(R u91 Z1421 91),Z4730,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2220 u108 108),Z6170,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2841,(R (R Z7098 u71 71) u85 85),Z2841,Z2841⟩⟩⟩,⟨⟨⟨Z177,(R u57 (R u27 Z3003 27) 57),Z7257,Z177⟩,⟨(R u91 Z967 91),Z3787,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1565 27),Z5423,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2402,Z6618,Z2402,Z2402⟩⟩,⟨⟨Z507,Z3209,(R Z7412 u85 85),Z507⟩,⟨(R (R Z1142 u70 70) u85 85),Z4142,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R Z1813 u97 97),Z5731,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u116 Z2568 116),Z6794,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z671,Z3314,(R Z7567 u85 85),Z671⟩,⟨Z1307,Z4462,Z1307,Z1307⟩,⟨(R u101 Z1995 101),Z5971,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2753,(R (R Z7040 u71 71) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u8 Z785 8),Z3572,(R Z7712 u108 108),(R u8 Z785 8)⟩,⟨Z1470,Z5018,Z1470,Z1470⟩,⟨Z2238,Z6274,Z2238,Z2238⟩,⟨Z2879,(R Z7117 u71 71),Z2879,Z2879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2901,(R Z7150 u71 71),(R u65 Z22 65)⟩,⟨Z819,Z3620,Z7811,Z819⟩,⟨Z1510,Z5101,Z1510,Z1510⟩,⟨(R u101 Z2310 101),Z6354,(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R u8 (R u6 Z355 6) 8),(R u57 Z3112 57),Z7302,(R u8 (R u6 Z355 6) 8)⟩,⟨(R u116 Z1025 116),Z3859,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1627,Z5469,Z1627,Z1627⟩,⟨Z2438,(R (R Z6741 u71 71) u108 108),Z2438,Z2438⟩⟩,⟨⟨Z565,Z3263,Z7455,Z565⟩,⟨(R (R Z1198 u71 71) u85 85),Z4206,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u37 Z1879 37),Z5772,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2616 u52 52),Z6821,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z694,Z3384,(R (R Z7617 u85 85) u108 108),Z694⟩,⟨(R u27 Z1374 27),Z4586,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2063 u72 72),(R Z6110 u71 71),(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2792,(R Z7065 u71 71),Z2792,Z2792⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z2935 121),(R Z7172 u71 71),(R u65 Z64 65)⟩,⟨Z894,Z3692,Z894,Z894⟩,⟨Z1531,Z5174,Z1531,Z1531⟩,⟨Z2350,(R Z6468 u108 108),Z2350,Z2350⟩⟩,⟨⟨(R u1 Z411 1),Z3170,Z7341,(R u1 Z411 1)⟩,⟨Z1057,Z3886,Z1057,Z1057⟩,⟨Z1650,Z5538,Z1650,Z1650⟩,⟨Z2459,Z6761,Z2459,Z2459⟩⟩,⟨⟨Z602,Z3279,(R Z7490 u85 85),Z602⟩,⟨(R u8 Z1217 8),Z4290,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u101 (R Z1904 u97 97) 101),Z5818,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R u116 Z2684 116),Z6851,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z724,Z3447,Z7661,Z724⟩,⟨(R u91 Z1393 91),Z4678,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2162,(R (R Z6143 u71 71) u108 108),Z2162,Z2162⟩,⟨Z2815,(R Z7083 u71 71),Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u57 Z2954 57),(R (R Z7220 u85 85) u108 108),(R u65 Z130 65)⟩,⟨Z930,Z3754,Z930,Z930⟩,⟨Z1547,Z5372,Z1547,Z1547⟩,⟨Z2378,Z6522,Z2378,Z2378⟩⟩,⟨⟨Z481,Z3196,Z7386,Z481⟩,⟨(R u6 Z1107 6),Z4094,(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5664,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R Z2486 u108 108),(R Z6780 u85 85),(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨Z634,Z3300,Z7520,Z634⟩,⟨Z1249,Z4374,Z1249,Z1249⟩,⟨(R u37 Z1960 37),Z5870,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2700,Z6871,Z2700,Z2700⟩⟩,⟨⟨Z766,Z3521,Z7681,Z766⟩,⟨(R u91 Z1425 91),Z4954,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2226,Z6202,Z2226,Z2226⟩,⟨Z2854,(R (R Z7102 u71 71) u85 85),Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R u121 (R u91 Z3029 91) 121),Z7266,(R Z190 u72 72)⟩,⟨(R u91 Z979 91),Z3816,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1584 91),Z5435,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2407,Z6628,Z2407,Z2407⟩⟩,⟨⟨Z511,Z3233,Z7423,Z511⟩,⟨(R Z1147 u70 70),Z4154,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1818,Z5737,Z1818,Z1818⟩,⟨Z2574,(R Z6799 u108 108),Z2574,Z2574⟩⟩,⟨⟨Z675,Z3319,(R Z7573 u85 85),Z675⟩,⟨Z1330,Z4490,Z1330,Z1330⟩,⟨Z2011,Z5994,Z2011,Z2011⟩,⟨Z2764,(R Z7045 u71 71),Z2764,Z2764⟩⟩,⟨⟨Z789,Z3578,Z7770,Z789⟩,⟨Z1483,Z5025,Z1483,Z1483⟩,⟨Z2242,Z6302,Z2242,Z2242⟩,⟨(R Z2885 u52 52),(R Z7122 u71 71),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u116 Z2890 116),(R Z7137 u71 71),(R u1 Z7 1)⟩,⟨(R u8 Z795 8),Z3595,Z7789,(R u8 Z795 8)⟩,⟨(R Z1499 u85 85),Z5035,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u37 Z2278 37),(R Z6322 u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨(R u8 (R u6 Z258 6) 8),(R Z3073 u52 52),(R Z7276 u108 108),(R u8 (R u6 Z258 6) 8)⟩,⟨Z1001,Z3824,Z1001,Z1001⟩,⟨(R u91 Z1592 91),Z5450,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2418,Z6654,Z2418,Z2418⟩⟩,⟨⟨(R u27 Z524 27),Z3240,Z7429,(R u27 Z524 27)⟩,⟨Z1160,Z4174,Z1160,Z1160⟩,⟨(R u98 Z1848 98),Z5751,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 (R u98 Z2581 98) 116),Z6805,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩⟩,⟨⟨(R u6 Z680 6),Z3337,(R Z7586 u85 85),(R u6 Z680 6)⟩,⟨Z1352,Z4514,Z1352,Z1352⟩,⟨(R u8 Z2031 8),(R Z6004 u108 108),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2771,(R Z7051 u71 71),Z2771,Z2771⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2909,(R (R Z7156 u71 71) u108 108),(R u65 Z29 65)⟩,⟨(R Z827 u72 72),Z3649,(R Z7820 u108 108),(R Z827 u72 72)⟩,⟨Z1515,Z5123,Z1515,Z1515⟩,⟨(R u101 Z2320 101),(R Z6402 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨(R u8 Z360 8),(R u121 Z3137 121),Z7314,(R u8 Z360 8)⟩,⟨(R u116 Z1030 116),Z3864,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1632,Z5484,Z1632,Z1632⟩,⟨Z2443,(R Z6747 u71 71),Z2443,Z2443⟩⟩,⟨⟨Z578,Z3268,(R Z7461 u108 108),Z578⟩,⟨(R u8 Z1204 8),Z4226,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5784,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u116 Z2627 116),Z6827,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z704,Z3415,Z7638,Z704⟩,⟨(R u91 Z1381 91),Z4618,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2100 121),(R Z6122 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2800,(R Z7070 u71 71),Z2800,Z2800⟩⟩⟩,⟨⟨⟨Z88,(R u121 Z2943 121),Z7182,Z88⟩,⟨Z904,Z3725,Z904,Z904⟩,⟨Z1536,Z5191,Z1536,Z1536⟩,⟨Z2355,Z6476,Z2355,Z2355⟩⟩,⟨⟨(R u65 Z441 65),Z3176,Z7368,(R u65 Z441 65)⟩,⟨Z1095,Z3951,Z1095,Z1095⟩,⟨Z1655,Z5601,Z1655,Z1655⟩,⟨Z2465,Z6767,Z2465,Z2465⟩⟩,⟨⟨(R Z613 u108 108),Z3284,(R Z7499 u85 85),(R Z613 u108 108)⟩,⟨Z1228,Z4318,Z1228,Z1228⟩,⟨(R u37 Z1913 37),Z5832,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u116 Z2689 116),Z6857,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z733,Z3465,(R Z7667 u108 108),Z733⟩,⟨(R u27 Z1398 27),Z4714,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2175,(R Z6152 u71 71),Z2175,Z2175⟩,⟨Z2827,(R Z7089 u71 71),Z2827,Z2827⟩⟩⟩,⟨⟨⟨Z149,(R u121 Z2976 121),Z7232,Z149⟩,⟨Z935,Z3761,Z935,Z935⟩,⟨Z1552,Z5394,Z1552,Z1552⟩,⟨Z2386,Z6578,Z2386,Z2386⟩⟩,⟨⟨Z492,Z3202,Z7402,Z492⟩,⟨(R u6 Z1112 6),Z4122,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z1786,Z5709,Z1786,Z1786⟩,⟨Z2541,(R Z6786 u108 108),Z2541,Z2541⟩⟩,⟨⟨(R Z643 u5 5),Z3305,Z7541,(R Z643 u5 5)⟩,⟨Z1254,Z4406,Z1254,Z1254⟩,⟨(R u37 Z1971 37),(R Z5958 u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 Z2720 37),Z6877,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R Z776 u71 71),Z3539,(R Z7698 u108 108),(R Z776 u71 71)⟩,⟨(R u91 Z1430 91),Z4965,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2231,Z6246,Z2231,Z2231⟩,⟨Z2861,(R Z7109 u71 71),Z2861,Z2861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2894,(R Z7142 u71 71),(R u1 Z15 1)⟩,⟨Z806,Z3613,(R Z7801 u108 108),Z806⟩,⟨Z1503,Z5055,Z1503,Z1503⟩,⟨(R u37 Z2287 37),Z6332,(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩,⟨⟨(R u6 (R Z272 u5 5) 6),(R Z3077 u52 52),Z7292,(R u6 (R Z272 u5 5) 6)⟩,⟨(R Z1013 u52 52),Z3830,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1603,Z5460,Z1603,Z1603⟩,⟨Z2431,(R Z6733 u71 71),Z2431,Z2431⟩⟩,⟨⟨(R u91 Z546 91),Z3247,Z7436,(R u91 Z546 91)⟩,⟨Z1169,Z4183,Z1169,Z1169⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5761,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2585,(R (R Z6811 u85 85) u108 108),Z2585,Z2585⟩⟩,⟨⟨(R u6 Z685 6),Z3372,(R Z7606 u85 85),(R u6 Z685 6)⟩,⟨Z1357,Z4530,Z1357,Z1357⟩,⟨Z2051,Z6018,Z2051,Z2051⟩,⟨Z2777,(R Z7056 u71 71),Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2925 57),(R Z7161 u71 71),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u1 Z836 1),Z3665,(R Z7825 u108 108),(R u1 Z836 1)⟩,⟨Z1520,Z5137,Z1520,Z1520⟩,⟨Z2335,(R Z6438 u85 85),Z2335,Z2335⟩⟩,⟨⟨(R u8 (R u6 Z367 6) 8),(R u121 Z3144 121),(R Z7326 u85 85),(R u8 (R u6 Z367 6) 8)⟩,⟨(R u116 Z1034 116),Z3874,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1641,Z5493,Z1641,Z1641⟩,⟨Z2447,Z6752,Z2447,Z2447⟩⟩,⟨⟨Z587,Z3272,Z7466,Z587⟩,⟨(R u8 Z1209 8),Z4242,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1893 101),Z5789,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u116 Z2675 116),Z6833,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z713,Z3432,Z7652,Z713⟩,⟨(R u91 Z1385 91),Z4650,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2117,(R Z6136 u71 71),Z2117,Z2117⟩,⟨Z2804,(R (R Z7075 u71 71) u108 108),Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u57 Z2947 57),Z7194,(R u1 Z99 1)⟩,⟨Z918,Z3743,Z918,Z918⟩,⟨Z1540,Z5288,Z1540,Z1540⟩,⟨Z2367,Z6490,Z2367,Z2367⟩⟩,⟨⟨Z462,Z3182,Z7375,Z462⟩,⟨Z1099,Z4058,Z1099,Z1099⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5616,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2475,(R Z6772 u108 108),Z2475,Z2475⟩⟩,⟨⟨(R Z617 u108 108),Z3293,Z7506,(R Z617 u108 108)⟩,⟨Z1234,Z4338,Z1234,Z1234⟩,⟨(R u101 Z1933 101),Z5847,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u116 Z2693 116),Z6862,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z747,Z3508,(R Z7672 u108 108),Z747⟩,⟨(R u27 Z1402 27),Z4722,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2214,(R Z6164 u71 71),Z2214,Z2214⟩,⟨Z2834,(R Z7094 u71 71),Z2834,Z2834⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R u121 Z2980 121),Z7237,(R u8 Z160 8)⟩,⟨(R u27 Z954 27),Z3778,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1559 27),Z5417,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2392,(R Z6604 u108 108),Z2392,Z2392⟩⟩,⟨⟨Z501,Z3206,Z7406,Z501⟩,⟨Z1134,Z4135,Z1134,Z1134⟩,⟨Z1799,Z5716,Z1799,Z1799⟩,⟨(R (R Z2564 u34 34) u52 52),Z6791,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩⟩,⟨⟨Z668,Z3310,(R Z7547 u108 108),Z668⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4422,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z1985 101),Z5966,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u101 Z2738 101),(R Z7037 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u8 Z782 8),Z3568,Z7709,(R u8 Z782 8)⟩,⟨Z1467,Z5013,Z1467,Z1467⟩,⟨Z2235,Z6264,Z2235,Z2235⟩,⟨Z2868,(R Z7113 u71 71),Z2868,Z2868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u116 Z2898 116),(R Z7146 u71 71),(R u65 Z19 65)⟩,⟨Z813,Z3617,Z7806,Z813⟩,⟨Z1507,Z5090,Z1507,Z1507⟩,⟨(R u37 Z2296 37),Z6342,(R u37 Z2296 37),(R u37 Z2296 37)⟩⟩,⟨⟨(R u8 Z309 8),(R Z3101 u108 108),Z7299,(R u8 Z309 8)⟩,⟨Z1018,Z3841,Z1018,Z1018⟩,⟨Z1621,Z5465,Z1621,Z1621⟩,⟨Z2435,(R Z6737 u71 71),Z2435,Z2435⟩⟩,⟨⟨(R u91 Z555 91),Z3259,Z7441,(R u91 Z555 91)⟩,⟨(R (R Z1195 u71 71) u85 85),Z4194,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u37 Z1873 37),Z5767,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2606,(R Z6817 u85 85),Z2606,Z2606⟩⟩,⟨⟨(R u6 Z689 6),Z3378,(R (R Z7613 u85 85) u108 108),(R u6 Z689 6)⟩,⟨(R u27 Z1365 27),Z4546,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2060 u72 72),(R Z6102 u71 71),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2783,(R (R Z7061 u71 71) u108 108),Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2932 121),(R Z7166 u71 71),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z866 65),Z3689,Z7836,(R u65 Z866 65)⟩,⟨Z1528,Z5158,Z1528,Z1528⟩,⟨Z2343,Z6462,Z2343,Z2343⟩⟩,⟨⟨(R u8 Z378 8),Z3158,Z7337,(R u8 Z378 8)⟩,⟨Z1047,Z3880,Z1047,Z1047⟩,⟨Z1647,Z5506,Z1647,Z1647⟩,⟨Z2452,(R Z6757 u108 108),Z2452,Z2452⟩⟩,⟨⟨Z592,Z3276,(R Z7473 u108 108),Z592⟩,⟨(R u8 Z1213 8),Z4266,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z1901 101),Z5801,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 Z2680 116),Z6848,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R Z721 u70 70),Z3443,Z7658,(R Z721 u70 70)⟩,⟨(R u91 Z1390 91),Z4670,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u98 Z2152 98),(R Z6140 u71 71),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨Z2808,(R Z7080 u71 71),Z2808,Z2808⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u57 Z2951 57),Z7207,(R u65 Z117 65)⟩,⟨Z926,Z3749,Z926,Z926⟩,⟨Z1544,Z5317,Z1544,Z1544⟩,⟨Z2374,Z6503,Z2374,Z2374⟩⟩,⟨⟨Z475,Z3192,(R Z7382 u108 108),Z475⟩,⟨(R u6 Z1103 6),Z4078,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u98 Z1755 98),Z5637,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2482 u108 108),Z6777,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z628,Z3297,Z7511,Z628⟩,⟨Z1242,Z4362,Z1242,Z1242⟩,⟨(R u101 Z1939 101),Z5851,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u116 Z2697 116),(R Z6867 u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z754,Z3515,Z7677,Z754⟩,⟨(R u91 Z1422 91),Z4908,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2221 u108 108),Z6174,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2850,(R (R Z7099 u71 71) u85 85),Z2850,Z2850⟩⟩⟩,⟨⟨⟨Z187,(R u57 (R u27 Z3012 27) 57),Z7262,Z187⟩,⟨(R u91 Z970 91),Z3810,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1566 27),Z5426,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2403,Z6622,Z2403,Z2403⟩⟩,⟨⟨Z508,Z3210,(R Z7415 u85 85),Z508⟩,⟨(R (R Z1144 u70 70) u85 85),Z4146,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R Z1814 u97 97),Z5734,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u116 (R u98 Z2570 98) 116),Z6795,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩⟩,⟨⟨Z672,Z3315,(R Z7570 u85 85),Z672⟩,⟨Z1321,Z4467,Z1321,Z1321⟩,⟨(R u101 Z1996 101),(R Z5978 u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2754,(R Z7041 u71 71),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z786 8),Z3574,(R Z7713 u108 108),(R u8 Z786 8)⟩,⟨Z1473,Z5020,Z1473,Z1473⟩,⟨Z2239,Z6294,Z2239,Z2239⟩,⟨(R Z2881 u52 52),(R Z7119 u71 71),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u116 Z2902 116),(R Z7151 u71 71),(R u65 Z24 65)⟩,⟨Z822,Z3642,Z7815,Z822⟩,⟨Z1511,Z5103,Z1511,Z1511⟩,⟨(R u101 Z2311 101),Z6356,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R u8 (R u6 Z356 6) 8),(R u57 Z3118 57),Z7304,(R u8 (R u6 Z356 6) 8)⟩,⟨Z1026,Z3860,Z1026,Z1026⟩,⟨Z1628,Z5470,Z1628,Z1628⟩,⟨Z2439,(R Z6742 u71 71),Z2439,Z2439⟩⟩,⟨⟨Z566,Z3264,Z7456,Z566⟩,⟨(R Z1199 u71 71),Z4210,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z1880 37),Z5773,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2618 u52 52),(R Z6822 u108 108),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z698,Z3385,Z7634,Z698⟩,⟨(R u27 Z1377 27),Z4587,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u57 Z2067 57),(R Z6111 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2793,(R Z7066 u71 71),Z2793,Z2793⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R u121 Z2937 121),Z7176,(R u98 (R u65 Z65 65) 98)⟩,⟨Z896,Z3694,Z896,Z896⟩,⟨Z1532,Z5175,Z1532,Z1532⟩,⟨Z2351,Z6469,Z2351,Z2351⟩⟩,⟨⟨(R u1 Z417 1),Z3172,Z7342,(R u1 Z417 1)⟩,⟨(R Z1063 u5 5),Z3890,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨Z1651,Z5550,Z1651,Z1651⟩,⟨Z2460,Z6763,Z2460,Z2460⟩⟩,⟨⟨Z603,Z3280,(R Z7492 u85 85),Z603⟩,⟨(R u8 Z1218 8),Z4302,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1905,Z5819,Z1905,Z1905⟩,⟨(R u116 Z2685 116),Z6853,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z725,Z3449,Z7662,Z725⟩,⟨Z1394,Z4682,Z1394,Z1394⟩,⟨(R u98 Z2163 98),(R (R Z6144 u71 71) u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨Z2817,(R Z7084 u71 71),Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R u57 Z2955 57),Z7227,(R Z139 u71 71)⟩,⟨Z931,Z3756,Z931,Z931⟩,⟨Z1548,Z5374,Z1548,Z1548⟩,⟨Z2379,Z6524,Z2379,Z2379⟩⟩,⟨⟨Z482,Z3198,Z7387,Z482⟩,⟨Z1108,Z4098,Z1108,Z1108⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5671,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R Z2487 u108 108),Z6781,(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨Z637,Z3301,Z7531,Z637⟩,⟨(R Z1250 u72 72),Z4378,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z1961 37),Z5871,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 Z2703 37),Z6872,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z771 u71 71),Z3522,Z7685,(R Z771 u71 71)⟩,⟨(R u91 Z1426 91),Z4955,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2227,Z6204,Z2227,Z2227⟩,⟨Z2855,(R (R Z7104 u71 71) u85 85),Z2855,Z2855⟩⟩⟩,⟨⟨⟨Z191,(R u121 (R u91 Z3038 91) 121),Z7269,Z191⟩,⟨(R u91 Z980 91),Z3817,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1585 91),Z5436,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2413,(R Z6630 u108 108),Z2413,Z2413⟩⟩,⟨⟨Z512,Z3234,Z7425,Z512⟩,⟨Z1148,Z4158,Z1148,Z1148⟩,⟨Z1823,Z5747,Z1823,Z1823⟩,⟨(R u98 Z2577 98),Z6800,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u6 Z676 6),Z3321,(R Z7575 u85 85),(R u6 Z676 6)⟩,⟨Z1331,Z4498,Z1331,Z1331⟩,⟨(R u8 Z2021 8),Z5998,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨Z2765,(R (R Z7046 u71 71) u108 108),Z2765,Z2765⟩⟩,⟨⟨(R u8 Z791 8),Z3579,Z7771,(R u8 Z791 8)⟩,⟨(R Z1494 u85 85),Z5026,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2243,Z6304,Z2243,Z2243⟩,⟨(R u116 Z2886 116),(R Z7123 u71 71),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39750 ok39750)
