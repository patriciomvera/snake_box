import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s33782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 1144021519413788718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745549) (lf 1112510066051481648) (lf 745549) (lf 745549)) (node (lf 108203214782563847118569510) (lf 8781641055673546145818) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 3154370575) (lf 3522869) (lf 3154370575) (lf 3154370575)) (node (lf 855780697969049742) (lf 1135032463510175844) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544200348022960848916) (lf 8707529813608332689422) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980484325) (lf 9445777888822361391136) (lf 16980484325) (lf 16980484325))) (node (node (lf 14429642899) (lf 3514795) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 9298059825442386935848) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1810525) (lf 9445615749340171108366) (lf 1810525) (lf 1810525)) (node (lf 2056403) (lf 1044956066809085994) (lf 2056403) (lf 2056403))) (node (node (lf 122606218076303) (lf 1026927927625547800) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197695649) (lf 9372063005305799114848) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025212113) (lf 108861583835156) (lf 123710025212113) (lf 123710025212113)) (node (lf 2072701) (lf 140752253354076) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3440913) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 1008913531397734458) (lf 15503581351) (lf 15503581351)) (node (lf 5436448837) (lf 14765416540) (lf 5436448837) (lf 5436448837)) (node (lf 57731273269289) (lf 792721498568998944) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 401441) (lf 3506497) (lf 401441) (lf 401441)) (node (lf 4362477609) (lf 8265006119719660945432) (lf 4362477609) (lf 4362477609)) (node (lf 12618104419007622332438) (lf 7305631307199385174030) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114718415) (lf 8781442902787499622436) (lf 17114718415) (lf 17114718415))) (node (node (lf 32437673631771) (lf 3260781) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526425) (lf 9372062974519473537064) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766813) (lf 8707908115977032499214) (lf 139103053766813) (lf 139103053766813)) (node (lf 7852433461) (lf 7674728336952530599984) (lf 7852433461) (lf 7852433461))) (node (node (lf 6509830175) (lf 878294296917508126) (lf 6509830175) (lf 6509830175)) (node (lf 1859779) (lf 12013748250) (lf 1859779) (lf 1859779)) (node (lf 17248821409) (lf 8781541973183208931348) (lf 17248821409) (lf 17248821409)) (node (lf 1153060609606975708) (lf 8560226106682844512324) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221798021) (lf 3293467) (lf 13221798021) (lf 13221798021)) (node (lf 828759099802173604) (lf 963880284506996808) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449731087) (lf 1062957276212330564) (lf 7449731087) (lf 7449731087)) (node (lf 16712016073) (lf 8707655924293503942688) (lf 16712016073) (lf 16712016073))) (node (node (lf 46732801122323) (lf 3244363) (lf 46732801122323) (lf 46732801122323)) (node (lf 1532083) (lf 9371846796239801221150) (lf 1532083) (lf 1532083)) (node (lf 16711868569) (lf 9529802766) (lf 16711868569) (lf 16711868569)) (node (lf 17248919785) (lf 8117459195324550135844) (lf 17248919785) (lf 17248919785))) (node (node (lf 51129505521691) (lf 3375481) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592315) (lf 9298185929530488422446) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424664186958) (lf 7231844334202947633172) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089207) (lf 8781641067768174051376) (lf 2089207) (lf 2089207))) (node (node (lf 123708011454623) (lf 878304193193394216) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630687899719) (lf 1153057305031344160) (lf 56630687899719) (lf 56630687899719)) (node (lf 64328477483045) (lf 90170288537626) (lf 64328477483045) (lf 64328477483045)) (node (lf 140204578824415) (lf 8781641085360360095824) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 335877) (lf 3162411) (lf 335877) (lf 335877)) (node (lf 59926672416805) (lf 1144030866671910996) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206729) (lf 1062977067421630568) (lf 15101206729) (lf 15101206729)) (node (lf 1941613) (lf 8781532972581023940640) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 3424599) (lf 117110136348821) (lf 117110136348821)) (node (lf 516119) (lf 9150368779262130241576) (lf 516119) (lf 516119)) (node (lf 1117015867118911640) (lf 8781442890692871716878) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1007733) (lf 14764703786) (lf 1007733) (lf 1007733))) (node (node (lf 52229017165851) (lf 3441023) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325179) (lf 9371900862525073948744) (lf 17114325179) (lf 17114325179)) (node (lf 9371950412022486253726) (lf 882786895388819476) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8523849851) (lf 120959567364166) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351717) (lf 1008913530458210348) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 114361222430762) (lf 5436416069) (lf 5436416069)) (node (lf 130307497435301) (lf 8781442897289941483546) (lf 130307497435301) (lf 130307497435301)) (lf 70926620958785)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 954870335466537012) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 1062947930162167856) (lf 876623) (lf 876623)) (node (lf 131407143526599) (lf 8781713113267584204826) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 96217938911367) (lf 3473719) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 1135033563021803622) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832804051) (lf 84671925010446) (lf 14832804051) (lf 14832804051)) (node (lf 1135037413930598572) (lf 792723697592254500) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2214797333) (lf 3539301) (lf 2214797333) (lf 2214797333)) (node (lf 3825639449) (lf 9371900844932887904296) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 8560181040999756775438) (lf 68725987057749) (lf 68725987057749)) (node (lf 1728691) (lf 1044957166320730154) (lf 1728691) (lf 1728691))) (node (node (lf 8191075032088930599054) (lf 1144021517937393688) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1153027620231119008) (lf 9372081021903331885156) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 17248821471) (lf 127553281785876) (lf 17248821471) (lf 17248821471)) (node (lf 70926889492573) (lf 140752387571806) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1089541) (lf 3227925) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 1135014320964337722) (lf 2751782949) (lf 2751782949)) (node (lf 7315497029) (lf 16577822828) (lf 7315497029) (lf 7315497029)) (node (lf 66527500509225) (lf 990879885126090784) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1225023082331373582) (lf 3195205) (lf 1225023082331373582) (lf 1225023082331373582)) (node (lf 11879702701) (lf 9371846792941266337816) (lf 11879702701) (lf 11879702701)) (node (lf 14967038151) (lf 8707583856803861233678) (lf 14967038151) (lf 14967038151)) (node (lf 140203773452463) (lf 120957285662756) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85232590957988797898440714) (lf 3211631) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622809) (lf 9298023798844391161900) (lf 16711622809) (lf 16711622809)) (node (lf 139103053717661) (lf 9445795893325266255886) (lf 139103053717661) (lf 139103053717661)) (node (lf 16712114357) (lf 8781532981377116962864) (lf 16712114357) (lf 16712114357))) (node (node (lf 6509830173) (lf 954870333990141982) (lf 6509830173) (lf 6509830173)) (node (lf 55531042086981) (lf 806241101060374560) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 8781641052375011262484) (lf 7181475939) (lf 7181475939)) (node (lf 2089087) (lf 9445723865418042146884) (lf 2089087) (lf 2089087)))) (node (node (node (lf 319495) (lf 3440927) (lf 319495) (lf 319495)) (node (lf 1044936280432255142) (lf 1117002671837872200) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14027448463) (lf 1112511167039520838) (lf 14027448463) (lf 14027448463)) (node (lf 1925227) (lf 114359947362336) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 9371954882630858309662) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711852233) (lf 999877188910399502) (lf 16711852233) (lf 16711852233)) (node (lf 17248919729) (lf 9445723847825856102436) (lf 17248919729) (lf 17248919729))) (node (node (lf 1279072873855819796) (lf 3473785) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 4228341807) (lf 9371846811632964010042) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862875) (lf 8707583860102396117012) (lf 140202833862875) (lf 140202833862875)) (node (lf 13872528070710259515496) (lf 8781650074967428808752) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 123708011454617) (lf 963877533915988008) (lf 123708011454617) (lf 123708011454617)) (node (lf 7896134315035445444742) (lf 16577232932) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280612) (lf 10335109146) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881518900173848766) (lf 8781695136252470034526) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4899282969) (lf 3309867) (lf 4899282969) (lf 4899282969)) (node (lf 129754184655012) (lf 1117010368419266646) (lf 129754184655012) (lf 129754184655012)) (node (lf 14430150867) (lf 1153051258992459884) (lf 14430150867) (lf 14430150867)) (node (lf 68726792429645) (lf 8560181050895361425440) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7822230220957885309074) (lf 3195229) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515687) (lf 8412553059507934543912) (lf 1515687) (lf 1515687)) (node (lf 6376087635) (lf 120955809267726) (lf 6376087635) (lf 6376087635)) (node (lf 1007667) (lf 15972810794) (lf 1007667) (lf 1007667))) (node (node (lf 34636696870927) (lf 878287699444989976) (lf 34636696870927) (lf 34636696870927)) (node (lf 1581121) (lf 9150611991234194735176) (lf 1581121) (lf 1581121)) (node (lf 53332690051105) (lf 1062930883167993876) (lf 53332690051105) (lf 53332690051105)) (node (lf 8523833403) (lf 130855172161606) (lf 8523833403) (lf 8523833403))) (node (node (lf 55528894308389) (lf 1135014320024813612) (lf 55528894308389) (lf 55528894308389)) (node (lf 13490512069) (lf 127555362160682) (lf 13490512069) (lf 13490512069)) (node (lf 8707908163813707907236) (lf 120956614574106) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 17249067257)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912598055) (lf 1035935128759353396) (lf 6912598055) (lf 6912598055)) (node (lf 99740291233317385855844362) (lf 13154312260) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9076870068535266164902) (lf 7231862355198526914592) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113261375897743) (lf 3391803) (lf 113261375897743) (lf 113261375897743)) (node (lf 35737416622125) (lf 1144052856904466556) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832803989) (lf 8707556835206096961550) (lf 14832803989) (lf 14832803989)) (node (lf 13503516619794991923246) (lf 999889283538305060) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520954929301) (lf 3457383) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705081) (lf 9371954888128416448552) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 8560226076996030562318) (lf 68725718556701) (lf 68725718556701)) (node (lf 8121131109) (lf 114361021104176) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191210140077751713934) (lf 878307490923020316) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1597507) (lf 806241099852414990) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 7305793440084505690132) (lf 15101305041) (lf 15101305041)) (node (lf 14020088513050675347548) (lf 130857722298476) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 2483200005) (lf 2483200005)) (node (lf 7046766629) (lf 963877535526600768) (lf 7046766629) (lf 7046766629)) (node (lf 6376005711) (lf 17180917879) (lf 6376005711) (lf 6376005711)) (node (lf 128108608659657) (lf 1071944679626719264) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812127763) (lf 3342661) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766697) (lf 9298185917435860516888) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430150857) (lf 6493992582353198022670) (lf 14430150857) (lf 14430150857)) (node (lf 16040960209) (lf 130852890460196) (lf 16040960209) (lf 16040960209))) (node (node (lf 120407194837147) (lf 3309935) (lf 120407194837147) (lf 120407194837147)) (node (lf 67623924883483) (lf 8486529189186280128556) (lf 67623924883483) (lf 67623924883483)) (node (lf 1135028616763703452) (lf 7305604288900155785236) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16443547861) (lf 8560181059691454447664) (lf 16443547861) (lf 16443547861))) (node (node (lf 53330676293657) (lf 1035935127282958366) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681115943859833552900) (lf 16577200160) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007331) (lf 8781695095570539806740) (lf 15504007331) (lf 15504007331)) (node (lf 70927023595583) (lf 8781695121958818873412) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 11208351879) (lf 11208351879)) (node (lf 90067113590792198824411146) (lf 1144024264971190339) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 1153030368271532102) (lf 16040845519) (lf 16040845519)) (node (lf 7181459499) (lf 129753110380576) (lf 7181459499) (lf 7181459499))) (node (node (lf 83418980840614172431630340) (lf 3293521) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 7895981175048344272936) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101141145) (lf 1152999578522697742) (lf 15101141145) (lf 15101141145)) (node (lf 15638077617) (lf 990888681219162154) (lf 15638077617) (lf 15638077617))) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (node (lf 8523341871) (lf 9371846814931498893376) (lf 8523341871) (lf 8523341871)) (node (lf 140202833862815) (lf 6493992585651732906004) (lf 140202833862815) (lf 140202833862815)) (node (lf 13872528070710259417144) (lf 114362363281476) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1008911880453079192) (lf 1116999921246863400) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1646665) (lf 999897534573559844) (lf 1646665) (lf 1646665)) (node (lf 130307497681093) (lf 999883785980166170) (lf 130307497681093) (lf 130307497681093)) (lf 70927023841377))) (node (node (node (lf 352267) (lf 3211569) (lf 352267) (lf 352267)) (node (lf 61026184060943) (lf 1035951072684589152) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 666610812995141646) (lf 14430134419) (lf 14430134419)) (node (lf 13429720636300764741676) (lf 8560280130087163756576) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237015) (lf 3162463) (lf 1237015) (lf 1237015)) (node (lf 1466535) (lf 8412580081105698816040) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 130851414065166) (lf 16846135515) (lf 16846135515)) (node (lf 2056437) (lf 1044942872669356074) (lf 2056437) (lf 2056437))) (node (node (lf 105014166282395) (lf 878297595049787416) (lf 105014166282395) (lf 105014166282395)) (node (lf 11806492703664705568816) (lf 9371981927318366765128) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 53332555735073) (lf 7231916391796985692180) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980599003) (lf 127557308317776) (lf 16980599003) (lf 16980599003))) (node (node (lf 88255274414894044026257412) (lf 954870335063883822) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15638012103) (lf 12013928496) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 130852219371546) (lf 1892455) (lf 1892455)) (lf 17249050873)))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 878307492936286266) (lf 15503532199) (lf 15503532199)) (node (lf 1794243) (lf 13959299123) (lf 1794243) (lf 1794243)) (node (lf 57731273498697) (lf 8560027928508030550048) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 663567) (lf 3350935) (lf 663567) (lf 663567)) (node (lf 4362477615) (lf 9297915701458217795608) (lf 4362477615) (lf 4362477615)) (node (lf 1761367) (lf 720654008523685902) (lf 1761367) (lf 1761367)) (node (lf 17114718443) (lf 7231916400593078714404) (lf 17114718443) (lf 17114718443))) (node (node (lf 12416393365) (lf 3309929) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 9371972902526925963304) (lf 12416622761) (lf 12416622761)) (node (lf 105181121531399715726917660) (lf 8781641049076476379150) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389566549) (lf 129754184122416) (lf 8389566549) (lf 8389566549))) (node (node (lf 35736342749213) (lf 1026927927893983260) (lf 35736342749213) (lf 35736342749213)) (node (lf 811075) (lf 12013699092) (lf 811075) (lf 811075)) (node (lf 123709890896033) (lf 8781532965983954173972) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304224653533) (lf 8117459212916736180292) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 128104447402149) (lf 1116999922857476160) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731143) (lf 936856486645727300) (lf 7449731143) (lf 7449731143)) (node (lf 16712016101) (lf 7305703374689027883040) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161240211) (lf 3293511) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544936) (lf 9371846795140289593372) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711950551) (lf 8117306060842591354894) (lf 16711950551) (lf 16711950551)) (node (lf 16040927409) (lf 8191237164420267802660) (lf 16040927409) (lf 16040927409))) (node (node (lf 981886983818403986) (lf 3391859) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 137451705688242) (lf 9150449847353957941294) (lf 137451705688242) (lf 137451705688242)) (node (lf 69825498701911) (lf 6051252713483388846100) (lf 69825498701911) (lf 69825498701911)) (node (lf 1040503) (lf 8781587024572645507120) (lf 1040503) (lf 1040503))) (node (node (lf 106113677910173) (lf 1144021518340046878) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026930679425286276) (lf 1112511164489383968) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930162520133) (lf 7231844337501482516506) (lf 59930162520133) (lf 59930162520133)) (node (lf 115457138711701987074490430) (lf 8191345269503022563398) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 891803995751956615) (lf 3408169) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1417261) (lf 1026937276360065108) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 1153035865829670992) (lf 6510223439) (lf 6510223439)) (node (lf 16846266603) (lf 7674728328156437577760) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516339658901) (lf 3490133) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 7084333443002902364200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008923978503880856) (lf 8117360104038119899150) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1071986469257216176) (lf 1153018270220419114) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14832345237) (lf 3539325) (lf 14832345237) (lf 14832345237)) (node (lf 12953575583) (lf 9298185939426093072448) (lf 12953575583) (lf 12953575583)) (node (lf 8265145767599913156766) (lf 8117306064141126238228) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17249018041) (lf 129755526299716) (lf 17249018041) (lf 17249018041))) (node (node (lf 2885984291) (lf 878307491996762156) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 98418102239274) (lf 57729796874311) (lf 57729796874311)) (node (lf 130307766132901) (lf 8117360110635189665818) (lf 130307766132901) (lf 130307766132901)) (lf 70927023611969))) (node (node (node (lf 1409156) (lf 3391797) (lf 1409156) (lf 1409156)) (node (lf 105015240155279) (lf 1144037459110920259) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995624981) (lf 7305577264003856629774) (lf 51132995624981) (lf 51132995624981)) (node (lf 15906726117) (lf 8707863089876363362336) (lf 15906726117) (lf 15906726117))) (node (node (lf 5838725143) (lf 3342687) (lf 5838725143) (lf 5838725143)) (node (lf 2023615) (lf 9371810772940340330536) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 8191237152325639897102) (lf 14967070875) (lf 14967070875)) (node (lf 2056439) (lf 990900775847247914) (lf 2056439) (lf 2056439))) (node (node (lf 122606352326799) (lf 900827138058944536) (lf 122606352326799) (lf 122606352326799)) (node (lf 11806492703664302850080) (lf 9298185951520720978006) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 12987084341976450695200) (lf 8560081965106489327636) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17114816699) (lf 122060555403356) (lf 17114816699) (lf 17114816699))) (node (node (lf 125906229469349) (lf 1035935128356700206) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638077641) (lf 891811144321777712) (lf 15638077641) (lf 15638077641)) (node (lf 57731273252903) (lf 8781532969282489057306) (lf 57731273252903) (lf 57731273252903)) (lf 17249018049))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 878304193998700596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876621) (lf 999897535378866224) (lf 876621) (lf 876621)) (node (lf 128108608643271) (lf 9445723842328297963546) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5301854223) (lf 3359031) (lf 5301854223) (lf 5301854223)) (node (lf 1071961176731410598) (lf 1144039658134208579) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12544308438262509879316) (lf 9445399576558056931342) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 15906676909) (lf 8781713116566119088160) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429708439) (lf 3375461) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 9371846801737359360040) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 7674737325460087685134) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056371) (lf 1062970465587003434) (lf 2056371) (lf 2056371))) (node (node (lf 122606218043535) (lf 1035935126880305176) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197630113) (lf 9372081019704308629600) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345490653) (lf 114359142055956) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889607277) (lf 127558247841886) (lf 70926889607277) (lf 70926889607277)))) (node (node (node (lf 1597587) (lf 3490065) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 1026927929907249210) (lf 15503515783) (lf 15503515783)) (node (lf 6241787981) (lf 16577691740) (lf 6241787981) (lf 6241787981)) (node (lf 66527500738633) (lf 10737762336) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 663585) (lf 3522881) (lf 663585) (lf 663585)) (node (lf 11215908654132681343016) (lf 9298023787849274884120) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12618104422856248573974) (lf 8117288046444081840142) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114718383) (lf 107763145932836) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738707987) (lf 3309933) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711688377) (lf 9372080988917983051816) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 8781695092272004923406) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980582645) (lf 8117450194722365145136) (lf 16980582645) (lf 16980582645))) (node (node (lf 53330676293663) (lf 878297595452440606) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613893) (lf 882803943590625306) (lf 1613893) (lf 1613893)) (node (lf 141302345375905) (lf 8117504222524730900500) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153060609606910172) (lf 8191345268403510935620) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1105927) (lf 3326235) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123428) (lf 1008916280780783688) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14027448519) (lf 1071964475467087940) (lf 14027448519) (lf 14027448519)) (node (lf 16712016041) (lf 8781442900588476366880) (lf 16712016041) (lf 16712016041))) (node (node (lf 29139004497941) (lf 3260747) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466531) (lf 8412724190796216795166) (lf 1466531) (lf 1466531)) (node (lf 15101239497) (lf 882783596853936142) (lf 15101239497) (lf 15101239497)) (node (lf 15906709713) (lf 8781541981979301953572) (lf 15906709713) (lf 15906709713))) (node (node (lf 51129237069845) (lf 3408249) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362592303) (lf 9371846808334429126708) (lf 4362592303) (lf 4362592303)) (node (lf 105784551419033653416149022) (lf 7305631310497920057364) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2023655) (lf 9445723854422925869104) (lf 2023655) (lf 2023655))) (node (node (lf 106113677893785) (lf 878307491728326696) (lf 106113677893785) (lf 106113677893785)) (node (lf 98530627489893313900199942) (lf 98417296883748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731139018789) (lf 7231862351899992031258) (lf 57731139018789) (lf 57731139018789)) (node (lf 9445881521099734106334) (lf 8560289170271767347292) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 335897) (lf 3195179) (lf 335897) (lf 335897)) (node (lf 11879686309) (lf 1008923977362178134) (lf 11879686309) (lf 11879686309)) (node (lf 123159329751240) (lf 1071984266676387944) (lf 123159329751240) (lf 123159329751240)) (node (lf 68726792478821) (lf 9445615759235775758368) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 117110136283269) (lf 3490135) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123072213014) (lf 9297942731852075089960) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 107761669537806) (lf 1794139) (lf 1794139)) (node (lf 958547) (lf 14898937898) (lf 958547) (lf 958547))) (node (node (lf 52229017165839) (lf 3506559) (lf 52229017165839) (lf 52229017165839)) (node (lf 12819226783) (lf 9371909869724328706120) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 990873288056324116) (lf 1843297) (lf 1843297)) (node (lf 8389615723) (lf 122059079008326) (lf 8389615723) (lf 8389615723))) (node (node (lf 29139809902627) (lf 1026927928967725100) (lf 29139809902627) (lf 29139809902627)) (node (lf 7047028805) (lf 135804450734122) (lf 7047028805) (lf 7047028805)) (node (lf 134705543946405) (lf 107762474844186) (lf 134705543946405) (lf 134705543946405)) (lf 141304359002361)))) (node (node (node (node (lf 286739) (lf 3326211) (lf 286739) (lf 286739)) (node (lf 3154452519) (lf 963877534721294388) (lf 3154452519) (lf 3154452519)) (node (lf 647179) (lf 1153019922709741616) (lf 647179) (lf 647179)) (node (lf 9076870068535266394310) (lf 738678302637850656) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95668115988614) (lf 3506487) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071961176664227982) (lf 1144040762276560998) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916741) (lf 7231817309306648477710) (lf 14295916741) (lf 14295916741)) (node (lf 1957999) (lf 11006197796) (lf 1957999) (lf 1957999))) (node (node (lf 3825410069) (lf 3359079) (lf 3825410069) (lf 3825410069)) (node (lf 8120639541) (lf 8412724196293774934056) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 8707754993589701623822) (lf 53332555767837) (lf 53332555767837)) (node (lf 9224480056518695862450) (lf 1071978764487606314) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8191210140627843104918) (lf 878294296783290396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231053472) (lf 9372081032898448162936) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15101321377) (lf 129752305074196) (lf 15101321377) (lf 15101321377)) (node (lf 68727329366109) (lf 129757942218856) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 172037) (lf 3277077) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 1144021520219095098) (lf 3288670245) (lf 3288670245)) (node (lf 7315628109) (lf 15973376110) (lf 7315628109) (lf 7315628109)) (node (lf 13282128667113555558440) (lf 999887084515049504) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 106114751783081) (lf 9298113859841822457880) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430036119) (lf 8781370833098833657870) (lf 14430036119) (lf 14430036119)) (node (lf 9372022478413690945710) (lf 122056797306916) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 85232590957989897410068490) (lf 3244399) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9150449853405299277976) (lf 9371846803936382615596) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135030266232520916) (lf 6051225691885624573972) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980549861) (lf 7674737344151785357360) (lf 16980549861) (lf 16980549861))) (node (node (lf 53330676293661) (lf 963877533244899358) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926681115943860034904130) (lf 10737836064) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15504023779) (lf 8560289130689348747284) (lf 15504023779) (lf 15504023779)) (node (lf 70927023824991) (lf 8560289157077627813956) (lf 70927023824991) (lf 70927023824991)))) (node (node (node (lf 581639) (lf 3211553) (lf 581639) (lf 581639)) (node (lf 1044936280432255140) (lf 1135017065582231563) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14966972615) (lf 1044943977214443590) (lf 14966972615) (lf 14966972615)) (node (lf 7449976939) (lf 120957017227296) (lf 7449976939) (lf 7449976939))) (node (node (lf 83417800140907063963435012) (lf 3211601) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363716797751741530148) (lf 9298185920734395400222) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14295834777) (lf 1044913185855193102) (lf 14295834777) (lf 14295834777)) (node (lf 15906513073) (lf 8781650068370359042084) (lf 15906513073) (lf 15906513073))) (node (node (lf 10805813403) (lf 3506553) (lf 10805813403) (lf 10805813403)) (node (lf 4228341791) (lf 9298185936127558189114) (lf 4228341791) (lf 4228341791)) (node (lf 123710025195679) (lf 8781370836397368541204) (lf 123710025195679) (lf 123710025195679)) (node (lf 113643749955258445950943288) (lf 9445732861622180626480) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 864779649745649816) (lf 1008913530189774888) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8486430125394151096454) (lf 882803944261713956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678058756990325784612) (lf 882790193923702810) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 9408965512754617893054))) (node (node (node (lf 9740205152083657146372) (lf 3326251) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 1433647) (lf 1135024766928781398) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1153052358504087662) (lf 14698586323) (lf 14698586323)) (node (lf 68726792429613) (lf 8117504229121800667168) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230218758660702340) (lf 3244381) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515671) (lf 9371783751342576058408) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 122055320911886) (lf 6376087579) (lf 6376087579)) (node (lf 811091) (lf 17180917802) (lf 811091) (lf 811091))) (node (node (lf 52228882915343) (lf 878288798956634136) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862534689) (lf 9298185943824139583560) (lf 70922862534689) (lf 70922862534689)) (node (lf 70925010329681) (lf 1071938082556952596) (lf 70925010329681) (lf 70925010329681)) (node (lf 8255266875) (lf 140750776959046) (lf 8255266875) (lf 8255266875))) (node (node (lf 55528894341157) (lf 878300895061114926) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147973) (lf 129754385449002) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003056068993060733092) (lf 122056126218266) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 141304358969537)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 11342766243) (lf 1116999922052169780) (lf 11342766243) (lf 11342766243)) (node (lf 1695939) (lf 16577495108) (lf 1695939) (lf 1695939)) (node (lf 9076870067985174806694) (lf 7305649331493499338784) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 927837191354310790) (lf 3440955) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3288719405) (lf 9371648634557661675544) (lf 3288719405) (lf 3288719405)) (node (lf 16443416773) (lf 8781343811501069385742) (lf 16443416773) (lf 16443416773)) (node (lf 13503584176538449985582) (lf 1071946878649974820) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10805780631) (lf 3539303) (lf 10805780631) (lf 10805780631)) (node (lf 8120639529) (lf 8486529186987256873000) (lf 8120639529) (lf 8120639529)) (node (lf 105181121531399715726983244) (lf 8191345238716696985614) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8121131093) (lf 120958090969136) (lf 8121131093) (lf 8121131093))) (node (node (lf 1318945) (lf 900827138327379996) (lf 1318945) (lf 1318945)) (node (lf 565315) (lf 12013649934) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 8117450179329202356244) (lf 17248821469) (lf 17248821469)) (node (lf 141304224768221) (lf 140753327095916) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 4630683653) (lf 4630683653)) (node (lf 7046832169) (lf 1008913531800387648) (lf 7046832169) (lf 7046832169)) (node (lf 7449747535) (lf 891820490371940420) (lf 7449747535) (lf 7449747535)) (node (lf 16712016103) (lf 1153009474127347744) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403094675) (lf 3162439) (lf 10403094675) (lf 10403094675)) (node (lf 11879686313) (lf 9298275989428408090648) (lf 11879686313) (lf 11879686313)) (node (lf 16711868629) (lf 90169483231246) (lf 16711868629) (lf 16711868629)) (node (lf 16040960177) (lf 140748495257636) (lf 16040960177) (lf 16040960177))) (node (node (lf 837756402579759250) (lf 3342703) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11585104751532957909034) (lf 9150611975841031946284) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1135030266232471708) (lf 8559982885914686996500) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16443547829) (lf 8707755012281399296048) (lf 16443547829) (lf 16443547829))) (node (node (lf 6510092321) (lf 1116999920575774750) (lf 6510092321) (lf 6510092321)) (node (lf 125908377215173) (lf 891811143248035872) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442787) (lf 8781713109969049321492) (lf 15772442787) (lf 15772442787)) (node (lf 115457138711704186634747998) (lf 9445777908613570691140) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 1144024269602144328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972559) (lf 990906279244038224) (lf 14966972559) (lf 14966972559)) (node (lf 8255266859) (lf 130852622024736) (lf 8255266859) (lf 8255266859))) (node (node (lf 83418980840616371656237060) (lf 3375445) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 828761849185206420) (lf 8264916056523206393896) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16711950489) (lf 96766553096206) (lf 16711950489) (lf 16711950489)) (node (lf 17248690353) (lf 999895880608120874) (lf 17248690353) (lf 17248690353))) (node (node (lf 10805813397) (lf 3391869) (lf 10805813397) (lf 10805813397)) (node (lf 8523341855) (lf 9150593972437638709312) (lf 8523341855) (lf 8523341855)) (node (lf 140202699612319) (lf 90169885884436) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249018101) (lf 120959433146436) (lf 17249018101) (lf 17249018101))) (node (node (lf 1008911880453062808) (lf 1135014319756378152) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 44535120453701) (lf 1062947929356861476) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 1062934181702877210) (lf 125909316706469) (lf 125909316706469)) (lf 70927023841345))) (node (node (node (lf 11611119749) (lf 3309873) (lf 11611119749) (lf 11611119749)) (node (lf 61026049810447) (lf 1117015865977405536) (lf 61026049810447) (lf 61026049810447)) (node (lf 8043744303020015894674) (lf 6493920524759159963662) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13429788191944845393964) (lf 8707854082677108604960) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 2080579607) (lf 3211615) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 8486367057400671240232) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 140747018862606) (lf 14832853147) (lf 14832853147)) (node (lf 2007267) (lf 1071964470836232234) (lf 2007267) (lf 2007267))) (node (node (lf 122606352326811) (lf 878300893584719896) (lf 122606352326811) (lf 122606352326811)) (node (lf 11806492703664705568800) (lf 9298276015816687157320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70925010313249) (lf 7305703368091958116372) (lf 70925010313249) (lf 70925010313249)) (node (lf 16980598971) (lf 129756331606096) (lf 16980598971) (lf 16980598971))) (node (node (lf 88255274414894044227608580) (lf 963877534318641198) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027399365) (lf 11812134960) (lf 14027399365) (lf 14027399365)) (node (lf 57731273482311) (lf 140747824168986) (lf 57731273482311) (lf 57731273482311)) (lf 17249050849)))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 900827140340645946) (lf 11745419427) (lf 11745419427)) (node (lf 1925315) (lf 13960110160) (lf 1925315) (lf 1925315)) (node (lf 57731273498665) (lf 8707601881097975398432) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288604687) (lf 3375425) (lf 3288604687) (lf 3288604687)) (node (lf 35737416605737) (lf 9371702677753190219800) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 6493974567954688507918) (lf 52232641470535) (lf 52232641470535)) (node (lf 16040943791) (lf 7305703376888051138596) (lf 16040943791) (lf 16040943791))) (node (node (lf 12416458905) (lf 3178861) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 9150620980841263448104) (lf 12416622745) (lf 12416622745)) (node (lf 105181121517887267174711324) (lf 8560289127390813863950) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 8389566517) (lf 130853695766576) (lf 8389566517) (lf 8389566517))) (node (node (lf 35736342749209) (lf 1116999920441557020) (lf 35736342749209) (lf 35736342749209)) (node (lf 1614019) (lf 1044933529773604884) (lf 1614019) (lf 1614019)) (node (lf 141302345474209) (lf 7674737328758622568468) (lf 141302345474209) (lf 141302345474209)) (node (lf 139104664527069) (lf 8560181070686570725444) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1613957) (lf 3195163) (lf 1613957) (lf 1613957)) (node (lf 101716705222821) (lf 1135014321366990912) (lf 101716705222821) (lf 101716705222821)) (node (lf 5302181903) (lf 990899682174271556) (lf 5302181903) (lf 5302181903)) (node (lf 15638241481) (lf 8117360113933724549152) (lf 15638241481) (lf 15638241481))) (node (node (lf 7748434236364146507923) (lf 3342663) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 8265006123018195828766) (lf 434227) (lf 434227)) (node (lf 15101255833) (lf 8560027918612425900046) (lf 15101255833) (lf 15101255833)) (node (lf 17248936145) (lf 8707745998485074772004) (lf 17248936145) (lf 17248936145))) (node (node (lf 981886983952621714) (lf 3424627) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1126004372998078618) (lf 7822320302841473335342) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690001951) (lf 720657307058569236) (lf 53332690001951) (lf 53332690001951)) (node (lf 974951) (lf 8191345257408394657840) (lf 974951) (lf 974951))) (node (node (lf 123705863954589) (lf 878296496611885096) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670170696942895236) (lf 1062947929088426016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162520101) (lf 7305631313796454940698) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304358985951) (lf 8560280150977884684358) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 204807) (lf 3424553) (lf 204807) (lf 204807)) (node (lf 26941055131685) (lf 1035944475614822484) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223433) (lf 1044956071842349148) (lf 6510223433) (lf 6510223433)) (node (lf 16040943843) (lf 8117450185926272122912) (lf 16040943843) (lf 16040943843))) (node (node (lf 117108525703317) (lf 3539285) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098977826827436180) (lf 7379481348182792060968) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867253227672) (lf 8191147080333092323342) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1153052362329948336) (lf 13153894442) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 990879889489084564) (lf 3359103) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17114341567) (lf 9298276011418640646208) (lf 17114341567) (lf 17114341567)) (node (lf 9371954918371161194654) (lf 8781388850795878055956) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16712016057) (lf 130855037943876) (lf 16712016057) (lf 16712016057))) (node (node (lf 11208532131) (lf 900827139401121836) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 135801497583658) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644005) (lf 8191147086930162090010) (lf 134705812644005) (lf 134705812644005)) (lf 70926889590881))) (node (node (node (lf 1409180) (lf 3424565) (lf 1409180) (lf 1409180)) (node (lf 131403519221903) (lf 1144037463741677664) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327672045637) (lf 8117234003248553295886) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980484331) (lf 8781650066171335786528) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671562903) (lf 3375457) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 8412616109902717845544) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 8560172033800502018062) (lf 14698569883) (lf 14698569883)) (node (lf 2023651) (lf 999907975236206634) (lf 2023651) (lf 2023651))) (node (node (lf 122608365609119) (lf 954870333587488792) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691323553) (lf 9150621006130030886998) (lf 106115691323553) (lf 106115691323553)) (node (lf 12987084341976450596896) (lf 8707655917696434176020) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16846250171) (lf 127558113624156) (lf 16846250171) (lf 16846250171))) (node (node (lf 125906229502117) (lf 1116999921649516590) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747652) (lf 936847140595564592) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 61029808365639) (lf 8191246166121964421146) (lf 61029808365639) (lf 61029808365639)) (lf 17248821441))))) (node (node (node (node (node (lf 548869) (lf 3260675) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 878307492533633076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 647235) (lf 1112511165563125808) (lf 647235) (lf 647235)) (node (lf 131407277777095) (lf 8781650062872800903194) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5301985295) (lf 3408183) (lf 5301985295) (lf 5301985295)) (node (lf 1071953480082833550) (lf 1144039662764933220) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12544308434414017740820) (lf 693632410759413774) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980484269) (lf 9445795903220870905888) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429642887) (lf 3391845) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 8265096200508301541416) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605909) (lf 8117459183229922230286) (lf 68725718605909) (lf 68725718605909)) (node (lf 1859795) (lf 1071977664975962154) (lf 1859795) (lf 1859795))) (node (node (lf 122608365592719) (lf 1116999920173121560) (lf 122608365592719) (lf 122608365592719)) (node (lf 869299194036617376) (lf 9150621013826612281444) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025212065) (lf 120956211920916) (lf 123710025212065) (lf 123710025212065)) (node (lf 68727732019293) (lf 129757271130206) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1597603) (lf 3178773) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1035935129162006586) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315529805) (lf 15570722920) (lf 7315529805) (lf 7315529805)) (node (lf 66527500738601) (lf 882793492458586144) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 663601) (lf 3547567) (lf 663601) (lf 663601)) (node (lf 97318524526761) (lf 9371810764144247308312) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967038163) (lf 8191075022739054264334) (lf 14967038163) (lf 14967038163)) (node (lf 140203773485287) (lf 108862657576996) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 85232590831888008332066826) (lf 3342701) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416524441) (lf 8264925065921484406828) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928797) (lf 9445777878926756741134) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114405) (lf 8191237171017337569328) (lf 16712114405) (lf 16712114405))) (node (node (lf 35736342732825) (lf 878307491057238046) (lf 35736342732825) (lf 35736342732825)) (node (lf 46734412161093) (lf 1062947928685772826) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 8191345242015231868948) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1139548161054703836) (lf 8560280149878373056580) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 122887) (lf 3391773) (lf 122887) (lf 122887)) (node (lf 1044931881915957412) (lf 1026930679290298440) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14966989007) (lf 1153029268759904324) (lf 14966989007) (lf 14966989007)) (node (lf 15638012073) (lf 107762877497376) (lf 15638012073) (lf 15638012073))) (node (node (lf 46731190542357) (lf 3293515) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466515) (lf 9150593953745941037086) (lf 1466515) (lf 1466515)) (node (lf 16711950549) (lf 891790796242894862) (lf 16711950549) (lf 16711950549)) (node (lf 15906709681) (lf 8191345250811324891172) (lf 15906709681) (lf 15906709681))) (node (node (lf 51129505521685) (lf 3424633) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362592287) (lf 9298113875234985246772) (lf 4362592287) (lf 4362592287)) (node (lf 105785658228184424664121374) (lf 8117288049742616723476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2023639) (lf 8560289146082511536176) (lf 2023639) (lf 2023639))) (node (node (lf 123705863938201) (lf 900827139132686376) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217785703672605851654) (lf 806241101328810020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930162274341) (lf 8117306067439661121562) (lf 59930162274341) (lf 59930162274341)) (node (lf 9445881521099734106302) (lf 8781650099156684619868) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 598041) (lf 3244331) (lf 598041) (lf 598041)) (node (lf 15906250925) (lf 1026938375871692886) (lf 15906250925) (lf 15906250925)) (node (lf 5839167571) (lf 1153049059969204328) (lf 5839167571) (lf 5839167571)) (node (lf 59930565189677) (lf 7674737335355692335136) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 6641530511650192507012) (lf 3539287) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515699) (lf 9371729708147047514152) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 108861181181966) (lf 6376104027) (lf 6376104027)) (node (lf 958515) (lf 15570108458) (lf 958515) (lf 958515))) (node (node (lf 17044242358287) (lf 3539327) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 9371954905720602493000) (lf 17114325167) (lf 17114325167)) (node (lf 53332690051153) (lf 999880487445282836) (lf 53332690051153) (lf 53332690051153)) (node (lf 8389615707) (lf 127556637229126) (lf 8389615707) (lf 8389615707))) (node (node (lf 29140078370853) (lf 1035935128222482476) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094345) (lf 122057803939882) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041039229124) (lf 108861986488346) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 17249067261)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 6912548903) (lf 1008913530995081268) (lf 6912548903) (lf 6912548903)) (node (lf 876611) (lf 13153894451) (lf 876611) (lf 876611)) (node (lf 9076870068535266394278) (lf 6493992592248802672672) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113260302033030) (lf 3522871) (lf 113260302033030) (lf 113260302033030)) (node (lf 1450033) (lf 1135043458626453624) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 7305604285601620901902) (lf 14832804037) (lf 14832804037)) (node (lf 69826438291503) (lf 882795691481841700) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3825475609) (lf 3408231) (lf 3825475609) (lf 3825475609)) (node (lf 4362543145) (lf 9150593959243499175976) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 9445624756539425865742) (lf 68725987057693) (lf 68725987057693)) (node (lf 2007157) (lf 107763951239216) (lf 2007157) (lf 2007157))) (node (node (lf 8191210140627843104910) (lf 878296495806578716) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445602264933327044768) (lf 806234502782550030) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025113761) (lf 130851816718356) (lf 123710025113761) (lf 123710025113761)) (node (lf 14020102025499227619436) (lf 130857453863016) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 303109) (lf 3326229) (lf 303109) (lf 303109)) (node (lf 57727649128485) (lf 900827140743299136) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 16577839214) (lf 1695823) (lf 1695823)) (node (lf 15638257893) (lf 1044923081459843104) (lf 15638257893) (lf 15638257893))) (node (node (lf 1543675923) (lf 3260741) (lf 1543675923) (lf 1543675923)) (node (lf 11879702697) (lf 9298167903037351002136) (lf 11879702697) (lf 11879702697)) (node (lf 9076798001593970114710) (lf 9445453619753585475598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16040960233) (lf 127554355527716) (lf 16040960233) (lf 16040960233))) (node (node (lf 87421711769747) (lf 3260783) (lf 87421711769747) (lf 87421711769747)) (node (lf 1531963) (lf 9298167914032467279916) (lf 1531963) (lf 1531963)) (node (lf 1008927827197329564) (lf 693635709294297108) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980549845) (lf 8117459201921619902512) (lf 16980549845) (lf 16980549845))) (node (node (lf 4362346521) (lf 1008913529518686238) (lf 4362346521) (lf 4362346521)) (node (lf 97926090784102505085681668) (lf 12013797408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 8781650059574266019860) (lf 15772459235) (lf 15772459235)) (node (lf 70927023726687) (lf 8781650085962545086532) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 4764852231) (lf 4764852231)) (node (lf 32438747504683) (lf 1135017070347386952) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 1062958375723958342) (lf 16040714439) (lf 16040714439)) (node (lf 7315742763) (lf 122056528871456) (lf 7315742763) (lf 7315742763))) (node (node (lf 83418980732527781374738436) (lf 3244369) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716797751741530132) (lf 6420241649148895789096) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711852185) (lf 1062927584633110542) (lf 16711852185) (lf 16711852185)) (node (lf 17248886993) (lf 11811553322) (lf 17248886993) (lf 17248886993))) (node (node (lf 121506840682651) (lf 3539321) (lf 121506840682651) (lf 121506840682651)) (node (lf 8523341883) (lf 9150485886046581620800) (lf 8523341883) (lf 8523341883)) (node (lf 140202833862871) (lf 9445453623052120358932) (lf 140202833862871) (lf 140202833862871)) (node (lf 13872528070710259515448) (lf 8781713125362212110384) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1008894837821505688) (lf 1026927928699289640) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8486466154191170060422) (lf 891811143516471332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132963) (lf 891797393312661530) (lf 130307766132963) (lf 130307766132963)) (lf 2105473))) (node (node (node (lf 122891) (lf 3440943) (lf 122891) (lf 122891)) (node (lf 26941189349391) (lf 1144031966183538774) (lf 26941189349391) (lf 26941189349391)) (node (lf 14295916691) (lf 5903624714399380570126) (lf 14295916691) (lf 14295916691)) (node (lf 13429788191944845590604) (lf 8560226086891635212320) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7822230220957683957892) (lf 3277149) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023609) (lf 7379562412976084877352) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 127552879132686) (lf 14967087323) (lf 14967087323)) (node (lf 111830139851395718072385586) (lf 891820483057057834) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86441664369572614550765582) (lf 878294296514854936) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 70922862469153) (lf 9371972920119112007752) (lf 70922862469153) (lf 70922862469153)) (node (lf 70925010329633) (lf 1153002877057581076) (lf 70925010329633) (lf 70925010329633)) (node (lf 17114833147) (lf 120960238452816) (lf 17114833147) (lf 17114833147))) (node (node (lf 88253503491431971867082756) (lf 878307492130979886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 140749501890602) (lf 14027399367) (lf 14027399367)) (node (lf 9003074083391570215076) (lf 127553684439066) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 17249067233)))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 1135014320561684532) (lf 11745435815) (lf 11745435815)) (node (lf 1794255) (lf 13289021510) (lf 1794255) (lf 1794255)) (node (lf 1908841) (lf 8117306070738196004896) (lf 1908841) (lf 1908841))) (node (node (lf 270351) (lf 3506491) (lf 270351) (lf 270351)) (node (lf 35737416622121) (lf 8412426949922274918424) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295802005) (lf 9445426598155821203470) (lf 14295802005) (lf 14295802005)) (node (lf 13503584176538181550126) (lf 1153011673150603300) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 101715631349909) (lf 3178857) (lf 101715631349909) (lf 101715631349909)) (node (lf 8120639513) (lf 9150611973642008690728) (lf 8120639513) (lf 8120639513)) (node (lf 105180088500219139439820828) (lf 8560280120191559106574) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8121131061) (lf 122057602613296) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022470681) (lf 954870333855924252) (lf 18144022470681) (lf 18144022470681)) (node (lf 581699) (lf 936847138313863182) (lf 581699) (lf 581699)) (node (lf 15101304993) (lf 8560172037099036901396) (lf 15101304993) (lf 15101304993)) (node (lf 139105067180253) (lf 140753461313646) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 4630814725) (lf 4630814725)) (node (lf 89464347826477860678582308) (lf 1026927930309902400) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465167) (lf 1112497972765573188) (lf 5436465167) (lf 5436465167)) (node (lf 15638257865) (lf 96767761055776) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161191059) (lf 3211591) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 9372080980121890029592) (lf 12953460909) (lf 12953460909)) (node (lf 14430150809) (lf 7231862345302922264590) (lf 14430150809) (lf 14430150809)) (node (lf 17248936169) (lf 7305793448880598712356) (lf 17248936169) (lf 17248936169))) (node (node (lf 981871590655615122) (lf 3482023) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11585104751532957909018) (lf 9372080991117006307372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 8707556838504631844884) (lf 1826911) (lf 1826911)) (node (lf 16443416757) (lf 8781541988576371720240) (lf 16443416757) (lf 16443416757))) (node (node (lf 87046201075363972919820312) (lf 1134993975838007326) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1026937276696404162) (lf 936847139521822752) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876069) (lf 9445804903823055896596) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634747966) (lf 9445795923012080205892) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355901063) (lf 3326245) (lf 13355901063) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 963886881576763476) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714383) (lf 1044949474772582480) (lf 16040714383) (lf 16040714383)) (node (lf 16040960235) (lf 140748226822176) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108525670547) (lf 3391829) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098979476296319140) (lf 8412490009113151242280) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711753881) (lf 7231916388498450808846) (lf 16711753881) (lf 16711753881)) (node (lf 1153052362330144976) (lf 1062946276330831914) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 121506840682645) (lf 3416479) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575611) (lf 9298167925027583557696) (lf 12953575611) (lf 12953575611)) (node (lf 140202699579551) (lf 7231862348601457147924) (lf 140202699579551) (lf 140202699579551)) (node (lf 16712114409) (lf 122058944790596) (lf 16712114409) (lf 16712114409))) (node (node (lf 1335331) (lf 1144021519011135528) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 1071955128611618852) (lf 57729259987013) (lf 57729259987013)) (node (lf 134706081112293) (lf 96767358402586) (lf 134706081112293) (lf 134706081112293)) (lf 70927023808609))) (node (node (node (lf 11544002692) (lf 3326257) (lf 11544002692) (lf 11544002692)) (node (lf 91277957943850287122137102) (lf 1135030259721961539) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 81373390077966) (lf 1744981) (lf 1744981)) (node (lf 110016824868412175078228012) (lf 8781641058972081029152) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5838675991) (lf 3277151) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 9150449844055423057960) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 7305793436785970806798) (lf 14967070931) (lf 14967070931)) (node (lf 2007251) (lf 1153029265336860714) (lf 2007251) (lf 2007251))) (node (node (lf 88521357582479) (lf 878304192119652376) (lf 88521357582479) (lf 88521357582479)) (node (lf 11806492703664705503264) (lf 9372062992111659581512) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 12987084341976450695248) (lf 8117360107336654782484) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17114816747) (lf 130855843250256) (lf 17114816747) (lf 17114816747))) (node (node (lf 99517413531813) (lf 1008913530592428078) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035269) (lf 16577331248) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273482279) (lf 7305793443383040573466) (lf 57731273482279) (lf 57731273482279)) (lf 17249050817)))) (node (node (node (node (lf 1335431) (lf 3211535) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 954870335869190202) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 13959618640) (lf 1925339) (lf 1925339)) (node (lf 66527500755017) (lf 8781388857392947822624) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436088335) (lf 3408193) (lf 5436088335) (lf 5436088335)) (node (lf 3288703017) (lf 9150395792063801491480) (lf 3288703017) (lf 3288703017)) (node (lf 52232641372183) (lf 87970459942926) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114718439) (lf 8117360116132747804708) (lf 17114718439) (lf 17114718439))) (node (node (lf 828750302635278484) (lf 3195245) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622837) (lf 9371981909726180720680) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715324264476) (lf 8707863079980758712334) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 7852564565) (lf 140749300564016) (lf 7852564565) (lf 7852564565))) (node (node (lf 53328528793625) (lf 1135014318951071772) (lf 53328528793625) (lf 53328528793625)) (node (lf 1630403) (lf 806232304564568090) (lf 1630403) (lf 1630403)) (node (lf 17248821457) (lf 8117459186528457113620) (lf 17248821457) (lf 17248821457)) (node (lf 9445872513900345131228) (lf 9445624786226239815748) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074183301) (lf 3244315) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289445) (lf 1144021520621748288) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449862223) (lf 999906881429028932) (lf 7449862223) (lf 7449862223)) (node (lf 15638241449) (lf 8191147090228696973344) (lf 15638241449) (lf 15638241449))) (node (node (lf 1220629) (lf 3162443) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 8412580075608140677150) (lf 483379) (lf 483379)) (node (lf 16711868617) (lf 8707601871202370748430) (lf 16711868617) (lf 16711868617)) (node (lf 17248936113) (lf 8781532974780047196196) (lf 17248936113) (lf 17248936113))) (node (node (lf 1286173) (lf 3539315) (lf 1286173) (lf 1286173)) (node (lf 137451504287898) (lf 8412616113201252728878) (lf 137451504287898) (lf 137451504287898)) (node (lf 69825498701855) (lf 6493974571253223391252) (lf 69825498701855) (lf 69825498701855)) (node (lf 974935) (lf 8560280138883256778800) (lf 974935) (lf 974935))) (node (node (lf 106113677910169) (lf 878297596123529256) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026937276495052932) (lf 1112518861070893088) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930430971973) (lf 8560009910810986151962) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358887647) (lf 8781641079862801956934) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 335879) (lf 3457321) (lf 335879) (lf 335879)) (node (lf 59926672416811) (lf 1117009268907638868) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396644407632502292552) (lf 1062971569863491678) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16846282987) (lf 8560172043696106668064) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190661) (lf 3359063) (lf 99516071190661) (lf 99516071190661)) (node (lf 516153) (lf 8264925063722461151272) (lf 516153) (lf 516153)) (node (lf 1117010369560772760) (lf 8560081961807954444302) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1153052362061512880) (lf 13288128554) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 9372062987713613070400) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161129118) (lf 792714901499232276) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445854497302812360888) (lf 140750642741316) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15235063971) (lf 954870334929666092) (lf 15235063971) (lf 15235063971)) (node (lf 7047028807) (lf 1466410) (lf 7047028807) (lf 7047028807)) (node (lf 128108474179749) (lf 8560081968405024210970) (lf 128108474179749) (lf 128108474179749)) (lf 70926889590849))) (node (node (node (lf 11544002692) (lf 3473717) (lf 11544002692) (lf 11544002692)) (node (lf 131403384938639) (lf 1035953271707844708) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995510293) (lf 8191020979543525720078) (lf 51132995510293) (lf 51132995510293)) (node (lf 15906726061) (lf 8707908125872637149216) (lf 15906726061) (lf 15906726061))) (node (node (lf 14429659287) (lf 3440993) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 8486403086197690269736) (lf 2023591) (lf 2023591)) (node (lf 16846119067) (lf 8707745986390446866446) (lf 16846119067) (lf 16846119067)) (node (lf 2023603) (lf 1044943972181000234) (lf 2023603) (lf 2023603))) (node (node (lf 87421577519247) (lf 963877532842246168) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197744801) (lf 9298185957018279116896) (lf 141300197744801) (lf 141300197744801)) (node (lf 12987084341976316379168) (lf 8781442893991406600212) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 16846119099) (lf 129757136912476) (lf 16846119099) (lf 16846119099))) (node (node (lf 6641602578041397330052) (lf 1135002771931029550) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 647245) (lf 1112503468981616688) (lf 647245) (lf 647245)) (node (lf 108203214782563847118798886) (lf 8781541976481743814682) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 286727) (lf 3293443) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 900827139937992756) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745551) (lf 1044933531652653104) (lf 745551) (lf 745551)) (node (lf 128108608413863) (lf 9445732849527552720922) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723245044522893318) (lf 3424567) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1071961176731410574) (lf 1117019164512288870) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262509764628) (lf 6493947546356924235790) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104127590573) (lf 9445804910420125663264) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1253401) (lf 3457381) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 9298113868637915480104) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605853) (lf 8191246159524894654478) (lf 68725718605853) (lf 68725718605853)) (node (lf 1859763) (lf 1153042459476590634) (lf 1859763) (lf 1859763))) (node (node (lf 7010483411371519295630) (lf 1135014318682636312) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1153027620231119024) (lf 9298276031209849946212) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101321425) (lf 122055723565076) (lf 15101321425) (lf 15101321425)) (node (lf 70926889558125) (lf 130856782774366) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 873787397950718084) (lf 3195157) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 1116999922454822970) (lf 1384489) (lf 1384489)) (node (lf 6241755205) (lf 15839158380) (lf 6241755205) (lf 6241755205)) (node (lf 57731139051561) (lf 891800691847544864) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5436219425) (lf 3178821) (lf 5436219425) (lf 5436219425)) (node (lf 106114751783085) (lf 9298059816646293913624) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134471) (lf 8560009904213916385294) (lf 14430134471) (lf 14430134471)) (node (lf 131407411994799) (lf 114360215797796) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85232590957989897477251082) (lf 3162479) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622825) (lf 8265006130714777223212) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218653) (lf 8781713106670514438158) (lf 139103322218653) (lf 139103322218653)) (node (lf 16712114389) (lf 8560172052492199690288) (lf 16712114389) (lf 16712114389))) (node (node (lf 4362346525) (lf 900827138461597726) (lf 4362346525) (lf 4362346525)) (node (lf 55531042054213) (lf 98417028448288) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 8560280123490093989908) (lf 6913040483) (lf 6913040483)) (node (lf 1153060609204256988) (lf 8781641078763290329156) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 188423) (lf 3490077) (lf 188423) (lf 188423)) (node (lf 1044936279962468516) (lf 1035937878545055816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040730831) (lf 936857586157355078) (lf 16040730831) (lf 16040730831)) (node (lf 9150634525732254580904) (lf 108862389141536) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46732801155093) (lf 3342667) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 9298167906335885885470) (lf 1482805) (lf 1482805)) (node (lf 15101239449) (lf 990869989521440782) (lf 15101239449) (lf 15101239449)) (node (lf 17248919761) (lf 8781641061171104284708) (lf 17248919761) (lf 17248919761))) (node (node (lf 1279072873855819802) (lf 3449251) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 8523358271) (lf 9298185932829023305780) (lf 8523358271) (lf 8523358271)) (node (lf 105785658223678075989245982) (lf 8560009907512451268628) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 2039929) (lf 8707863098672456384560) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454621) (lf 954870334661230632) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466157489772093634) (lf 12013830180) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 107598678076773038304280644) (lf 792718200034115610) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881521099733975230) (lf 8781695135152958406748) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 598057) (lf 3260715) (lf 598057) (lf 598057)) (node (lf 15906218149) (lf 1035945575126450262) (lf 15906218149) (lf 15906218149)) (node (lf 6107603027) (lf 1071986465699643500) (lf 6107603027) (lf 6107603027)) (node (lf 68726792478765) (lf 8117459193125526880288) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7822122132367603810436) (lf 3178845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564857) (lf 8412526037910170271784) (lf 1564857) (lf 1564857)) (node (lf 6241869851) (lf 114358739402766) (lf 6241869851) (lf 6241869851)) (node (lf 1007699) (lf 15838576682) (lf 1007699) (lf 1007699))) (node (node (lf 52228882915351) (lf 107215269134347) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114325151) (lf 8486529204579442917448) (lf 17114325151) (lf 17114325151)) (node (lf 70925010329693) (lf 1044916484390076436) (lf 70925010329693) (lf 70925010329693)) (node (lf 8389615675) (lf 129755660517446) (lf 8389615675) (lf 8389615675))) (node (node (lf 55528357437477) (lf 1116999921515298860) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912455614661) (lf 135804584968234) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074085041039229092) (lf 114359544709146) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141304359002337)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 6912532515) (lf 1026927929504596020) (lf 6912532515) (lf 6912532515)) (node (lf 876635) (lf 13154803780) (lf 876635) (lf 876635)) (node (lf 9076843046387410583718) (lf 90170691190816) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 113261375774854) (lf 3359035) (lf 113261375774854) (lf 113261375774854)) (node (lf 26941189365801) (lf 1144050657881211000) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482325) (lf 8559982882616152113166) (lf 16443482325) (lf 16443482325)) (node (lf 13503584176538450182222) (lf 990882084149346340) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10330428900450345598996) (lf 3424615) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362543129) (lf 9298167911833444024360) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556749) (lf 8117504219226196017166) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389599349) (lf 108863462883376) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843072142) (lf 878297595318222876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1153027619828400288) (lf 98415820488718) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 141302345490593) (lf 140747421515796) (lf 141302345490593) (lf 141302345490593)) (node (lf 14020102025499227619420) (lf 140753058660456) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 565253) (lf 3375385) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 954870336271843392) (lf 3825541157) (lf 3825541157)) (node (lf 5436465223) (lf 17180917811) (lf 5436465223) (lf 5436465223)) (node (lf 136904835916005) (lf 1062937480237760544) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812111379) (lf 3293509) (lf 1812111379) (lf 1812111379)) (node (lf 12953460911) (lf 9371954879332323426328) (lf 12953460911) (lf 12953460911)) (node (lf 15101255893) (lf 738668407033200654) (lf 15101255893) (lf 15101255893)) (node (lf 17248936173) (lf 129753378816036) (lf 17248936173) (lf 17248936173))) (node (node (lf 102815008792731) (lf 3285391) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 9371954890327439704108) (lf 34638576050203) (lf 34638576050203)) (node (lf 1135030266232520860) (lf 6493947549655459119124) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980549813) (lf 8191246178216592326704) (lf 16980549813) (lf 16980549813))) (node (node (lf 6509830169) (lf 1026927928028200990) (lf 6509830169) (lf 6509830169)) (node (lf 97926681079912863791333380) (lf 10738393120) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 8707908119275567382548) (lf 15772475619) (lf 15772475619)) (node (lf 70927023726655) (lf 8707908145663846449220) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 10134610055) (lf 10134610055)) (node (lf 58827831861283) (lf 1144024264971190283) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893165199) (lf 1071965574978715718) (lf 13893165199) (lf 13893165199)) (node (lf 7449960491) (lf 127554087092256) (lf 7449960491) (lf 7449960491))) (node (node (lf 83418980840616371656237074) (lf 3260753) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 93091568007182266614972436) (lf 7379472340983537303592) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711950537) (lf 1071934784022069262) (lf 16711950537) (lf 16711950537)) (node (lf 17248886961) (lf 882802288551657514) (lf 17248886961) (lf 17248886961))) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (node (lf 4228243487) (lf 9298059838636526469184) (lf 4228243487) (lf 4228243487)) (node (lf 123710025162911) (lf 738671705568083988) (lf 123710025162911) (lf 123710025162911)) (node (lf 13872496543863466164280) (lf 108864805060676) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1008911880453079196) (lf 1035935127954047016) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486466157489704943750) (lf 936847139790258212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474425541) (lf 990876586591207450) (lf 128108474425541) (lf 128108474425541)) (lf 70927023841401))) (node (node (node (lf 221195) (lf 3178801) (lf 221195) (lf 221195)) (node (lf 61026184060971) (lf 1026943873429831776) (lf 61026184060971) (lf 61026184060971)) (node (lf 14698602707) (lf 6051198666989325418510) (lf 14698602707) (lf 14698602707)) (node (lf 13429788191944845590572) (lf 8191345248612301635616) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230220957885309060) (lf 3293533) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 8265006128515753967656) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 129751902421006) (lf 14832853203) (lf 14832853203)) (node (lf 2023669) (lf 990899676335603754) (lf 2023669) (lf 2023669))) (node (node (lf 88521357615247) (lf 878296495538143256) (lf 88521357615247) (lf 88521357615247)) (node (lf 11806208975238511067168) (lf 9150620998433449492552) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 70925010313297) (lf 96766955749396) (lf 70925010313297) (lf 70925010313297)) (node (lf 16980599019) (lf 122059750096976) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274378863047984037892) (lf 900827139535339566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035271) (lf 11811577904) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 129752707727386) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 17249067201)))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 1144021519816441908) (lf 11342766215) (lf 11342766215)) (node (lf 1925327) (lf 16577511494) (lf 1925327) (lf 1925327)) (node (lf 66527500755045) (lf 8191093047033168429088) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 401423) (lf 3522875) (lf 401423) (lf 401423)) (node (lf 3288719401) (lf 8412471985918548705304) (lf 3288719401) (lf 3288719401)) (node (lf 9003002017000365523092) (lf 6051252710184853962766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16040943847) (lf 96768029491236) (lf 16040943847) (lf 16040943847))) (node (node (lf 10805780629) (lf 3211625) (lf 10805780629) (lf 10805780629)) (node (lf 12953526453) (lf 9298185926231953539112) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715726983196) (lf 8707854072781503954958) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8389566565) (lf 127555160834096) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214846493) (lf 1008913529384468508) (lf 2214846493) (lf 2214846493)) (node (lf 680003) (lf 1044933529370951694) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 8707745989688981749780) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224719069) (lf 7674737355146901635140) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1220741) (lf 3522841) (lf 1220741) (lf 1220741)) (node (lf 97318121824421) (lf 1035935129564659776) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 936856480001851443) (lf 6375989319) (lf 6375989319)) (node (lf 15638257833) (lf 7231916398394055458848) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (node (lf 12953460905) (lf 8412471988117571960860) (lf 12953460905) (lf 12953460905)) (node (lf 15101255881) (lf 7305649321597894688782) (lf 15101255881) (lf 15101255881)) (node (lf 16040927441) (lf 8117450188125295378468) (lf 16040927441) (lf 16040927441))) (node (node (lf 981886983952629915) (lf 3359091) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104466155454618) (lf 9150422825756193669166) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690034775) (lf 8781343814799604269076) (lf 53332690034775) (lf 53332690034775)) (node (lf 991351) (lf 8560226095687728234544) (lf 991351) (lf 991351))) (node (node (lf 88521357631641) (lf 1135014319085289502) (lf 88521357631641) (lf 88521357631641)) (node (lf 954873085387358340) (lf 990890335050367008) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731139264581) (lf 87971265249306) (lf 57731139264581) (lf 57731139264581)) (node (lf 115457138711704186634616894) (lf 8560226107782356140102) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13356032135) (lf 3375401) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 1008922877850550356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 1062963873282097232) (lf 1712209) (lf 1712209)) (node (lf 15906726115) (lf 7305793446681575456800) (lf 15906726115) (lf 15906726115))) (node (node (lf 117110136283283) (lf 3473749) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098979476296319124) (lf 9371720700947792756776) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1117015867253227720) (lf 7305703364793423233038) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1153052362330144944) (lf 1071953475719790634) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 14832378013) (lf 3441021) (lf 14832378013) (lf 14832378013)) (node (lf 12953575599) (lf 9371954901322555981888) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161194702) (lf 7305649324896429572116) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17249018089) (lf 127556503011396) (lf 17249018089) (lf 17249018089))) (node (node (lf 2617548835) (lf 878300894926897196) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 1153019921904435236) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 7231916395095520575514) (lf 130307766132933) (lf 130307766132933)) (lf 70927023808577))) (node (node (node (lf 1278084) (lf 3375413) (lf 1278084) (lf 1278084)) (node (lf 97318524477583) (lf 1135030264486920288) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995625029) (lf 7231790287708884205582) (lf 51132995625029) (lf 51132995625029)) (node (lf 13429788191944442740780) (lf 9445723845626832846880) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 5838659603) (lf 3318163) (lf 5838659603) (lf 5838659603)) (node (lf 1564823) (lf 9298023796645367906344) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 8117450176030667472910) (lf 16846151899) (lf 16846151899)) (node (lf 2007219) (lf 936857579513495594) (lf 2007219) (lf 2007219))) (node (node (lf 105014166282383) (lf 878307490654584856) (lf 105014166282383) (lf 105014166282383)) (node (lf 96718788228421268019740704) (lf 9372081006510169096264) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 12986944728738600452128) (lf 8191147083631627206676) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17114816731) (lf 140751448047696) (lf 17114816731) (lf 17114816731))) (node (node (lf 125905692598437) (lf 1026927929101942830) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638012101) (lf 882803945067020336) (lf 15638012101) (lf 15638012101)) (node (lf 61029942616135) (lf 8560172040397571784730) (lf 61029942616135) (lf 61029942616135)) (lf 17249018081)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 963877535123947578) (lf 11745419399) (lf 11745419399)) (node (lf 128657491869890) (lf 16577593424) (lf 128657491869890) (lf 128657491869890)) (node (lf 66527500754985) (lf 9445471644047699640352) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5436219407) (lf 3440961) (lf 5436219407) (lf 5436219407)) (node (lf 4362477613) (lf 9297969744653746339864) (lf 4362477613) (lf 4362477613)) (node (lf 12618104422856248672278) (lf 7231844330904412749838) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16040911023) (lf 8191147092427720228900) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 3244397) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 9298275998224501112872) (lf 12953526441) (lf 12953526441)) (node (lf 123709890977949) (lf 9445732842930482954254) (lf 123709890977949) (lf 123709890977949)) (node (lf 7852564533) (lf 7305793455477668479024) (lf 7852564533) (lf 7852564533))) (node (node (lf 4362346527) (lf 1144021518205829148) (lf 4362346527) (lf 4362346527)) (node (lf 1728707) (lf 806241100657721370) (lf 1728707) (lf 1728707)) (node (lf 15101206689) (lf 8560181044298291658772) (lf 15101206689) (lf 15101206689)) (node (lf 1153060609606975724) (lf 8191291225207982391364) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13221666949) (lf 3277083) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160357) (lf 954873085252239432) (lf 128105521160357) (lf 128105521160357)) (node (lf 6375989263) (lf 1044942877702815812) (lf 6375989263) (lf 6375989263)) (node (lf 136904835899561) (lf 8560081971703559094304) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 46731190509587) (lf 3195211) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482931) (lf 9298023791147809767454) (lf 1482931) (lf 1482931)) (node (lf 14430052505) (lf 792711602964348942) (lf 14430052505) (lf 14430052505)) (node (lf 16040730801) (lf 9445615761434799013924) (lf 16040730801) (lf 16040730801))) (node (node (lf 18143888236565) (lf 3252619) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 9371846805035894243374) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 87970862596116) (lf 69825364418591) (lf 69825364418591)) (node (lf 2040055) (lf 8707854091473201627184) (lf 2040055) (lf 2040055))) (node (node (lf 123705863954585) (lf 878300894658461736) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630279) (lf 1071955128343183392) (lf 1630279) (lf 1630279)) (node (lf 59930430971941) (lf 6493992588950267789338) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358756543) (lf 8781650087062056714310) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 598023) (lf 3522857) (lf 598023) (lf 598023)) (node (lf 59926403964965) (lf 1135023667417153620) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206735) (lf 1071978769118249054) (lf 15101206735) (lf 15101206735)) (node (lf 1126030764565946594) (lf 8707745996286051516448) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 117110136316053) (lf 3408215) (lf 117110136316053) (lf 117110136316053)) (node (lf 466983) (lf 8412499016312405999656) (lf 466983) (lf 466983)) (node (lf 1117015867253129368) (lf 8707655914397899292686) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1153051262549885104) (lf 13959299114) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 18144022454295) (lf 3408255) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819325087) (lf 9372081002112122585152) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918370892693662) (lf 9932455956) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2056315) (lf 114362497499206) (lf 2056315) (lf 2056315))) (node (node (lf 1017911383462019235) (lf 963877534184423468) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 57729796874309) (lf 107764152565802) (lf 57729796874309) (lf 57729796874309)) (node (lf 134706081079493) (lf 8707655920994969059354) (lf 134706081079493) (lf 134706081079493)) (lf 70926889394241))) (node (node (node (lf 1171471) (lf 3506485) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 1117018065000661092) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308438262509879364) (lf 8559955861018387841038) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104127639781) (lf 8781695102167609573408) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10671546515) (lf 3490145) (lf 10671546515) (lf 10671546515)) (node (lf 2023575) (lf 9150485872852442087464) (lf 2023575) (lf 2023575)) (node (lf 9224371956933029675162) (lf 8781532962685419290638) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056419) (lf 999920069864292394) (lf 2056419) (lf 2056419))) (node (node (lf 105014032031887) (lf 1008913529116033048) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115288670369) (lf 9298276029010826690656) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321437) (lf 107762072190996) (lf 15101321437) (lf 15101321437)) (node (lf 9372081034554964132026) (lf 130856648556636) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8412526040113757855906) (lf 1135014320159031342) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 630851) (lf 990890336124108848) (lf 630851) (lf 630851)) (node (lf 108203214755541699262988326) (lf 8560280126788628873242) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p33782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x441641c9103929e229a470c94711c144062588558a1fb13b42c081790ab212c487c509789da425a862c41f0cb7197432d870aa15705e485550c385a20c02491c28d085a102420383fd014a43146728f671ebe10fc7b190fd1c8e163481084631b0243ec7b090f121fe146c47788f71246430a87fd0211b0204f40a180771bca42ee00a8173217543c623e90f0a1fb431404d8ce4a187430c33950fb82ae435a87cc59908c504de27c8136a157163c85550f78de61bfc3d250f58d36107a879c773067143661d0870aa18b0a3486c80a51ebe43bc8108d811ece10241fe90c5204236042168409080e0ff4865808d1ec2004c03c82590ce6248449788ed0a32146c2b1847d08c643c61f98f4ea1df028472350ed827a0a3486b50eb829601da874c3f90dad439e08d81d0a1cb0c841c250e387f2118a870c5670a31437e16880eaa1bb429c0e850dba002246a86cc13d21ad43160ae816f1bca420c86288430ce6226449250838816101c84150d780ee01ec01c8268a1ab02340098076a1a7123429650d1892214b2474c95111d1433e028804f04fe429c866c74503a2130408d87fd06021bdc3d250cba16e4326009808ca18f24847fd85188b0713b43de85830ab943167b390c384ba3b72860c58502ae13b42ae852d0a5e1f0485fc72d0f3d42f61cd803b0bba0ee285dc4f9026942e67b587bd1ed142de0ab8076a16b1d143a08560a1671d143a08556a1630bc4383860ca15f00bc2e18231123324641d750ad84f6023a41fc92f107d42ae3de855ca153157c47750a786fa0e0418050a5858a0b0c013487391ee21ca851c17502ee0c02850c20d1f95157e47b89228ab7157c20a855a8d43105c20e85588a931ddc3a087ed0a921f0a34cc6a10d32107a820c74106c241023e3c7410f8d427e3b9879ea13b0c9c124509b857e036418d82d6866f0b0419b50998b2a14ba84bc5850a5d231e4638410a12b22a4465433786be0cda830c35b070d206649f881892b741844ad509392a22472821d043059942463219088a11f0d6c3f7838c866b0af40908334a11b0af419a508b85d60b9c0c3495d92ba256a844c73f064e1d72843c4eb02d60492842c1c70715420e057812491532544454508191e2253c46448a3914622944ac487b928e21ea83fc0c70599223e4ae888ea09f18f4827507d8c6e41ee10c860ea0f322741b7507787120bdc08e45cd8b9a1c2a83ac0f908ca1282839cdbb059940e639f8327207141c63a0854d0f8e0bdc2564937818624dc166463f8e7e18fc3ae506f8e7e40e26dec737061636f2836c11701c90a2e1b286a3042a0a2a835c73f064e1c8c321875ca0d3190c82447a18e021e82828c72b20a1419e18f835b056e0e1a832c0df0a593f9639b87131fb61d3c46ed06111b922061718fe510ad20464088880859b0aec16650638e821db43e148d592aa2352441c2e30e9e220c830c95d1281203640688910665217649a885ca0bf0c5c101505d8d0a1e8a82dc89f128b251c4a25059901e252a16dc2bf05b5415e3518284a0ab1db43cf505390ba24d44a450518d021e7a6dec74f059636ee43c8942831b0d9c0c3418983120bdc0c64db99b7a36e41ea8dbaa09f1cac34085e5209b1bfc3ce504b9022228a419c9471065244649a8910a08b1cfc392904505d21d72824c73f0e520c743ae4937a08e043a409c813126e1bb2823c879106141162d5860ea087227443cc95510f141063bc87c6a07f204c44182e290b7251c42d490b92ba242a81ec2e31fca20ba81dc2210d3e184281cc7230eb920d63818300901f203c41a503785821d043bc870a85ab0afc16a42d9857e0b6281ac349049a40ce3b38333857a0cca818c95d11b90a1e3b687c4850b0a1417a8286905724bc41547a789e604d2169c2bf05a51e8e3d386f10f4540be1608773067940b61608336a0571cb43d245ef86860ddc1718fe5113517a63a1821d0b6218321c7c5e90de617ba1c5c38f05ce0e2a57acaf915de1f5457a502982ae409e01d8076a04b1cc42f25023864a0922810c1532039407e06d901d806e01da80dc4a907912466457862b1013202448c501984ce405e01c8078a02b247c809c93f1155404618f8249201f0bd41c344a38e7a128a806c03702b201da436c03b077109d613a82e310da251c44343cb873a0f2a805c03b00f1402618f832503a1092e1318078848b0914174824aa00f16342af5005844216ac306454f88860e7402983c9004e118c03b8fdf011a03fc09683630a9e06ec0c5500380e2094a800c94f10c13ffe1c984290b7a00bc1d74ffd885216f43384ffb925e23b27fcc3930b8a0eba7fbc3930852171401a83ae90d320244344ff5806a0e4c1d781f11fe722bc429c8f710a5218e4a88862903b20744314ff18c9e09bc1294fef806a08b42e181ee9fdb255449c48b3929e22ca7f5c84f12a2205a7f4c64d0ce13f9e17188771fcb257444147e786ce1db43f34fe3929e20e27f0c83b103b254440e4851927e21427efc449011d23fe48088fe9fbb0d0415e824d06653f6e232849e8fcf1d042a887e70f8d3f661b087790675068e1a281a306ed1aa63a086a91faf08843094fd5895a03f42704fd3860a3f4615d81eb05952dee39d873d16f52cde1a08343166d3f3e02a83ce9f9b0c141b84fcb8b4e17f23a4c7370e912a76182830f1539) (ReplayFast.packedGroup 6 0x1f0e3a087c2953b0c4454e433d85820cf23e5c7410f951f163a087c488e70e7c239475d8e7e1d723e4c7410f9102ee16280ba85af0afc16b460f8e86183a7ebc7431fad184e3a186128c171d0c3054fd38e3e3f4a306c7430c1918463a18610879b0e741e643c9873a0f221dac39b07690ef61cd83bc87770e6c1dd43b987360ee20efc2c303bd12b63a284ac84fb115413e46fd8dfa42c25bdc7f120d524be39b8b7a90db0e6c43648ab9ee6055c81490b700f63d44014803904b20e4c2148ea71dbe1714038864d0ce2246c48f894f127e165445e88ab08220ec427184750a5924b6349854511eb24b449788f4a0230c0408a82d101c9401e2ca90d2911b13c44464fed882a14b27d7c595016f05bc3d381cf003602dc1bd837f011624c613b830091ef23dc4984c2d873612341de4c238f5a1a4a0f1c06b03c6032a584c03d04012c163258692923b0ebc40dd0150ce108fe44c881a840f0b8c3768fed110907fe11f8300802f081c00b81fe84fb014413e808e91db1cac3d2488d89de1c2a438c179219520ee8548674907321a4420482785c6229444645a38eae1382129c9511075018621685a3086e10ec21c825300c233c46758cef107233a435d8cf30f12209c2c6902108c631d4438813d028601dc85d8c8890e30f4488983f319c5209e2d1843b00c2094c41c843919e210dc6758587104d0ede1cd83b69073168c21d8061086e33ac21c8cf104a610b42c08463221a028464e482799d23274677828d0d7633cc3d1891c80c343b403045dd89f20604413406184a6168c21c8437085a102420383fd00c23e147c385dd10e23de441c90210d76361c7c487890ce6248449788ed0a36146423e85631f5e3d5248ec38b222d21c621b828d21f620e60508e4c8bbb096413090171d55018612985a3051a10b42ee88390d761e8c611858d02f240842318091011a1adc1e8826b0d4609fc009801d200e01e425884bf097a096413483f303a20da48088387062e080c2da80611efa3e4c7c58d8b1eb208cc889847d160a1f4458440618812101c1fe90f1185a19c448e891f1242254449f892f10e222ac47682a300c21462611c2530b0e430a610cc2118460c0286bc1f70489430e12985a30bba20e435b828d085a1aec86b90c30302056c01b807904b2420c21684630142442288bc36d0ae61e245aa510987a210241fe91171c9e19cc48f893f07e622ac7ff8e44a1e330b488d91190f1244247754c2d9ea63dec8848ee0907310e4146842d1f223dfc890858d02f240842318091011a36341e88051009e20e436b8f9507ea1e248898f5a907310b42c68463185a30ac14690a721e11776129828d085a13b42c085dd201a118c89190d7217205440ae91250aae12c429587811072420e0508e50907320e412c8261202e0284707483988120ff4339891b129e20e40509082a24f0e7c20f50839a7e420c6db51258d321a8c00f8fdea247094c21685dd0b46448621c911f8142394a88ec39b00820ee288dcf8f0f123dea88ccf530f123d7288bce550f12392a7ecc2c11fb144565198a3d0faa28e2889c033080e10141fe847d0a360eb4888c8ed125e22b2886c4ed02ae01dc296801909621a642ab510389da14b2413c827026943f63bb87c69f5f0fcc2314b1f963e2c3c3ea8b22956736bc23e8fae90c3440c4304061880a0ff4119806300c22ad455983af0faa3eca878c1d105060d9425f90068bbb05e4048858d09da43f42ae90b521e20d942ee5107864243d6883811c86770b041af833aa187118c04890f1011a09f413f86a309f2004c027855b00f201dc87a874504d2056c15f90c2a1eb0244878808d0d4613e400d855b02b612c425f80eaa1e30244351855ca19b15cc28c50b9811a024400f90f4a1570b0419d433985820ce22eec7e5050d094e2d18439087610dc217828d085a42e460d8ce71ede3dd40bc8253027a43ec04890ab04fe4332129c5a3085e10b485c843b19ce10dc7b7817908723dd47b98c1f18360a342058409080e0ff487d808d01223db4009801d00a2013c135827f06023b7c12e90ab1eee1e24339891b123a24844a78951125e218443888ed04a6146428d81d90ac63a9c80490f102a6046c6c181d108fa0da418b8f510546080c11985dd1ee142ae0bc858f215543060a981170399160e2c190c0a1ff04f403b50cd8b1643c2855c08d009e01443de90ab0ab61d1485350ab812209fc046804f00a2163c3de90ab0ab613dc866490f928e243a43ac89910e943c60e781cd06420e1a868c57f21a142e62d1842f0142392249cc9390dd9305e00e8200924704ec413c01b0119168e21689231ece305c60a90b921de44347b087891ed6168c231902107a2360435d86cd21e23da47b2843d08823d8c672817921fe0234009804300a2013c015823321d6429c6f281d1015e041c413510da1de0a3487d50fd8b3213b487e852aa217007c20f50b99ece248c7af84311ec644347b087891ed642e42c7910aa19f145447488caa1733d7c21984311ec63d9c491910d1ec21e2485c8f6b086a33947b48c15182e10b4885817921560244046855b09ee433a887c91d12a2232a886cf5f051a43ec885c0a71c8d44262058409080a0ff47fe85bd1236247c4a7893f10c222ac1298003075d209e03580cd102e2544413510785ee0e12414c93f1051)) (q (ReplayFast.packedGroup 6 0x44bc6f381710272229484c512f89d602bc7b7880b212e24943c08674903b021c40e9002a1cf055c03d507d806e01d2333c42b0f1219da332c47d006610ac33386650a36444487649fda20a43b2416c1d92005000e0018ede8a0f229c273888880073dcc326807100060e4c283842b005e160c4168015006e00e46c18ea70b8a43b4453888909c6139c09a8de6905b141c7b9842b0006193403b8583805e01c41c9813d0296054c6f38d8309ce02bc23e88c7111220b445380cd00ca0eb2001cf730a0e10ac0018c1b183e3d4401d858319ce115413e8fcd011a024403b900b1ebe013c13f813d029609641ca83011dbe379c038864d09ce222448d88e713fa41f47bb90a721cd44b609e9026a24718147b851138b6a16fc43683eb1ee1160e7a88583204d430e39885e693fb10ac3c486728b07160c7fe49b589520f1a2c1c1531b0600ac022814b1bce02bc28384e700da00ec7b9842b0006092c8058ea71dbe0e647b9850121861af43d189b501020aa44fe45079eda000c0598ce7008a01b40458f6f02ae3dcc806902900ee360c7a88015005200e41c984290f4e3a9c6f384eb015e3b7c1ccc64d03b2202c46340b388aa432a045c4510b05000e89180b319ce022c09e90271ea222ac7b6911b04b244847e68f5f072a3dcc2158f750c962224283891b114e19cc1cc85111e223b7c49a800320e9022e8918f731eea192c4558f6d0166339c7e68f5f072a444c04590271ea244842158889123619c4895c5c51d4e44a601c8076a24701c476f439987323dca890c4e709ca379c2ee8f6e8117444c0598ce71f9a3d7c1ca8f7311563db42158f750c96052c0a98de71b0601bc27380af118e222442188a711ce049483e808b1ea200cc23e907587ae0eb2045c64b0856339c7e68f5f072a222448d86710b6a239c463886b117a24a445a803b077a21b423a83d10a2a022c7888edf04de24d434980070f5214f41e190751edd022e01d8fcd1ebe0e541258ea71dbe00c40ec88c710d6202c801804304d6022a889c8ab1eda3dcc7ba864b04b2402c7a8807b0296054c6f38d8300de00cc8894397872e400a88bc889221b239c28a450788564004434891b0a0e222a869c671202a43b2059cf7501663ff604b8f1081673dcc886842b0c96445c059813d2236409c7a882631dbe3a9c13981d90b8a400c86d867087333ff41cc8f70872f21ac46340b39ee6192c8869117085601b41cb90271ea20e4c017907b1ee20e6448d891f1112404c27184e71bce04d405980151b0601d444cd0ed04c6171475343999ee610ac33987890d9e3dda1cbc0451ee6192c8869117085601b40a581531bce360c273802b015e0e5c7a8839308fa231c444882d1236239c066867320fa041c3c490d303a10e5e057842b00da192c60c8c1d0076092c7538edf04e60764801886510ce40044318803107e246c4948399072e42c449f86730d260cbc19887890f161edc44c8960a22f096488d900b1ea201b40179116a23704f403d511784b2402c7a8807b22270e4c7b9842b0296054c6f38d8309ce11f444488a711ce43b4335851aa21b22ac7b6510980fa00e47535101887a11047b7817919cd43ce139900292cb1e2428d4897912e2592878c5d30bc61c2a876c47d0761434e1c18f76a1871e2435e8f76a0fb158c83e85188a0f141c3395011807a404285dc8f70d2142e67f184e7024a003444450b189ce04a60578128a15f17dc1e250a18d22421e47b88b8a0fb1e242d08f76816702cc09a50758932156a80dc11503a53fc613d8090822b044408a83009fb709ec22a80909fab18141e54fcd889e014c0464fcb885a0244046827b00a63dd421c8f5e9b7b114c8804919872624624aac3e3215d254e3a28fd492a3115485c494f8e2a36f24a3c73d20e924fe0379086927b1cec850493b8896406a128c07104a10956038825492731cec7e545ff8e7617fa300c73b0c0117f639d85fc875b0e4c1d6425780e2095a49ac0711fe10ec61c983b087570e4c1d543af87260eba24fc73d093d240639e8fda8e9b1cdc3a647518e6e1d423a5c7370e951d3e39b874e89431cf425047b78e721eda3dcc7390f711ece39c87b28f6b1ce43da412b80de04aa094c06f0251049e0378126878b0e541e2412580de0492165c2bb05950b3e15d82ce810f01b404343c3872a0f0a460c3411f99229616090f28bbb114c2ee4897914a225a42fc8a510bd20de45288369133251c4604885928e2212405c899101521ae44c886a90ab226442a48439132210a416c899105922f64a888bc90032544400484f92a2213a471c90111c5236648088d8908f240442348239202208a483c935120d249e4aa8938920b25544a948f192aa2412448c955112121164aa8844900724fc40148b7927e22da444c94f11111ffe4a787fe918b253c49348c3929e23c2376c93d0dd9230649d86ec8823230c20848bf9182104245ec8bf0821222e4628410911322f420842e391160b8a443c88905c5221644382e2900b22141714011900a0042400c8010021202e4058010900f201c0084803900600423ffc7ff002141ee1c983e30b7a00bc48ec429123941ae3a1907aa08b1d0c83e42878e820a1a31fc3270c7d40ee3a1903a8c5f18bc82250678fde419a802c74320093ffe1f18ffe879f0e741e743c7873a0f1a7e7c39d1f9d) (ReplayFast.packedGroup 6 0x3d4476f847d011a109c03881d9082a44ac09a913e8767000c128914707663ff467390b7002645240598f5f089e3f3404783cb02ee18143038282816745240018251080e3a9c03d8edf03b201c48148f51072640846c18259216e005461691471e22012c584900701661e9c7ba8de7228224d28a4c3f107a240a47a8839304a23d7c0258595200e432c0e68415099614b2803c00304a2101c753807b1dbe076403890211b0609648a38f11045630b40ae817902de3dbc6f380af09d6201c400880310a6205c41e81ed00d6030c092440784ce00e403e43b3800609448a38f111ee208cc1d98407205201ec80c8f511d4e170c3418afa8767000c12891471e223dc46168c1b183e0ecc7fe8ce7089e014c814807b2032023c7a882591d4e09ac76f81d91fde21344299001115e400c201846c9ffb000c12891471ff930b60018251005200b403e82671d4d0ece1fd839b0076401c61684150765451e132807a879b181c1e650ad88aa42b232bc6590cae1c2a8a2c73305b543ce32781d921e52236446870b0cb2107a89cc64f11791e6e45e88f2881710e420544f1847e01aa203c00304a2306c60f83e31ea21654803848d0a6613c427783b50f36101a88ec5e122392c261eb8f510bae12341da40ef96120b5a074c0ef002a03a2897c053089e3f34047827721460dfc33fc11b03a50ece2e885df07662234298867f083d449e27d870a8f2b1e6c3ca888d224e1c2a880c35d11490cc6213833088d70ee41db841f0ba2177c23584f70e152106227808e8ca30f5423c4583800e0f1223cc5c3075d0cc623e83ac84a33b7c001858320323a9c0a98d830056055c7b6814b1bce139c057806f220204f43308c1b1832307460f81d922723d7c22780531f9a023c0ae817904d644bc7b78841107a3f8c429886911ce0944801832f0662100c206864f0ca2200c7ba8047009209f485690a31e220c0c115880503de07b4482871f124e11e428d85150ace1e3289cc0030b06406475381d902a6360c01581571eda052c6f384e7015e01bc880839500961ffc401886f102a213441e8865225e057489c8f51084e11f489551398006406475381d9005600ec8a191391e2221b41de822b126a0f440358f75020e115404884c304d607441b482a28b07339c8a28f511dbe160c7ba8ffd0d66000a8a2c0031ffa450e132900aa28321940578802a27f02bc6f345d586c21de43e545cd8baa173289ec5ab0c1944ee046804f060144e62da85d703de44de1188f70a26b12541de5101a2023b7a898c6c50bd5442612c900aa203442475381531b0600ac0a58de7015e055c7b684e700de096412d81d91e22402c03c8f5100260e4c213847d22563d7c8988ce7089e3f34856815d1eea44bc3279101226720fc208513184b24424753825b1e22402c7a880030b061acc7ba512b8726012c1eb880b11620eb2884d0190005160e0ab8f6d084e11043278582a1a7114c2ae4fcb89d6231c42181248927122c249870a93fb139428a48ab878620741d6440b8b860f54205481d9166229a236c5c307c60eba205c3af0bee229c45983c4880f174438543fd91662052030c9fd2131002601c826300e9000e76f806122623dcc03091090006409c7a880091eda10241fe912b03ab00cc86940838b161572030c14b1bce054c6c180af027a00247b68003085a102420383fd1ee63b7c030815d220244bc7ba8841107a3f8c2af88692026239c40e8f51073600ec80582590106339c0bc81751ede10dc7af8053011e09ac801867103aa16d401383bd080b11b405d408388161014041481d806611f44554083807600ac022880303b23a9c1258ffc80c3000c0418ce71f963f340308f108107054c6c1813d00123db4001840707fa3dcc2208f75103a3d44019847d010644bc41e8fe32026239c455d0ed0a3616f43c48f710d6a3dda40ec003080e402c041912f1082157c40e40838106000a40ecf73000610ec7af825908120ff433885b507d221b2045c7bd0aad00268148f511ee6055c03b80391d4e1714009807b04b240346c18003001244047ba802f085a102c204840507fa3b7c13481d9215a339c21f80451ede05cc84b8de70f0202bc33a855f100d0026001842d2196339c220843f1eea022c7b740039dbe20740048ce7000605740b78de702f23dbc27588ab1eda01bc8138f5107263dcc214864d082220fc84c9131a03a360a2d1c5a10b4542660578143024922662e280af08520e4c037864d03b2104446388bf107e2154809812503e203241d8481d8006002467381791ede05bc6f384eb02ba3dcc0ab912f1eda10ac6f3806f107e21044348edf0c9a10441c9800f072a3d447af900b00a6113c12c808f04d6400a004cedf0006057484c881d1ee610ac036864d00123d441c988c7108644bc45f9013005e025c7888f730856408403d88991b05442612c825f221144be09e814b02a6379c6c180af0249207627384e51bce05cc7b7400980763dcc3269099085601b4001815d2042409c8058d83027a052c12c8de709ce02bc85c8125123620fc208800f072a002440e8f5f04da3c441258ea7222619c284ccf6d1dbe439c12c8f730c9a40a47a8802f08520e4c022815700da000c8068077002a00e475385c503b24264463888910aa229c0f78067075d42666c18edf0c9a3d44214839309c6))) (q (q (ReplayFast.packedGroup 6 0x448c7ba88690872222a059c39b19ce114c05680371836307c24a83bd231e3dcc2ef85d1083e02cc32b45d189ee13d42e851938c9a097433891918abe222a8c7c0ad006e12541db83f71ee245b41de85b500063924805825901423c441258ea71dbe00b40ec864d231b07bc428891f0ce1462e27b841ea31300d42e283b0a30f19344445185916e22fa8c1c4ab0791460601b814f00ed4346276815921a145fe0fd82d4a2fb193445e50c5889a43128bdc64d04ba400a8bcc64d20052a4e2138a93075945de0059002a2d3054403b4a97884e11f41988a93a222453a412c7890ae6147240cc30b0e950e9617d828284af057409241e38b7a2472056cd83015a3d4401980031c92095c7b69169002a00e475383a501423c440f1815109e604e403d832d0c0709641328f731dbe10a42e2864d03b209541d4c861075d078e0018e4901423c4412b9169007200640098f6d19ce360c08480ad1ea200cc1c98de700de02bc0f1804b00ba3d7c2278fcd011e09dc13c827b1dbe3dd432785471ede062c89f84eb087a0bac25580fb1f9e20f442188c7079220a41f880cd048e40141d48a968a8f13b42548547083e164e2d783ce8a8f12a48b7860d079d078e6c180af00de000c72483a504ae45a401c8ea70032004c7b68ce7021202b47a880330726078c41e8865227e3dbc22984ed011e107c13586491dbe076480187ff102a209403581e50195078e057806f103220a40f18802874b095c8b48019002600547b68ce7000639246c18109015a3d4460d8c1f07a20f5c1f18f5f1ee224ec2278fd51ede0f2c1e48f750c06129c1d28de702a213cc3d38139083e45cc0bf877b0b2612ec3e58a931eed0e9612b9169002602b47a883d71ebe0f44673844f079212641f18f711faa3dd400c893b1ede000c7248d83021200cc1c9806f015e44fc41e8253108620a44798547074a03328bac4290759095e67380ad1ea2360c0018e49084e11f412b833107a20f5c1f18f5f1ee2113c0298fcd1faa45bc1e4815d1eea3dbc24c84e50ad2453c21e85431186239a12bc0031c92028478880ad1ea2360c23e842719ce042401988af115a21a44158ffb019a453c055800b015e3dbc6f38453030213e40488ff1027609ac7ba832d1dbe193c12b516999ce360c0568f5100660e4c0018e491eda45a42278053014201dc03c808f1e22054412c826504c6379c7b98edf1d4e01bc05784290b8a076489188652026200c02f83ae95271eb454951738a5e14b4396876f0e1545c61f88fd48d4b13b4254857f079e1a942ab516f873a0fc449d516d846208cc753916b84963c428b4cf6d1b0602b47a880330726000c7248f5f00960f5c050807700f23c440a8826504c6379c7b98edf1d4e01bc057842903b2171440588b1075d44fe057913e86c31de41b087c4866300cc1985167920a1e3289bc26500f102b689b803b0736000c72480ad19ce113c02980a100ee01e47e6808f1e22056c098812d04ee098c20f80270b66077a8b1c0570c1a0f1a056d1371eda00ec0018e491ebe0e548b18ce7015a0edc23a80a100ee01e4788815b0182099476f8f6f1ee601c4326843709ca10ac2088ffb229d445e27e84fb0ba103061cd9164815b01fc7af804b072a000c7248d83021200ac89b8f6d00760e6c60c8c1d07a2028403b80791e22056c12c826504c63dcc7538edf08560764038864d22ca3dbc2728569018210dc4458889117e0e644348815116e02b4801825500d60f141088349045e09d2060c64d00e207642158395007610e488b888b073211d442980c1077a16d40f85165830213e40468091083e006c13c914b027517462e885df0e15458e7af8395226e3db401d80031c9210b4673845308aa3dbc7ba84e50ad2458c1db847522be445e03c82651ee63b7c215864b00e2445a8b1c4531ede139422a8f75085a012c1ca803b000639241e880a100f23c441328f731dbe10ac3258071117e22dc85783f71ee1339e0018e49012a339a40fc8f7103d44de01d91610006392489b915f81423c4289bd15f1ebe012c0018e491b0604240158395007601bc057824b1d4e3b7c0ec8801102e44da8b0c48d07d20eda8afcde702a2409a89bc03b091a0edc1e883f7226e01aa8aec03b0495456e21e8690a2b33f8c88651578e56179a8aac43d111124c60468931011d454e18d82d6a2a3060c0c2830092630d8c498514f8ad227f28a6c13922971dec19c514989da14aa2e7c3b70772173c2494547887a000c724816109d6231c2a3864b0f5a3dcc3608f76a2830b9c0c5513f82c2437e27581248233046486f512384d609ec7ba8edf2243193c80150af887242ba46bc90711ad02d6232849f0906235446f40b3816a02ca803c3610ef20ce27fec495076d181600e8202876718b4355425180ae0c02059c4a508e5000e0018251228e101c3028f6d076609147fe8ce7216e452405980131ebe3f542278fcd011e05dc584c215050518161288003228e18141e88b091ebe3ff4673844f00a63f34813808f079605dc7a8822107c6448c1414fd5889a3f52616c5670a252c261e8800307ba0f5c7b88f510c0f175c436460584a230b43028f5f1ffa339c8908fcd2042409c0ae816f1b063d446f3847d084e426488283ac8c0b09440018c2d080e3a9c1ca804b1ffa339c803902100ee409c6c180150026) (ReplayFast.packedGroup 6 0x1b147284f6d9eda40a47894f6f89e604e27b6d0291edd10d6005843507ee40847224f51a042391a21ac00b086a0fdc7a74435800610d400583d1072a012c1fb8e451e1a35fc76d802b00e202646718f511ea63db422e88cb11923dc444491130c9a3d6c3568f589ee3139c2728de31eaa17760a585dc9edb304c60785630aca15bc7aa8f5d02f2114c1c1809103a209e413b81138236044c1804f5180e2304c60781570b2a02dc03d91470012378c12c8f591d4602bc32681d90732201c271855f0ce63c463c0852e81171144045441188223b7e7fd85128f0b114c0bc808c8ca7114c8b244958e0a197a008c173039d002e00183fb0022002c81087848017000c32980a30162002c24a90211c691256001802d0462170481091431ca1002e76f8495007638d474b8153022e002c03e4edf807640841258e0e902b2224464465381464084711401187f6000c0088f651e2e36247728395085e012c01586530f0b028c727465380e200ec81491431ef6409c1258f8b0856052c7568ded03db02bc273839880230fec00180111dba3c3c6c0802b03d9170612f8f6c83db00ec8a1900b04963d9c12c8ea504623db2008c00301463b7c118802d0096000c217839507f60f448848f5100e207647b68f1117de2fcc6b78e35204e40a409e814b1e26375421180af09ce201c00887ff1006202c45f8853107e3fec40a88c91176194c0f781ed2162049403583c507861704164832f01f2031c2fc845d110a146c2b787849e23000c01682311eda0764038804b085e0e5404c9027201604f41328e511b1633bc814814b1efa37bc21180af09ce004440188bf107e193c0928f111f213dbe8a18f7c9edb109432685bf0ce207bc42ac85512493d46025842f072a3b347118d5f2052450c8138ee11dce04f40a5842b1b9201bc05784e7013233047a88fdb1dd23d7e857864b23093d46273815d02f204947718fe30aca232422e4edf8006028c0258003085e0e541fd803b07a2360c0388edf1aa63a5c707902922863aa48138eaf085604f40a5864d1b8202bc2738099117a231c65988b5108642bc0928eb11e2305747ed4edf87f60f440018edf1ade38d478890191e313c46038804b085e0e54212864d2052409c789813d0296375405784e7117a231c45a88cb108642bc1e1845d024a3c6c24c85630ade15940ae8f1d1e2a1ef42ad4edfa2ba0fea6c1cecd04963a2a21ac4351b0507be0ec81ee9d4f22dc4664c19a15a014460c4e498b1615626f3c0af1f95360e21784310866391c7b48f0f19ca3d8c673c1791fb530760b787a6983705e48694c199fb609ec851837f04760ae2430c0a300051e2e1ce90c48c0700d443081f083c70e4c0f141f188523fe2005c1fb01d1000e005813d203a000a0a7d14d083d000e673814f089e0e7400580031c92360c0a28f6d027e379c09e807709e6107c005813d002a1e9c09c817f2295053e0018e490016360c09f8de7028a3db4279814f1ea200bc09e8f5f07ae07c400a803902723a9c19680a100f6180c78841f1a1fe002a0a7d12d0015049e399917e815b42ec445400b8016407405640b1806e44d2005c003015a053c6738127016200dc00581f11ee51e164ab878c83e3113c029839d1f9a4064047807906c609940c582fb01fe040c7e78283004e18240ef40b384de02ca005c003015a053c0f88f5119ce049c227805301623f3404783630316040c7e783c907e2002a0f8cc1b1ee602b40ac8f6d08563b7c0018e49006e049c0588ce7089e014c1ce8f6f0ad23f340f882fb01fe040c7e780270b62077c050916a8b731dcc8554127815a000c72481271ee600dc03c826522bd049e05681591eda1e2c0588f6f1ebe053c6f380031c9205842b48c19183a012c01783d7152611dc23d8edf084e10dc1ca84e700de193444488bf117a231c45388e7116e23cc42183af0a320f142a281270b7219ac3c28789069a249c059895f0d1a1ed23c5cf5f0f163b7a60fc49507ee0eda3c5c04b1ea2307c7a880b11ede10dc1ca80ad029e379c0018e4902c205647b6856909ce01bc01b80bd18323074215864d111222fc45e88e7116e23cc28a85190a8611d43c2878b09360edc24283d111a60fdc1e288130be63dc27bac5b510d902ce037864d118e210c4358f748163339c22980ad02b23db401b80b31ea2109c01780b100a612a48b783cf1ee2002c7b9916d1dbe45dc12c82671d4e076423685c30ba33fcc0f7400b9ee23ffc45788a710d23f8c76f8ce700a60e7405681591eda053c6f384e7006e3f34047815d04d60494055800b004e45ec2f4827b1e2102c60598f51005e02b40ac8f6d084e0e4c6738453029e379c273806f00fe000c7248c19183a3d7c02583d701423c4476f917704b209941318f731d4e19340ec85c50ba20ebc0ae88af114e42e442988690ffe10e40f7900304aa02c41178229231f0d2413a5177815a44e601b8078a22710e489c418383060232059c0ad02b23db4059842b183f3dcc60dc0031c92028480582651e2107c66738053011e09ac7e6815d2016096405681591eda053c6f384e7006e02f40018e491836306460e8c1f0c9a0284788824b12623a9c181802d22260764801886510ce214441f8ffb03e207bc09281270a2a1c84166822901620cbc7f3512384a6218c7bad177024917461ca80911fe2)) (q (ReplayFast.packedGroup 6 0x164490c43c580960f12914c58108c5489e1d691110a25489604681d1009e01448535223895e118a910cfe7232d487e3169004a43b05bc7e6521b87ce0eda90cc3ed08c5463e0bc8fcc8dc70e741f4893a890f096403c4255a31e0952240c4870dc612025b7c30916dd485e07c8900a42b142438c8486a4271d843d9521186161d321e6c0570799094602a82509f9705447e5520f8f5a1a3a906c94d0e9d482e276844b0aad254e01d83bc89af254c26b4049809240fa904c235240f414c3a752058c461d3a901c4650905081e2d38206a403014c22783c8a3ff0c841c451fd8e9e23c44a14605802618128fdc44508c541de1909076a3f336ec16751f786be0ce2010c021040547d62ca81d2a3e7191412243c388760f0a8f8c449011947be389874ca3db15441b387c8997747b465a8cbb0b7a32f28f6d1ed0b86171469051ed99fa16fc67d51eb8e6e0c540798884a32709741308e8a8cef01c48c94275842209d2337c66f080619da5c8c0a501322e421f2c3e507c230fa8f4c69f0795476e1f291da9fe720fc46741f39fe607ca8f3c7450e7e136a8f2c101004d25561c989548dd302640528cd486a3257439c835123561ba481f51e390221bb28f0c95d11f5477e14a820b0bdd4776026843b010d476e1f183dd1f2d206638a8818a3b316f42df8bcaa3af192c2198888a3ab014c49d51d391520cc28e8c4e5086222f28bec07122f90cee3b9833aa39f13cc0a880770a5e0054858c139216204d28e6c44908c5472e3d68544a393005403b414d829a1e9a1e1c04d0785471e1548fdea38b0fcc8e1c03b076d42662739098a38309ac7ef51bfa222146a8dec17b03a146ee1d691110a2946e621083aca36f193412a51b580960f0a8d9c01b09e6054409c87a7216214ba8d8c1fd040218e482451af8e221d228d6c69f044218323b8c027214a086c180476f8ede1dc420f51ab86a21ed28d4c6171271469e13f817782ee02428d2c1570a59468e38a874ea3431da4846519f86aa42aa8cec7190a221e3a8cdc1c7071121060298840a3331d843da51978e320c3c83f51959cb61e2472f4e719cfa3a043c48e70a30b1f941b286a3050d45de389810f20b21d328b6c7d322d70d1c1b951658d3a1f228a5c34506e544e634c87c496df031c087433b825e0cea5b4cb6915fe2bf430b8afa96d32da4312861f16cd2da65b7861b16d14206218845d21021502870c34521ab1f74188874d218b416c1b94f5f8eae168426d4f5180260f2a788c4e521c127f62768451083d24761ca8f5e9177159422e4809901622ea05bc62b101222e2005c00300160e8c05b83fa8bbb0d9c3e541cd8ade117205bc0b7085e10cc78786b91ed102de01783d1016e3b740518f0f0842391c7a88d8121fe3a940e68f61066222bc2af85dd0d8a3d9a2eec4212189073687f8ea500e20e4c0ab859500f6451c12c8f670c9a07c42e288af114e157c444867509c63c4205bc02f08420e4c1e8804b016e026405181cd1d9a38d47898cd300e240846b78331114e1774444864d0c9e3c6478d901908aa3a5c0ec87ff015e37540a5816f21a9177627384e51baa177478a41cd809600bc210839307a243fc0e6891d114e22b47fd91392296394464e826500f201ec00c8037027a34fc0ad847d0ca639342b289fca2970e4c8a5807122d622243279164a2d7139c272916b00ee451c00c8cef1bde194c7c2516b82961b146f751658d721b147c8514b8d8a3b9a89cce4b1dc23df4754902100e2451c0ec8d8502961ffc0578de8923b2474198914b1ca234fc1329138a29740843628d8a923b1b147be41cda1fe00bc210839307a2073445788a72026157c466914b123a01c4326888909ce13946c185c51c1e3aac6e085dd1965360e22e85030cd9247621083931c46360c66085c50d723ba4325845d123a159412c8ee300f2114c0bc90c8a2973b8475490c58c9a17147d7c25f0ce130762e28eb2839b07c47548e0f066240846a940b7809600bc1c98099014640348b288af114e404c2af80b7039a3b3471a8cd31ade3c640388157216e406400a8e9703b21ffc0578c1d1ba9073680690ff218a45ac8b6807103b21ffc05781cd00f609947288c29184e33bc7d78dee839b055c0a88db6816f028c33080b721f638d205bc8cd01460264017842107260f4487f91952296132c8bb85c51b06383c5e38bc9196601c43268157039a02dc0bc88bf1b8213ac7555177a1fe0e4c8c2815703a60ad403d514ba1fe028c017842107260f448a585c522ed46561e8856308b9452e6c180710c9a452a8bbc39322ee055c8c2ce231c1e45fe326825f123945de03d853304b21e0433b516588420f441d6847522ca45dc71a8f1902ae165403d917b8d0a14ca8bbd1770b2a3dc28bbcf7102ae42dc296807b228e004c1548415011e33ba8b6ceaf1ee6383a8b5ce231ee63b9a8b2c3d108420eb423a839303e2360c038864d229638d48afce97229b00e485b514ba1fe383c0ab807b04b2165489ac52d0a66138c3c0912d9112442648d8672a1ff00e41254d839b0600e474550d3882e1a842ab83670f89431669f8f731b153db611a8f6d0b9142c61af88a49ff305e40e84fcb89e614b27b6c8f110b110d601b815900f9002e00180a30016000c21a8423084a3db47228f0d1ea63d647b9c157228d3db67b68e351ee3) (q (ReplayFast.packedGroup 6 0x22b441588a71fc622bc439824b1eba00bc6178c3100b604f40a1807b00ee43247c08259002605740bc859921f23f7c8e38f8907a209ac78e84eb045604ac92c82a3020e0d04068806b0592011c44d837280b7202472a90211b1e02bc456882b114e01bc1258f5d005e0e4c066805b0ffe0764775416580de202472a824b1eba00bc1c98c2f1862011404b80851e3a04f40ab815321fe3e046c78eb3084e11f427380af21b2229c4568fe30ffe20ac7fd9099127e075c066851502ca05a408591fea1b3202472a808504963d740ab8f81084e02647bb80971e3a43fc759802f08da4a3a7b5c4e50a3124d6029916e907b0e7c86c4809814602847bb8f1d2546028478e8eeb01463ddc87f8eb30c9e092c7ae86cb0da23e4c7c7825f20f5153e03c844907da014c91d854f1f9a0f2c10d836305521a7c14147a782a213cc2248077029f005400c87a702fe053a400c13f227d19de13386888b8300b42e0465387ea42f2125ceeb126a20047c9864d0496110c1f384630ac600ec805902710da486c12c813d0b6a11d42928f81085619c44908ffb0ca64a9428a424b90123e2433b8f811ed6012c1ca8071007640a480690271caa363c09e8151014200ac6f98f1d227e02bc125883d1d66076440148098cee3e047b5804b072a01c449a84450b02118c1e883f5007640a480690271f1e39546c78151014200ac6f98f1d015e092c35f8eb31f2a076440490ae8cef3dac1ca88011f261934038842b0cee409c9508cf308764a6c44492a589ce37ca950c07110023e4c3268f6b085619dc94f8f89126a11141ca92a11caa028478e80c11be6139c444843925471afc7ca52a1926a0fcc92f529f872a139421b88888cef409c47386771be6194e94d8cf3027a20047c9842b126a0e6c01d814b1caa028478e86531f12453c23a83f3076d4a6e04a814b1ca919de4008f9308563dac025839500e2139c33b8cf3012e025421d8f1d1caa00ec0a9824b1b1e3acc01580af073119de7b588e7027a139c49a84490cee3e544008f9308564a6c35f8f1ca53b15443e3529b923620047c9864d126a097433885b525330fcc436467790023e4c215804b072a01c449a84390cee3e3c94bc3dd123919de21583f508c6158c36885151e3a11d433b83b58b6a0ed249ac8011f26000c21280a30132029472a8cf31e3a00ec87590292016409c810824b1be63e0412c813d1b1e3bac759802b0c9a17047c786b91f2a24d448d86710b6a21b48adc3eb001524d621984e700de10948eb90b9072a05747e68f6a8b8308c42e04801a2b600ec94c8f8f22863c7494b89351ed6012c1ca90191d6600b4775807103b2028472a902121d6363c6f980af100222d485786b11f294a661fa85d707714a5e49a8f6b07a20f743038f8e926b24d48adc003014a402c1328f1c926b0f9c88e8eb30d963c7449a825b1dd524d694b86cb1e3a1ac47ca83e70d86110c94c911d1d6608ac1228acd1f2a3c74775828503b2193c49a805310c60f2c37189290be2456c7c4529984de3baa94bc3e7252b1a0c43645d18ba20eba042c32d032602148138f5d07c64a3e94a8f8e810b3954042832d8132000a042d0271eba0e4c775806d204201dc9478d8f00f6005401480391f02096475984270662011404b81d9115e229c8098f1d0ffe21a48a380af1f2637cc32691b722f20cb4042813909c622fa949c03b091a0eda947d28f1f263dcc949528f82ae01dc01c8eb321ce09648108d8f006610a42e292951f1e08c423688af10a64a3a94ac6d12527025c78e529189ca4552947c1ef1dd54a361ee90aea4bf111492f4fe1815e3f828ffd03f11f602642bd4897837a47fa3dac34d0ed20ccc44b87b4a2db4a046dd8818a19301dc22490c88f1b1d843c6916ca5171d9c3c751538e3e0b3206fc73501be454a944c7110c4a4a1e189874aa50b124416b526f869a49ba941c19f2295228e07a810e900f214c403478d91461e32940c715059549fe18b927d8e5e0b52908c715242149ee3b3908ca4f30d943e452778fa649d63b087b683db00c40f652738e9a1e3c4828942a1ab1c3c86a52718ed21eda16cc3190e6607e416c526f8ed214f43db526d86b20e22935c31d05ad49a618e872905a9477680988be8fd70c8c3f59060a1eb0c840e190f491eb1efc0bd855c8d2b1a5447a85409fc305ac49f8fe123b901260ec8934808f011c024526780a6009a932c41b0d5547561ce91d4a4c7113c0298fcd0792057424c8542a4c31124920525f8b1a118a438c45310e149763fa81d2a4b706e403b5259a16e055c00981d31fbe0da413582a2a4af0c6c169525583be009a91bc05311a248dc47b840f0d1d26d622589b4a4a712a490551d188464742928c04d215d493e31d838ea49b09ec4204815902a1172925c729213549260e28076982f004c60b524788720f12850c43921420f12922c691126721ac49952438b56182a920c59f08c54866221921887fb0ff4035523f820e158c0e8523d802601e291dc0531fbd48e618c82d29fab014c7ea520f8c9e483a496c08d011e0574135892ca46f113c46888c911ee230c2a2854102ba126404983cf04d617c434a4fad886610c47d6523586160b3a919c43308420cc484a81cca4630af41a58826a45f08342ffc5a70bfd48b6326907aa3f7161c8fd51b9805e0f848dc522b8886) (ReplayFast.packedGroup 6 0x3a220ffd0b71e25008685b90eb180a300c79d8ddb1da643648eb864d1aee054c03a825918063014017907b10363d142da85c51d3e404416881ff00414bd60528f1881cb023400d80e5062e072a979c4e708fa050c28a50dd8b424372074c15305a203a2978cf3d1e5a17dc7a052b589ca22ec46588c922fa4ad2896c4e722594bbe3a287410ab54bb613e8a9708aa0afc18b90d8a0bf402482f52eb8f0211d429951a38b86096c8d152e9917a24a2973c26b2225461e0389186a0bf417c0e848bb886222ea972c21504854b8e1ab8386a5c30d5c14152d1a5a2000a96fc64b0872222296ec64b087222f296dc7fb07154b661ad87c8a5af3cec8bb8dd8a5ab35dc8bb8d2ea5a712648da52d1814a4b3e0518e348d4b0e7435252cd8c9a0974339515580e24552045c4a501153f460378fd0a59717c4964c05309520f3a963c03303c54b163258672a587103c45488e90756198c28946a58d4a27f2960c91112914afe037917e921b249c486893ca177192c958491988722462301c603251d24662fb85bd0c9610a41d7881b123222bc14790ba9fa3139c7e84239847211721d2c2f707494af6457855f0cdd4aee0378de6a57317142e852b78e0a179270cc5c50b7a386295ad1771b8d4ace2e29280a56300d42e2826110354abe15f82c3040544168828800a55b1344265852aa55710bc2188f2ea55319343258ed6a54f07d491c4dbb9b7633ca952c03508f14a862f892a0a54716d412c881aa543191c3ab86daa53703ec180528f8c9a097c41652818c96206a93bc35d050549c62aa87fca3bf113c8ef492388a606044914fe984ba3fa292cc64d03de215433a523b91de157c333512d8c9644b286dc2610c9a436a11ccfd1119107fe11c81fea1b748bc86d882ca26701bc27591331001453e0a2914ea46b1d5c3fe514f88fa453a8bbc06f22ed48be2e282610ce104ae7e6812b1081483e1ac8384a40b0f841f183d71f6d060e02781829263014449851ff80a63f340ba8930a3bf1d0c3a28053079d475e19891052131472e21984311f89471e1c18046a34f170c8d1c1d90ba146863a183cea2430764890519b886611728c4c439236945fe218917789d622228aac4e50c9e45528b6c04b10a144fe219842f1f7922964528138a277114c0c0808ca2571644297512789fa449a889c45302f20242876c019004a07f2870c6f10dfe17aa86cd0a3227543263a281030601308e21e8c228ba300d42e8478d8fa61e3285cc30d23bd173e1fb85cea00700bc8954061806601820eac42b03a93fd603790b89fe310f49074fd1884a475a7cac31522ed3e4e38790e09f1f01c488941cd88660732205c03508151a9622586a48183114c0604665881e19927c4c30b22d93e0638b8fd091eb163c47a4f778e2248127aec25d24593c7618b919a8ca300d4328446d805a11b2775c03321d9253e15d894e912f0d6444b4eb386164a0272ac34724ed37ce1a692709b1f186c9174cf38e2a48d260fc03f183d30c62149188985f0c2c8d14c1d869a468254bc455234d24f630d893c903710a440d83ae9277114c0c2836501252196397909a8c7f1c9431f40ef81de005a428c3d5215d20261ab82888a8713942a144038ace472a1bdc7330bc90b261ce893a82e305c41bd81ce849700fc7fe40cb8212032a0f8c42f07b60f120ebc591239905a684a845c82cb051454b412b86c60a0a076c5d9040103464a288928157112c20f408587a63fda023c8091caa011c6f9814b010a33cc0b790eb002a004c02ec135082a0232023c8091caa092c7ae816519e6011c2018429084e10847c98f811eee406487390b71ee63acc12c80131e3a3bac7ef86c303b209ac7c790031fde016e4288864808f059467988091caa092c7ae804708ea016c457855f00ba3c740528f77204211246c7847d1f02055c87390b70b3243e41fc853304b200e47c787810d0a3acc2e1866f1f2501760b28cf3008e016c457885304963d740178eeb01a23acc0558f9300ba171412f806703dd02ae4048e5504963d747b99021015503464048e5504963d7401c8009216e054c055cf8108fa363a02ec16519e6011c02d88af10a6229c23a806f101239541258f5d005e0e4c0ec85c504be07bc7fa805d058e1ffc05580af1b1e00dc0a980ec80b7202472a824b1eba00bc02d800307c202941d78f1d0256363c23e8f811ee643fc068412b9012408472a40d1983a3e4a02dc475101239541258f5d005e40842248d8f08fa3e042cf815721ce42dc87c853300720f443428eb303e23e4a023c16519e6202472a824b1eba00bc02391b9075a3ddc1e89260808f092c7ae802f0726229c023800307c2029478e8eeb00b63acc0958f8101a204f48a38f930b8a45fa095c0a51e3a0594679806f101239541258f5d072642dc4388f7300263e247c990ad09d6475c7ca40d182ca33cc0238003014a3c7477588ad1ff6229c03788091caa092c7ae839309ce145422c856511123e24327845302f23fc47ca405b808e000c0528f1d1dd622b47fd88a700de202472a824b1eba0e4c01c9019001242dc7c9813d1f021934273888908b21452023c8ad1ff6059467988091caa092c7ae80471d6600e480c901700ee42dc7c98eeb04b204f47c0922d09ce3e3c28a856307f24732023c8091caa40846c780af02ca33cc22488b1047e))))) (q (q (q (ReplayFast.packedGroup 6 0xb4401b913710c21a3c80582591ca2000c2128c1f016216d46df891b11664a347274f718b6a002c436468f85a200dc89b88611ca2000c1ed886121fe39148e88e0e88e71a3c45c42d190c20b448668473000643fc43082d11c1e1084025840b1ee2393a866c2651ca10b46001886121fe0b4486691791c9d433687f88611c1d11ce8058e4485a30f6c70791d108e6388c1ed91d1084a192c1df80711c8a409c0ad80c1219a392c1688e4c88e711cc72251d1a566097c711510f8846474446588ba891b44ec0ad4473891a0fdc8e140b9817211ca0e6c425039a443c799528d80964a328b6c161100213ac9524ff191ee3fc205bc3d70b8617dc11880b722d94bde48d8670a5eb3d5c94bc04b08724a5a799c42b1e654bb6756881d9ffe20748b652d78f123a220a7d16909e605440a752479cba45e62fb83dd046216fc05b924687fb0f74025823107fa42ba0f6c42b00e207b2495c313046904668aa88e7023122de2728eb88b07192c21c8691125224ac43188b70b0645e247cc84311f14916327924522414b5600390aea5a716fc59849d793ae07a44f152d184be07ba282c50507554b0e8aa88a691d3108447452bd82b616040c5418388a6060a959c03525654a9612988f30a892cce21e9132875300d41d49120907320e44164b3196622b5430f8b3283e74a942e181f28f431bd43d052b58a421a225dec3830b36074a5ddcbbb177a0c02347c8f70d1d20d637c8834a5571e7c553c6f30cbd12260318aa688e7122423952a389da360a950c23b046e0c0291fc331115a3fec415847d23ae02bc979815d247e0332904c837021d440e2c09102887710ec21f8f62a31319343258e30a2930afc16181fca1bb11d469750cd9c96391c94f8e4ca18308c40f750799c62180c70e4bdb857e2f6a808c05b03dd3fe632581e29ed713fc20f4f5f87c60f5c77e4f4ba22609e42c5817925de1e1402884531e953d3618992089e97044c86c837f1ff13d1e2b5845c9e8b21e483c4f4396fa2e1c3f08b589e7f10fc4444f338f124b12798d04904053b662e28eac9dab3fec28d46fb8df60c02283c50706613b463c08e9d8b3214ba744c64b0cd937862e285bd1d59377e23086d4914b00544524dd98b8a4af47fb4b4d8fa61f3c5a64dc78c9641ea6dfc64b0ce1360e254844b0ab135de3c490cc9a5f16048a441198ad23daa01ec03d0231301621b917698031cac2f641cf8866073a5edc31706011d6e3ad84de80c3139c0304b9f80a6113c1e58841044204aa02ec05d21d5095e12c807483ff10f48bb402180060f8401041cf8c961a42074d0a90cdd0086968802f08420e4c01080e9014a073c0098039006e01743c281ff08622e7c2b282570c96117446588c911520cc496a42579bc23a846be82571fed2e7e954802f03fe10c42108393173e4b5c40b8e9c973f10c401784210726439c2ca815704b2206c2e28dbf00de45dc89a88a708ea46e240bc8a71fed07fe1c98e9f1e92376c7fb85c50c96229c40d8fd104b2439c79d41cf814a03a401081cf086243ac210839325524ad40ff41cfa1d60294074802108420e4c0ff8b9f08662f6c22e85631e2a4aa4017845302f2463c3c2911300860144135828306ca0d5c2ad855d039e074424c84e302a6041c25f807904b2206c83d85b51802205c45a892900d64624348822725423cc2600c393115245f41988d5c97b70e4c46588c911523f441988ddb1a5e05e42c590c0973f3b5c6f08f4909ce05e48c7858b0f0a444c79a8051085e0a0c8be8365116a4b4c2ad40e98042029407448e98aca22661988257a2224bca074cf4d086610841c98ed50c9e095c7a38ed500e210841c98899007200dc02e8d7b1bbe45fc453833101d23cfa44cd0eb216e377c79f917f05a3232445d42579e9a3b54327807102f221c48c7858b0f0a444c79f8f330026014487582831bbe0d94273855b117e126445b918881cb095c7e6405d802600540b7814b00b9008622a92f5014a00840098039006e1e14046815d02de0392074c26921cd039613e8a9708aa00bc07280e905a243ec76842d1886200bc210839300e2193416890e70b2a055c12c881b226a171423a8dbf237245fc45342d19bb23a746ba84eb04be2262072ce9f1da6171412f864d1035008697a80a500420b44029827d152e115421890b721d610841c98b9f0aca03a495a88bb02ba19344658dc717b62f64474811321b24bcc6ae815301c92e7e218853508420e4c6008bff1bb23b44796811309d619348be92d7116a232c45391b508ba46e47ff84990ad611d479e8f5f1e8500865cf82d100a64aac027827d152e115485b8f3b21d6376c2738c051806044c21083931da600848be815d1196437422e856f1e952e7e0bc858b25de115454b827d216e0b440278f13173e2f6408990d921ba402476c856f0f121e8c587806315592e7e0bc858b25de43ac85b82d11e26014c00e802f0c9a2e7c6c18c0b84d201e25cfc42107262fe45cf842f09ce35dc8be8c07119611742b786b51815360e2c5817904fa2a5c22a811321b2074480492ed04064a8c0fe4d778c9a01c421083931ffe16f445788a72026157c44488cd1b050b46875827d152e11543c2808d02ba05d401081ff01d31594218842107264ad422e864d1196371c5ed8bd911524b0c8eb811321b23fdc23a8d5d01d2) (ReplayFast.packedGroup 6 0x3d2c030856509ae3d9c00583950096470c3ff84752219135e01d805d0736113c029847107d20f241e582e910da04042d5925488b3115c7c1828d07c200bc2108c29184e028c04c8e5119de3b9c60b85630ae23abc7c38f910c9e116445391b9075e11d47b18f4b00c215942b58f7d008e055c8d28757225e002c27784d69f0f339c85680610026159485b8f7c88b3305c22c809919de028c86c4c1788ae3e0c04c8cef1dce028c7288f871bde01bc1f084210726305c4539013119a45fc7c884330c9e41f28bfcce700c210c422e4c17813233bc0518e5108ae3e0c1f0802f084230a461383af0b6a45fc7c88fdb0d7242b454b81751ec63abc13192a1182d45fe7c38def184e028c72884571f0602646778f4b00c213ac2188ee700de0f8421083930c9e20528adc4ed234943667288f871bde01bc210839320fb45fc444806109ce21c47be4f879f0e028c7284f8780ba026467745718ae200e421090b71efa00242b7813d008e054c0a583831b1648fc6f7457184c600cc6c58009086a054c7be85711ca13e1629d80609f073c647bcc0030042027c6774f638b8617147c5467f88aa09f454b90d887030e0433f4f559186498a78ac59f07da4732771c39525bd3aae1f691d49c9b19742e74deb8d9e011a6c3c153001133ae0a9907c80c33aac9868f1500c2000c89b8265002600dc01d807b1b0e3d541c9842107c23d8c7c384331f0633ac77180710c9e028c726805d02ae37ac2838f789f0701841964f6380c2000c856809919d53aae7c2930d1e2a01840018099014633ac72690ff1dc63aac2e0825f1f061ae47c38f631eaa3fd61f092b29ec70184001930d1e2a43fc7558ee30b823e0c35c8f870866097c326805d1bd610948139029027a3de48ad886d0b6a19c448d8fd11fea0e540ae8fcd1ec54c3e0a59026a61b018445ec0a50005018603088bd1eaa025c0508ceb1ffa3932958c7050bcd22f69588ceb089222f41e8846300c202842cf8e4c917b4ac46758449117a3de42138061014200bc726902100ba361c6f5847d0662050c057923f23ae22bc456836902ba21cc415808d01220334009826b00c64c1e03c825905454ac604b8060a34708b421391a2a02317dc13790a09fd70db402340619e2a404403090ff1d5505060358feb218101863698ee3008e193412f88bd1ef21e2421580611c9a4ac46f5814109ce35dc477855f0ce54ac645e8f790f120184726857308564ac48c08d87028a1474477855f1e661afc7c352b188ea22f47bc91811b0e11f48e28f5480c322f47bc902121fe361c755806119d64ac47aa9027228604f40a58f851bd63b8c21584e70da6011c3c493070a3611d48e2530791de239c4348fe3251e020484c52b1a02240846c388bd1ef211f40308ceb21fe3aac61888af0abe21a477185c5084e193412f867521e64c0435e8f8680c343fc75590211b0e22f47bc805d1bd63b8c03780af03b23ff47aa842708fa400c7b18fcd02ba01842e290118d963e127fec449245100fe01f8ffc917b404467592b11f0e1afc45e52b1a5623e0c8088ceb261a361c01593071c9a4c447aa83e3012e3c543658f8521ce09647fc52b1a02233ac04b86d11e2940469838e4d0b3247341e890111f060fd436886b70d863d5478a8f871f0a192c958914d1d554046771930f1f0e4c1c726930d1b0e00ac9888f5521ce42dc12c801300723f7c755826b0b8644841189010a6234c1c8148e4ca61f4c1c72686bf0d623c547c28ee31eba40a47aa530da60e4084726530b88ea44d2983d00d260d4c261fc81d6a60f361c084802b01423c5487f8eab24561b447b18f830d7e0ff47c3530587e64a4a90fc69f243d455e3409156a60712bc1e348bd812e3c52282c5bd0c9610a41c99093115222f42828e88a6031e24023525180663fe2843c033247d1a4692890870bee192c21c8690a5ff375c792816b19a94bf635183650f894136395904d0bd94bee1b18288a1930d8c86452f98f9e1f545aa52e585560c7c9715241855a4b927fec3f31ff9453e213914ea4530fcc920520d80ae0b42353c6a704420b42249c5ab092511ae1cd801308d502ae27c839d015547fe0098057227a0ee27c4c44524512c96371801322c12b4e0799231241924363ee8f88859f0c2406382ce880b1cec2d3890c81ff03fc569829315b903fe14b829d1649035607f812d01aa1012836c08f06c60232452c769066511c622791fe820311c408080ba82e305442798595216e14bc0b888a49743104c0474b9980a6113c1e542c58132307c97c82c5184e41b4607842107c24bf45cc8bdd25f62e8297ecc1f00ba052c8a38b90a5f740645e380af00e20bc417782e505e607645c98c2108fa475c801815d1f9a3052836cc1f1ee641b2162c03702a60b1297ccc27228641b60528bf0858b0afc162906ca54b0b0c15f803904ce07f2933c2c3058a0e7493351d18caa27f262fc3f721792f9662f826f17c9433634385eca14b096c5ee50438e0e1bdc16182bf04c600e48ae868f0bca081260fc0a31759248e1cd803b21491a3e13180390d1d181e1fb86068d1f08f48a440f781ee46d2306c3e107b630ca2d7c4f9124508ee82188c0846f014c22791df046e08ec2d743bb8856246c47386710a2a16d423a83ba8b5f454404644a78e021252168c5af0c1902e625380b88163)) (q (ReplayFast.packedGroup 6 0x1054669806d16f2229c1d6833108ea46947894b799e36011c3d6864b086e14d41ca8ee322ee4a7c29b8dd51e262d940a890630a5d20063588f1b251a1b0c78b44358006108421a809919a6008402e90192042375474b8d6f00de02bc4008f1308fa400c0ec8ecc900310d4001809919a601746ea8021204235bc057806f20323a5c210815721ce165476681d9200611d48bd4435a59e000a129c25308b218547668435007200ec74b8245071e09a47868f630462097c56a443584a611648068d6f1d9a193421b839522d242dc6ea8e35012a44cc669842903ae0fcc78642539d9a094c1338e97086a096415285c3260a3c3221ac84d11662de2129cb79086a35bc45a825300f6439c0a88e35100237525bcd28d0d623c6a1e6c3cd04a21d6e089875a9117222c40a88890abe229c336850907552dae0fa8f7c96b30c9432282ad0491084e109802696971dd43e14b478726109c8aa4b45842a0a225a0c143210d06362bf84ed09520b246c1920b00aa0632563c7151032459c4a148f98b3a4862054c0a9006e403489b902108b223e45588e4a91f3403456388f915971b447bd4ac7806e02a489b8ab108b123e601b913708b202a403c8259201a00fc47c8ab121fe3d4c7708ea91ec210a40ec83d504624ae247cc037226e1164054900d1562153c47c4ab18f12208a47cc09519d1041e13986908153041c05486d1006e44dc87f803f10773d6475185bf1ead20ce4198b55033e2b1a419c1b303422afa2d8c5b11cb9041e08380a9006e01dc09e807904b246048069137007e116476d8de31ea61934273842b107610ac6bb88238da6011a410c7050dfe13fa083c6d1006e44dc87f8107007e0e3a152c02d2181041e054803700ee04f403c82592302403489b902108b2388c7258db71c8a193421584e712a619d423a8ed5124102a681090ff006e44dc368810704760e8c1c7910b00f202a456582a51682020464e844901210a961528b171c9e08c4707432f8102327211dc3a31c3216c473e40a9806e460419b86d1226e43fc1d1838f221601e403b828d20422d2c05482b505662c5c1978f6b16b202f406c84d5168e2e1c7a1823a865f47ec8e6818881531b4401b913721fe0e8c1c7910b23020cdc5a5810700f20a348108457017a161c0c4807f11f202a44108823106622845588b6b1b723d7c15a82b3065e2d6458b830d06dd2ac626784b709a22e1c5bc8ab1160f0c5445141078da200dc89b90ff07460e3c8858079020e2c1c5b58b4505662c5a5a2d01f16fa06cc5a2501f89a23dae0318ab0960f1b4401b913721fe2a7e6f08458820f1b4401b913721fe0e8c1c7910b1ed60e9c368910b006e01e487f82b300ca041c54f90d91531041e083901f153e43645834f6b80f20acc0338b16968b0ad45ac45b38de21bfc2f641df804a077c38286ff0b663daa555c0fb0aa2062a54fc03700ee2a7c5a280d915552a7e01b8077203e038454f510b806e403489b86d30f45397e224910b1fbd16c62d88e1b0b86397a2d8c5bd0b7e384211dc3110e2a08ea10ec21d0b62077a86cc627219307a4756508385ea0b9c12050118c9e404283ed2d110aa3fa2839c231234d23e601b854e8a87426447c8542a0870fcc8fd4ff184be43ca7f0c59f24313e461cd918b0b9d3e3e134900a9f1710a495c4f878ab2156c27b92fc9f071cc424b870520493df618c927c9ecf08548644631863a4a121bcc63323590dd6318913c85bb0de416e83749e331fa497e4eeb8e2a41cc40c4ee7845608cc7564ed99db23d5a1c0c5a107013abe3eb92f89ca310ac96b4c05872a30126f7c42725e536fe2128dbe9b1710949624899884e226245dc423117533be0dc920e88e3477c2384c57872a3e3a614c58522b5012612d8048976b406482142cf8e420b3a452c34d114902e627d80b8925b109c775491d983e2ed245cc2c518ad21ce21e892c8a8f112c2a3439980e20e621cbc071072d1a5621e92368ae310e448e44ef883a45ca22cc459000613bc22485711eb20fcc91491fb1ca201840508f190da23b9c34a8f8a8ae3116400184ef089215c47c583f90da2118c78c859f210515c622c800309de11241f185711e3202841198e51204201746c58def11723df421383310286475c457908702ba21cc1b48091011a09ac0099306917315c478c80a121f639422b8c3e311723d9c22c85710005309e91e90ac917313bc22c80031d5648ac2a78f1500c23df401b8e5102ca362a34ac4ef08b2000c35f86d31f22011c45c8f6707da48ac34a8f7c91734a342fb8ff111711a5675592011732210403084990be209ac21e84e50f5a159c34a4c178eea107a277c459000613bc1f98f5919de0fb47b383f91f16025c78c8571a1fe3abc35f80b71f2113be6778c171ece15c46138f5907ae013422c80030b3e40842318d8b088e3e442778f7d0662229c459809710a23c643688f8a89df1164001859f08c6111c7c88c271eb242dc01c8eaf016e3e2c36884ee984f309c0308459000600fc6c58097012a409c78c8e51027a1afc0a58ee71f2237bc1398fe0984f11648fd8002982f33bc22c80030886118c2cf8571812a3942277c0971e310ff601683fc88b3026467780a31ca201746f784591eb240846c580af014a3c64773915d1d5e076401690291efa139c0378423204e04f422b8c29184e) (ReplayFast.packedGroup 6 0x23ce36e85d90db5218e1ab82af0719212e18986290e9d20ae1268349066520961db85ea8797476c1e5480d92861d3a375c9491286241c46a85cb0dd611fa403caeb049a2b92402c2830121200617e89308f7b106c344460780a2023224ec11f18390cd61a5833481bb127418d80dd05ea0e1408b849d0636037417a83850386181a1a9c53d06a649d23d8c999004d18de4c98026847f104c932421f83ea18dc12141678faa059a06ec23f01b904ce147848c81bb0374806860681bb127406e838b0386045c30340dd857e087c17c90a70f6204cc06e47ab80060f6c7a740dd81ba1eac03b47b186360afc10f82f9214e04723d5c0d902b5027604e87ab0136027c73647ab9a22029c6534679800601ac0538678826708fc099409d9c7e337404e8f368ed7185430782128ddf072496d41678e92256c6f9413382ce087c1ac91c9026519e60358003013e3272303d12924ad17ce45e806a8a5b011c030856b0005087e18d849d070a087c5ed449d893a036487f9256896b1064296449d8012407492b448d84163d3223dc20b12560c4c389920688ef0264671446b8a7e485a21ad11908b10f2e9028f9b07b63e821ddc77f0e15094e34085e4849f1f543ed8b88847f0c6c0e1823981b2047210fc6ef022e0b5a10bc7cf1621084e5b481838306186431386231635060e0c1861d0c422c520c1cb130c522e120b3c31b06aa060c0b382d483e314442868a5683070d5418d8183070a07c4004420f9256414c3a441f182ce426a0c1c117030507be02891f083070c6c1aa82d702cf1bc419c4129897e0f2c256410b842e084a066c425047101ae066800300d638d410f8f0d204235bc813814b1baa02bc037818300c240a478984e5027a402c1f9922924c210b4221844719a64a547878f1b127e11641ca864b108610ac46340cd80d638d410f8f0d204235bc813814b1baa02bc037802b030601848148f1309ca04f45f98bef08621594211849d238611d428a81ef11ce23ac6698fe31166230c41481292132498c066834b02ce3c3c0858395009607c46028803041e1dac127880d1009087e129818300c2087c789823f000615940358e35115a3fec04c8cd300ba37548108def1add094e11f800307c2087c789806b1c6a0cc48108d6e847f01ac71a859f10024864787421f80d638d44008f0f043e000c2cc9218843f087c0358e35216e00e474b90e704b2004c4008f0f02ae0e4c0c18061108201741358dd509d6094c0018021086210841f0823f1d9a3c5c0ec83970c9e45c478d425380d638d44008f151e1d060e12980030306087e04c8cd2830701ac71a858b04a601ac71a918f1e1e10d478681831e2e0fdc303900b217a09a20c1c2530c2a01ac71a918f1e1e10d478687850026444c10f8453030605e45fa8bf100160edc1dd86df0db2429c3de81d1096a156a1ddc013077219e4235425380d638d4222886300d638d412988011e1d094e755847a83df108c273893f0aca456209fc1d9100e07ba065cfd1123636fa035c4771e1a094c787843501963c4c1dd82531e1e032c78983d1091a01ac09f8060891b11dc7868253086a3c3a23bc25308ee0fcc005447781964a4c78943bb83ae2de2129c0cb1e2648ac430410d88562092065cb790146000c06580610ad213947668071021a3c34813803b201604f412c825310da04643418f0f08b210ac326929f0775043676680a3000604341e8811907ae3c3a08cc477173d043621383930146000c065806102ca35bc01b901d00f204f409f854f239a3c3c2ce8047021a3c5c36186b708b23c6c3c481188197028c00184490a02064c766848d0f563c3421387b108c60f4412c83f91e2e17cc06547b18146161c00147ab8146410c00146518d460a0a246c07b00f2004c01b848c8497127412545f98f123c422f9c25904ce3b348398e968ba3170c11885d0893b0fcc1f4800a879b12a41648d8302f60f3223dcb791c6a0fb492f447780a6110c8f48840880f099c100425387a204fa11fc40700f63a5c12c8231234e3b320dac6c708b104fe1f68f0f07e63c341fc8f171002094c71a8f1302ca35bc01b8079021a011c36386bb08b2207478d410d805e05946b7901d027a2a4c23b847b230237540b084e50ad2109c21b810d0a8a23cc09f8ecc821b10dc5f98bef0f561ec4766813f109622d41e291b50bf217cc24e8927100a0dac08681b4827f0e4c454917d0ca211641338e96819748b422c406b80d6410c786406b8b0213b404a8f8919a61e9c8068dd507f235bc09f8f17015e01ac22c86b120323c6c05b8e9680d704241fc8f17005e012c0c9844517ea2fc47ff881d115a22c478d882b047e1aec4a8827d224a032c035838b22a2155c1638227097a12fc1954b79812a334a431d2291e19200621a83d7204235bc5bc901910023a5c45a886311520cc478990b721ce004c12c86b11d9a3c6c87991212382334a5bcc43508b22de4030925f170e0fe478b4b8787ae40846b784591b72229c45988af0abe10a494685bd1e361aec87d8f13260219bc336866584b2446c3324b79886a167c1eb8435204235bc6dc88a711662e1c5bc4db986623fdc8af8f12970f10a421a90211ade1adc35d8f17008e094c7ff8f13115a11f427293010ace3b7a5bcc3d7086e46d421490211ade00bc78d928d1e2e0fe4366846324c2))) (q (q (ReplayFast.packedGroup 6 0xbbc38186bf0f8a1bf45648c6118d23d6411882130b862c542308b190faa2c2a095cae3176a016445c8bc704be2f7207fc0390409016602c82c5000603fc02c81198d96116202cc059025605bc08c83db049d046607f81190da2000a0b7c12b01fe05bc08c86d10d9e0754001424f8076499c60a41d5808e0bc417782e505e607346109029183d04ae09580ff02321b44367805902de075412780b1075230e4622860d039a017461d887115250ea61eb92b3178d093e6238c33179a183495941d5825603fc02c81190da221041358003178e2f7460783e10c0504ae07f868f0233198408c845701fe1c1c37b90ff0256179c94c411980b203fc0ea82a9108205bc08c8c55188e45e45da8bce8233093c33081190daa016407f81d505520ad438182ef183e444c3e587070e061bdc131803b2052179c1dc83bd0f4a13242d087fc849f198408c86d500b203fc0ea82a910821bf40b787070e061bdc17785e5049e18341fd8c1f2226098c3e58aeb16da2d9c3468b3c83ab198407f816f02320bc417281d50daa402c12783e5183e10945da8383048e2bac15c826b178e2f741d48c0e849f093c61c41d588ae402c09541838c36432202cc0ff0e0e1bdc17882f30306248c02c8bb503aa1b441f3886d0d96179a0eacb690005060e5b4816f01fe04ac36286d10d1e2e5461c88b9179e192c21485c50ce2246c80090f317c104ae07f81190e0e1c0c37b82f105de0b9437e8183187230fc36586d321fe179462087c50eba31141238bcb25a6084c11882b508c204aa0c1c1190dfa03fc38386f705e20b94127875d0e120784498824703061b2c1328c550b862cc20c1c2f105ca1c240f08247006a1bdc127875d05de1c0c08c87c50dfa05bc07f86d5015207542e1818304262cc47fc8461056a31a43cf823115e5075601a8c611736192c2e281d51036316c1eb922b18951c2607f886f15921c24567d0ff1d592b2687f8bd290df1b2c3b5d019179d1c266e3816e849f05bc07f86d30d9231546e388b882df0464615412b8f3e2bca07fc16f023203fc62785f302561b0c63186c705ca1bdc3ae86fd17e20bc4124823307ba1c2423083f3049d1c261098683159d093e0b780ff0232310c5f885f302561b0c631823305ca0bc412486c718d61bdc3ae82ef0e061f1437e8b890e0e2bd47ef8013171a2f542f585c316622c2c58a8685049d05be5c48af5108103fe17785f302322e2422482f117260b9417785f302561b1c07f838d0d861c0c08c87c50dfa2fc41788249171a3b9c0b783d105062ce458d8ad882df2fc42f9812b0d860b941788249171a3b9c2f9812b0d860b9437b86c70eba1c1c1788b790ed621bc63240ff8be62e24930870905e604642f98b8902562b2425684610d860b9436382ef0e061f145f882f104922bd47ef8013171a3b9c0b78acd01fe2b5c568853917c905be2248fdf002602440b787030e1219f472f90b709fd21be1778703023217cc09586c70f8a1b0c5f88be910de3ab25c6cb8d255d2ce65f68c652022314257ac2f105de04641414af395ea2c7c3e987dd0fbe2e02564c2f105de0a0c889454b8f5a15b4564412b8be62e2422481190e0e1c0c17882ef05e60a0c32f8fdf0122397c00980770262152c09590b7172104ae5c485f308920bbc08c82f1050602447ef801300ee04c409e84e302ba04ac5f887030e1213fc0bc8b39174e2efc5db8bb315e62e7259cc0a117e12bce2158395087202ca2a5cb890be60bbc08c82f105063f7c0098077089202441728cef0e061c1c32f8e5f026204f4271815d02562fc437b82f318ce2e945f58c4d04de193c21c9123116a24a4946869318c21b346348c2318ba05e4276854b17761e748e68eaf06da190459c4ad995b22bcc57c868d18552e8e3e78a3c972f0fb45cc4b9380260a0c0474b9189da062a5c7d01917892e36341914897132fc404b8b92970f1a143e78a3a970b02940354ae583c209a2571c661058a000a437c11905e20bbc137804905062b3457290010d0a21bc57187d305452c6e1b68bac8f6b2c545858b190faa1ed2575cde123b230fa48ec61d14fd22f62b288148233046435e86bb117a2fc208cc119058a1164358800282332bac08c82e505e20a341248b1b123a3b9c48e828d15d630943308bc70b7e09a456a4b1b81422eb414682e505e2092458d8b798e0e1bdc9528683201617aa58dc28d0dee1c1c36f85e5162f111c9144119823201aa48ec039255d046608c8b1b15d61c1c38186f705e20b9435f86b318aa22e462c8be1172a193404a907b123a30e48148bb50f3a314c12385e7179e1e242df8231162d046658d81190d7e000a08cc45515d6301c5fd8bd90d6201c4604864d20f62fdc08c922917524c148218bff180610ac5fc83951812011c21b856d260a0fcc5ff91c30f12139423a841082330f9c08c4b1b95d6115c16286610dbe2ed458d82c501322e5c5c785c117192da604c8b9296370b1433086f708ae1b7c3838bb50bce0bc417282470eba42b4029860f0016084c6124aeb8d721ab435b8b1b17f62e440108aeb17ed2c6e0528097172a008461c8aeba016317c1344a93884a30cc6228bdf1746183461e8395085e01c4326856b09d620524ccc55506ce040c3e387010959256e1a780f3207d048e09191b681a303443a7493f8efe20f2498d1310bd9) (ReplayFast.packedGroup 6 0x1d3a5c1cb4922022cfa5c0c4ed0a5d2de612883ce96d31cf417188e309452d9e60b913896af03240628972967b1cec108895a8bfb4b042fe49378e2a24da242c7db0a1a121259cc0f324612cc66179059021d2c6e18b83868223044406e4b138fbe1f841508b7716ea2dec5814af587e64732136c26d04e23bca578c49709c12bae8eb8db295d310542314363842a0d8a308c9291845088e308903b04463f7a239c7ad087a17dc239928c95cf1d143a183c6879b165427683cc95c72e045c187dd16ad2b8606482cc84730c6c11c4adf862e0c7c1014add8c9a3eba56bc019226d121e00c848683c70f540f14ad187ae28b2474c4cf145922e61339269200e2e8c51c488b803201e2430c4e50f1230b2421c72f05ad1d8e3b790be8ddb0bd4173824883c7193412e81e28c1b084434689388253036492b40fd81fa04a22d4c20b052a08d226bc34321a90f1638b87630b521bb20c6c57f031a46cc8b7432d87be078a125c4e50c1904661c984231115030608c8003065a383c0608ea307c2092c56840c1865a383c81080c11d4a04640018bc9178e135c568432d82322182060c11900060efc1ed80c11d460cb4659884304970464001824b1d522f1c8108f4b00ba354c03088e91b810cb61968119823222e475183c500c247ec36883ed1d5a1afc752881d1d610f160548d5304963aa445c8ea308fa00ac56b9175114e22cc1c9842b09ca0f140b281431c1e370402e8e8b1966193430643c589ca2b5c8dd85630ace48640238ea50d761b3421b83c51d6217dc7564ad787c62b7245cc24b1d5210ac805902720860fcc12c813d00c221b436985b51172011a125c24b1c1e40a47b98ad71d46116400186bf1d6248ac752881d15bb1b447564ad982a213cc8b48015216244aa125c24b012a32ca56bc24b15a30264659424b9d1640340388d530056092c0018ad11c1e40a48738f7302ae01744388ea304b211646e08061072610841f0864d086213ac8be88bf1196404c22e91750ac64c2a568c86104972b24707824b24563a92564c449152742dc87389558026248e154808e8497092c03084370da6011c3d38dc1201a354c2b6916d0f5a1afc758424b8d96160422c86d10d7e3ab475892191d4a20749828ea28183457401d913700760e5422c80c100064c141f980790d7e21b4821902704b216d4030813d04961b4c02386d11246249e21588b892473dfc8bc8f7a91731e2407485f884973aa47458eb1085619348aa92f681831164060824b1087028c707424b884a10bc1ca902920423aa48138d531d16052c038864d1b82139c46388432132057404c8cb31fb622e475840c188b2030404c8922818310bc22b828d0082092c005902707b64a4c8e1813d08ea25540ad80c100c2249c0518e4a92ab00b40258425085e0e5402e8f4b00c225546c28de91dc2258e27580af073125561ed842f124f1594272876a924710bc1ca88a520524084674902718ea33040a58c89009607b245cc64b084a10bc22b828d00820e54813900b00160964949886d0b6a36fc48d855f11a222e40a5892307b611747a580610aca45dc6f4492399d2032e0658c889173115c05888a5814632721dac47507692276130806a91230854120486f888a13d420f4807a0da0a0a3dac3f322391e3e836818a8ed7108c867845c8e1317dc13792448b0717dc13785828ccf139421586670f12159c76f89208e0f056c81346fd888610a483d895504b217c47a880788d1f012c205416982d23ffa306c06d1e7d179e064816e890b0c543879272890706648a5446b8e2611ac46e874c87cb1d9c846909925150b860d280c50fba43541708f94877b0c8c3ae43a98e261194493436386c64a6a19bc71b059503be18e872901de49a2179c465018e1212172c2cf208e2dba162c6e10dce120a161c8e312c5093e394926a83ab04bc19b41cf8e221d3a082c10523c90676079819d16dd05be38c82cd10fe204446c895909061b9c3c7412b84be3fd207fc5f1039d01662fb9244808304ac035816f00b203fc33082c50082096c5f486c317c1010607f8661058a01040b78ead0d862f3a07fc04100b21164130825d1785010680c804100b2096416182bf03aa18f407f41d580b2096416182bf007207f2020c12b00b2096417882e5008105be30a816f03aa093c02c812b04b20bc417280411785093e127812b00b2096417882e504ba01045e2424f8256016412c82f105ca2f4c020c249008107560b7824f03aa40645e1424f82562e3a0eac16f03aa185417286f70d8e1d7417787030d621f14095805905e20a0c160824920322f545eb8ee704de201c57087ad0faa2f442c38adc83ab1984162876a82df04ac02c90a517e1010638386f705860afc0fe801700821792095c12b0da20b9437b86d30eba1afc37e86cb00b2096438382f121fe091c80585e702de07547568bd51796084c40e83ed179907560b7812b0da2016412f8be902561b4487f86cb0dee1c1c2f382f105ca091c369875d0d7e1bf41098461046201640b7825f02561b4412c900b21fe2bac36586f70e0e179c17882e5048e1b4c3ae82ef0e061afc3e286fd051a0b0415f8b1515d22b9c5898b1916160c2c3da88a5069a1a343ea889115be2274157837115e105be09586d10d961bdc38390ff0bce016412c900b05e20b9412386d30eba)) (q (ReplayFast.packedGroup 6 0x1ca45a183090eaa0aec3798b3d033a2dc45b284b916c61cf44a3895b077e08243074127824e05740cd814916c213142598b65034b2d8c2ad8f84829341245a183090e422dbc418887920fd049e07980f9155213045b14017a0922d0c39f835706460ef437b86f30e4e1c945b0801716060aac10a838d0602090c089819301e207841728aa8802f2db45a1822703d2049c7568017054e4b8a093c61b235a2dc2071c32909a641bc5b287df16ed035e06b814901c6042c5bb40e3824e038c5a1814916ea2d4418887dd1032253482581a5169207549418ac0834b1f7440c894d2096250c4828941111e24341888eeb0e2a09641a08767206623041b98ac70c9a067c14c883907c9049e5ba80e31686052406b8b5102162ddc3ee8127034a06ac58141cf884a42020d5cb5102162ddc3ee812703560a6459f41ab96a2042c5bb87dd024e0a3430a821503562db430b8b710d3e1bb414141ab851a435a0d2cb751712187c14a8b6d16e2487c59f412784b20c4403581a50566227c581894510b1042e293810a81c7035c5a88b7501c6185418881cf16ee1f7402381ab00d6069415986bd113e2c0c4a286250c3e049c5b68b7105d244f20d5c61505320a8459f8b03063207d492040e38292035c5ba8b510622073c5bb870f0fba1d2c4a6904b03562c0c18c92a703ea036455481ad01c506ae18881cf16ee1f7415081a580d60dc41548b3e8293035c5ba8b5102922ddc0d58b430fba1c3c18881a50e99049e10c812716d90866944861716062dc41598219043d06963ee870f15720c444a1894d120a412c2418ac1034a2aa42638b610a224674945875f23ee2d220d2c7dd06222534825894b101e069417082dd16c212bc5b188a3017a4a9c1508b0283572dd406b8ab902922ddc5a887dd062206ac5b085110bcd06ae3ee870f24220c444a18879059a030c2638aa882932ae406b8b7516a20c440e78b4302922d8426381ab098e12bc5548b6301ea24da0a4cab916ea2d4406b81cf16861c541888ae110fe211c06487f304b2011c0858b930a022e2458182b300d60db40a441cf8d0a1fcc3c082590ac60c44529872f16d6427c3cf8b03171e11645a4875f0ede1c443128341085a117c001842508ba232c84986730c9a034419941ab834a2aa2085c7f320b9037e34388ec81af073c5a1810b06362dd406b8943108a2d445b282470e5e219455c80df05ae06ac5b080bd0a160522123cb7516a22d943f087fd008d042e5c68b6516a22aa40d88b75039e2d0c06b894d20961f8408581f516560a7c16e410b839e2d0c18c82d50e6a1382071c37305ba0d0c1468891167d035e5a88b650fc20c4452991ef16c20a0455481b10e9a1d44388861516da0b0458182d9063207e406b80e30216091a160c3110e9a1c445b6870f16ee1d4430a86e50dc21cd415f87370c3e2dc43a1921f0b562cfc8ab8343052a42e40fd837701ea2cac44d8b63111e11a47ee85230e150a065a8831116ca1f848f780df16c1073e5ba8b6516a21f849088b7516a22d945d28aa90fc20c444a6904b17462ae40d5848305ba0dcc560833f06860d0407d8b3f16920b040e782a116060a0410a83250ffa2f041804ba396ea0c444a6904b0fc206cc8a5837315820d045d14ba58e2a1f8418892110362250c4a6887920960b348a5837301862b041a08ab9174707545a44b9da42225348258b9a970714a481540cd88660332589c0f505c9148e3b98b4885032e6c5ce8b8284831b7c30a874e839f2d4414f8b2b05422c0c14c8b3f17460a043e68b1316ca073c18c8b43064a2aa41938b750e2a1f745bb8685048221e44a1828d0e9e18545d24241a0fe2d8429187a2839f2d441508b0305322cfc14f8b2b17460a0410a828d039e250c43c8241048607840fb81f516da2d0c38f82ca8483190c31e8b7516da1f743888b7716d62d0c16581e10481073e5a882a116060a6459f829f16562e8c5d386430c7a2dd430a81cf16d92e9e5a882a116060a6459f8215051a09225d2c59f0dbd2e8e1818ba485030a0444f894510f62d4414c8b3f05422c0c14f8b2b051a2e8c18c8327168648445ba4ba3974e085412181f517462d0a5d3c6150c8618f45ba8b6d0e221d2a5d1cba316ea2dec3218b770486078419b4ba390323acc30a81e104850a065a88299167e0a845818215053e2cac146819317460c941408ba5860a0c445a18b7503ea190c9204ba396a20a6459f82a116060854146819315520c3c140cb9d16920d74140805d20592e761a0837297370a641a18376971b2e345814b958386439242ccb2b058e1d1c1468859056a2d4490887dd0fc22ddc5b28b9396da1cac3c08b2b0d06294c2b187f3171f1e7c22c876f0cde10b422f855f00062344212845c85630c7c158838486e30d0c1b84b8996ea18945a181e9129d216642c8b51168607a45ba86250e2216d41898227059621f442e85a9167e0aa400b80c090b32d0c0f48b750c4a0c4c5c48b3f041608d442c88791d652e265a185b5044e2e2400b82a7171d2e261ab81e916ea18942da82271d5a191c02082af0e8608845c990e51c1a2e245544b8f86ae2d0c5ba8b8f00c62aa41908bf103d218941c387cd2512252442e892b041208345b887431727018c0898aa897230c5c1c24b8f854e0d5c8728b8d80c62aa25c4c1e90c4a1c4418981091b76) (q (ReplayFast.packedGroup 6 0x5c330804707420e7450883030c861ab431e8645208a1a1c37b8b6314722db451a8a3b16a249e438b85a70fb6269429a85c71466240c2a6903114620f0407c84a296c7011c5608a110c860c0c5b88b6316eb2a3c3e98a8c96e32b5c1668a1115821ab449b4a11859a0b1456080170cc2011c1d0839d1386274c44b8a110fbe1aa44e589cf0d5a190431c91ed24f227144e689a10a6a153438b85a71392171c1e080f9120640c425142cd858a2b0456b80470736007c20982cd138626f445189d314221f7c4e586ad23da024c1364b6d94722e1c51e4b638fba1f5c3428a90850f0d9c1434b61808e2d243ee87d323da2a3a5a8c047147628e43e787db147a47b451942cd858a2b0456b80470736228c356864311da2cac136c2cd16a209b41398ece96a3330c1378cd48cef020466a45cd9e1a3b6c12d8ea285df3c341b68e44858b2b0456b841b08320e7c162831f11460e1c17c82ef06b60d543bf85cd0cee420a181c63d0f790b164518ac1002e2b5c02383a1073a274c35682c513a21f3c3ed89d513960d6c3e291ed0ef226844e082bd20c20ba41818321062e184c4b689bf139e30bc4a08b3d050626f2162cac115ae1ab41cd86330646273c1c392e30fd60b144de89d50d1a3ca25a4c7dd0fbe29ca5a1c9850fba25da59fc8f1128630ba595c01f17412b861e58a42958f0f2c5164ac1802e0e6c7ab4a5193fe28043e789fa926f0d9458442c5939e0e6c00f841306ae0d6c1ac89bd13aa08fc049868d0589005e00b88a38d0a222a314c69d0c150f66174900e86f30e841ce8a8b20d62752147c3a1073a28dc83589c2802f005c4518615008e0e841cd839d06f22944305869d0d620a3c49b86270c5229fa147c39d0c2a0e8456b88a3002e0de4528860b0d621a7c1cd8683158227ec4f3828f1e3e3c841ec8ab914912b061ce86150742228c00b837914a2182c358869d008e0e6c314893695730e6c1ce83fa94a31854023839b073a2a1c54486290fb6291c53889e588c20fea1bcc017114618540238379150e1bdc54489cf0f9e419c545437987420e741bc860a8c5f0e841ce8a7d20d627321bcc3a1073a41ac34e89d113a61f3c4ea40178c2a2b5c02383a1073a2794305906b0c1e0de434e862f05d20bd4837875d002e0e1c5284aa987f62932528ca3b138628d451e86270fa228b42678a32802f18548248019004a080c023839b1422005c54089ff052a3a640f48a14802f011c3ef87d314f62a142678627002d28464e987d313a9279630a904911460e6c0128019142229443428681207208044f289cf03ca3a8a528c6152092228c508804707360064011839d1512294454587d114e2134c26284cf130603ac52d8a47018e0f746c84a5191462a2430a8ad714a21fac51b4a51a092284438d80470736006401183050fbe29c426984c5130603ac52d907f018e21fc6b8880f06da038c25c8a66949f1d043b6883c93c728e430b8a349147222c13388a29377281c19bc305066d24769729067047d218e54086191499087e20d8413043e0c7c43186aa907320e448e8a449073186441c48a395ae185412288a2921b0e6c1ce8e570bee3982451c90d0c2a2b5c1cd802500320e744dd868513c6186c30f862114fe291482484c904060fec30d8a590c422914540841907361ac423088a314de14ac11685091d6d278e30a80250032273430c8617138a27442649049040626fc4e389d308320e6c00c8023099e135429589cb058225b428480c71b2526ee486861515ae0e6c01280190f7a08044dd89e3139a185c4e89049137e07ac75149e38c2a0e6c30d861f14fe41248378a0f0646079451a829b1d3126ee4f1861b1375285e0638d5492b3187c3108a48926f0fec482490d8d06222a482ca49149a1f3c52948ed835627b2451c39b073a3ca42fb8f1e912f1c844e9489187420e6c012801923621c942f5485987f6291a422c3fb138920e630b8a48903318fc0fe47e39f623bc41398cfa8def1bdc544479b87360e741e5472193861f744e846f7950e1f7451b46f387823e6a370c3fb07961a1e5168a490fba29322a2c419099a134c2954523941a1f6450b451b80d2261a287c72f0405128600f84131245120e04b80a11959101e01280190bb2101a22fc2a900f10f9620990e2878b192c1b8cde110350d8e39585e4867f097c92c4333809a214218dc42709ca159c91342e188623d1a16ec427237e24b2166cf29058b09b467f42c1a4d203aa074c42b238621b423a85b501d2146a155c6850fe21e8a140c32506c5091e3b687230fc61e7a10fc31f056e423a0cccae103323d1210cc7730f4906ae4ff87dd13f506963f28286833b0d641ab809082931c4c3a741278ff24242071c0f516dd005e3938b610e461d4c0718127002e2d42093c7291686038c55483090e4e2d8406387530eaa0aec3928b6d0e462ddc093919710ee21fc408903111b2067425c8b650a121f7c0b740e381c62b042698b6509820692071c75301c6225c5a840e38ea61d540718046802f1d5400b8b3f0e522d0c15d872516da2ddc38c83231552031c18482cd10ee21fc4089031101e23644ac81491582067425c8b650a12485416287910cd6378459582b519de44a20cecaa90e3211d45278a5116c6136439e846501ea240425092030ac60f1421b84e50a8a143c3cd4149a062) (ReplayFast.packedGroup 6 0x1db451e87d50c7228e20e7c23f1476078400b804707420e6c1cf839d1eb21e1c7a78c11039e18542ed8b870c7a18e431689c3147228dc3e787db062608341e08a3d146628c481b899909762cfc50c41cf94760e6c7ac87870a0210641d08f570bca40943998725145e14ac5028a390ac61f3c7598a3d10fe0b7c46c857f0b2228dc23f8061000618742338465039d0a26144823f05822bc451d4b3f934a2b4c4bb428985820a22379c2b30c860912160c39b002e10d2144caf105821ba411f804705121b8459f840704c60e6c1774407880e29dc0e286f2967f078454683a1073a07d40fb9045142a2a0437b87150c2e169c59f85ca8dc3011c54687d715220e6c11f840714ee27a43aa8b3103560a445b88f0d07360e7411e86bf0dc12dc6023823f07420e7482286f7002e0e6c00f841323da024c136823d0fc6377c30e868696630d943518b2b855a2c223aac9e903c2011c54687d715221d041888737047e01042038a77002e0e841cd802500320e7c4e9820103fa0a6c39985e5107a40dc30a862d0ebe28a437b82bd0682083411a885710b6223c81f889f211a20ac1b788ed02be1a8c33bd1ed136d0a2600c8079008e2a343eb8a91080e29dc00f84130eaa0acc33b83650d4608548f6808d051119de023875505662a343eb8a91080e29dc1cd801f082606ac59581bb011e26dc14c867696570acc1cd8a110532335450bc0951c6d1d560238a8d0fae2a442038a77002e1d544c381c5142216cc0d5832f136e0d9c07d8551031d16ce1cd82a90d3e1a8c97e86db0b661b5a508c01f0826023404786a323d91d5603189d285e704a417986f38fd6274a179c129130e0e6c9539021035a3912160c6e915e2222c179926905e6285450882c12121130606383c11b210b0600b8b1b15020e6c00c80230e4e297c2608987142e0b040638d970b7e1d546ca44c187420e6c1ce875509aa13048358a4d14d62a2430c86f29423285400b8b1b15020e6c4e981e91d6e284402384190736104c2698a770982159c2b98eb91c2206dc2ac4a11942e13245084a17930e0e6c00c802314be0b0450b4b1b87420e6c58d42f3802e0e841cd82f310c71c9431c85e485e70784012801915022cac50a82030e3e218c53b84c514be134c4c382cf10fe236425c82f314d5218e02383a107360e743ec8a910c86424482282b30de21c9c5448f1913fe2cc426a84c1149a218c3798a6a9663297c50a839b0032008c4c380eb018e0a646b84b2ba09207d492589d30c82284258dc7250bd92bc600b87a295af039c127432f833e0cba560c0f314a3031c598450f804a0064395850e93af07ac4a747eb80c6261a374c01900ed08fe11f86288b6711842d986468c53006403c82cd856a0e2a11fc2cd002e0064209862906461904319888b056a01dc3f592e3210a08fc23186da8c53222c00b80190c5242dc3d146ad81e60b92314c2b5059a005c023839b004a00641cf8b8901de0d6c833838716360c8481090b704d2080c31d85db15e1183e2a89040859b00641668357856a01e216fc3a1073a18a2166c0170dae0b3435192e306460e2c023801900ee42dc84287a301dd0b361d0839d07b2183c00b86d707160b341cd841b08261aac3f58b8d05be3c3400b8047003208cc4e889cb0fb642dc3d189d285bf007c209808f07360b7c79342cd87420e74835891d056e1b5a076c9d3149a2a0486c8a14802f0b3435880ed16e2005c1cd80a51f410b360768b71002e0e6c16682df812e33ea166c01f17420b3456b82c586ae0f6414140ef81de0b1453d87cf14ed0b163ea87db152103be5468a8f0fa229ca076c0ed05be1ab41668ad7008e0e6c1628317070e4b8c1ad8b2b04da2942076c2cd01de089c1cd86850d0203b493f89d71d4517364d2899914610b3616680ef044e2b5c1cd86e913b22b042e680ed804a0064076469f87420e7434f8fd69747134c03489768dd30b34077801707362e8c50286e900061b0c7ab4ba38d0628d41338b6d873622e60f48ea28dd30b343428a3b0d0628d438b826701de005c56b804707360e7493488b914722db450c87db057a1d9c51986e906ce15445a8899922ca1a2c3568a31146e10147cd849b1f551ba61cd801f082602343744b9380c625da4ebc9d703ca079c5074b8f878212e45184b7187362dc25c6c38b171300640e3c1c700ed2e1e31d86390d0d2dc656b8f0c96c72dd45a4d007144d284628d8a4c8bb3176454887d914ed17663ef87d314f5101e3ef87e115190c0e5a48a8d0fc229da166c0ef15ae0e6c16642df81de089c162840724d10b361508f0c858b03bc11382c515ae0e6c786822b1d450b1601280190bb2080a077c04715820b3418182c505be03bc26286430bff28444e540ef81de17fc32189c681df009493485d90c861a1407745ff8c86006401189bf1422272c269896d01d6031c2ff4a118fb246144ea45ff873635fa2e3c0c71afd0b7e18182cd230a0b7c16282cd1582005c330804707420e6c1ce86ad0d863f5c2e389d10c8a1eac524416d80fe05b22e3c3110fae2a1454587110b4e47f42e342df8d020c0a162c303059a0b145608017008e270c3219185147219841d0839d147a1f543408645208a28cc51a8a2d146e1c442d385c7120623c448589430e221d3c16f83150bfe25dc1e084bb14610c0e16682c51582)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16cc53886171ead091e0af8155004a00641028203039e0a24374804708320e6c12385270a520acc14ad1a505dd091e1d0839d02aa00640af8025040641ac0d28a8714fe169c509871f040a07840e78017008e0c0c54682b3066e1b7c43e8461120e20e42e5415f834a073c14486e9047e005c023839b048e0e4444b815f052a1f745ba82df0dee0dec53f861b1ead0dee1d0839b06f50a5602381a5002e1ba414481cf048e0e440aa839b052a1d520afc391008e073c0d280170dd20a2412381550736009400c815f0e6608042338295880e0a52233c39b008e1ba40e781a5047e005c144824706060e440af86f1112e1f745ba92fd14220a840d58ce31e1a020435c84668723005c1cd8047034a1ba414481cf048e3d640aa81f903ea1b843ee8a7f0cd6279a0afc615002e0e6c02381a5047e1ba414481cf048e3d640aa81e107420e7c44b830d072207ec31687550dee1f743c1873b041a2dd44f390370536289c11a82bd0682215c42d888f207e227c7ee908d06de23b40af86a308cf2d844d94391804a006410083030736165414ac26305dd06960aa82890dd2005c0128019034a0a54179c3a10736218a14ac20302b2093a0d2c155039e0a24023841907362dec8349091034a1c9c159852b0b2a0bba0d2c025003220641024155834a49a40d281cf05121ba400b8047003205543ee824705e601e2123c247008d05560d281cf05121ba400b804702aa091e293872f20aa148a0aac047002e08fc54681cf034a0a24374812916860554031872082ab0e6c7ac8a8d044e48e42e681550cd60bbc15989e6834b073c14486e9047e005c023839b0722091c0d28f5908ce2a34509866b13ce3a8c0f48295112d119e1c881a50dd20a2402381cf0fba28541cd8ea303d207ac4e9829513d1069602381cf048e1ba4144852707220e6c0d287e11426119c0f481eb08fe279c14ac2b302ae0bba0d2c041008e148c3a0876d107a1c348c28a0d14e627d40d289cb03d2189414a848c834b46144fa80410e821db441e870d002e0e6c7ac83a1073a41145388617042215140d286b71db106968c289f5002e0e6c00f81a520c624ec41d86d104d915161d0839d208a29c430b83050e9e25044a1890b10f246a47e9868b13c20acc36d45238a4629ec3eb8a728a471f843ec8a8e88ff272c3f089d0848f073c14486e9002e011c23f85270e46148c123909113961f644ea452388fe1ba414485270722073c00b80470736091c45c852288ff0e442da81cf0b762854182871f0bb6293423f89d301da07a431386331512169c2e5890910220b2a23fc71f039e0c1414485010dd218c42928a5f097229ac232847f11b620442a2907f130d18c620c852b0e4e42422f6c4c90a55176e14484190992133c29545bb8722073c02387df0b76176c5b68a0c8bb70e44267806716da281a2ddc3910e2e073c02387df05121404374801707363d643c185db137e272c15d85250972271c4e4873d08ca11fc46988db102620442dd83368bb7005c20c864321221c9c29585910dbe1306159888a8723073c14486e9047e005c02383a107360064011839d09020e442e68b1b1502283c4e687df14de411429284cf097229f42698a59148a29944c080eb098117361cd88970b9a2a043ee8a7e8b9b18f41c7448187420e6c2938481180216ce53787e114fd120658d8a6f0fb2091c5424391839e011c1c88a810fba1f7c53f8a6f099e019c5224391847e005c023839b071e0b060338b86839f08fc00b804707420e6c0e782c10bda0e3c3958b870c7a019c4e142c1839e0a2428086e9047e011c1d0839d146a0b0451d85270a5228cc517871d0902270c8228b7b146e28e44f187d5147a46144f683910422281461789410dd6242c0f5893913b21a2c15990830349120611f8a35039e08fc1608a3b0dd20a242938a3307222db4502446787363a8a1c8c23f002e011c39792690f3e28e43b687d514790b0600b839b1eb2073c14486e9047e011c1ce87170f0619ac4ec82c114721cdc3e787db147a28cc2928a2f0722270c2d98625062627b41058ea3181a16ec0f48a05025225dc3a789411286256c1d485cc87230acc14486e907363c3450881570137338c04d8e44858308fc00b839b1eb219ac4ec81cf05821bcc4e142c187363a8c0f492691409073e11f81cf146a07844b382890a021ba400b804707360e441ce82c114761c5c7ac87830cd6198c3348f4f181a30444ec848114721f6c5198525145e176c0fa89c30c4a3d5c2338a370c6a28b4375884a88cf17c42d386470b960f4423089030006204c21784671029176e51a81e10742009400c839d140a080c759904510fa28dc48386170b8f169c2e544818582073c1448419004a0064240852b0e4e18c4848820289030e6c1ce823f1e9e0a2437480190046149451784812092134c502897701d6171a240c6330c8228dc5c78a2c8583073c14485010dd208fc2938529146628bc11f8a3503c2009400c82c1090228e481c8f3089031c7411f8017008e1f5451e876d05be1e7c51b872f0c2e28143758c2e858308fc51a871d03c2005c0238615058228e43ea8a3d0dd61db4617879f0e5e2812160c615146a1c740f0802500322dec3198203146e093c2d380bd0b96235c24041cf85121ba411f8017008e0e841cd81cf0a4e1cac3cf8a330bca) (ReplayFast.packedGroup 6 0x29ac1e08601128e1a2c33b4289951a011c34383a1073a411437b861d0e6e261c1038a5f0292253426e839d0a9a266482089b7167228a2103c63d07420e6c39885eb03c207e44a78a148363066c023830307360e7431d89e48337093406c8a81002e066c53b84cf149a0e9c2628a5e8337036454080170362190c32089d3149a0e9c0cd8a5e83630364548820715121cec8248a1505760c140768a4d0992297c0c19091097a13543788a6b130e3c6407a81b113fe2dbc1a182112079060e50a8a81004a00644e98203030503b68248a81002e009400c83d1074e297c3939091040603b2103c63305bd066e266851a81f71c9c10340d9808e1f7c0aa80d901f6066c2ec92fd0de242441444207863a038416b419b81f6055406c8017098a0934267869f052212e41b286a325fa47b43e486f10ebe1de429a84d32122066c14d834506d6271c52d897b14aa081c50e436b874e273453e898114ca288c103c30d041a03d41e082bd16d1066e4e28a3f148a25e45208a1b148e0c34106871901ea1cf423282bd0682081a07dc15501b2005c07d819b098a0dac20284cf049a0a42202c0170972183c8f682950ebe134c267824d0d1611fc4e28a3f148a290450d869d0e32119415e8405148d11fe24683a708fe2732246c9c708cf01a44bd436b802e18fc2678291052a1bc4848429194a62a141d38a608337011c3ef801707420e742ec89f513320d0c531873d033618fc8348643211241145378a0d0e4e29c415d830514ae08441d38a4309aa25fc07a92208337011c14485d881f7055406c80470fbe03ec2ec89f5135a066c144c9cb05120a44537824d86d60932144c64114860a24266806912fd0a462da89cb004a006482482df040628340c18a7083370d0c02387df002e0e841ce863f20d2190c844904514de28343938a7105760c1452b873b04220e9c52184d5052225fa07dc15501b20e841ce80fb04b209343de84c5033641a482284d308ce29644fb89af14fa283c4c083430e76084415d83050523465c0798fe68337055406c84c501f6096412684cf002e066c30a8633052229144e684d308ff01a44c042918e2e19ac14883a708fd0a464e289ef0522291a23fc9f1138e296c148c291061a082c0f385a71ed9066e0aa80fb04b2036412687bd09a64124262819b08cf19ac22c419b94b226bc4c089cd141e066c07981e505c9093631f8639112103ee0aa80d9002e009400c801f0046133c07d898d13260dac3d883a7098a265207dc15501b2133c07d824c86d71a0c179424d8126134c126429b935e0e9c4d44093803e104c04989ef065e269a126c01f0826024c14d832f049903ee0aa80d9038a03ec26789ef053701944b840fb82aa036426781c501f6269c126c06512d503ee0aa80d9099e071407d898900ca294a07dc4cf038a005c25c900701f60af4126897d00ca2902126c193099e0e7412689790536167c902429b8c86019c4b6424d81f21cf414c8343061e0dbc44f889b110a2cf4105806502db0e841ce8a47208a271207dca1b00ca25d206cc0470fba266c5b180fb008e057c18183690fba05b45a181c505360dac1868305112e284c06c82d9254e29fc3de89e7166219ac476824d1c5d0a6e023847f057a26cc233829b13ce0aa400f841305df0234142429b808e057c18192790a9a29a407c8369073a0e8435486f705de0d145988897041a0a6c442889f033e0dba233c303038a26cc1b4801f0826119a23fc303038a26cc0af8369003e104c351846791da024c197416d857a0da402387dd0606057c17780fb13660d1418780f302da2214203c3910d3a1a8c37b821111d90e46104804707420e7430986f704220834476889706ca2caa177c04707420e7439d873d0dee29a434e86130a9a0bd43e4416d808e1f7407d89b301e6066c187834502be212444f836f051a0bbc3519279050a14d40b642ef86d20a6447640fb808e057c18183690fba0e741b381bb16c2183c2a8899922ca1a8c5138a690dee24bc4768b37057a084407d8985061e03d4442889324f6047c0c7ca11031103ee023830302be15441b380fb1422063a160c367037e2aaa14ac36725390a2600b8a570c720e9c53742478e6a125a11fcb571412030c4bd423d8bb228f451d87d1146508164c38a4d00d2274a0e7c72f149d06ae2919114834b131c4bb41398832008c09c860f0269057e5ba87dd0fae2a420aac13d0dd1005e11f804708320e6c3748289039e05540d2815f002e06ac29385290a461d043b68041107a143c11e8294835707840128019060614940d588970582080a0d5c61507420e7431e90450dee06ac48488f11022250c1028a13066e2a32102c7dd185e28520d5c1ab0fba297c54085a70e26172a0d5ca7f151a1c5c2e3401782be06940aa81e1039e08fc00b804707420e6c10285e50de21cac1818f59048e284c5468b75060a1e0c19b82df25fa21dc43e86f70356223c42e82ef112e07dc4f3882b16910bbe1cd839d0b5227944ac4247802e0e6c02381a5047e08141d085e50e56073c378870d02aa07843ee87d70dc22a440fb82df25fa225c37b81ab0542187c246420582be06940aa81cf05121ba411f8017008e0e841cd802500320e74101820520d6091c3ee82ef06061bdc54082b30c2e1b7c793859906da3972177c7e107420e74835839b0a4e)) (q (ReplayFast.packedGroup 6 0x18c4e182b3055a276481a88ec837f1a2c351869d11da1bdc0408274834b03b406c81a51479055602381830fb6036451980ed147a064c0df81c502723f640904147808e060c3ed80ed01b2055451e8a33028e06962c59040828f011c0c187db01b2055451980ed147a1cdc0c9839d14320af43b3814716a226640df86a30d3a28c44bb88ed0dee03d418a83490422221417188271126255c407894d034a42320a3c0d902aa286402381830fb628cc0c989a5024207144bb80f3062a0d2c3b3804701b21cdc0e3889312ae42340a3882f128206960d281c900ca1a1a0e4c315008e1f6c519870f002e0f4423088990f22198412041a5862a043a0a3c0f306960af407680d9147a011c81f83910d461a744768b3d0ded048606c89a514321d9c02387db1466264419a81211126225442381470a2228bc0d281c786960af407680d9147a011c20391ea82ab011c0c187db003e104c0aa8b8901de265c0dc808d20ae27d4035829720ce272a0e0c1f7071d06c64c4806313a9060e06c8a3903061ba40e18985056e018c4e8418381b228e40768a8f06b6419c1c389d10642049e031898481db036402380190f5203b407781270f9e28e40e38628824f011c07687a901de036400c8a3b038e011c07687a901de036451d8019024e0d5c8424127808e03b43d480d91476049c18b80ef030611840d88419082614c42d284b724da15820c1c1b114be036451d8127062e011c07687a9008203bc00b8905074e2a0439981831e3a07040e483888383006401180e705b208120d8c7a9008e03b407784c3120a131c03289868307106c20c82f906aa24fa093c0ed151a036451d80470f520e841ce8a15061606c48228a89024e185431e8645150224147bb89411216183497289fe824f03b454680470f520e841ce81b1208a2a24077812714be130c482861d01b228ec15b831f142a1c5418582bb0306082412441b1824e297c07680470f5203bc26181b113a5060e39c84c7095e1d3c4c38a6b128203d41e0890b207e1ebc300412781da285402387a901de07c4093818313a6070431d81b08383274c546830b0e2a18543a7894310f22a0432381e909a20b3c4c34183808e03b43d480170c7a191454083a71209049e0f88a1501b228ec02380ed0f5203bc09382350381049e0f88a89142a03b454680470f5203bc1cd89d30306187c106812703c207941c7868313d1049e50a830b0e2a1d3c4a1887913a63d34679828d024d070606c8a3b008e03b43d480ef063e0adc12181e10716064c0e081c9136e1ab44c342358836104c17482f5046a0adc10a838d0d56167c36e423585d2009400f8405044907c60768a8d008e1ea4077801707420e6c1ce904503e2274c316806713ca29320f8c3a1073a41144e98a15004a00645408203074e18940f48a4d0c6a3ab20d8c0671209049e06c8a3b0192031c4ce8987038a0e2a076c7a9008e106400c84130046049c07684d5099e19042648987097a29dc8248a5f0a5629ac2ab8a1501d614e407a80c7061224046d288e50ae64822076c24d024e2a0400b8a4d074e03b452f8643099a0812093c24d008206c43d480470fa2049c53784c5091a134c1268a0f099e291426280190046260407581f10c8601a44e641f1898a29644c080c7148a005c1ce84b914ca01a431783c107c6367a093c761008e1f440d883230f521ce400b84190736006420980230e2e049c26a84cf0c8213244bf84bd2092295c2958a630aae28340758465018e08f46d58da70f5a14fc0f88789156636c44d689970d6633ba093c0470fa206c411a82cd047e295c266872712fe049c03489ca847f01040d887a9098a123426984c50972295400c802301d60e841ce8467138e0adc321904514b618641e08d9f047e42144ca42cd9486131451f42358ec2011c3e8804103620c8c3d48739002e11d41d38a43060618543198643148e27142468a07046a12e4520423583d20c1c10680470fa2005c1d38a4308fe217c166823512f20a34377448d8e7e106c20c80190046134c394883d0efe0d5478e8ad688ff244c30689ef080b0abc9714303802e0e9c23a87170032008c2699049097225e450380eb1482031c232823d1b110b361848017074e204441b8f8101c6276c0c982cc847b0aec2e185b723c60b3a0d8c7a901b2005c023823d098a28bc0cdc24d099e28d40afc3a71459036600b804706d203643d487d3047a057c26784c5049a293452f83a7150103661b4804701b22a440cd8a8d03622a0418186150c2e0b7c37b430381b22a44023819b06d22a3418881b115021c441818207121625043a7430381b22a44023819b06060da4546831103622a042028687096e29ac23087110e6e47b41b089b714520d1415e80f91106011c1d0839d04120a2430988970dee191410886dd055a23b2202ca8d002e011c31183a714be3ddc4a0894d121640c410391ed136e0d845148405095e29aa202c73701f248c41b5c04707420e7410486130dee08441e088ed094614d493c42078d161a8c34e88ed0dee084449c41b1808e0da40cd80d915220c0c54683110362081c44b80670d0d0c7631682de8513083410586f70d3e23b2103c04707420e7482286f7040e084459888ec840f2a34023868707420e7482286f70c3a0a2418e820714bd0c7630e87130e9e250448590310976) (ReplayFast.packedGroup 6 0xe7435e86c90d9e490c2f2838f15121c340f0861f041d048607881290736009400c86c905521b3c1bd81fd071d03c606c8a3b055e036451d80ed15220d6c3a0812913a60c4c39b828d07420e6c012801f13fe048410583610f8a28a437882bd069224c415a831d03c243b41128a8917b6187c0788881125504a610689ff0252036451d82b513a62a04312871113d2079c099412993a608344ff820b1502189414687cd2512252442e892b03c207a40318a15130e04a4374420d93a6090c10682478d3e2a22121ca8113a6189412187cd2512252442e828d1256079c15489e8848703641578a3a84831074869423f86ca194211ec7ed142108d63899202840f10ac4304205873e21ba0fdc42b0bf107de3e8835283e708545ac41c98afe4a8a034c78100d1071e2138506837f06ec95e41a58d4a151a0cdc03503e5065e21391ba832b4a54805418f885635da0c1c429245d057e21490da82ab0e5496e412180d204820a4c9d300ce2932090c39b073a1ae435f83cb1551047e4e5806312fd03ee84782e90d462844404406980d203ec31440b580c6019c4bc406981b2005c05a824d03e228d44bb8069074e28bc3939091034901a606c80b5023e28cc0f8897700d2106451684c90a5606bc0e3411f816a036447480d9098a28bc00b83a7146a18fc5d189c281a31314517819b002d02d606c8069140a1c6c15d80ed147a011c1cf839d14721f6c1858a33016a03445188999095a12ec4d284af05ee25dc51787c922ca41fc35186f710ee2cf447640d1808e036407d80ed147a01a4502871b14720c2c3ed8a33016a410450c81210d0e1d9c0a4815516a20b04351869d023e23b437b83490c3a034484641558292036451c804701f603b451e8069140a1c6c18587db146602d40908687002e26942638a2f074e28d418e86f7078218744a388dd0e9d052602380d901f601a4502871b14720c2c3ed8a33016a0484343814780ca25da09cc16b1b6d048623084b70b4a28c428084d1098625dc51780c720fe480c46c887e816b03640238a390fb628cc0348a0506161c6c15d80ed147a14d42a685511462269407c812114321d9c05a897702721a1c0a48901028d052606c8a390616237c43c907f028f130c517413981b228e415d830b0242286407c8737008e04e447288e32462252c1448c2f0c2a1874147413981b228e407c873701da28f400b84a307820f5451b8ad30d3a0daa090c0f901b228e439b804701da28f41d0839f0ef240dc1b092fd0d161a7447686f7069e084444382e31222238c8d48901146a1cc451740b581b203b451e804714721f6c519854d146215444d280f90a6a01a4502830b0e6e0aec2638a2f12023f9446f88e50c2a0ea491882df0bea1bda034c0ed01b228f43a0804707420e7c15f814714721c3c3ed8a3300d2264405a883d206e1d7c50c8149146204e429a8551134a048419a80f9032a224c4bb88e1098e2404517413981b203b451e80fb028e28e438780470fb628cc034813902aa063c4d24155873e0e8407680d9147a02d481b814714721c3c02387db146601a44c8815d032e04820a4c39f074203b406c8a3d016a40dc0a38a390e1e011c3ed8a3300d226441ce899909762694090819512ed02d606c80fb028e28e438780470fb628cc034899101da28f400b84190de21cd43998295145e14c451a89a50a220e9c3438461096e1694518853509a203e405a80c512ed01a606c8a39008e03b451e8155145e01a434384b71462057c3788733052a28d44d280f9037e0b7c37b84d113c625dc18a8183029106fe06c8a39008e03b451e86150c8a225c189874f03073f944a085351216081c3e1415f94721a1c25b8a310e6e0afc3a083a1073e20f481b875f14320af40af8615170e191431a8a35112e1bdc2d38313075220320afc461157101a606c8155145e28e402380ed147a005c1d0801907a20e9c0348a3505be1ccc41286f703c207ec0fc861d13b2225c099828913da3d341b286a3051a1f242c388f282ab0e6c1cf80e10a4a091a034c0d9002e0e9c51a873300d2426c4bb4069808e18f40348896828f03648248641145a03640f89069034a25da07dc0d90832064c0a38155030628cc0f8897701f614bc0e3904920d219040df40fb81b205540a3824d146a005c0e4904901f619040af8a2e839303640a38155030628cc0f881930392071a0f8c24d146a005c2668a2f074e135451641c7940a093451a80170032008c4bb81c7145e03ac28483a7018e28b432084bd1b4e28c42e18b12838f1c9c26481c6839303640aa81470306106429584cd0e4e13244bb81c7a12206fe51681a580d2270a0c1c0d902aa051c0c181c512ee133c0328a2c8307055406c8147098a28bc00b8419132214c428884d3132228bc00c8023073a25dc07380c51b3a133c5684155971203b420c839f08260e740aa82f706b60d6453d89b90aba12b47c28a6c82ab060c0a38323070d051e0a3815503070ad44454155828e011c0c187db0e6e03b406c83a10736007c51e8a3302aa25dc18a81a514320af40df8b5103760d9c2a882950d161a8c34e86b90d6642b409c81910de223b437b85e501e20d241088a35110e24448d441bf81b2060c02387db146605544bb81a514320af418a80ed147a051c1468737134a03cc1a581bf07220d2c15e91eb1126))) (q (q (ReplayFast.packedGroup 6 0x1d344a1894d10f2412c19b8b9b13d504be03487cd14e629745098509060a05ba07cc09d0826118c03486bb0d8e115c04f80f1025e0c9426a81f3047e1bb412281e1097e132c08b822501f21ff20e0c1e100d21f34113839d051e28e451989ed145e14242be92f111fa0a4c43d89d91d6607d450240f98326006414480f882db05b44fd829900d505b603487cd06221d344a5894d11fe412c5cd80690f9a27d44f8898f0a2215f207cc419082615643e586f105ae05b407c8a311f2629a20b6c9a51346135c4d940f980d21f3407c81c10a7615ec0b688fd14ba28bc4a283110e9907065198f9314e505b603487cd1202237c470887911fa15ec5198337141904be078809f013a104c097831f083201a43f782ad0aba0a0435d837d003e02345a286c70ff20e841ce904500820e6c243816d04ea07044ef416d847e01a418f819308ae1f3410781f903fa05b43b08a8e85030e7c1ce8280855b03c4097831f003233bc03b428b873e0e7408184ac850312b417d824884eb299c5368a6314d227cc53289ab0d1a185c29e8fc8847f0e841cd870d0e1e1c5c2f28a7e83fb01a43e681f902da2a1c5478a7313f615ec8f081fc841f083c4c4853912fd083e10580690f9a06444a0894b12ba23fc1078a7114f627d43b081fc841f01a43e685390a7615f44dc850d19de267a105ca8f0a7229ca0fcc983131225fc0fc898482db03d40b68191862a1d320b6c9411296257481888ff093e15ec3738a7114f607f44fa412f832601a404e86bb08ae0e841ce9045008203c41cf801f03a204bc3fe820b0e820d9c497819102da14d43c287bb02e62d14385870d215601a43e6820f01ea0a0413a874d1296253447f904b0af628cc5cd89f482db03c404e80690d76064c09787fd03a2082c0c886c7013e0e841ce9045073617542ee86f10bca05b41078281047e1c3c38b8a7e85030c541878a38847f064c10780f503a2082c49780690f9a08fc3a68275950e28e451389fb057a0a6410885ee847f03d40e8820b03260e6c00c839f1296203c08780bd09b642dc24b420f92ee261426b8970832301a43e6897d14d228c4187870f0e9a25348258b9b13e605b610a823e825f0274034809f008203c420d841907420e7c39f87e9051607440e9835f025e42ac193841308c6106425e82490aae0bec0b6409d813e0e741cd83fb013905b600f8413106a064410a808e813b02743d4809f01e205b4176820e82db010404f809d04ea089c078801f08261e6c0b68a2d055a1a2c34686d913de198410a82b705020bba15bc979213a06b41878a490e1e1e32156c09d04ea03c404f879b145a0d1c3d480690f9a46644af8879048a083c0f0831913750a260db807684eb03c404f809d0f520c7c107422580322e5403b420f87420e74822841b0826091412482150d56406436c41f98e1e01a43e683a10736083c4b089450e92484430b8973130207e439985ea841f1d8403487cd03ee25ac0fe8971044a3d9c345897d0a721eca0fec68d23550276034809f07360e7404e87ef04e902760fe8069013e0e7411380f10736083c0c982890fd21fb455c809d03662b8204ec28f147228b430e809c8513064c113839b073a28f41bc81b3013a29ec3fb8a8f0c3a0fec529420f83fa027c1078288852b106c20c83a1073e16840e981d10ffa075439f828b8ea60eea144c39b073a09d655c8274841f027c1cd839d07f60a2c03487e90f9a027c11380f1073600641ce83cb02da28b44f78a4900f20a641a190d71072083a0fec09f01e2007c209808f042a07f411f839b073a09d61e58a5283fb027c55c417582ea06b40d78a3282eb25dc0d9897e813f07f40ba809f0c8a0c7c0788355070a01a41cd8019073e01dc81090b70296070c8cf86f1092e168a0bac1fd013e18f4321861507420e7482280f115122a3454082890f9a1ad43f78a91235e2504485860d13fe085493b409f83fa0e841ce9045013e1ad448e409f8c8a07f418f82750c7a190c30a83a1073a411402082890f9a1fec3f78295013e2a245468a81145229dc8d78941121625743068df324de27fc29c89b71ece29aa04fc6150c8a190c31e81fd063e09d414487fb0fde0a5436080f1055a0df418f87fb0ec2089c00f8413013e05b45248a45148605d404689a7168a07dc4f78961121e18320bac0250032007c0118cef037a18dc2428978813f01041cd801f082601ac001809f056e023c046802102ea085460990a6856f0e6c1ce8ce307a63392156c1fd0c8a0c7c13a80f1003e104c1c2906d0cf10a565298a7b08b6000a144c1fd00d203b48338a9084eb03c436686b700d203b4548908f06b6497c3e44243900e0a12112c21525f5083e1888377113e25143a5870f0e222a02106d05b06ed082e06c839f073a040c256858924e107f606c86cd03cf03c42f94149900e023a078c4c101e1036606c8069147504ce03480ed152104862e280c081e303c403486cf01e201a409086d302530e6c1ce83cb1089048600c913711160e6c09481e1071e03c4034839d0d7a1b4c25082a907960fec52289ef02422a7c3f14129a1fe03c403483a107360e7475681210d7a1b24369860b071e29f431083fb1489048630d862707420e6c1ce86bd0da6182c42c40f181e22a344e9814909aa1faa078c9d3025203c409089ff04161f3414683a10736) (ReplayFast.packedGroup 6 0x4b64053858d01f5029e01080f101ce04cc034809f013a274c14b89ff0d461b5c1f286da8043027c04e839b073a008430a80a702520fec1e582a1052e28b44f787f90d3e256452340a78042027c119839d0742008430a86bb0c161f340738041013a104c4e989cf014e270c09789cb08c604440d980dd0fd213542648191052a271c2848e72825f0e741d086150d76182c4e787f708c2274430e89c48223027401080a713860e741d086150d76182c4e787cd01ce010420989cb08c606cc06e87e905e613544e682950b7a243206ec9c313a618541cd89d1047e0c4430b874d139a250c927837b10f2078416589be814f02741ce83a10c2a1aec30589cf13a61f3407380f10736104c3fd87f91396118c4e8823f0c2e2734812924f06f6271c0f089bf0a120c2c2f3816f131602f406390f512d9008604e83a1073a029c01089cf03ce1aec366860a804303c42f98021013e1b3404b8cec804303c404e809f01ce029c4e98111003e104c04680210d761b3406e828b139202840308539025e27543f789c281bb007c3c2809f0142393a010c413003e0234078809d013e039c05389d302220e6c09480210d6a1d5c0b689c30fde27540d381c10f0a029406e41c1814a3e7a0d3c5350a720a2c4e4416d93a61f340d9812f0366274c4e8870f06221d2c4a588ff014a15ea097c5350516272429c89d50fd217544e889c106824352088c7cd073e0e744e587f70ff61fb44e889c313aa1c3c14c83110ec20d1c3a589bd1282257472a91990a6a1a2c14283a5095a27242ce8021014a1cec1cd839d1f2e30dc2fd849b1025029e04f82a1052e029c088812f0d3e28dc3fd8a70825f27d43fd89ec8223027c14b80a702220a843e6801f082604bc04789f913da1fbc3fc816d140227ec3879287128225740fb80a51346069c29a8539051627ca0d3c2970f9a0e841ce92130d16192c305809700ce1b348508d02825f1f3400c869f146e1fbc3fc8a8b150e1c3c943894112ba07dc4d8812f1be628940ea8076825f14d429c828b14cd044612389fe814f027c0528003014e027c1508a3b0ff22a3418987cd0ea2252c47f87fb14ee1fbc548841308c60284031857b130e14e425f8a6a814f027c15087cd01ce03c4209812f0fda1fbc3f48a3314721c3c9438941129623fc053845708c604442848a2f09962e4a088c09f014215f2053c90b052e0a844b387a90e760e6c08881a900ce28b431d8a350b4e19a46c7893d08722c1449481550eca140c8038a19057a204c2748575014e15e2097c09f054204bc0d381a9246a027c150812f038213445c941c1825e027c15081bd80ce28b20d4c39b073a0fec56341a78b3a027c15084130ffa118c26a8b928323106420985970a561ff4264846282db039c04f80f10736044436680a1012e05b2097c09f012e028400c801f0826079c3668ced025e393a0b6c019003e104c6908e7d025f496c04641119ef23d62073c09f013a03c41d0839b073a198408887cd0d821b1c357812907f60f2c30582a1053a291c5268a2d13b61fbc3fd87f90d06294c5218a490426291438792890b4e25044a4895d120e07dc2e489a703c207a40738a0682230274078806901b2274c031812f0642261a073c3590032008c18b82d505a60e1467787350222039a097d061026503e638a816e81e727ec51c832f136503be1d0839b0bd640642f240ed803e104c12140dd8142396204fc0f100d502760788419003e104c04f809d01ba03bc53580ed01e62a3407c8987064a07cc26884cb255a023c4ff86ed14ee297c09780d9071a06f40e189b70ab2267429d80810a16344a097c7cd0fde28ec1888299068606cc10691ee81f302740778a6b01da03cc54683a1073a411454480f101ea03e406c8a3b0f9a04bc4ff86a301ea04bc49b89fe825f06b418a873b04220a645cd85ef113e1b944a2819081f3419c07640f38fd2419c06c40ed813a03bc53580dd013e01041d0839f152203b43e680f314760d1c07c8a8d0e7e133c26484d50ea629dc52f89870e1614e407a875f12020b0c3db40f9952203b41cd839d0e8e27943fe40f3813a2a4407680ef14d603741d0839d208a2a2404f80f1063e1fec3fc8a77151a03cc4c386ed044903ce29c80ed0f9a0e6c1ce81af01ea0c541fd824908ae082410a857b13fe23ec346835081df027406e84bd151a12c452f8713096e29dc25f8987035e027c078839d048a078407c8a15018e0b940b780f30f9a03bc4cc89b681f303c404f8245003207d403c40dd813a29341ce809f0736104c06e84630795037604e8a4d073a027c1cd83cb07420e74822859d0b3e161c07680d9043e4b64548409d80d202742ce80dd01f2027c078812f02ea0c7c3768384825f03e404e80690d761b1c04f80f10dda04bc584801f0826023c04b8c9c825f0e6c1ce8e3f1c723904721881d1c6d037607c809d0826118c03486bb0d8e115c3e6809f01e2106419284d503e608fc37682452046078495684cb05f6047405e812f01ba06cc0b6816f14e505b60d381b3141a08e44cb40dd80d21f340fc816f02da037411c8a3303522642097c32501e2408c17d811d017a09140f086ed00d21f3409781c102da05bc0fcc22514710706078902305f6091406e81c082df0c2c8fc921082db0894502412f817a078403487cd01e205b411c812f0622)) (q (ReplayFast.packedGroup 6 0x36601087f300d3029c01080db01c2011c3f88a39014e036c070804701b2281438a830b004201a43c987971466140420c83a1073e104c1ce80410fca1c2c51e87450e8642cc51880e7146e312406e874d078225044a58a2d12ba23fc26580f30af212d450c81a106762692070c0e1014e036c01087cd002e010407581ab14721db4527918520a21cb439789ed146a28bc50283a7145a03b407889c30c4a07a423d40f181b6029c3e680170042010407581ab149e1cb451783a100d21db48288a35074e28b43978a05147246144f680e1146614041ce90450c8a28dc4f18211185e25044a5890b11fe46a4345828720c61b544d2853508ae06842bb40ed946a28e41d0839d051a0a5c4e190450c8a28dc36b89e30b4e084434585fd185d03ae3e680a701b600845bd812e81c301a4053802108360e842098799008e03c4020879481b7036c05380f100d2008420d83a108261ba4070836d00821e5403584590f9a005c01090ff02421202070c6e901b61f3400b80a701e201a4010841b0742104c020879508b2038403580eb21fe383c2e2848081d701a4010852908324692070c0db014e0084099829916f606ac8c289f50fc227ea06dc06900420e8400c839f008e1e5c3c980410e16036c03484b5008e03ac06c80210832104c3a282ff05f21cfc3a090b301c2283452b8a7b14c629cc182921108d625044d6888f067606dc510849d0315038602387410e8a03ac06c80690a0200840d980ed062207044a5894d11fe412c2bc857d08b60384536816f14820d1c0f9819081c306cc5cd85390a76280452989b903e60cec4ea80e105420dda076c419082642cc3a0873f05f21d140118a8f14d2044429c833b0b7205345dc40eb81d6037606e91e681d7008403487930f2e0e841cf80410e15037603480210032036e294807681b3008403487930f2e0e841cf82bf0e160bb442180d90922479a06cc41910ca4192034c021003201dc03c8069057e1cbc4328b6b149e06c40348021003201e403b886516d6047c010801900f201dc034872f01d6036c07e82bf149e08640708865014e05d45b580dd01f203b406c40f992ea25b4150830d06ee226c4ae926f1be625ac29a8539051625f2076c021003201e403b80690e5e03ac06d80fd0f4a1d7c15f8a4f10ca029c0ba8b6b061e069c8f78063004201a400c807916d60aac4e840db804201a400c807710ca029c03c8b6b025101a605380690042036c51e80fd0fca1e8a06dc01900f2008434280a700d203b450c8a05146600843d187cd01e625844a280db242228e2079c769069a1ea493787b701f62692076c0a71466008400c8077003e104c3b9833b220202344d289ed0342020464e814b067901a6010801900f201dc0348a0d060a03ac07e82ab14e61c543a68943129a21e482580ed14420cec88089ad13ea067c5cd40ed860a2304165828d15c903ae010801901d601e2034c021003201e403480eb8f9a4172034c021008e1f9403440db80420064155807880d3008400c807905560084034877301c21bc406d81b3153a04441b9889f128a1d3490887510e2218540778a0e80d3036c02380fd0042006403c807707420e6c011839d1706037c3d280eb0e1a1c8c093829901e61b3435d860b00d227ec4f589f713e225c44fc80c70c2e03e46d785c51b2901a602380fd0042006403c807701b62e0c06f87a50e1a1c8c09380f30d76115c150828d153a06cc88081110e9a252c47f857b00d208540764127953a06cc093910101c20ddc44f89450e9a0442093ca9d0032008c075839b0346227c43d8945024e1d340b68a5d142629fc4c282b3018e0b3c6b885c51af5068e1bb8b9b068e2802093ca9d128a1d34093416d937a26fc5ce89d08223284c0888a2682cf297452d861714b103ce150829901b603f400c807700422e0c3d287230e1a03cc30a84e10c8a26f403489d513a244040b389c081e703f4010801900ee036c5c187a50e460e6c1ce83fb09c1036e07e80f301b503f6451802081e706cc010801900f201dc15580f301fa044450940fd8ee603840d98311218a0702079c021003201e4155877301c21d7c0d983a1073e007c209839d144e280c5158311242225040d3895d208a1edc29a853901fa287a06dc1b30042006403b80a7003e104c3d2872301b6284c0888a270676440404680f3029640ba088c305151e45ac44d895d1be649bc29a820b022226ca06dc70d03660c443a6894d2096036c070837281b70c440d98021003201dc06d874d129a412c5cd83a1073a0cec880816d134641140d182a11379070606d92110e9a1c4c50440e1868e0d0451540dd81c203720d3c347128225344ae904b0f6e06461bb82a100d105b600f8413073e10642ae80fd06221d344a0894d12ba412c0b7816d173628020b6c311068e14e40b687b914b61a344f8416f973627ca0b6c53908d61ee44d8868d134504ce14c82a10bfe26f2097c1f102532e4c4e14111851629a207dc5350516039a078c73f0e8206aa073ca310a7228f2034c06913a9036e06d872d01bb0e6c1cf8529092d036603189c6814f00843fa86290042006403c90b720b9027e0f083a10736284c0f481e514fe279c39590cc813b005c12684cf139a0e9c4e24069834e14f44d04021813a03c404f80e7004201a406c813313a60a5c4ff86a30db6) (q (ReplayFast.packedGroup 6 0x6b65978b270fa62cb2075c0eb095906ae1289183060106a658f82171619069e1b38068834b2b8c7578b7f0fa62d4a0d1c7452341029e2e180a683430f8c8d1419f9ee604ca0ccc77d0671065e0298b99096e0f3a0c9caef161e1f4c5884191893215020bac78f0119029e213892d2222029a0b7c47d05b905b62b384e50299059e84a82e0829b11f40198196828f1acc2f9413983b2202a099c0a3010904be0b181388253445c05e41279dce01aa091c48b076d04862c587c11835047e8e988b481f7196407d411182960022087d0b7002642b4644410b9ee61162082cc951e96381a07fd1c7168103f61988d2c81f3114407c40fb89ee02f207cc4f70cba02f207bc2ff05f2061c85a40f59fd601aa079c4ed08a602f2078c0c100d503be1ef8478802f005c5b340ed802e1d8a075c0170209039e00b91d081c7005c44640e1802e1dba06ec01713f9036600b877081a7005c0d240cf802e1a6205ec017083d009e00b8026816b0d9c2a980688127097c049405984e60162007c00f081a4632053c47d0a29021604f80cf01b22e140538e53010a388c2e08c1f1c9e2ec405a408581b22e1472380cf014e026405280d304b2388c72281d900e200b4025842f07b60e540428f8b115e229c5d78bab045208bc43488b30ffe03dc05e40dba1fe030206ccb8501a6098c06040d3970a029c6138e5281a344dc22c40cf813e0294067806b184e099422c40cf970a029c72940c98a7646d2063c25d1c45031612e8458817b076412f864d04aa4a3a05ac0170076393413d8455083e00ec1fb85cf10da1ddc1d940a788ae02c4723409f8132229204ec4fd0f15024e214864d03b23fdc45788a710d2222409187fe8003034c00080ce80d3005c87e8c170f8d00960298841089e09ac07f83ce8047110c1f383c923fe0f1a010c04b07ba13942b8401f88524b1200ccc31202a060a00bc0d1008203640238069014e008400b8019099e130c2688a5d0fae29843f39185047a293c4d489f10e561cbc1978a591412162c0e5906302161a744ee816713ad006600b80690ac6006426284d3059a01944bd4019802e034406c804700d2008400c801f14ba1f5c53087e7230a08f406e89a913e2038426e401f808201a4010872d098e293c00f806501a203640648046803f034406c80c5008d005e06880d9008e01a4010839b003e11842cf8591002e093482780bd008200843958a4f018d005e034846108ea034406c80170042008c14887e7230a08f404983a705360cbc4fb402381b2005c034846101a2011c01087d70046134c04e401f88ea034406c8017008e01a404f80b509a6036c00f82910fae008e52483a714fd007e04f802100d202d426980d10082009400c801f00461f9c8c28a4f0e1a1cbc0718a49134e27bc0498a0706220d1414c81c5033218da071c069047a00848c287e708ea036400b809f016a134c06d80d100320e9c14d89f701c3492419740db808200843958a4f01b6031e0638a5281b7008439580ef0c7a034406c8047017b1f5c524806713a102d604f80d101b2011c03480b50972037405e80db018b26143eb8988817b11d406880d9002e011c05e80c505220e9c3eb8a4881bb03640348021073e0e743b6907081b7034402080d9008e00843958a4f00ca032652487d714a5031e010872b01de18f40208a4f00ce2752062c0d1061e11d402080d9002e011c034802107360e7453f8a45035a1f5c1e582910c2a1f9c52789af1582031205ac09f08ea0364034802109ba02765bd80b5013902f64bc83a71301027e0688069099e12dc268809f061e0c444c2409f81a2036402380690042027c05e872b018a29fc4c08a65057606b43eb80f501c62a14528882f0fce461430a89af13ee0b7c59e8a7c817b034406c804700420e841cd80bd0fae29fc340863b0bc902f60208021149e02f431d8a84818b1cac3978a0e817b01040108a4f01de2a1204fc39b073a027c30a83fa813f1c7406880690042027c05e80c9018e25a44c2810b0e9e25bc4a188791fa502f604f80bd0b6a01a401080250032036c50989850e5e03144cd810b10860b6c18c820081b7034406c80470fae037406c804701a21f5c06d40dd808200844b981cf1311036e1cd839d07f619140318041004226fc0e789d4813f1c7406880410042027c06d874f1296203c0708a4f0e5e282c06e897281c3036402380d10fae29b44c480dd835a2c1a06dc0d1008203640108a1314d2261439781ad01ea293c0878a8f1062203c1a388d51142480c280905d13ce0a7c1b7409f81a2036401082c701b629a44c281ad01ea0b940f5809f13ce274434282b30c8a1b7a06dc71d0e9e250c43c915281a3036400b8069014e00840688a3901b60374386872d0e561cbc5178a35140a0e9c1858a2d08c212dc268874f146225dc4a180f5018e23547f28a51046a14d40c985010b49037605380d900d2034451c80e101ba18ec51a87110c8a270c1898635146e01040108a4f147a036c02384c3096e13443a78a2f146225dc4a080f512163f943d6893c81bb038405380d900d2005c51680e7138618f406e8a3481cf029c0de40e181c2029c03484610351038605380ef146a036400b8069145a03761d38a2f098e051a06dc0a701b201a4068802107420e6c30a80db0e56094a06dc6151472278c51a8625051d) (ReplayFast.packedGroup 6 0x1c1c67386bd035637fc6e785c11b8906ae06080af084a3dec2e08eff1e0e437c7f982e083333be476085c11f75061e6d38d590b82358a09bd0210265035665385c11931015e01d844d07d203544368ae700ad048e005813701ca048c0c38f53021604ca0c3cf53026643fc438805d1d463eb48068129084a3b6c7a78d7f0332378a091c1d9030204cc805825922ba0104987902102463d2c060913f084a061c7b08d851bd2066603083950096258a0c3c4251e0a3be46e78eff0c9645e46028f0112360fdc7ba8dbe81cb04dc020800b01ca3d4c0518e45108209dc029844f20da477c238815706fe044c8fa4137801604dc23b809d030340a40994137801604dc23b40b982a213cc05c844b095215fc05591b32166164c27740f7889612a427680f7039202c40c680bd21160d9c5bc818705f60b4209bc03b22c20272094c02d00563552091c02d00563562080c25f1dc102c62bf9252813b02646744067830216bc048835d00cd017e218805e8017002c5c2407584e6308a02bd0f10bc60272006cae700e9002e006800b0162015c072c3e903d901d62ef807480cf0ce43bd819880af01040588099013e00ec345930f2016450c12c826300ee04f422c8c8909ce32cc02b80671981015e02b80ca81ab0fa409140cb87d21b8c8ff89b480af0fac22586e30952162c5738057026e05ec3ad81aa816304cc065915d016201040ec930f01aa03947a581011e1245e4748410187b60e5432584230aca22ec11e81e71191039606a83db072a032c02081d90c9601c48878f4b00c1035698780cb201609648ae80b103b2108c752802d0202246c80080e51dfa37342df8231001e3f42058c4570082032c0ec80d5072a02c41ed864b07ee3d2c09481dfa21e0182094c6610a021b3c3d193011495035609980cb008203540ec40e5807601dc09e80e525ce4a3a080c64b0846115c7b8867081cb08a4033c061005a10cc2118565041a16d46df891b0abe461c468800f00ce117206ad30f007601dc09e900b04b20fdc7a5822901d21e246f540cb83b204cc065809922ba039467640cb813233941fb83950132402c987886d04b216d406540758cae04a2005c00d00ea002c06a810103be028c8ae81ed1c3a38c41f585c11cfd077e05181de83db2e64029803b22ba470c03b821d04723f320efd1431d050406006810100e9035600680d500e90406005813281ab09ec0fa800b8a02010400581d903da210413b921d1f9a463c227805300764574810902703be009c08080d524020f3c1ba895283db082c8ae9021261e085c1ca842f0096086475881ed1e963c2a10ccf4b1c09085e7a58fbe841710c48ae9021261e3da41ca804b1be23ac477481ed83da36320ecd14308b1002e0ec8ce7249a402c8138259027a1af403084e508ae011c005878901d1076622b823e826f112c2c586e30952004c3508f9080eb0034020809f22861164805826320424c3c8a18099191231d4678850100ea32cc6728395085e012c0f68cc081cb32cc2e08cc080eb1ae422683e910da470c573820b0e62430c11283e9238621b44da80f90925003610c8137001a3b6a02fc5651f9a057484c8543107e126446782172401003623b800d21fe193c03a84e700e23a8c22c802d03b2408489b8d7f002602bc3c280610aca10cc02f83951e9e113c43987ad0d92011a02fc423117e200c02f910e80eb01746f1400d8c9e01c423b805d086643fc006813d1bc6050c1238d7f006e0aa403a400d80e2108c6f184e71d46076412f824704d64a3c1cb8867072a003441f80e51e9d091e22b884122263d3c3d58061072a443a121c44f00a612ac2548174846f099489b807b006e056a09bc0a31c89020e0b984f9026e401c0414219808211dc10c8457046e3d6c11fc14708b108de7ad86b91db617047ab42198432028c11f4201a49a210411b92c90bd24014100423f9cc2493404242198846115c02e8219072a10bc1ed90ff1d7a3a346e1814719ce01c42738ebb1d72193445e421984323af49268eb4843308641318c191eb508f69468ea72335016e21391bf186100c611685bf006220b402d92d0841b1594272820c8473035401342358fe64972024c7ad009108be2e2907c82df16f40b7408b8116196a114c4e709ca37ea113c56509ca0f4c0a6422590421e2a10fcfcd0702428a10cd1df186900663258018814f0514053421787a222ea107c4e1041e137a108d0f706c5083e23480ea841b21b44a9847507a21daa105c6f525610826292902683fb16ac86141f9923e404c7ff41f7898a133c8e141f5908204ca0f9cb4b0f861ddc05e404984de01220c8c071087a193c137819083e3193c1378c570c2107a609e914683234ba46114167889e014c2b5843d0f5a2344464869511ee230c2f88c23079e103c0c840498c9e0124499869281df0f7c0b380ee83cf018495f8dec83470fc40d181aa8333066405e41e58f921f0c17386f10eb9022e2c4808a837b12940de41d584ba160a0b4c42102d1071e12d8708831b0fc40c641c380de071a0dec4530379048627b812081df1084077419785e2070a067c44f032d02d606786bb08aa1a8c05a8090827f01c409f41cf87e20f320b4c3e302d106368ea818c838f0e4c0e341cb8f9a10d20e2c3e30ba1070e17d8800838308ec2d841bd82f239220d8c0851cc9))))) (q (q (q (ReplayFast.packedGroup 6 0x21c40994025a49a014c22788411f9a41b40a78277004a09947b9807b00e2062c0818fcf24020dd436286a7256a02f2038c841089e03cc3628070804b028c4208277089e053c029906d1f9a477c9268457004a020c042818b05d6068c36a408582ae439c0898595054e074a012c84104ee09ac227814f249a43fc01783e108420e8c36780850382090c22c8025075d02168ef8157043d009645788f7004a41e2041c05301a501c635392c880bf09e40bb401181320044004800b0146017c12c8263193a0184060839302e20f84085843108423fdc7fa88a719e2043c27591871981017e8738c9c80230264020800b001222947b98157185201ec84b847504b21e048dc88af0abe02640088cf11b16042a008c157212e30a4396858509da114406e90b3011603b2004c00b08ae010400880a3015a017c042805d001201c4041902100c208fc2b2809d1c1237f40498d36813b0f8444c8d8c8107028c04283e10726046402e83e1013e40840418dd31b9a34b4049d147027a089a041c3e1013e40842b288991abd01c61f0839301aa028c042805d00e2020c218856502d23ba435c8ee48107017403883e11ba23c2c77d8be71fb609f435c8a97085e19fc0ae8f0906fe475c0b48d650ac6054c80d407187c20e4c32580ef005e192c1f080d119d6361c12c81cd25660f143678e948013028c02f8085015a115c0048071047e3dfa038c0a3015a017c042800900ba00bc21083930106024c8108de90c9e01c4030843309d6231c0388f611b0a3aa402580af0271024e0418f031df23a3c34786c51e0100260048061013a43fc326843100ba00bc1f0842101261ae40cc8de1075e0394453832d180a37fa049c071005e0e4c7de8e011d8e012c049409d8012018421883a308ae3c145f190ad04fa1ae454b867f002600741fd8f0102d2158c2b58f0702261d64107400980ba0274030800921fe04ac32583e108423b046e28c05103a232475682e10d9e3b22004c64b08660f8421083931df2373c07f806f09d600240668155027a22d40648110813b0f846758d8704b24acc754405f814602b41f0924d00be027472580fd1d0639ec13291370aca139403d8037027a05346a540fd87c202b404e8e4b01fa01c41c9811681fb38bc7158265226e1594272807b006e04f40a68d3a813b493405683e10726392c04e8e31020a39ea04ec3e10726192c04e80ef80e2077a04ec43307c238ac2b284e5117605a4464809d1c59017e7e6815d249a028c056802f07c2108402e805f01fa045481081230aca139409b91470d8a04f40a686c91b6236d407790191ab504de5758e08824738148eb8dac822b03f41f08393022a046603881178c9e077a08ac05d1f9a057401783e1013e159427281172042045480c8d68822f475c0a681e91ba504562108d691a9e1b146b386c901de35b204fc05d2042027a07ed24d1efe00bc07e839308420f84030864f249a472c420826b00ba116436481151c06059c170411580e2115c275852d102903f621080831e063bfc74786c51e021b240778f0680bf028c056805e81ab01c432681de81a30e4c04f88bb221e232c03788a901f9027e2108d65013e374202fc84100ba034408a90ff108209ac1f080d500c2357c02f8dc8822b0aa467540d1a49a03447bf40ff8c960e4c77f8e8f1b9e07fc40b40d1a3be113c029906d108209dc02e847106fe0344325924d23963f340ae826b08420e4c07f8009027a044403880611bd2379c6c241119dfe373c95d8d6281ff0f8477080d58c060302068c3e1072604546758d8702a6096477081d3256601c42b18ec51b8a13ac06640ad815a49346738084815b02b47a58084815b014c8c78fcd2276057405680d507c236dc8eb80d1046e3522068c03701a1035605680532276463c11b8e72815b463c06a8e53231e014c89d8db709ce01bc420826b08a610841c984330c964b2c05640d5908209ac8c7845307c238a43018e150072098c49a8200813b0fc47aa4083a0321162008c00b08ae0104008814708b2026405186b90106035487f8c9681071ae404e809908ae051c1f08083022e044421083e1005e0e8c22b814719760ebc453839300c210c42b284e501fd045e01783e108420e8c1c98d87197601841d784310aca139445380ff82d2461c66540838d72027404c811721fe114407f814b010503fe1f083a308ae051c65d838f0a6a162c35e842126021e8c07f856f16f9045e67581530b16045c15a81d2820b01c4326910e81ff041407f8c8282230024030813d0aca13940a68c748023002c04e809919e2028c04c801102220f8463a83312026233445d80608223408464e40118132028c0918011193a099403d809907c2052c6448433084204dc3278c71013f48cc07f401181460264091809f07c2004408c81111912192c21983e1026f070c63a4011884232049198d2901fe0e0c2c780111921046608c8135829605cc27c91c9026904661f084330c96322403784e7038604642e28c6e82470f8401b9137193a33ac6c3825908b24acc65940118296004207bc1cf0319002e005806a817302e407b40e584be030203ac64f00e9002e005812301ca04dc7a980a30132021485b8013215a338a09bc457028e116409b8099030233a48ae86b903320f6c0c380a3261e02120c3d15d030e409c09e8fdb02ba) (ReplayFast.packedGroup 6 0x4aa436680470f12167c1fc8463085a10ac7f09021002e01b427280231e6a3b5c1ca929f001b071c473825904be0032011c0470ace13949548789085601b43d682170496104403a82271aba11f4767400f844a000a006d01700f63ab409e86cd0131002e0ef80030102008c04f8443001600ec0c6400b801e002c08c8003013e08e4006842b03f21e2447c8046813f027c005800f012e0f7471c400f80160204007409f801602040078239001a002c04b8e39020e3882011c00b001a020411c800307a20fcc1f680231c6e395c0528e5c8047003c220806d0a0a22d419980971c71002e11c800d0102000c05490ff00160fcc1f6814d0046391c026811f1c9d008e72b92471c21002e00190ff001a1984040823903be1b4c8fd80610016110c0f98023013e032e01d8152813f192c21586611cc607041c787ad150603e2011c00321fe02a4325842b0cc20e4c1d1823b0485002e00190ff01520184325842b00460e4c1d182010496002c0a6402380c2192c215806d004639a472e8e81253e089a011d30121fe008c04f8e56804743fc330806109ca10ac01d83b9201616d412c81390419003622c8097010208e40ef800300fe06441f686cb1c7e00341f18e21050a09cc80c82451c1a08c456d400d80061b1c22183ed0d96011c0208081047211040ef8e37043200ec1dc83b70916032c011800d1c7a12646db812f0ace150a0c8c097000606443658e388323025c040823903be000c0aa8e3f07ba17dc11e9019032108f671f803b07e60ee43da9243048a38341188afc82ab1b2c0014081812e0204126800307f208f2040c24d047e000c1fc80810b6a21b40aa80971c1a171471b4155849a091c0aa4081849a091c0aa823900061b3402387890101093636880028487092c48d88a71ca2090a100c4270726192c2e2824b1c2634e44538200810311042158e891236230c4628080848f1b0c00142439cc624b46a6423fa1fe076211ed1fb1c7908e60ef8e52843f0e4c1ca8e5683f307e410f422791ce246c72883b5040d085e53c906314e9020610b80810c96308a03ac44100da193c9748074821f041c928810e843f16f4744417b8b8a24b200bc003043e162c0ef925f1fc20fe404b8135002e05ec112806b08fa43fc36984591be203c498084e70286016a0bdd0211b19005e00b822508b1005e220925f07a24084213839300da192c00b84e7038622fc8098fff1fee2b3c6bc4017826a408400b8d31103a34ca00bc64b088204d492f83d1088a109c1c9806d0662229c459888909c6379440e83c31bba126436985590aae05ec00b421f843e021e8218002804b11040128086843f000c0ef925f1fc20fe409a8097043e0896365806a843f3d6410e84e71eb610ac03692f51e9d08766fc8df71bae37d487f91791b85086669e803f1c6d085e2728402841f458c1e4420d9c26386c70f8e17072a192c07c420b87e63e22104c9b505924834064420187ae0cc204cc09900c107f67648ec11d8a11cc75641fb8c9611ca0fac3f91f8d047e42883d5023d06d60da800283db2c5c00141eb8c9a461c97b41c78c9a461c8844199a47604320c7c18f081e06620d5c3dd1cb903e612581c6815710a40d583ac80ab0fb41648055136a18242288ae70952161c07c80410d3a1a5c2ad80ab040a422c385811d09b21c9c26f41e98f120664332866e8207025408141e78d7e000a0efc0030d7e076604b806a83a71adc00141cf812a38ea0e6c0951a79072604a8e38836302540d841c7923606620dec64d230e246c33641aba22204320d1c0971d41067e3c4831a828316fc118825f028106663c4866c8063097401841978b7e097c15240358c9a16f401a825f103505366a18d471a82053469c41919c72383471f814d1c6d063690d9223004500060a2864b0f12043447788eb0abe20a4799866d03d600020c3cb47114d06062df802d04620cfa076c44501d905de1ea8918800b0ffc0024129805e04a20b9c4f5037905a61748196828f1ac40a3416787a23e220aac0971c81003e04b8e3e800b0014007415388860f9c90d8463077207f4981414d809a109c20541398c9600b4220806d0b7e08c433a800f232104de28e84010a2d04ce21c81c6825716f4214909311523a241d5878121b9048e2c08b8080b3110412f805881db160488180ed1701046604b8e36822f08248e140ad815a1562004c0091e4104560048f38822300245fe410f80123e5a085c0091b4504160048fc08207002473540ff80123cda07ec0091ded03be0048d9a81bb00247db40d580123caa069c0091a1d0346297906316c903362de83930c9610a47ff88af114e157c4448e8909c63b42064c44b09da02f2001c009000502b61438556814b09c434840a3a2f23ada04fd1791c2102762c591bc813307ec02340938cda4bac1d8408b90aa2b72042c3a502e901c62728190801302940044025903e2c12008cb4711ce453a005c8a712590026035800b008200240088025033e0104005800900220094042813308b201c485b8013215a439c12c815721fe0f842108a93082a16547f6852f08ea1e048dc88af2026157c4668d8b008e0b846ec8eca810b0104005800900220094099800b0012004487f90b702ae439c2cd801304b2248c20a8fed0a5e11d43c091b9115e157c3678459010737843374071804a)) (q (ReplayFast.packedGroup 6 0x246924097801233ea04ac009194d024e0048cbc8103002464b407f801232da03ac009197101b60048d2880b30024666404d80123482024c00919ed00f600480d2804b10f402440158f5a10f42b6916c801f006c01e400b889205e42c6925f2226181c7c3828325c212fc04e4009812e002400a80608013002c00781df0cc215fc2768003088a02f400486d300da3e22004c00b001e077c00180ad0012013402c802500ea025471f800307f20202012c00b0006077c0569305142d0026004824d0012009400584ed0afe003c0ef866100fe06c422286d31f1202f4036c021096201b46974021804202f203fc009004a002c8688059001e077c056902921ce03bc07e80dd079609640874025801613b42bf81df00fe112c25480b1019242cc00b8241008202e407b8025041100260058059001e077c03f8bf10126044406a80b901ee2c940ab80ff0012425c214878103f1024e5f8807f03be002c05680b9039102067c4800a80eb0f54857812b116901b607092aa80b3002c00a81df00b204547a480ad012a390a02cc24d002a0184001800b03be4c14056806d005e003c87f930503be02b47c483d100da13b422280bd0c920dc40728ee8801700540ef800b00b204147a08fc521fe161c76391fb2432042c0fa4059812a000c02c90ff002a003c00580751cde3b143688fe11f8645e47dc4075a1fe002c2c390430da248647bd800b01963b04007800b103a028a02cc015001e002c71d8f3b24be3f84222922907f23cb4791881d1e79005604b8015201a005402c80a92042002c0e7405980b2002c00a9021020501668068014808b44a4756401583b2000c3698014804b055c5de84cb2349005605280030a6a003c330807f002a00941d181d921fe2b640c4812f008a16443688de1071e2b0c0d981af157a41dc54a4045802a003c0ef9189002a36dc0978003014a076487f828d00b20094019800f08520e4c21f92bb22ee03c409e891b114e16442e28092804b00940228015014a000c29a81df00fe43fc2c89305239e1b4475f8e111d7a062403a406d83be02547304045814a000c0369305008901b600180a500da005429a807f0b224c1491591cf0312020403a8e448103003c330808080eb058c0ef807480db000c3688025812e000c0529305142e00560528015004a40a4022c1df1eb500960128003014a453400a81df1fc23b0c1eb90e704b242dc01480450da2068a022c00f03be0dc43268e92804b0054052800321ce09640ab8599087e003c0ef80450c9a3ba200ac0a50006439c12c81570b3210fc007864b002a0094022c00f0b8a10a41c9806d023244d2012c097000601b40528157001e10fc00a80cd08520e4c7f0864b008a439c12c90b7005245342cc853503be3ab436883f9008e3a6c57487ad07ae44d40688475013d005604b80031fc202948a69029001e0054368811f1d5a3a3475a83dd020d0056001807f1fc2011405290b7002a055c81485990a6a003c0ef8661008e3c7c3d681fb1e4e0fe487c8ae91fda3a74247909f1ede4bfc1368024823f000c03f8fe1008a0294814800f03be19843688171043a02040b587ad004a09cc3f191791dd9046623a8671202a30c200fc01f202a45d2052c1d900061b4c052410b83be002c7bf80cb801e002c8bc8f60814b002c00180950a6a2b2c87f800f03be002c30a80a51d8e38543258fe103f902960ef800b1efe003c30a90ff0cc2002c3259179014a3f841f686fd0196396a052c00b1ec1027e0078429072610fc03688ab22ea14dc8ee40758ada14d42a592d920c6079455d88330fba2b1202cc10b012e016487f914d0399016600180970216077c02c8d511afa4c1403a8d7080b3042c0019305001e077c02c80a51ab50166085800300b210fc04f4059a60a0164091410b80160464005811f02150296368922b0149027e04f86d1001e01b404a8d3f1b12055c066409f801e077c91586d1013e368203ac00f245635cc44e807480b3003c0ef80591b31048e9828d54823f047c04a8d44823f002c87f8d59001e077c6d48fe10da236748bc8da6814b02947564119812e35d202cc6d1245636546c880591ac1027e6d883d5013d003e04b800f08b103e69158002815b13b42c3844524be055c61481230962132c11a80ac814b355440e8d5681033ecc77a8fb500b23e7201ad0e923f5008612080170aad002e04a800a802f13dc3ba80bc801b1c1432f82048017002c006808108b200d40018fe1002e10ac325802100760fcc1dc900b204e43ac2da8259027a025c338891b11664a3411480e90f12011c369806a8043192c215806d00420e4c7ff88a725220182010c06d014a43fc04b8020814b01b47a7842b22f222dc94b402188563c940108f1e806b020404b806b006a000c87f8fe1002e077c030843b08b203c47ad8f6909ca10ac2df900b072a09640f58ee8806b077c1f1809700d643fc22c80f1006a3ba204fc0351ad5020600186cb03b1008e1f98194801b002c00b8097001e1164006806b00c2000c7f081df09ca10fc87f8ead085601b47c68f650c960e54463886b1fe23b92006c00f08b2000c36886cd008e1e242cf83f908c610b47f0801703be01b40118f491e5e3b4c00684e71bb643ac0a5803b007201ec7928e9f04b201d61eb92b2801b0e542158ee30019008e00186d103be) (q (ReplayFast.packedGroup 6 0x19ec8f9852b0042011c1c58127096636f42aa8af28023020400886550006091c0c186cb030e1b1c00541878d9601ac80c817b814205ea0c1c2470102000c0088655082e03d40c140a7884e029c2368d8d030e357a0c5cee907c6468c758418383061b2c03f418380c2406432a81831d523dfc77086c7008e0094112418380c24064365806b048a049c0c1817b9c8a393c1f1817a8307020432a84170d8e167c023867d0cf6159c03c819300260b1404741339ca6383c72781331c4503d62ee87cb016f0d9404840118006020422480bd0022081436580b700d6018423784fb0e0a1bd4040901908921b1c0a386c30f42011c3e18245024e17ac2b3815903021184107822304261d7417482e70b3e03d20c0c1a9077a064a0accead1dca00947c640f58292013c0c58804816f0044102901900c23aa477086cb00d61b1c0a38047004a3dfa008c081089202f40a38011016e1b1c3658182816f392c05b823700fd02de0408e4b089202dc0468013226e01fa05bc13102b100463618081089202f40a380b70d96004436381828023020480c806b00223aac7a78ea51eca068476e401180d6020403084ff2302447c07a8fcd1c8e3d3c76e80111b0103d6040806b089204c403b80131fbe05241108b9721dd02de0408449017a051c80c86cb048a049c0c086c7008e060c1c580f51ca6391470780b71c9d03d607a857315dd060e040805d001613fa0c0c0812032112405e8147077e1b2c3638223008e0914093854900d6167c2c3838b00c2447c3d68b1d15f217dc1b68e4e82f739147078e231c96468c7274081828e02020acd14700fd0206040823882ab03fc05080fc825f028411e408182aa04bc040806b00061a2c14281b303ea08ac12d826f159a1b0c122412f8102405a060caf90fa22bda040c06b0006020413386c31fc20302087c1710662025a060c1b303ea04bc09981388103048c03fc0a100d5007e0018001803e028403580a90476006400f808100020514095904303ea0184272807e8003020400f801908560304084847d0002208a060c0a90475020604081b321fe01aa040c0a1003f007c040803b21d6048a040c123003e006487581350072020409581b3072610ac0bd8061258607d2040d0210475016e8c3810e803f007c06081590032007c11a84e7035e068c05490ff047e02040a1847d00b61e2436981b0818301ac87f80c11fc20a020acc019003e08d401d8077027a139c03590ff018207d403fcab1085601fc0c0812e80ff402c12c807e803f007c11a41519eba089a00fc01f024604bc00c84e700de10ac94b8fe1027103a60d18f5d021501fe1fa80e8803f00642158235024607d427383f91fc21b3492f8139008e07c4030401983f209ec3259305003205440ab8159003e0fe403f8111042e06bc11e839308522ccc8fd80fe80ff00640ab80a10245007e00c8157260a09ec035809b04f600640358157003e01160508094803f3d740fa4019a60a006413d864b003e011408881fd039e41ec01c8256808b4c1400c807f0032007c0c182591b8e01120c1c07d21ce00e40508080803f006413d8183003e096403e8039039e09740e44183a60a006403fd1290399007e00c827b003e44a40e7401f87f20284894802f0b2200640408fe121f22ba403f8fed1d3a0f5c23a8781003d02b605081108033006413d864b015a4c140c1917903c241ec12c826121ce06ba0f0c0cb1fc2068a0c1c61503c21984982838f048a16fc11891790142044406683e307da2bea056c27b003209448bc8288803309ec00c81f90d164c1408880970142068c05686cd01ba046401281ea81930284128401988520e8c1c981e104f6192c345828b0b2208340fe801904ee060c23a83d107ae246c7e580c9040208240ff80ee841b16441478445088601ac21483930c96006485d818308ea0f5c48d8fcb020607fc106428f87f21644231428b84f6094485d83d7051307647f082878142047a13dc27b03f248ac140c6d1027245e4097427b84f643fc0e6807524561b44976807e84f74c140fc4277812e42ec756427596fe11845b94071884e0e4c03842738dea4ada053c4e50ad2029a0edc1db029100260048cba84e3002468b426d8012342a131c00919f909560048cde84a70024654425180123362126c0091905092e0048c808487002463d4241801231f211fc00918d908f60048c728477002463a4239801233c211ac009191108a60048c8a844f002464242198012324a10bc009190d08360048c8c8403002464741fd801233720fcc00919d107d60048cc083d7002466141e58012331a0efc00918f107660048d04839f002465841cd801232d20e4c009195d06ce0048cb28363002465641af8012326a0d1c009193d06560048c908323002468a418d801231da0b8c00918fd05ae0048ce082c70024667414d801232aa0a5c0091a3104e60048ce4825f0024676412b8012338a091c0091939047e0048ca2823300246804115801233fa088c00919a9043e0048cbe8217002464c410780123312082c00918e1040e0048d0681ff002466d40fd8012329207bc009199103be0048d1a81bb002467c40d58012344a069c0091a3903460048d1e819b002466b40cb801233d2064c0091a1102e60048ca08163002468640a58012349a051c00919a1027e0048d22813b) (ReplayFast.packedGroup 6 0x28a01ec01f028e015c022803d0006006400f86bb00b200bc1f1807500b6055203ac23d014208fa02dc47d02ca06c40cf825280b3001404d811080af3f84001404580061afc00f403d8006007c35f8003003e3f840e980448033006400f800300023f8435f810e8033001400080490486076400c808104e23ffc4578853004a094487f8075032e0792012c03303c6079200cc001003e000c35b8190800b007c001800507e6090400080d50d7603440f680fd028a02048e186bf2532034c23a80ff0b6a066412e80f6800b007c00c8041000a000c000808100761adc813815300ae056a002c019000a000c05c86bf026900660f6801e800b0004001801f088e0014914811f03ce0322002c003003e1aec0028475086e0e54272801903da020435f81af04aa011c11e8145021a10ac02d88e68033000c35d844708ea4a6491484830b6a0204050900b04a60964333400781f6118a002d1c500050006000930500050006040800103ce1404001823900321162000c0c5000e063400181a30222020487390b7229a098c12c8029039a000411581150d6e002400281e115b2012c11480af027e07aa003c0c50006020406c8025035e08f412a8599006610a40ab914d0002073c0b585c5088e1adc23181fd071e09141e88fff046207140cd88b1156e001c06184f0804b031404080d9072602b4001808304a6034c125914d0066024c11580f9014a3f84136803d009a1b34036802500b103e6001914d01261adc0048ad91fc2065413680af009604fc02c4083818a020406c8003085200040918599216e055c8a680290472111c35b86bb08c600241c782451dce0f44585881b075e1934457855f01061e0429984c9162a1f6c05140d984b2439c09140c5818a04bc062812b01f2077c00186d10d961afc0b8824b103a08e2062c0c500061afc04080c501f2042428080030472036487f801901260ff409c40d984720204062850100061b4400c804c818b02040958003015a031435b80a104aa03fc0fe8ad91ffe441410b40c58472000c280801901b102b600f80030216031435f80ad0416000a085c0c5000614d4105811a818b002c0a5800309da111404080bd04a61924000814d0d7e06bc08580c520f61adc04a414b803e000c35f807e826b02840664133885208ba045c5bf0116065a08dc1a300160372087c28704a1011602281fc81db0184005812281c70284129401f8472007c040845881b3028412a409fa0da03647ef40978de22a9a029c3ef173d00f62e185f707aa18ac48b8915109e22cc96a8fee803b112405e400b8016020400e803d00d5007609a800b003a065400580870452014c0a8820080a7000c00580010d6e086200ed02108b2014c071801d0286139c04380030016497c00083d107f210ac04b809f021e11f435d88ad013a3fec4b240e3803a050c27380870006002c000812b02de038c35d930080a7021c005818d00a605c4073cf5d0209014e00183f924bd00f600186d100061b2c222801d00161afc073401d8006007401e800b01021b4c87d403d801600f200ec00b003a00f601e81e50102497c810827107a2090c000864d02961afc35b82510322097496383f300910076005808102ae03b4001400b823604cc029801d001505663c481c682670074029811b00221b6a096c2210c8d044e7b08f7f22f23aa2029c1790b1e4bbc229805300060104912812d11ea044a096c4bf15d1044e0bc81ef0225014e08d80530f09046e0208f4a80a7163c0bc855b0f7e007488980510505007600e80110235007600188710f0a014c00e801319ce05e422986bb0b1a4734889814725de01043518f870d6e12fc25e83d104d619fc24c81d120120da403c87a304b209a456f85b5025a3d6409984351e463ea40ac8fa4826710ac03581331db505661198b1e82673fa44928875054608cc7ab412d88b200bc214881b075e102432688af114e157c459866f236a4c0477c41218e461e7208dc0410242339c0bc858b25de05cc01d867f0f0a3e3c08d801d21e2417a018c64d0061030606087df0fb22c8a033c44900cd049e01b80a9181502de3e28185016d039e914812b1fc204e487f842701ce0294026868f012503ee0018085889202040018449088e0212073c0010471038e7ae8162810b08e400f8458804f06b459487d91669008e1d2808902ea0524096821b004d00460088023000501a61b280688023020433080110de21bfc32c808501c6000c03084492032038405e877701ce1a2413281b5028e1b0c0358047048a049c0ac80fb02f61eb458c8133058a0f641de88410c262c8430b8b1c82f73d6c0c58f7e82672be459187df0b3e2c4207dc0810022021400190190cb2112407080e70d120994361817b00d5039e008800320321b0c87040e388a603ea042c0110dfe1bc438187010df202040718449000500460088002804318f412240118d96004404084490d8e011c80c8021010a42dc86590e721f216640ab8013028e1b0c8f985dd0d0a3f7c0938533058a132457940858022020498486b1010240640088127048a1124363838b0042018403580470f4e03d407380bd010a004c02980770a42147c0c9856d026643ba042c449010a3f7a073c127048a011c1c58591083a473433d85ed15e5008604090190892039c07988710b0213b47c486c70d86)))) (q (q (ReplayFast.packedGroup 6 0x3f54000409d84fa000204dc9510001026600a909c812b0054811408f811e0002049c0150dad0146028800081230054141408d84fe0002044c0890001022e00a8384810f00541c54083802a0e32040c01504d101fe00a824880fb0054122407b8122000202cc08d000100fe7ef80008043008401dc01500fd00860008ffd0002005401d83f5239a112436692990c72194c01086b72016470c08b838b23f6131c0f9803f1c7639bc70a8e7500b239da01fc001002a00ec329844907ea1b3494c86b70bae16d48e68563238611d4813813d23f607cc263900b071618e4010803f1c82386c7418e791d0a016611587ad01ae019454d403f84b200fc74386671cf500fe325930100b100ee1f9803b176200042249299076e1cc4020803f017a01ec245865a80f7000400a929900f647342f0859d0dad00fe000929900f647341db8731204e045c2e98041224e00fc0ad407b802a402c008826880eb01b45bb402b805601d455a87df154901d63e887d9154501a6000801520da2c24096814880cf16fc1308ad480bf0004224809e809f000400a82030c0a076a026c001002a0bec02781488097000402882151fbd011600081a700d20242021c1a5006700cc3ed87d50fc22d7a019c0330fb21f7c5c5403396b61f445ae4027804e0f5c0d540279cd20f8c72b40158022116400080030892005491480010006005402186610d7e0a3400584490da61b443e4804504d60abc15480a921fe2b24019806702521e8c09e81bb08c60f440238061009a009c0258434809b0a3407880e502023b6c0b68d5e808b00040018fdf0026013402282b300f1013600080030892024400a81b900650116000805f00063f7c02784490122210400a800b00861afc36987c90da2011415c8259015243fc5648033025241740df813d08c60f44023804d1bc20f141b88f7f0c9a249c785404d8cc2072c03080750ace013203acaad00c6064a036c2750fae2d3a02fc001000611240488015036e00ca021c0010892017a01ec001003a112429584db01c212542564015802a036a016c1d700010056001802d0da23b9401680a91abe00b47118001008a1b4c35f802d1b92011c7749179002a3b747558060805b000435f86d1005a43fc0548661008a0a34326825f00da01d46db807b032e41ec4269001105a09ac7ef8841008600f410e810902820f4408b91cc80f7011403a86d11bd901d60369305000201b412f864d00ce05742248033027a1afc36886d3005a43fc05480750116065c83d8401109a3f8c09280af1afd01d612f8d8900ea01847c68ed91eae059c9404075808e3e3400a8e4e80db00042248033015201140ad405d8856056202dc2eb228101160228002809b3e647d28fa303f63e9a022c00108921b440a780451ef6000402d83ed008a11240a790ff009a1afc089405b80020114224814f21fe1b4402681690d7e118c01980670262007416880cf02263dea022c6d3008a016c26884c72386017202dc0010da62bd402e4045800211240248011008a016c94c805d80021124368805d21fe02a4006804d051a1afc0198067027a04c400e864900da039407880611db63b940538e2280db4c04215867312423fec04c40678002112404680910026117a02dc00108921b4487f80a9008205a41c7914515ea0fcc80581f723860ad415990c306561bea02cc42b026e42a43364057864a0c9c26d405580ba0002026c01108b1012e07886031dd23fe477240498002013c0be808c808b0004224827902fe0242019c033000100f669b8d2b1a6634d48bc8d30806701dc4aa807a80572abc55687d31541007e89480010016019c0ad401981420702006c0670001001600080f30c92002c984800508b2031c03540098e020032002c45920f6393a000c0030012001428080010006006400f809d010202a4810804d03fa02543c4857306da1e8c1c58b550b0e03bc8c082010312058455f4025845604ca00fc01f008a020400c8047004a0954000902101c500960008037000a109c3c485bd1ffe22bc456855f1ff619bc12c807d027a3c440c780ec803f01140008003007e04440008003007e408404d401980061aec00f400583f24034000c005000600ac0008033009200640c8801f0486002c04086bf04e20154128802503b100ae0198005003e051c00186bf0d760064005804b007a0284015404b803e051c00186bf003205c4125823d01ce063201ec09504a603a40d7402b828a00ac088825503fa011c23e83e3015500ce04380048033000c004c6b7003d0016002800901ba00f40658437072a0064272818d003e000c04082630d7610ac08c85670f1200ac02580330a26146409e80bf225207341cc81ea8067001400c800901ba00f40658395086e0204131842b09ca239c8c381ea801300f400c801f000a0024120810303a603bc1ea8331115e157c04080d30b7a000c21386bb03d20342004c4e50012077c21b80810496000c21386bb049a1e2401986b702e100ce040824b072616f40de810480130024040826d08fa000c21386bf0d7603340588789040e23bc2af92cd020d002621b847d0066000c040842707ae41d445388ad1ff6002435d805a8013000c04084470b3e1aec23186b70d7e015c026806d0ace05b409e9129048a493c0048b0b0466095202bc47d09ca109c1c99187040e) (ReplayFast.packedGroup 5 0x431c9664043810201e200ccee700fa006456a4027804e002c8fd83f90009010612c901700d6464c22c403d85d20b9c048403384ba02ca016c069011d00ae1168066802f005c0f94027824e000a007c00f00a5008e7ae806a803f158c1fc807509a6190c0454017802e02da00ac3f9015d003e1f7809e800b01ac00a80b5202e1aec043809d203200e4002900d001e008c01380a1008e007c1198e4e804f02640644023802a02d480b86bb010e027480c8039000a403400780a30042158c2308023013202840134023800a403400a84610ac602d480b86bb010e406401c800f0146008401184d30076009e013806d008d008e01d8027008a011a00ad019012600e4051802100d60284020400f810a038481587a301be1e9435d872f009e012c03f800f018d001601d8015005a008401c80a30b22406400280230082024a011c09d0d7602d404380470086026426a802b00c6007e0608192800b00540109019003e0014722401f810a03848949019170614842c88ad90072028c00f824f10ca210c175805b013600f200fc021203202148948521017a007c0708b830b222b64011865f013a026c34d805b007e01fc30240238072028c38281dd01d6080c025805700fd007e2d68362802b00e480c90172252008400f803b002a0844042815b0092028c0108273095a3e0c052802700461c942f285ad003a04c403d803305ce02343ae80419c8a00bc722806b1c9e394c0da81771c8d00ce042803300f602b401087250e7e009c020830101220ca43ac86a3008e0114230802b00c603040c04045811639c4035804504662c0a045c48916010116738806b0fa608cc576403381620c8c04540238196030c0118086802b00e405180210076009c042912902b6012400f9017012a02e405f82b10096026400a8045008e010c019846100db035c5a6806c8173007c042912902b6012404a80390146008401d80272032405c05c80cb049e013c3028059007e04c434d80bc8197021400a8045008e010c019846101ae01b4738806b0f9e08cc57f40b980720214058808701721aec02740c98086011a04ac0390146406404280e120561e8c3d2859d0d761d4c37a872f095a013c26d804b012900562ce86bb002a1ff2011c59d09b5005604280c90eea13f400e4005802a0012000c01500460002064c0f5000102de05b800080a700540298000818f00540a48000803b007400040c5802a43ea01ac015006902d605a80008187005488340bf802a1bb205cc015172102c60ce8000815f498400040ad83de0002035c01500d502ae9848000815341b400040a7802a49da052c01521ad028e2a78000813f)) (q (ReplayFast.packedGroup 4 0x660068009001600840028085000201ec03b806b1b6e4604098801d012e129c24b8e231a7e392c7228e5308fa0f5c13783f9167500360058005001e391a004c0ab0009000600280ab007601dc00480070ac60014366800100a2029c044801b027a003200ace1f1c66057c731400d800a01ac007800b08b2008400a8db7001a460409d84e3003201147158d3b1c4a389c71983d702d9006673b8e5b1c52399c73a8e6f085207c200ac00b00420014007821f08b201047298e470872392c037842b260244b2004c3f90009000601e8077010a01340058059018e000417e800d0012017c01380ba800b002c002800b004201041c78081003201aa005c4590042010402a90211fc20054057806b07a200ac3268023008604a41b88013007e09ac062800b1d6e364c0188fa4804700ac05783d100d600547f0902100aa11640108041229a002c7a980231ef5002e005802100c213940178f571e9e07541ca84371eb6017435d8046805f19340118ded1eca362421b81c2805702bc1e8801508b20084020802b229a3b6c01780490b7a3b92024c429075e206c457864b0abe19bc77486bb26023b82015c0c500aa010c00a807d00d63b9c010838f20421164020802b1bc2020456a402b9dde35847468dcb1de2050c01585bf00e62ada022c42b2602) (q (ReplayFast.packedGroup 2 0x2cac08e803b0012005c041803501560fe40038015001a08ac00c800f01c24134090802c80331e248ca80251c51003e54c8065003d00367058e111c3a385c0388e1480131b34002400180d60284006800900160084002800f043e0214000807b02ba01dc09e806b08b200647118e4b1ca610ac27384390065) (ReplayFast.packedGroup 1 0x4400180050d6e0014035800b08b20084042804d0002004c0148037007200fc054826b007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33782 : (runProg 6 (evenMask 217) (s33782,get4 s33782 0) p33782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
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
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h8 h30 h68 h70 h85 h94 h102 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s33782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z4420,Z932,Z932⟩,⟨(R u37 Z1875 37),Z6472,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2619,Z7386,Z2619,Z2619⟩⟩,⟨⟨(R u8 Z308 8),Z3570,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1195 u85 85),Z4688,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2139 u44 44),Z7050,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u120 Z2790 120),Z7485,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3763,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),Z5380,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2329,Z7136,Z2329,Z2329⟩,⟨(R u121 Z2940 121),(R Z7619 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z765,Z4100,Z765,Z765⟩,⟨Z1651,Z5851,Z1651,Z1651⟩,⟨Z2463,(R (R Z7239 u30 30) u94 94),Z2463,Z2463⟩,⟨Z3158,(R (R Z7722 u30 30) u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3394,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z4488,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1906 37),(R (R Z6510 u30 30) u94 94),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2657,(R Z7411 u85 85),Z2657,Z2657⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3618,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨(R u8 Z1218 8),Z5005,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2194 u44 44),Z7073,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u120 Z2840 120),Z7510,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z621,Z3814,Z621,Z621⟩,⟨(R u91 Z1426 91),Z5416,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2365,Z7167,Z2365,Z2365⟩,⟨(R u57 Z2956 57),Z7644,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u8 Z786 8),Z4192,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6250 u30 30) u94 94),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u108 Z2480 108),Z7263,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨(R Z3207 u94 94),Z7744,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3447,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1036 u68 68),Z4560,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1974 37),Z6558,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2690 120),Z7431,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z469,Z3665,Z469,Z469⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5276,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2259 108),(R (R (R Z7096 u30 30) u85 85) u94 94),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u120 Z2896 120),Z7533,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z675,Z3858,Z675,Z675⟩,⟨(R u27 Z1554 27),Z5575,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2403,Z7192,Z2403,Z2403⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7676,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z813,Z4268,Z813,Z813⟩,⟨Z1773,Z6348,Z1773,Z1773⟩,⟨Z2556,(R (R Z7309 u30 30) u94 94),Z2556,Z2556⟩,⟨Z3251,Z7806,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z153 4) 8),Z3517,(R u8 (R u4 Z153 4) 8),(R u8 (R u4 Z153 4) 8)⟩,⟨Z1108,Z4620,Z1108,Z1108⟩,⟨(R u120 Z2054 120),Z6690,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨Z2753,Z7451,Z2753,Z2753⟩⟩,⟨⟨Z504,Z3719,Z504,Z504⟩,⟨(R u27 Z1372 27),Z5337,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2275 108),Z7116,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2915 57),(R (R (R Z7582 u30 30) u85 85) u94 94),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z728,Z3883,Z728,Z728⟩,⟨(R u91 Z1592 91),Z5760,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2434,(R Z7217 u85 85),Z2434,Z2434⟩,⟨(R u57 Z3106 57),(R (R Z7699 u30 30) u94 94),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z883,Z4344,Z883,Z883⟩,⟨(R u4 Z1831 4),(R Z6418 u85 85),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2586,Z7341,Z2586,Z2586⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3326,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,Z4436,Z936,Z936⟩,⟨(R u37 Z1880 37),Z6482,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2632,Z7395,Z2632,Z2632⟩⟩,⟨⟨Z343,Z3577,Z343,Z343⟩,⟨Z1199,Z4704,Z1199,Z1199⟩,⟨(R u108 Z2144 108),(R (R Z7057 u30 30) u94 94),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R Z2804 u102 102),(R Z7489 u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u4 Z576 4),Z3783,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u27 Z1397 27),Z5389,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,Z7141,Z2341,Z2341⟩,⟨(R u121 Z2944 121),(R Z7623 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z772,Z4120,Z772,Z772⟩,⟨(R Z1655 u94 94),Z5862,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u108 Z2467 108),(R (R Z7244 u30 30) u94 94),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3172,(R (R Z7726 u30 30) u94 94),Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z35,Z3415,Z35,Z35⟩,⟨(R u4 Z992 4),Z4508,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u37 Z1911 37),(R (R Z6524 u30 30) u94 94),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2667,(R Z7417 u85 85),Z2667,Z2667⟩⟩,⟨⟨(R u8 (R Z377 u6 6) 8),Z3633,(R u8 (R Z377 u6 6) 8),(R u8 (R Z377 u6 6) 8)⟩,⟨(R u120 Z1231 120),Z5020,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u108 Z2201 108),Z7079,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2850,(R (R Z7516 u30 30) u94 94),Z2850,Z2850⟩⟩,⟨⟨Z643,Z3820,Z643,Z643⟩,⟨(R u91 Z1430 91),Z5462,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2374,Z7171,Z2374,Z2374⟩,⟨(R u121 Z2976 121),Z7650,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4220,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1729,Z6302,Z1729,Z1729⟩,⟨(R u57 Z2493 57),Z7281,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3211,Z7758,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3463,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1040 u68 68),Z4580,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1988 101),Z6584,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2700,(R (R Z7436 u30 30) u94 94),Z2700,Z2700⟩⟩,⟨⟨Z478,Z3689,Z478,Z478⟩,⟨Z1321,Z5297,Z1321,Z1321⟩,⟨(R u108 Z2263 108),(R Z7102 u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u120 Z2900 120),Z7556,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z3862,(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨(R u27 Z1564 27),Z5671,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2411,Z7199,Z2411,Z2411⟩,⟨(R Z3073 u44 44),Z7680,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z822,Z4284,Z822,Z822⟩,⟨Z1813,(R (R Z6360 u30 30) u94 94),Z1813,Z1813⟩,⟨Z2563,(R (R (R Z7321 u30 30) u85 85) u94 94),Z2563,Z2563⟩,⟨Z3262,Z7844,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3524,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4640,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u121 Z2093 121),Z6706,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2770,Z7457,Z2770,Z2770⟩⟩,⟨⟨Z508,Z3743,Z508,Z508⟩,⟨(R u91 Z1380 91),Z5357,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2287 37),(R (R Z7122 u30 30) u94 94),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2925 57),(R (R (R Z7586 u30 30) u85 85) u94 94),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z738,Z4052,Z738,Z738⟩,⟨Z1606,Z5776,Z1606,Z1606⟩,⟨Z2439,(R Z7224 u85 85),Z2439,Z2439⟩,⟨(R u57 Z3118 57),(R (R Z7703 u30 30) u94 94),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z898,Z4364,Z898,Z898⟩,⟨(R u108 Z1846 108),(R Z6434 u85 85),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2590,(R (R Z7347 u30 30) u94 94),Z2590,Z2590⟩,(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3339,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z954 27),Z4452,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1888 37),(R (R Z6495 u30 30) u94 94),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2645,Z7401,Z2645,Z2645⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3591,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1203,Z4732,Z1203,Z1203⟩,⟨(R u108 Z2156 108),Z7065,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z2829 u56 56),(R Z7496 u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z592,Z3789,Z592,Z592⟩,⟨(R u27 Z1401 27),Z5402,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2348,Z7148,Z2348,Z2348⟩,⟨(R u57 Z2948 57),(R (R Z7635 u30 30) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z776,Z4148,Z776,Z776⟩,⟨Z1659,Z6122,Z1659,Z1659⟩,⟨(R u108 Z2472 108),Z7248,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R Z3183 u30 30),(R (R Z7730 u30 30) u94 94),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u4 Z1005 4),Z4524,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u37 Z1960 37),(R (R Z6531 u30 30) u94 94),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2676,(R Z7421 u85 85),Z2676,Z2676⟩⟩,⟨⟨(R u1 Z417 1),Z3641,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1238,Z5045,Z1238,Z1238⟩,⟨(R u108 Z2251 108),Z7083,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u120 Z2888 120),(R (R Z7520 u30 30) u94 94),(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨Z648,Z3824,Z648,Z648⟩,⟨Z1467,Z5494,Z1467,Z1467⟩,⟨(R Z2380 u102 102),Z7179,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2980 121),Z7656,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z796,Z4236,Z796,Z796⟩,⟨Z1737,(R (R Z6308 u30 30) u94 94),Z1737,Z1737⟩,⟨(R u121 Z2529 121),Z7288,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3221,Z7764,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,Z4587,Z1063,Z1063⟩,⟨(R u101 Z1998 101),Z6598,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u37 Z2719 37),(R (R Z7441 u30 30) u94 94),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨Z483,Z3694,Z483,Z483⟩,⟨Z1347,Z5319,Z1347,Z1347⟩,⟨(R u108 Z2267 108),(R Z7106 u85 85),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u120 Z2904 120),(R Z7572 u85 85),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u70 Z706 70),Z3868,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u27 Z1571 27),Z5716,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2418,Z7203,Z2418,Z2418⟩,⟨(R Z3077 u44 44),(R (R Z7689 u30 30) u94 94),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R Z828 u72 72),Z4304,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,⟨Z2573,(R Z7327 u85 85),Z2573,Z2573⟩,Z3267⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3546,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1158,Z4656,Z1158,Z1158⟩,⟨(R u121 Z2106 121),(R Z7040 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2776 u56 56),Z7475,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z512,Z3750,Z512,Z512⟩,⟨(R u91 Z1384 91),Z5367,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),(R (R Z7126 u30 30) u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2931 121),(R Z7593 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z753,Z4068,Z753,Z753⟩,⟨(R Z1628 u30 30),Z5782,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2450,Z7228,Z2450,Z2450⟩,⟨(R u121 Z3137 121),(R (R Z7708 u30 30) u94 94),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z908,Z4388,Z908,Z908⟩,⟨(R u108 Z1852 108),(R (R Z6450 u30 30) u94 94),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2594,(R (R Z7351 u30 30) u94 94),Z2594,Z2594⟩,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),Z4472,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1898 101),(R (R Z6501 u30 30) u94 94),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2650,Z7407,Z2650,Z2650⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3613,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R u8 Z1209 8),Z4950,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2170,(R Z7069 u85 85),Z2170,Z2170⟩,⟨(R u120 Z2834 120),Z7502,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u108 Z607 108),Z3799,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1422 91),Z5407,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2353,Z7161,Z2353,Z2353⟩,⟨(R u57 Z2952 57),(R (R Z7640 u30 30) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z780,Z4168,Z780,Z780⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6190 u30 30) u94 94),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2476,Z7255,Z2476,Z2476⟩,⟨Z3198,Z7735,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3441,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1019,Z4544,Z1019,Z1019⟩,⟨(R u37 Z1970 37),Z6538,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2684 120),Z7425,(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3649,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1248 u72 72),Z5156,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2255 108),Z7089,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u120 Z2892 120),Z7526,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z669 u69 69),Z3835,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5539,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2388,Z7188,Z2388,Z2388⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7665,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z806,Z4252,Z806,Z806⟩,⟨(R Z1761 u102 102),Z6332,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2547,Z7297,Z2547,Z2547⟩,⟨Z3236,Z7782,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3509,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1095,Z4600,Z1095,Z1095⟩,⟨(R u8 Z2020 8),Z6626,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u101 Z2734 101),Z7445,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z497,Z3713,Z497,Z497⟩,⟨Z1357,Z5329,Z1357,Z1357⟩,⟨(R u108 Z2271 108),Z7112,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u120 Z2908 120),(R Z7577 u85 85),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u70 Z715 70),Z3879,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u91 Z1585 91),Z5741,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2430,Z7209,Z2430,Z2430⟩,⟨(R u108 Z3097 108),(R (R Z7694 u30 30) u94 94),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u1 Z836 1),Z4328,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1824,(R Z6402 u85 85),Z1824,Z1824⟩,⟨Z2580,Z7337,Z2580,Z2580⟩,Z3274⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z3564,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨Z1182,Z4671,Z1182,Z1182⟩,⟨Z2124,Z7044,Z2124,Z2124⟩,⟨(R u120 Z2780 120),Z7480,(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3757,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1389 91),Z5372,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),Z7132,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2935 121),(R Z7599 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z759,Z4084,Z759,Z759⟩,⟨(R Z1632 u30 30),Z5826,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R Z2458 u44 44),Z7234,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R u121 Z3144 121),(R (R Z7718 u30 30) u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z924,Z4404,Z924,Z924⟩,⟨(R u108 Z1861 108),Z6458,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2604,Z7360,Z2604,Z2604⟩,(R u120 Z3308 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,Z4424,Z933,Z933⟩,⟨(R u37 Z1876 37),Z6474,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2623,Z7387,Z2623,Z2623⟩⟩,⟨⟨(R u8 Z309 8),Z3572,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1196 u85 85),Z4691,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2140 u44 44),Z7052,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u120 Z2792 120),Z7486,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3775,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,Z5381,Z1394,Z1394⟩,⟨Z2332,Z7137,Z2332,Z2332⟩,⟨(R u121 Z2941 121),(R Z7620 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z768,Z4104,Z768,Z768⟩,⟨Z1652,Z5852,Z1652,Z1652⟩,⟨Z2464,(R (R Z7240 u30 30) u94 94),Z2464,Z2464⟩,⟨Z3160,(R (R Z7723 u30 30) u94 94),Z3160,Z3160⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3397,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z4492,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1907 37),(R (R Z6512 u30 30) u94 94),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2661,(R (R (R Z7412 u30 30) u85 85) u94 94),Z2661,Z2661⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3619,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R Z1223 u56 56),Z5010,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2195 u44 44),Z7076,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u120 Z2841 120),(R (R Z7512 u30 30) u94 94),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z637,Z3816,Z637,Z637⟩,⟨(R u91 Z1427 91),Z5417,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2367,Z7168,Z2367,Z2367⟩,⟨(R u121 Z2973 121),Z7646,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z787,Z4200,Z787,Z787⟩,⟨Z1712,Z6254,Z1712,Z1712⟩,⟨Z2481,Z7266,Z2481,Z2481⟩,⟨(R Z3208 u94 94),Z7754,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z88,Z3449,Z88,Z88⟩,⟨Z1037,Z4564,Z1037,Z1037⟩,⟨(R u101 Z1985 101),Z6562,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u120 Z2691 120),Z7432,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z471,Z3666,Z471,Z471⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5292,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2260 108),(R Z7097 u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u120 Z2897 120),Z7537,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z678,Z3859,Z678,Z678⟩,⟨(R u27 Z1558 27),Z5616,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2404,Z7193,Z2404,Z2404⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7677,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z815,Z4272,Z815,Z815⟩,⟨Z1787,(R Z6350 u85 85),Z1787,Z1787⟩,⟨Z2557,Z7310,Z2557,Z2557⟩,⟨Z3258,Z7833,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3519,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u70 Z1133 70),Z4624,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R (R Z2059 u72 72) u102 102),Z6694,(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,⟨Z2758,Z7452,Z2758,Z2758⟩⟩,⟨⟨Z505,Z3722,Z505,Z505⟩,⟨(R u27 Z1377 27),Z5338,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,(R (R Z7118 u30 30) u94 94),Z2276,Z2276⟩,⟨(R u57 Z2917 57),(R (R (R Z7583 u30 30) u85 85) u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z733,Z3885,Z733,Z733⟩,⟨(R u91 Z1596 91),Z5767,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2435,(R Z7221 u85 85),Z2435,Z2435⟩,⟨(R u57 Z3110 57),(R (R Z7700 u30 30) u94 94),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z885,Z4348,Z885,Z885⟩,⟨(R u4 Z1834 4),(R Z6428 u85 85),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2587,(R (R Z7343 u30 30) u94 94),Z2587,Z2587⟩,Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3327,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z4440,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1881 37),Z6490,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2641,(R Z7398 u85 85),Z2641,Z2641⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3578,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1200 u85 85),Z4708,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2145 108),Z7058,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2806,(R (R (R Z7490 u30 30) u85 85) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z579 4),Z3784,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨(R u27 Z1398 27),Z5397,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,Z7142,Z2342,Z2342⟩,⟨(R u121 Z2945 121),(R Z7625 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z773,Z4128,Z773,Z773⟩,⟨(R Z1656 u94 94),Z5872,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u108 Z2468 108),(R (R Z7245 u30 30) u94 94),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3175,(R (R Z7727 u30 30) u94 94),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z1001 4),Z4512,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1913 37),(R (R Z6526 u30 30) u94 94),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2670 u56 56),(R Z7418 u85 85),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z406,Z3635,Z406,Z406⟩,⟨Z1232,Z5027,Z1232,Z1232⟩,⟨(R u108 Z2205 108),Z7080,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2858,(R (R Z7517 u30 30) u94 94),Z2858,Z2858⟩⟩,⟨⟨Z644,Z3821,Z644,Z644⟩,⟨Z1446,Z5472,Z1446,Z1446⟩,⟨(R Z2376 u102 102),Z7174,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2977 121),Z7652,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z793,Z4224,Z793,Z793⟩,⟨Z1733,(R (R Z6305 u30 30) u94 94),Z1733,Z1733⟩,⟨(R u121 Z2516 121),Z7283,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3214,Z7759,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3470,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1041 u68 68),Z4581,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1995 101),Z6586,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u37 Z2703 37),(R (R Z7438 u30 30) u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z480,Z3690,Z480,Z480⟩,⟨(R Z1329 u30 30),Z5301,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2264 108),(R Z7103 u85 85),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u120 Z2901 120),Z7559,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u70 Z699 70),Z3863,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u27 Z1565 27),Z5696,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2412,Z7200,Z2412,Z2412⟩,⟨Z3074,Z7681,Z3074,Z3074⟩⟩,⟨⟨(R Z824 u72 72),Z4288,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1814,Z6362,Z1814,Z1814⟩,⟨Z2565,(R Z7322 u85 85),Z2565,Z2565⟩,Z3263⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3525,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1148,Z4644,Z1148,Z1148⟩,⟨(R u121 Z2096 121),Z6710,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2771,Z7462,Z2771,Z2771⟩⟩,⟨⟨Z509,Z3745,Z509,Z509⟩,⟨(R u91 Z1381 91),Z5362,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),(R (R Z7123 u30 30) u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2926 57),(R (R (R Z7587 u30 30) u85 85) u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z739,Z4056,Z739,Z739⟩,⟨Z1625,Z5777,Z1625,Z1625⟩,⟨Z2443,(R Z7225 u85 85),Z2443,Z2443⟩,⟨(R u57 Z3123 57),(R (R Z7704 u30 30) u94 94),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z901,Z4372,Z901,Z901⟩,⟨Z1847,(R Z6438 u85 85),Z1847,Z1847⟩,⟨Z2591,(R (R Z7348 u30 30) u94 94),Z2591,Z2591⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3341,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),Z4460,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1894 101),(R (R Z6496 u30 30) u94 94),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2646,Z7402,Z2646,Z2646⟩⟩,⟨⟨(R Z352 u69 69),Z3593,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u8 Z1204 8),Z4920,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2157 108),Z7066,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z2830 u56 56),(R Z7499 u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u108 Z598 108),Z3792,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1403 27),Z5403,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2350,Z7158,Z2350,Z2350⟩,⟨(R u57 Z2949 57),(R (R Z7637 u30 30) u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z777,Z4152,Z777,Z777⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6126 u30 30) u94 94),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2473 108),Z7251,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3187,(R (R Z7731 u30 30) u94 94),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u4 Z1008 4),Z4528,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u37 Z1961 37),Z6534,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u120 Z2678 120),(R Z7422 u85 85),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3642,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u120 Z1240 120),Z5054,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u108 Z2252 108),(R (R Z7084 u30 30) u94 94),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u120 Z2889 120),(R (R Z7521 u30 30) u94 94),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z665 u69 69),Z3825,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1469 u30 30),Z5496,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2381 u102 102),Z7184,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2981 121),Z7657,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4244,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1752,Z6314,Z1752,Z1752⟩,⟨(R u121 Z2532 121),Z7290,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3232,Z7765,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,Z4588,Z1065,Z1065⟩,⟨(R u101 Z1999 101),Z6606,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u37 Z2720 37),(R (R Z7442 u30 30) u94 94),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨Z485,Z3707,Z485,Z485⟩,⟨(R Z1354 u94 94),Z5320,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2268 108),(R (R Z7107 u30 30) u94 94),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u120 Z2905 120),(R Z7573 u85 85),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u70 Z708 70),Z3874,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u27 Z1572 27),Z5735,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2424,(R (R Z7204 u30 30) u94 94),Z2424,Z2424⟩,⟨(R u108 Z3090 108),(R (R Z7691 u30 30) u94 94),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z829 u72 72),Z4308,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1819,Z6390,Z1819,Z1819⟩,⟨Z2577,(R Z7329 u85 85),Z2577,Z2577⟩,Z3268⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3550,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1164,Z4664,Z1164,Z1164⟩,⟨Z2112,Z7041,Z2112,Z2112⟩,⟨(R Z2777 u56 56),Z7476,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3752,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z5368,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),(R (R Z7127 u30 30) u94 94),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2932 121),(R Z7595 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z754,Z4072,Z754,Z754⟩,⟨(R Z1629 u30 30),Z5786,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2451,Z7229,Z2451,Z2451⟩,⟨(R u121 Z3138 121),(R (R Z7709 u30 30) u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z909,Z4392,Z909,Z909⟩,⟨(R u108 Z1855 108),(R (R Z6451 u30 30) u94 94),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2597,(R (R Z7352 u30 30) u94 94),Z2597,Z2597⟩,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4476,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1899 101),(R (R Z6502 u30 30) u94 94),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2651,Z7408,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z361 8),Z3614,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1212,Z4951,Z1212,Z1212⟩,⟨Z2181,Z7070,Z2181,Z2181⟩,⟨(R u120 Z2836 120),Z7503,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u108 Z610 108),Z3810,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1423 91),Z5409,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2354,Z7163,Z2354,Z2354⟩,⟨(R u57 Z2953 57),(R (R Z7641 u30 30) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z783,Z4180,Z783,Z783⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6218,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2477,Z7257,Z2477,Z2477⟩,⟨Z3201,Z7737,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3443,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1026,Z4548,Z1026,Z1026⟩,⟨(R u37 Z1971 37),Z6546,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2685 120),Z7428,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z455,Z3651,Z455,Z455⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5261,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2256 108),Z7091,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u120 Z2893 120),Z7528,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R Z670 u69 69),Z3837,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1496 u94 94),Z5542,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2389,(R Z7189 u85 85),Z2389,Z2389⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7673,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z807,Z4256,Z807,Z807⟩,⟨Z1762,Z6338,Z1762,Z1762⟩,⟨Z2548,Z7298,Z2548,Z2548⟩,⟨Z3240,Z7783,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z3510,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,⟨Z1096,Z4604,Z1096,Z1096⟩,⟨(R u8 Z2029 8),Z6658,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u101 Z2738 101),Z7447,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z498,Z3715,Z498,Z498⟩,⟨(R Z1358 u94 94),Z5330,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2272 108),Z7113,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u120 Z2909 120),(R (R (R Z7578 u30 30) u85 85) u94 94),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R Z720 u94 94),Z3880,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1586 91),Z5750,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2431,Z7213,Z2431,Z2431⟩,⟨(R u108 Z3098 108),(R (R Z7695 u30 30) u94 94),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u65 Z859 65),Z4332,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u4 Z1825 4),(R Z6404 u85 85),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2582,Z7338,Z2582,Z2582⟩,Z3276⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),Z3566,(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨Z1184,Z4672,Z1184,Z1184⟩,⟨Z2134,Z7047,Z2134,Z2134⟩,⟨(R u120 Z2781 120),Z7481,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3758,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),Z5376,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),Z7133,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2936 121),(R Z7600 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z760,Z4088,Z760,Z760⟩,⟨Z1640,Z5829,Z1640,Z1640⟩,⟨(R Z2460 u44 44),Z7235,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨(R u121 Z3149 121),(R (R Z7719 u30 30) u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z927,Z4412,Z927,Z927⟩,⟨(R Z1867 u68 68),Z6462,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2606,Z7365,Z2606,Z2606⟩,(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3323,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z934,Z4428,Z934,Z934⟩,⟨(R u37 Z1878 37),Z6476,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2626,Z7390,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z310 8),Z3574,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1197 u85 85),Z4692,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2141 u44 44),(R Z7055 u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u120 Z2794 120),Z7487,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z558 91),Z3776,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),Z5383,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2335,Z7139,Z2335,Z2335⟩,⟨(R u121 Z2942 121),(R Z7621 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z770,Z4112,Z770,Z770⟩,⟨(R Z1653 u94 94),Z5854,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2465,(R (R Z7242 u30 30) u94 94),Z2465,Z2465⟩,⟨Z3166,(R (R Z7724 u30 30) u94 94),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z4496,Z985,Z985⟩,⟨(R u37 Z1908 37),(R (R Z6518 u30 30) u94 94),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2662,(R Z7413 u85 85),Z2662,Z2662⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3620,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1228,Z5011,Z1228,Z1228⟩,⟨(R u108 Z2197 108),Z7077,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2843,(R (R Z7513 u30 30) u94 94),Z2843,Z2843⟩⟩,⟨⟨Z640,Z3817,Z640,Z640⟩,⟨(R u91 Z1428 91),Z5424,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2368,Z7169,Z2368,Z2368⟩,⟨(R u121 Z2974 121),Z7647,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z789,Z4212,Z789,Z789⟩,⟨Z1723,Z6282,Z1723,Z1723⟩,⟨Z2485,Z7278,Z2485,Z2485⟩,⟨(R Z3209 u94 94),Z7755,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3452,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1038 u68 68),Z4568,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1986 101),Z6566,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u120 Z2692 120),(R (R Z7434 u30 30) u94 94),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z472,Z3668,Z472,Z472⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5295,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2261 108),(R Z7098 u85 85),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u120 Z2898 120),Z7552,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z684,Z3860,Z684,Z684⟩,⟨(R u27 Z1559 27),Z5623,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2406,Z7196,Z2406,Z2406⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7678,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z816,Z4276,Z816,Z816⟩,⟨Z1788,Z6354,Z1788,Z1788⟩,⟨Z2560,Z7314,Z2560,Z2560⟩,⟨Z3259,Z7835,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3521,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u70 Z1137 70),Z4628,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u57 Z2067 57),Z6698,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2760,Z7453,Z2760,Z2760⟩⟩,⟨⟨Z506,Z3724,Z506,Z506⟩,⟨(R u91 Z1378 91),Z5339,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),(R (R Z7119 u30 30) u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2918 57),(R (R (R Z7584 u30 30) u85 85) u94 94),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z735,Z3886,Z735,Z735⟩,⟨(R u91 Z1597 91),Z5773,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2437,(R Z7222 u85 85),Z2437,Z2437⟩,⟨(R u57 Z3111 57),(R (R Z7701 u30 30) u94 94),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z894,Z4352,Z894,Z894⟩,⟨(R u4 Z1837 4),(R Z6430 u85 85),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2588,(R (R Z7344 u30 30) u94 94),Z2588,Z2588⟩,(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3331,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),Z4444,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1883 37),(R (R Z6493 u30 30) u94 94),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2642,Z7399,Z2642,Z2642⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3579,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1201,Z4724,Z1201,Z1201⟩,⟨(R u108 Z2154 108),Z7059,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2824,(R Z7491 u85 85),Z2824,Z2824⟩⟩,⟨⟨(R u4 Z582 4),Z3786,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨(R u27 Z1399 27),Z5400,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,Z7144,Z2345,Z2345⟩,⟨Z2946,(R (R Z7633 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z774,Z4132,Z774,Z774⟩,⟨Z1657,Z6114,Z1657,Z1657⟩,⟨Z2470,(R (R Z7246 u30 30) u94 94),Z2470,Z2470⟩,⟨(R Z3180 u30 30),(R (R Z7728 u30 30) u94 94),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3420,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1002,Z4516,Z1002,Z1002⟩,⟨Z1958,(R (R Z6528 u30 30) u94 94),Z1958,Z1958⟩,⟨(R u120 Z2674 120),(R Z7419 u85 85),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3637,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u120 Z1234 120),Z5040,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2222,Z7081,Z2222,Z2222⟩,⟨(R u120 Z2886 120),(R (R Z7518 u30 30) u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z645,Z3822,Z645,Z645⟩,⟨Z1447,Z5492,Z1447,Z1447⟩,⟨(R Z2377 u102 102),(R Z7175 u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2978 121),Z7654,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4228,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1734,(R (R Z6306 u30 30) u94 94),Z1734,Z1734⟩,⟨(R u121 Z2519 121),Z7285,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3219,Z7761,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1044,Z4584,Z1044,Z1044⟩,⟨(R u101 Z1996 101),Z6590,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u37 Z2710 37),(R (R Z7439 u30 30) u94 94),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z481,Z3691,Z481,Z481⟩,⟨(R Z1330 u30 30),Z5313,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2265 108),(R Z7104 u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u120 Z2902 120),(R (R (R Z7567 u30 30) u85 85) u94 94),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z701,Z3864,Z701,Z701⟩,⟨(R u27 Z1566 27),Z5714,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2414,Z7201,Z2414,Z2414⟩,⟨(R Z3075 u44 44),Z7685,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z825 u72 72),Z4292,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1815,Z6366,Z1815,Z1815⟩,⟨Z2568,(R Z7323 u85 85),Z2568,Z2568⟩,Z3264⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3539,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1151,Z4648,Z1151,Z1151⟩,⟨(R u121 Z2100 121),Z7038,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2774 u56 56),Z7464,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z510,Z3746,Z510,Z510⟩,⟨(R u91 Z1382 91),Z5363,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),(R (R Z7124 u30 30) u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2929 57),(R Z7588 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z749,Z4060,Z749,Z749⟩,⟨Z1626,Z5778,Z1626,Z1626⟩,⟨Z2445,(R Z7226 u85 85),Z2445,Z2445⟩,⟨(R u121 Z3132 121),(R (R Z7706 u30 30) u94 94),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z904,Z4380,Z904,Z904⟩,⟨(R u108 Z1849 108),(R Z6446 u85 85),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2592,(R (R Z7349 u30 30) u94 94),Z2592,Z2592⟩,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),Z4464,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1895 101),(R (R Z6498 u30 30) u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2647,Z7405,Z2647,Z2647⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z3595,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1206,Z4931,Z1206,Z1206⟩,⟨(R u108 Z2158 108),Z7067,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z2831 u56 56),(R Z7500 u85 85),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z603,Z3793,Z603,Z603⟩,⟨(R u27 Z1404 27),Z5405,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2351,Z7159,Z2351,Z2351⟩,⟨(R u57 Z2950 57),(R (R Z7638 u30 30) u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z778,Z4156,Z778,Z778⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6138,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2474 108),Z7253,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3192,(R (R Z7732 u30 30) u94 94),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1011,Z4532,Z1011,Z1011⟩,⟨(R u37 Z1962 37),Z6536,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2679 120),(R (R Z7423 u30 30) u94 94),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3644,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u120 Z1242 120),Z5056,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u108 Z2253 108),Z7085,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u120 Z2890 120),Z7522,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z666 u69 69),Z3830,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1470 u30 30),Z5508,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2382,Z7185,Z2382,Z2382⟩,⟨(R u121 Z2982 121),Z7658,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z800,Z4247,Z800,Z800⟩,⟨(R Z1759 u102 102),Z6318,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2541,Z7292,Z2541,Z2541⟩,⟨Z3233,Z7767,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3496,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1067,Z4592,Z1067,Z1067⟩,⟨(R u101 Z2000 101),Z6614,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2729 101),(R (R Z7443 u30 30) u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z492,Z3708,Z492,Z492⟩,⟨(R Z1355 u94 94),Z5321,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2269 108),Z7108,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u120 Z2906 120),(R Z7575 u85 85),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨Z710,Z3875,Z710,Z710⟩,⟨(R u91 Z1580 91),Z5736,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2427,Z7205,Z2427,Z2427⟩,⟨(R u108 Z3092 108),(R (R Z7692 u30 30) u94 94),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z830,Z4312,Z830,Z830⟩,⟨Z1821,Z6394,Z1821,Z1821⟩,⟨Z2578,(R (R Z7332 u30 30) u94 94),Z2578,Z2578⟩,Z3270⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z3551,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨Z1173,Z4667,Z1173,Z1173⟩,⟨Z2117,(R (R Z7042 u30 30) u94 94),Z2117,Z2117⟩,⟨Z2778,Z7477,Z2778,Z2778⟩⟩,⟨⟨(R u27 Z522 27),Z3754,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z5370,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),Z7128,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2933 121),(R Z7596 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z755,Z4076,Z755,Z755⟩,⟨(R Z1630 u30 30),Z5787,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R Z2456 u44 44),Z7232,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R u121 Z3142 121),(R (R Z7710 u30 30) u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z920,Z4396,Z920,Z920⟩,⟨Z1856,(R (R Z6452 u30 30) u94 94),Z1856,Z1856⟩,⟨Z2598,Z7353,Z2598,Z2598⟩,(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3384,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4480,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),(R (R Z6503 u30 30) u94 94),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2655,Z7409,Z2655,Z2655⟩⟩,⟨⟨(R u8 Z362 8),Z3615,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u8 Z1213 8),Z4988,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2188,(R (R Z7071 u30 30) u94 94),Z2188,Z2188⟩,⟨(R u120 Z2837 120),Z7506,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z612 u68 68),Z3811,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1424 91),Z5411,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2355,Z7164,Z2355,Z2355⟩,⟨(R u57 Z2954 57),(R (R Z7642 u30 30) u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z784,Z4184,Z784,Z784⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6234,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u108 Z2478 108),Z7259,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3205,Z7740,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3445,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1028,Z4552,Z1028,Z1028⟩,⟨(R u37 Z1972 37),Z6550,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2686 120),Z7429,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z459,Z3661,Z459,Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5262,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2257 108),Z7092,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u120 Z2894 120),Z7529,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z671,Z3841,Z671,Z671⟩,⟨(R (R Z1498 u85 85) u94 94),Z5545,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2392,Z7190,Z2392,Z2392⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7674,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z809,Z4260,Z809,Z809⟩,⟨(R Z1763 u102 102),Z6340,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2553,Z7303,Z2553,Z2553⟩,⟨Z3245,Z7785,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z3512,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨Z1099,Z4612,Z1099,Z1099⟩,⟨(R Z2032 u56 56),Z6678,(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u101 Z2740 101),Z7449,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z499,Z3716,Z499,Z499⟩,⟨(R u27 Z1363 27),Z5333,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2273 108),Z7114,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u120 Z2910 120),(R (R (R Z7579 u30 30) u85 85) u94 94),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z724,Z3881,Z724,Z724⟩,⟨(R u91 Z1590 91),Z5751,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2432,(R Z7215 u85 85),Z2432,Z2432⟩,⟨Z3100,(R (R Z7696 u30 30) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z866 65),Z4336,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u4 Z1828 4),(R (R (R Z6406 u30 30) u85 85) u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2583,Z7339,Z2583,Z2583⟩,Z3277⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u102 102),Z3568,(R (R u70 (R Z298 u69 69) 70) u102 102),(R (R u70 (R Z298 u69 69) 70) u102 102)⟩,⟨Z1193,Z4676,Z1193,Z1193⟩,⟨Z2135,Z7048,Z2135,Z2135⟩,⟨(R u120 Z2783 120),Z7483,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3760,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z5377,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2322 101),Z7134,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2938 121),(R Z7601 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z761,Z4092,Z761,Z761⟩,⟨Z1642,Z5841,Z1642,Z1642⟩,⟨(R Z2461 u44 44),Z7236,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R u121 Z3150 121),(R (R Z7720 u30 30) u94 94),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z930,Z4415,Z930,Z930⟩,⟨(R u37 Z1873 37),Z6464,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2616,Z7368,Z2616,Z2616⟩,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3325,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,Z4432,Z935,Z935⟩,⟨(R u37 Z1879 37),Z6478,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2630,Z7391,Z2630,Z2630⟩⟩,⟨⟨Z326,Z3575,Z326,Z326⟩,⟨(R Z1198 u85 85),Z4700,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2143 u44 44),Z7056,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2797,Z7488,Z2797,Z2797⟩⟩,⟨⟨Z565,Z3780,Z565,Z565⟩,⟨(R u27 Z1396 27),Z5388,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2339,Z7140,Z2339,Z2339⟩,⟨(R u121 Z2943 121),(R Z7622 u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z771,Z4116,Z771,Z771⟩,⟨(R Z1654 u94 94),Z5860,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2466 108),(R (R Z7243 u30 30) u94 94),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3169,(R (R Z7725 u30 30) u94 94),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3413,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z989,Z4504,Z989,Z989⟩,⟨(R u37 Z1910 37),(R (R Z6522 u30 30) u94 94),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2663,(R Z7414 u85 85),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z373 8),Z3632,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1229,Z5019,Z1229,Z1229⟩,⟨(R u108 Z2198 108),Z7078,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2845,(R (R Z7514 u30 30) u94 94),Z2845,Z2845⟩⟩,⟨⟨Z642,Z3818,Z642,Z642⟩,⟨(R u91 Z1429 91),Z5457,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2371,Z7170,Z2371,Z2371⟩,⟨(R u121 Z2975 121),Z7648,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4216,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1726,(R Z6298 u85 85),Z1726,Z1726⟩,⟨(R u57 Z2490 57),Z7279,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3210 u94 94),Z7757,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3456,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1039 u68 68),Z4572,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1987 101),Z6570,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2697,(R (R Z7435 u30 30) u94 94),Z2697,Z2697⟩⟩,⟨⟨Z475,Z3670,Z475,Z475⟩,⟨Z1307,Z5296,Z1307,Z1307⟩,⟨(R u108 Z2262 108),(R Z7101 u85 85),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u120 Z2899 120),Z7555,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z3861,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R u27 Z1560 27),Z5641,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2408,Z7198,Z2408,Z2408⟩,⟨Z3052,Z7679,Z3052,Z3052⟩⟩,⟨⟨Z819,Z4280,Z819,Z819⟩,⟨Z1812,(R (R Z6358 u30 30) u94 94),Z1812,Z1812⟩,⟨Z2562,(R Z7320 u85 85),Z2562,Z2562⟩,⟨Z3260,Z7838,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3522,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u70 Z1140 70),Z4632,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u57 Z2070 57),Z6702,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2762,Z7455,Z2762,Z2762⟩⟩,⟨⟨Z507,Z3742,Z507,Z507⟩,⟨(R u91 Z1379 91),Z5346,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2285 37),(R (R Z7120 u30 30) u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2924 57),(R (R (R Z7585 u30 30) u85 85) u94 94),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z737,Z3930,Z737,Z737⟩,⟨(R u91 Z1598 91),Z5774,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2438,(R Z7223 u85 85),Z2438,Z2438⟩,⟨(R u57 Z3112 57),(R (R Z7702 u30 30) u94 94),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z896,Z4360,Z896,Z896⟩,⟨Z1845,(R Z6432 u85 85),Z1845,Z1845⟩,⟨Z2589,(R (R Z7345 u30 30) u94 94),Z2589,Z2589⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3337,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z951 27),Z4448,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1885 37),(R (R Z6494 u30 30) u94 94),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2644,(R (R Z7400 u30 30) u94 94),Z2644,Z2644⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3589,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1202,Z4728,Z1202,Z1202⟩,⟨(R u108 Z2155 108),Z7064,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2827 u56 56),(R Z7495 u85 85),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z588 u44 44),Z3787,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1400 27),Z5401,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2346,Z7146,Z2346,Z2346⟩,⟨(R u57 Z2947 57),(R (R Z7634 u30 30) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z775,Z4136,Z775,Z775⟩,⟨(R Z1658 u94 94),(R Z6118 u85 85),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2471,(R (R Z7247 u30 30) u94 94),Z2471,Z2471⟩,⟨(R Z3181 u30 30),(R (R Z7729 u30 30) u94 94),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3432,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z1003 4),Z4520,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u37 Z1959 37),(R (R Z6529 u30 30) u94 94),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2675,(R Z7420 u85 85),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z411 1),Z3639,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u120 Z1236 120),Z5041,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2250 108),(R Z7082 u85 85),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u120 Z2887 120),(R (R Z7519 u30 30) u94 94),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z647,Z3823,Z647,Z647⟩,⟨Z1461,Z5493,Z1461,Z1461⟩,⟨(R Z2379 u102 102),Z7176,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2979 121),Z7655,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4232,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1735,(R (R Z6307 u30 30) u94 94),Z1735,Z1735⟩,⟨(R u121 Z2525 121),Z7287,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3220,Z7763,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1060,Z4585,Z1060,Z1060⟩,⟨(R u101 Z1997 101),Z6594,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u37 Z2716 37),(R (R Z7440 u30 30) u94 94),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z482,Z3692,Z482,Z482⟩,⟨Z1331,Z5317,Z1331,Z1331⟩,⟨(R u108 Z2266 108),(R Z7105 u85 85),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u120 Z2903 120),(R Z7568 u85 85),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u70 Z702 70),Z3866,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u27 Z1570 27),Z5715,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2415,(R Z7202 u85 85),Z2415,Z2415⟩,⟨(R Z3076 u44 44),(R (R Z7688 u30 30) u94 94),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z827 u72 72),Z4296,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1817,Z6370,Z1817,Z1817⟩,⟨Z2570,(R Z7326 u85 85),Z2570,Z2570⟩,Z3265⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3545,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1152,Z4652,Z1152,Z1152⟩,⟨(R u121 Z2102 121),Z7039,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2775 u56 56),Z7474,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z511,Z3747,Z511,Z511⟩,⟨(R u91 Z1383 91),Z5366,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),(R (R Z7125 u30 30) u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2930 121),(R Z7591 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z752,Z4064,Z752,Z752⟩,⟨(R Z1627 u30 30),Z5780,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2449,(R (R Z7227 u30 30) u94 94),Z2449,Z2449⟩,⟨(R u121 Z3136 121),(R (R Z7707 u30 30) u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z906,Z4384,Z906,Z906⟩,⟨Z1850,(R (R Z6449 u30 30) u94 94),Z1850,Z1850⟩,⟨Z2593,(R (R Z7350 u30 30) u94 94),Z2593,Z2593⟩,(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),Z4468,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1896 101),(R (R Z6500 u30 30) u94 94),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2649,Z7406,Z2649,Z2649⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z3596,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u8 Z1207 8),Z4946,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2168,Z7068,Z2168,Z2168⟩,⟨(R u120 Z2833 120),(R (R Z7501 u30 30) u94 94),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u108 Z604 108),Z3794,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1421 91),Z5406,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2352,Z7160,Z2352,Z2352⟩,⟨(R u57 Z2951 57),(R (R Z7639 u30 30) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4164,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6154,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2475,Z7254,Z2475,Z2475⟩,⟨Z3196,Z7733,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1016,Z4536,Z1016,Z1016⟩,⟨(R u37 Z1969 37),Z6537,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2680 120),Z7424,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3645,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u120 Z1245 120),Z5082,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2254 108),Z7086,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u120 Z2891 120),Z7525,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z668 u69 69),Z3833,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5529,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2383,Z7186,Z2383,Z2383⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7663,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z804,Z4248,Z804,Z804⟩,⟨(R Z1760 u102 102),Z6326,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2544,(R (R Z7296 u30 30) u94 94),Z2544,Z2544⟩,⟨Z3234,Z7772,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3508,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1068,Z4596,Z1068,Z1068⟩,⟨Z2011,Z6618,Z2011,Z2011⟩,⟨(R u101 Z2732 101),Z7444,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z495,Z3712,Z495,Z495⟩,⟨(R Z1356 u94 94),Z5326,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2270 108),Z7109,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u120 Z2907 120),(R Z7576 u85 85),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u70 Z712 70),Z3876,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1584 91),Z5737,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2429,Z7206,Z2429,Z2429⟩,⟨(R u108 Z3095 108),(R (R Z7693 u30 30) u94 94),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u1 Z833 1),Z4320,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u4 Z1822 4),Z6398,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2579,Z7333,Z2579,Z2579⟩,Z3271⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z3563,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨Z1180,Z4668,Z1180,Z1180⟩,⟨Z2122,Z7043,Z2122,Z2122⟩,⟨(R Z2779 u56 56),Z7478,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u27 Z528 27),Z3756,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1388 91),Z5371,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),Z7131,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2934 121),(R Z7597 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z758,Z4080,Z758,Z758⟩,⟨Z1631,Z5788,Z1631,Z1631⟩,⟨(R Z2457 u44 44),Z7233,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨(R u121 Z3143 121),(R (R Z7711 u30 30) u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z922,Z4400,Z922,Z922⟩,⟨(R u108 Z1858 108),Z6454,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2600,Z7358,Z2600,Z2600⟩,(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4484,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z6504 u30 30) u94 94),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2656,Z7410,Z2656,Z2656⟩⟩,⟨⟨(R u8 Z363 8),Z3616,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1215 8),Z4989,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2193 u44 44),Z7072,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u120 Z2839 120),Z7507,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z618,Z3813,Z618,Z618⟩,⟨(R u91 Z1425 91),Z5415,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2359,Z7166,Z2359,Z2359⟩,⟨(R u57 Z2955 57),Z7643,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u8 Z785 8),Z4188,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6246,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u108 Z2479 108),Z7261,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨(R Z3206 u94 94),Z7743,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3446,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,Z4556,Z1030,Z1030⟩,⟨(R u37 Z1973 37),Z6554,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2688,Z7430,Z2688,Z2688⟩⟩,⟨⟨Z466,Z3663,Z466,Z466⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5266,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2258 108),(R Z7095 u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u120 Z2895 120),Z7530,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z672,Z3854,Z672,Z672⟩,⟨Z1553,Z5550,Z1553,Z1553⟩,⟨Z2401,(R (R Z7191 u30 30) u94 94),Z2401,Z2401⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7675,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z810,Z4264,Z810,Z810⟩,⟨Z1765,Z6342,Z1765,Z1765⟩,⟨Z2554,Z7308,Z2554,Z2554⟩,⟨Z3247,Z7789,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),Z3515,(R u8 (R u4 Z148 4) 8),(R u8 (R u4 Z148 4) 8)⟩,⟨Z1102,Z4616,Z1102,Z1102⟩,⟨(R u120 Z2045 120),Z6682,(R u120 Z2045 120),(R u120 Z2045 120)⟩,⟨(R Z2748 u85 85),Z7450,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z501,Z3718,Z501,Z501⟩,⟨(R u27 Z1364 27),Z5334,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2274 108),Z7115,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u120 Z2911 120),(R (R (R Z7580 u30 30) u85 85) u94 94),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z725,Z3882,Z725,Z725⟩,⟨(R u91 Z1591 91),Z5752,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2433,(R (R (R Z7216 u30 30) u85 85) u94 94),Z2433,Z2433⟩,⟨Z3105,(R (R Z7697 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z878 u85 85),Z4340,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1830,(R Z6410 u85 85),Z1830,Z1830⟩,⟨Z2584,Z7340,Z2584,Z2584⟩,Z3280⟩⟩,⟨⟨⟨Z300,Z3569,Z300,Z300⟩,⟨Z1194,Z4684,Z1194,Z1194⟩,⟨(R Z2138 u44 44),Z7049,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2784,Z7484,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z550 91),Z3762,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),Z5379,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2325,Z7135,Z2325,Z2325⟩,⟨(R u121 Z2939 121),(R Z7618 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z764,Z4096,Z764,Z764⟩,⟨Z1649,Z5850,Z1649,Z1649⟩,⟨(R u108 Z2462 108),(R (R Z7238 u30 30) u94 94),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3155,(R (R Z7721 u30 30) u94 94),Z3155,Z3155⟩⟩,⟨⟨Z931,Z4416,Z931,Z931⟩,⟨(R u37 Z1874 37),Z6470,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2618,Z7384,Z2618,Z2618⟩,Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33782 ok33782)
