import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s40765 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3490073) (lf 12616957994) (lf 155655)) (node (lf 1071953480082833550) (lf 107213927350316) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7315628109) (lf 8412616103305648078876) (lf 7315628109) (lf 7315628109)) (node (lf 136904835915945) (lf 1117018059967430756) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516071190675) (lf 3342667) (lf 140753461313646) (lf 99516071190675)) (node (lf 3825639449) (lf 900825487919087680) (lf 3825639449) (lf 3825639449)) (node (lf 15101255881) (lf 9297942731852075089960) (lf 15101255881) (lf 15101255881)) (node (lf 13577380161132323242088) (lf 15839158380) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 121508719730837) (lf 3441021) (lf 1071986461069115434) (lf 121508719730837)) (node (lf 139100906021045) (lf 1144031962425442390) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976811344076) (lf 954857686519414828) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17249018041) (lf 13288718406) (lf 17249018041) (lf 17249018041))) (node (node (lf 11745419399) (lf 85771236016156) (lf 1044956073788506204) (lf 11745419399)) (node (lf 1630403) (lf 1116976278525575192) (lf 1630403) (lf 1630403)) (node (lf 130307497681093) (lf 9298276008120105762874) (lf 130307497681093) (lf 130307497681093)) (node (lf 9445881521099734106302) (lf 127553281785876) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597587) (lf 3195179) (lf 15570698344) (lf 1597587)) (node (lf 417827) (lf 1035923581135798318) (lf 417827) (lf 417827)) (node (lf 14027423944) (lf 9150548916650155622428) (lf 14027423944) (lf 14027423944)) (node (lf 16040960235) (lf 1466510) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838675991) (lf 3293533) (lf 8560136017098110894116) (lf 5838675991)) (node (lf 16711622825) (lf 1135012668542779456) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253227720) (lf 1008898683024703528) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2023603) (lf 140754065293354) (lf 2023603) (lf 2023603))) (node (node (lf 999903581552459926) (lf 878296495538143256) (lf 130855843790958) (lf 999903581552459926)) (node (lf 9298023808194401697948) (lf 1035953271707844708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123710025162911) (lf 9298185928430976794668) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846250171) (lf 127552879132714) (lf 16846250171) (lf 16846250171))) (node (node (lf 828759099802173604) (lf 1026907585788018718) (lf 9445777922907221852254) (lf 828759099802173604)) (node (lf 47834058006599) (lf 7379454319987958022172) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003056068993060733092) (lf 9298276011418640646208) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70926889590881) (lf 8117450179329202356244) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 598041) (lf 3408183) (lf 122058944790596) (lf 598041)) (node (lf 103915996881045) (lf 963877534721294388) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509764628) (lf 9298194926834138529820) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 130307900350637) (lf 882803943590625306) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1269787) (lf 3457383) (lf 103365904662570) (lf 1269787)) (node (lf 1126003273486450842) (lf 1117002671837872200) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14967070931) (lf 9297942734051098345516) (lf 14967070931) (lf 14967070931)) (node (lf 7852564533) (lf 1112519962998456388) (lf 7852564533) (lf 7852564533))) (node (node (lf 10773132750418941878306) (lf 83572212760600) (lf 8560181070686570725444) (lf 10773132750418941878306)) (node (lf 12953575599) (lf 136352529055856) (lf 12953575599) (lf 12953575599)) (node (lf 17248821471) (lf 9150485876150976970798) (lf 17248821471) (lf 17248821471)) (node (lf 141304224768189) (lf 891820487888912452) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 3020251173) (lf 900812293779554344) (lf 3020251173) (lf 3020251173)) (node (lf 4899528773) (lf 9297933718055750565916) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394310) (lf 1026930673720262728) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751809) (lf 108861986488346) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 5570207763) (lf 3547567) (lf 15973613678) (lf 5570207763)) (node (lf 1515687) (lf 878307492936286266) (lf 1515687) (lf 1515687)) (node (lf 134704470204565) (lf 8412616104405159706654) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826572574767) (lf 16577495108) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8043618172539944263818) (lf 3391859) (lf 999906875724562474) (lf 8043618172539944263818)) (node (lf 35738221912093) (lf 1117009268907638868) (lf 35738221912093) (lf 35738221912093)) (node (lf 105180088500219139439820828) (lf 864785693971841068) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 974935) (lf 1112519965682810988) (lf 974935) (lf 974935))) (node (node (lf 6641602578041397330052) (lf 878300893853155356) (lf 8781695121958818873412) (lf 6641602578041397330052)) (node (lf 106115691421873) (lf 8486204919017992585240) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 1144013269855240244) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 1062977064938602600) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 129754989961380) (lf 1144021519011135528) (lf 129754989961380) (lf 129754989961380)) (node (lf 876635) (lf 7379535384781250838556) (lf 876635) (lf 876635)) (node (lf 66528037642341) (lf 1117009263874408532) (lf 66528037642341) (lf 66528037642341)) (node (lf 3514795) (lf 1153035864151949338) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 14764703786) (lf 1138821)) (node (lf 106114751783085) (lf 1135014320024813612) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832771277) (lf 9298059818845317169180) (lf 14832771277) (lf 14832771277)) (node (lf 128108474212521) (lf 1135033558256975974) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117108525703317) (lf 3490133) (lf 891802890870800420) (lf 117108525703317)) (node (lf 8120705081) (lf 963875882702389312) (lf 8120705081) (lf 8120705081)) (node (lf 14430052505) (lf 8265006128515753967656) (lf 14430052505) (lf 14430052505)) (node (lf 958563) (lf 16577839214) (lf 958563) (lf 958563))) (node (node (lf 990895282651873428) (lf 3359103) (lf 114362364067908) (lf 990895282651873428)) (node (lf 106115557138605) (lf 1035951072684589152) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298154428528259072156) (lf 8265105209906579554348) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523849851) (lf 15570419816) (lf 8523849851) (lf 8523849851))) (node (node (lf 1384489) (lf 1134992877333479452) (lf 1071978771064406110) (lf 1384489)) (node (lf 55531042054213) (lf 9372080980121890029592) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132933) (lf 9150485886046581620800) (lf 130307766132933) (lf 130307766132933)) (node (lf 2105473) (lf 7231862348601457147924) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221666949) (lf 3326251) (lf 107764756545596) (lf 13221666949)) (node (lf 1466531) (lf 1116999921649516590) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 8486511165991677591580) (lf 5839167571) (lf 5839167571)) (node (lf 16846282987) (lf 9932529684) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3277151) (lf 8117450188125295378468) (lf 10671562903)) (node (lf 34638710399019) (lf 954873081494143048) (lf 34638710399019) (lf 34638710399019)) (node (lf 1117015867253129368) (lf 8486529186987256873000) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1859795) (lf 16577593520) (lf 1859795) (lf 1859795))) (node (node (lf 1335331) (lf 878304192119652376) (lf 8117450201319434911804) (lf 1335331)) (node (lf 1564735) (lf 1117018065000661092) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479638) (lf 1116987273641852972) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70926889607261) (lf 107763951845444) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1044936280432255142) (lf 1116979578335592478) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 98530627489893313900199942) (lf 9150341751067296202780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616135) (lf 8412670170690432434248) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889394241) (lf 8781532965983954173972) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1171595) (lf 3359035) (lf 140750642741316) (lf 1171595)) (node (lf 6936804533563976614036) (lf 1026927929504596020) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330785989) (lf 9298275991627431346204) (lf 121510330785989) (lf 121510330785989)) (node (lf 130307497500845) (lf 12013830180) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10404368998033204142098) (lf 3195245) (lf 127555160834090) (lf 10404368998033204142098)) (node (lf 35738222026797) (lf 1144024264971190339) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846119067) (lf 9297969755648862617644) (lf 16846119067) (lf 16846119067)) (node (lf 16712114389) (lf 1112516664597741638) (lf 16712114389) (lf 16712114389))) (node (node (lf 99517145063587) (lf 1134990678310223896) (lf 990906280384888900) (lf 99517145063587)) (node (lf 12819325087) (lf 139646433361987) (lf 12819325087) (lf 12819325087)) (node (lf 141302345474257) (lf 1116988373153480750) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224719085) (lf 1153029266276876356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7315234859) (lf 1008898684836642856) (lf 7315234859) (lf 7315234859)) (node (lf 13490512069) (lf 7822203199355556839452) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 1035937872975020104) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1157564759124410560) (lf 127553684439066) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 10403111059) (lf 3260741) (lf 129757136912476) (lf 10403111059)) (node (lf 1466535) (lf 1008913531397734458) (lf 1466535) (lf 1466535)) (node (lf 12618104422856248672326) (lf 9298113863140357341214) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 110621361578709332567638062) (lf 1703987) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1946378261) (lf 3375481) (lf 1153029265336860714) (lf 1946378261)) (node (lf 68723570810925) (lf 1144030866671910996) (lf 68723570810925) (lf 68723570810925)) (node (lf 105181121531399715324264476) (lf 7822320301741961707564) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2023639) (lf 882786900355088404) (lf 2023639) (lf 2023639))) (node (node (lf 8412526040113556504708) (lf 878307490923020316) (lf 9445804930211334963268) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 9297933715856727310360) (lf 141300197728433) (lf 141300197728433)) (node (lf 59930430971973) (lf 8265042167208377647162) (lf 59930430971973) (lf 59930430971973)) (node (lf 2089087) (lf 6936669407425293664276) (lf 2089087) (lf 2089087))) (node (node (lf 1360121175480811558) (lf 864785695783780396) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 1925325) (lf 8486340029205837201436) (lf 1925325) (lf 1925325)) (node (lf 66527500738601) (lf 9372081013107238862932) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178765) (lf 11812503588) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 15972810794) (lf 1138823)) (node (lf 864788446912544936) (lf 864786795295408174) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15906611405) (lf 8412670146501176623132) (lf 15906611405) (lf 15906611405)) (node (lf 1049465172316979368) (lf 1135043453861691504) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136283269) (lf 3424599) (lf 1071946878649974820) (lf 117110136283269)) (node (lf 12953526453) (lf 1026926277485690944) (lf 12953526453) (lf 12953526453)) (node (lf 15101239449) (lf 8265042157312772997160) (lf 15101239449) (lf 15101239449)) (node (lf 2023669) (lf 882803944261713956) (lf 2023669) (lf 2023669))) (node (node (lf 10551960982613777399830) (lf 3473791) (lf 1153029268558577732) (lf 10551960982613777399830)) (node (lf 139101174472877) (lf 1117015865977405536) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690001951) (lf 8412724198492798189612) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833403) (lf 96768030261284) (lf 8523833403) (lf 8523833403))) (node (node (lf 10920940896786378440740) (lf 878294296917508126) (lf 1153049061915361384) (lf 10920940896786378440740)) (node (lf 117111747322053) (lf 8264852999531353325596) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474179749) (lf 1008911877164236864) (lf 128108474179749) (lf 128108474179749)) (node (lf 70927023841345) (lf 846758097832984596) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 581639) (lf 3457327) (lf 122058407919676) (lf 581639)) (node (lf 33538661720085) (lf 878304193998700596) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995625029) (lf 9371954881531346681884) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129722662957) (lf 1112479277846396948) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10671546503) (lf 3514795) (lf 936857585150640164) (lf 10671546503)) (node (lf 67623924883483) (lf 1008916277022687304) (lf 67623924883483) (lf 67623924883483)) (node (lf 8255152219) (lf 1035920280788975656) (lf 8255152219) (lf 8255152219)) (node (lf 8389599349) (lf 1112519962461585468) (lf 8389599349) (lf 8389599349))) (node (node (lf 11208532131) (lf 900827138058944536) (lf 8560181066288524214332) (lf 11208532131)) (node (lf 8523358271) (lf 1144039662764933220) (lf 8523358271) (lf 8523358271)) (node (lf 1144036915530088606) (lf 9372062976718496792620) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 68726792364093) (lf 127555161145448) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 58827831877675) (lf 1144021518340046878) (lf 58827831877675) (lf 58827831877675)) (node (lf 127008023044231) (lf 6862963500321660567580) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407277777123) (lf 8412679177889687191624) (lf 131407277777123) (lf 131407277777123)) (node (lf 70926084087873) (lf 8560280123490093989908) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 96217938911367) (lf 3522875) (lf 127556637229126) (lf 96217938911367)) (node (lf 9002857884217955877012) (lf 107214464221236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443482325) (lf 7379472335485979164702) (lf 16443482325) (lf 16443482325)) (node (lf 1067481769849749676) (lf 2023466) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 102815008792731) (lf 3211631) (lf 891816085010481194) (lf 102815008792731)) (node (lf 33539064504349) (lf 1008922874092453972) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398294557) (lf 7822257251347178405932) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549813) (lf 140754065948800) (lf 16980549813) (lf 16980549813))) (node (node (lf 99517413531813) (lf 711654512359882780) (lf 8191345268403510935620) (lf 99517413531813)) (node (lf 17114325151) (lf 1144050654123114616) (lf 17114325151) (lf 17114325151)) (node (lf 6913040483) (lf 7084387492795500675124) (lf 6913040483) (lf 6913040483)) (node (lf 141304224653501) (lf 120960238862428) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103915728511141) (lf 1035935127954047016) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012103) (lf 8486285986010308657180) (lf 15638012103) (lf 15638012103)) (node (lf 57731273498697) (lf 1135017065582559304) (lf 57731273498697) (lf 57731273498697)) (node (lf 1157563659344150720) (lf 96767358353434) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 46730922074131) (lf 3211591) (lf 129757271130206) (lf 46730922074131)) (node (lf 2023615) (lf 102263910432826) (lf 2023615) (lf 2023615)) (node (lf 14430134471) (lf 6862963506918730334248) (lf 14430134471) (lf 14430134471)) (node (lf 131407344877742) (lf 14764703795) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 51131384569883) (lf 3473785) (lf 129756331606058) (lf 51131384569883)) (node (lf 95509714816837451367415836) (lf 1026938375871692886) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123709890928845) (lf 8486403088396713525292) (lf 123709890928845) (lf 123709890928845)) (node (lf 13872528070710259515448) (lf 10335928346) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6912548903) (lf 954870333855924252) (lf 1071971073811923014) (lf 6912548903)) (node (lf 1153027620231151800) (lf 8265006119719660945432) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 59930162274341) (lf 954865383100809274) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358985967) (lf 9932455956) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 131403519221927) (lf 954870334929666092) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 9371783744745506291740) (lf 1925339) (lf 1925339)) (node (lf 62129453998121) (lf 1117015860944175200) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293453) (lf 13959987236) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3424553) (lf 13288996934) (lf 1204363)) (node (lf 105564995944616) (lf 963877534318641198) (lf 105564995944616) (lf 105564995944616)) (node (lf 7449862223) (lf 9298113862040845713436) (lf 7449862223) (lf 7449862223)) (node (lf 7449976939) (lf 2023475) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230218758660702340) (lf 3178845) (lf 1062946280089419812) (lf 7822230218758660702340)) (node (lf 12953526441) (lf 105562445316160) (lf 12953526441) (lf 12953526441)) (node (lf 16711950537) (lf 9150485872852442087464) (lf 16711950537) (lf 16711950537)) (node (lf 2007219) (lf 135804584968234) (lf 2007219) (lf 2007219))) (node (node (lf 122606218043535) (lf 878287699444989976) (lf 120960239140956) (lf 122606218043535)) (node (lf 139100905971869) (lf 1144037459983581280) (lf 139100905971869) (lf 139100905971869)) (node (lf 105784551419033653416149022) (lf 9371954890327439704108) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980598971) (lf 1062939681543258148) (lf 16980598971) (lf 16980598971))) (node (node (lf 101716705222821) (lf 900827138461597726) (lf 8707908158857985982556) (lf 101716705222821)) (node (lf 8412634141899923931268) (lf 9371657643955939688476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705543946405) (lf 9371972915721065496640) (lf 134705543946405) (lf 134705543946405)) (node (lf 70927023743073) (lf 7305757411287486660628) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13355901063) (lf 3473717) (lf 140750105870396) (lf 13355901063)) (node (lf 103916265447589) (lf 900827139937992756) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544200348022960848916) (lf 9298185919634883772444) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 110016382146554406048989228) (lf 1153019920830693396) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1261038683667218452) (lf 3506533) (lf 1071971071530221604) (lf 1261038683667218452)) (node (lf 138001394393243) (lf 1035937878545055816) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967087323) (lf 1144006672785473576) (lf 14967087323) (lf 14967087323)) (node (lf 8389566565) (lf 1044942877702815812) (lf 8389566565) (lf 8389566565))) (node (node (lf 29140078370853) (lf 1008913529116033048) (lf 8781695117560772362300) (lf 29140078370853)) (node (lf 4228243487) (lf 1135033563021803622) (lf 4228243487) (lf 4228243487)) (node (lf 193522637217884) (lf 864786793483468846) (lf 193522637217884) (lf 193522637217884)) (node (lf 114852565098911132447113276) (lf 882808890587643964) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10994736881380184383522) (lf 878300894658461736) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8486466154191170060422) (lf 8412490002516081475612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 9150593976835685220424) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358969569) (lf 10335109146) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 783713206178758790) (lf 3408193) (lf 14765654108) (lf 783713206178758790)) (node (lf 319511) (lf 1135014320561684532) (lf 319511) (lf 319511)) (node (lf 16443416725) (lf 774706004842872862) (lf 16443416725) (lf 16443416725)) (node (lf 1957999) (lf 12616958003) (lf 1957999) (lf 1957999))) (node (node (lf 102815008776339) (lf 3441009) (lf 1071960072789655594) (lf 102815008776339)) (node (lf 68723570860061) (lf 1035944471856726100) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 9150422824656682041388) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298276040562678857908) (lf 1112518865231642718) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99517413499013) (lf 878296495806578716) (lf 9445723865418042146884) (lf 99517413499013)) (node (lf 11806492703664705601592) (lf 6198808653873847435288) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15369789603) (lf 9371954894725486215220) (lf 15369789603) (lf 15369789603)) (node (lf 139104664395965) (lf 999920073085534300) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103365905588388) (lf 1116999921246863400) (lf 103365905588388) (lf 103365905588388)) (node (lf 15638077641) (lf 9371729701549977747484) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243881) (lf 9372081006510169096264) (lf 62129454243881) (lf 62129454243881)) (node (lf 3318163) (lf 8117414153830718210074) (lf 3318163) (lf 3318163)))) (node (node (node (lf 46732801155093) (lf 3195211) (lf 130857453863016) (lf 46732801155093)) (node (lf 9076653869361316282518) (lf 1135009370007896122) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9076798001593970114710) (lf 774711502401011752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856946281) (lf 16577708126) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6241624093) (lf 3219847) (lf 1044957166320730154) (lf 6241624093)) (node (lf 106115557187741) (lf 1117010364661170262) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890863261) (lf 9371846803936382615596) (lf 123709890863261) (lf 123709890863261)) (node (lf 16712114409) (lf 1163306) (lf 16712114409) (lf 16712114409))) (node (node (lf 11342766215) (lf 1008913529384468508) (lf 8560289158177139441734) (lf 11342766215)) (node (lf 1597507) (lf 9150593950447406153752) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304034852) (lf 9150620990736868098106) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 140204578824415) (lf 108861583835156) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 131403384938639) (lf 1026927928967725100) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 9150449837458353291292) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 9372063005305799114848) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375385) (lf 129753378816036) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 286739) (lf 3162395) (lf 13153894442) (lf 286739)) (node (lf 1071961176731410574) (lf 1116987274916986924) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 761933) (lf 8486403079600620503068) (lf 761933) (lf 761933)) (node (lf 128108608430249) (lf 1135032458745348196) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516339626131) (lf 3375445) (lf 96768029442084) (lf 99516339626131)) (node (lf 8120639541) (lf 900827140743299136) (lf 8120639541) (lf 8120639541)) (node (lf 16711950551) (lf 7379508369780556333096) (lf 16711950551) (lf 16711950551)) (node (lf 1657395039200723048) (lf 16577822828) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 103364630364308) (lf 3473789) (lf 1153052355081388074) (lf 103364630364308)) (node (lf 103916399599773) (lf 1026943869671735392) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265136760400524181660) (lf 9150539918246993887276) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16712016057) (lf 1704078) (lf 16712016057) (lf 16712016057))) (node (node (lf 15503581351) (lf 107212853608476) (lf 1062970472298020956) (lf 15503581351)) (node (lf 1728707) (lf 1134990677303492632) (lf 1728707) (lf 1728707)) (node (lf 130307497681061) (lf 9372080998813587701818) (lf 130307497681061) (lf 130307497681061)) (node (lf 9445881521099733975230) (lf 129752305074196) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597603) (lf 3244331) (lf 15839133804) (lf 1597603)) (node (lf 417811) (lf 1035935128356700206) (lf 417811) (lf 417811)) (node (lf 15034097868) (lf 9298122869240100470812) (lf 15034097868) (lf 15034097868)) (node (lf 15906726115) (lf 2023566) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838659603) (lf 3342685) (lf 8707709969688055742500) (lf 5838659603)) (node (lf 16711622809) (lf 1135014321366990912) (lf 16711622809) (lf 16711622809)) (node (lf 1008923978503880856) (lf 9150593959243499175976) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2056419) (lf 107764153450564) (lf 2056419) (lf 2056419))) (node (node (lf 999903581552459918) (lf 878297595049787416) (lf 999920075367235676) (lf 999903581552459918)) (node (lf 9298023808194401632412) (lf 125353654616164) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202833862815) (lf 1035922479812231212) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846119099) (lf 129751902421034) (lf 16846119099) (lf 16846119099))) (node (node (lf 8560118009301034123428) (lf 1026927928028200990) (lf 8781713156148537688168) (lf 8560118009301034123428)) (node (lf 56630687899719) (lf 8412471988117571960860) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074083391570215076) (lf 9372062987713613070400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70926889590849) (lf 8191237155624174780436) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 598057) (lf 3424567) (lf 127556503011396) (lf 598057)) (node (lf 134702859460773) (lf 1008905281906409524) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804051) (lf 1116978477548830748) (lf 14832804051) (lf 14832804051)) (node (lf 139104127639725) (lf 1112496870435356698) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 32437673631771) (lf 3539303) (lf 107763951239210) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 1135017066589290568) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846151899) (lf 6862999537914772619308) (lf 16846151899) (lf 16846151899)) (node (lf 7852433461) (lf 114362498310214) (lf 7852433461) (lf 7852433461))) (node (node (lf 10773348923201055662114) (lf 107212585173016) (lf 8707755023276515573828) (lf 10773348923201055662114)) (node (lf 12953575583) (lf 138547794247792) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 9371846805035894243374) (lf 141302345490641) (lf 141302345490641)) (node (lf 139105067180253) (lf 114362363789380) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 59926403964965) (lf 900827139132686376) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047028807) (lf 9371720694350722990108) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 9150611991234194735176) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224555201) (lf 13959905306) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10134659219) (lf 3178821) (lf 17181573248) (lf 10134659219)) (node (lf 1515671) (lf 900827140340645946) (lf 1515671) (lf 1515671)) (node (lf 9003002017000365523092) (lf 900806794409476126) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438291503) (lf 13288128563) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043618171440365453450) (lf 3424627) (lf 1044942872669356074) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 1135023663659057236) (lf 68723839311917) (lf 68723839311917)) (node (lf 105181121531399715726983196) (lf 9150449846254446313516) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2040055) (lf 1153057310265835630) (lf 2040055) (lf 2040055))) (node (node (lf 8412526040113757855906) (lf 837755301926486044) (lf 9445777908613570691140) (lf 8412526040113757855906)) (node (lf 141300197744829) (lf 9297861658262689251352) (lf 141300197744829) (lf 141300197744829)) (node (lf 57731139264581) (lf 864793390553235514) (lf 57731139264581) (lf 57731139264581)) (node (lf 9445872513899808129212) (lf 1153051256509431916) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1062952877965025444) (lf 878300894926897196) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12175328519692063703106) (lf 7822257242551085383708) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 62129454227529) (lf 1135023662652325972) (lf 62129454227529) (lf 62129454227529)) (node (lf 3547567) (lf 8191345245313766752282) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 14898937898) (lf 1204357)) (node (lf 106114751783081) (lf 1144008872681259052) (lf 106114751783081) (lf 106114751783081)) (node (lf 15906513101) (lf 9371846795140289593372) (lf 15906513101) (lf 15906513101)) (node (lf 136904835670185) (lf 1144040757645934694) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516071190661) (lf 3539285) (lf 114360215486500) (lf 99516071190661)) (node (lf 3825541145) (lf 963877535526600768) (lf 3825541145) (lf 3825541145)) (node (lf 16711868569) (lf 9150449844055423057960) (lf 16711868569) (lf 16711868569)) (node (lf 958547) (lf 17180917811) (lf 958547) (lf 958547))) (node (node (lf 120958896808084) (lf 3383707) (lf 990899681972944964) (lf 120958896808084)) (node (lf 106115557138589) (lf 123154631360608) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976408625308) (lf 9150548925446248644652) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8389615723) (lf 15838855276) (lf 8389615723) (lf 8389615723))) (node (node (lf 7046766631) (lf 1135014318951071772) (lf 1153043564357222494) (lf 7046766631)) (node (lf 11953868503918762827842) (lf 6420178592157042720796) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 130307766132901) (lf 9371846814931498893376) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023841401) (lf 8117306064141126238228) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13221798021) (lf 3359023) (lf 108864268189756) (lf 13221798021)) (node (lf 1466515) (lf 1135014320159031342) (lf 1466515) (lf 1466515)) (node (lf 6107619411) (lf 1008892085954936860) (lf 6107619411) (lf 6107619411)) (node (lf 1126030764565946594) (lf 12013699092) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 10268893319) (lf 3318163) (lf 8560172045895129923620) (lf 10268893319)) (node (lf 33539064422427) (lf 954873085252239432) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117015867118911640) (lf 1026913081534218280) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1859763) (lf 135805659381870) (lf 1859763) (lf 1859763))) (node (node (lf 2885984291) (lf 864774700667502616) (lf 8560172059089269456956) (lf 2885984291)) (node (lf 4362592315) (lf 1135032459752079460) (lf 4362592315) (lf 4362592315)) (node (lf 1008928926708973726) (lf 1135001672419770412) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889492573) (lf 108863463473222) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1044936280432255140) (lf 1116999920575774750) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 98531217785703672605851654) (lf 9297915703657241051164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808365639) (lf 954873079682203720) (lf 61029808365639) (lf 61029808365639)) (node (lf 70926621089889) (lf 8781541973183208931348) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1269899) (lf 3391803) (lf 13960265798) (lf 1269899)) (node (lf 9002857885867424759972) (lf 1035926879670681652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330785941) (lf 9372062967922403770396) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104127393965) (lf 16577232932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10404369013426501156891) (lf 3244397) (lf 129754184122410) (lf 10404369013426501156891)) (node (lf 35738222026781) (lf 1144024269602144328) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 9371756731943835041836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114357) (lf 1153057307581481030) (lf 16712114357) (lf 16712114357))) (node (node (lf 99517413499043) (lf 1135014318682636312) (lf 1044949475913433156) (lf 99517413499043)) (node (lf 17114325179) (lf 139651063988336) (lf 17114325179) (lf 17114325179)) (node (lf 17248821457) (lf 1135002771931398190) (lf 17248821457) (lf 17248821457)) (node (lf 141304224719069) (lf 114362498007110) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4094009381) (lf 1008913530189774888) (lf 4094009381) (lf 4094009381)) (node (lf 128106595147973) (lf 7895990175650529263644) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 9150620998433449492552) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171569856) (lf 129752707727386) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 14161240211) (lf 3293509) (lf 130856648556636) (lf 14161240211)) (node (lf 1466519) (lf 1026922978950807610) (lf 1466519) (lf 1466519)) (node (lf 12618104422856248672278) (lf 9298194927933650157598) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140203773485287) (lf 1704115) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 51129237069845) (lf 3408249) (lf 114362497417258) (lf 51129237069845)) (node (lf 68723570810909) (lf 1008923973604081750) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890978005) (lf 7896107278036934131756) (lf 123709890978005) (lf 123709890978005)) (node (lf 2039929) (lf 114359142563860) (lf 2039929) (lf 2039929))) (node (node (lf 8412526040113757855876) (lf 900805696709787676) (lf 990906280519106630) (lf 8412526040113757855876)) (node (lf 141300197695665) (lf 9371720692151699734552) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930430971941) (lf 900822187572265018) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023726687) (lf 7231817312605183361044) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11142328850567594852390) (lf 878307491996762156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679499) (lf 837755300114546716) (lf 1679499) (lf 1679499)) (node (lf 57731139051561) (lf 9372081014206750490710) (lf 57731139051561) (lf 57731139051561)) (node (lf 3195149) (lf 103365099356196) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 17180917802) (lf 1204359)) (node (lf 97318457409704) (lf 878307492130979886) (lf 97318457409704) (lf 97318457409704)) (node (lf 1062970472298815684) (lf 8486457122796149047324) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1117020816129196200) (lf 1144050653250650224) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 6641530511650192507012) (lf 3473751) (lf 882802294994272292) (lf 6641530511650192507012)) (node (lf 12416622761) (lf 1026927930309902400) (lf 12416622761) (lf 12416622761)) (node (lf 16711852233) (lf 8412616109902717845544) (lf 16711852233) (lf 16711852233)) (node (lf 2056437) (lf 891811143516471332) (lf 2056437) (lf 2056437))) (node (node (lf 87421577519247) (lf 3506559) (lf 114362498285638) (lf 87421577519247)) (node (lf 139101174472861) (lf 1135030260728823904) (lf 139101174472861) (lf 139101174472861)) (node (lf 69825498701855) (lf 1008900882047959084) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 882795696448110628) (lf 17114833147) (lf 17114833147))) (node (node (lf 97318121824421) (lf 878300893987373086) (lf 1071986467645800556) (lf 97318121824421)) (node (lf 125908377215173) (lf 711654510547943452) (lf 125908377215173) (lf 125908377215173)) (node (lf 134706081079493) (lf 9150593972437638709312) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023808625) (lf 990873288056324116) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 127555966140476) (lf 10134610055)) (node (lf 93091568025198314593337380) (lf 864790093830291508) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045637) (lf 8486529180390187106332) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727060930605) (lf 882803943187972116) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14429708439) (lf 3375461) (lf 990906278237405220) (lf 14429708439)) (node (lf 94905178124558541550665770) (lf 1008916280780783688) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869851) (lf 9150620980841263448104) (lf 6241869851) (lf 6241869851)) (node (lf 8121131109) (lf 1112497972765573188) (lf 8121131109) (lf 8121131109))) (node (node (lf 15235063971) (lf 954846693215076376) (lf 8560280145480326545468) (lf 15235063971)) (node (lf 4228341807) (lf 126456924340326) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 9372080991117006307372) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419772) (lf 129754184401004) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10994520702001000833058) (lf 878296496611885096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1035945575462789314) (lf 7379472334386467536924) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108608643271) (lf 9371909869724328706120) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002361) (lf 8707854076080038838292) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 86871016292486) (lf 3309885) (lf 129755660517446) (lf 86871016292486)) (node (lf 516153) (lf 1116991672963498036) (lf 516153) (lf 516153)) (node (lf 14832803989) (lf 7822194193255813709854) (lf 14832803989) (lf 14832803989)) (node (lf 1135037413930401964) (lf 1441843) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 120407194837147) (lf 3260783) (lf 990895278289027114) (lf 120407194837147)) (node (lf 68723570860085) (lf 1008922877850550356) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 7896044227642150830124) (lf 68725718605853) (lf 68725718605853)) (node (lf 16443547861) (lf 1112516666074136668) (lf 16443547861) (lf 16443547861))) (node (node (lf 125905692598437) (lf 756690508633669660) (lf 8560280149878373056580) (lf 125905692598437)) (node (lf 1581121) (lf 1144050657881211000) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 9297996781644673400884) (lf 7181475939) (lf 7181475939)) (node (lf 141304224522429) (lf 122059750490206) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 130304007577765) (lf 92368305782824) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399365) (lf 783712104586002460) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498665) (lf 1144024264971518024) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162371) (lf 846761396367867930) (lf 3162371) (lf 3162371)))) (node (node (node (lf 29139004465171) (lf 3227975) (lf 130856782774366) (lf 29139004465171)) (node (lf 1368215) (lf 107214866874426) (lf 1368215) (lf 1368215)) (node (lf 14967038151) (lf 7379472340983537303592) (lf 14967038151) (lf 14967038151)) (node (lf 139654017663150) (lf 14765416540) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 4093878293) (lf 3506553) (lf 130855843250218) (lf 4093878293)) (node (lf 95509714830349899516968988) (lf 1035945575126450262) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103322218709) (lf 900814490990870572) (lf 139103322218709) (lf 139103322218709)) (node (lf 13872496543863466164280) (lf 114359545217050) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6912598055) (lf 963856091493089308) (lf 1153035867104739398) (lf 6912598055)) (node (lf 1153027620231151792) (lf 7822320290746845429784) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 64328208785445) (lf 9298113878533520130106) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304358887647) (lf 11812372500) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 105015240155279) (lf 1008900883859898412) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794187) (lf 7379562406379015110684) (lf 1794187) (lf 1794187)) (node (lf 66527500509225) (lf 1135030259722092640) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326221) (lf 120957285662756) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335435) (lf 3457321) (lf 1704112) (lf 1335435)) (node (lf 1466419) (lf 1008913530592428078) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 9371900838335818137628) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315742763) (lf 16576307242) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822230220957683957892) (lf 3195229) (lf 1071953479344177188) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 107215269527616) (lf 12953526425) (lf 12953526425)) (node (lf 15101141145) (lf 9371846801737359360040) (lf 15101141145) (lf 15101141145)) (node (lf 2056439) (lf 135805256138794) (lf 2056439) (lf 2056439))) (node (node (lf 122608365592719) (lf 756688309610414104) (lf 122059750768734) (lf 122608365592719)) (node (lf 139100905906333) (lf 1144037459110920259) (lf 139100905906333) (lf 139100905906333)) (node (lf 105785658228184424664121374) (lf 8486529189186280128556) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816747) (lf 11812323370) (lf 17114816747) (lf 17114816747))) (node (node (lf 128104984289445) (lf 954870333990141982) (lf 8781695135152958406748) (lf 128104984289445)) (node (lf 8412670170696942895236) (lf 6346436651858344083484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229124) (lf 1116998268758130752) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023743041) (lf 8117414150532183326740) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 108864805060676) (lf 13356032135)) (node (lf 103916265447573) (lf 954862086377865268) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879316) (lf 9371972895929856196636) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 110016824881924623630434348) (lf 10335182874) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10268893333) (lf 3359079) (lf 1153035864823037988) (lf 10268893333)) (node (lf 855787295844221082) (lf 109960491827272) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853203) (lf 9298275998224501112872) (lf 14832853203) (lf 14832853203)) (node (lf 8389566549) (lf 1112516664463523908) (lf 8389566549) (lf 8389566549))) (node (node (lf 55528357437477) (lf 1026904287253135384) (lf 936857587298123844) (lf 55528357437477)) (node (lf 8523341871) (lf 1144040758518464614) (lf 8523341871) (lf 8523341871)) (node (lf 15101321437) (lf 9150449847353957941294) (lf 15101321437) (lf 15101321437)) (node (lf 114852675792886373586534460) (lf 999902480899489852) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10994736881380318601250) (lf 878304193193394216) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1035945575395639430) (lf 8486276978811053899804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407143526599) (lf 9298167929425630068808) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358969537) (lf 11812421658) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1204243) (lf 3440961) (lf 14899871838) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 1144013270727770164) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134705007206597) (lf 9150359766565317345310) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856929839) (lf 12617932860) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 120409073901723) (lf 3457393) (lf 891820483057057834) (lf 120409073901723)) (node (lf 35738221977645) (lf 116557561593940) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556749) (lf 9297996777246626889772) (lf 68725718556749) (lf 68725718556749)) (node (lf 991351) (lf 1112518865902731368) (lf 991351) (lf 991351))) (node (node (lf 125906229502117) (lf 783712106397941788) (lf 8560289157077627813956) (lf 125906229502117)) (node (lf 1441222253865320508) (lf 6346382606463792283672) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15772475619) (lf 1026919678603984948) (lf 15772475619) (lf 15772475619)) (node (lf 139104127525053) (lf 1044956069359321180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1062952877965025444) (lf 1134999474403246120) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1044949476249747652) (lf 7379508363183486566428) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500755017) (lf 8412724220483030745172) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326211) (lf 8117450182627737239578) (lf 3326211) (lf 3326211)))) (node (node (node (lf 46732801187861) (lf 3244363) (lf 140753058660456) (lf 46732801187861)) (node (lf 1515577) (lf 1135014320964337722) (lf 1515577) (lf 1515577)) (node (lf 15101255893) (lf 9150359772062875484200) (lf 15101255893) (lf 15101255893)) (node (lf 70926084202605) (lf 15570108467) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 103914386186389) (lf 3375485) (lf 1062971565098647594) (lf 103914386186389)) (node (lf 139101174472891) (lf 1117010368419266646) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218653) (lf 7896161321232462676012) (lf 139103322218653) (lf 139103322218653)) (node (lf 16712114361) (lf 1441934) (lf 16712114361) (lf 16712114361))) (node (node (lf 15503532199) (lf 1026906486276390940) (lf 8707908146763358076998) (lf 15503532199)) (node (lf 565315) (lf 9298167903037351002136) (lf 565315) (lf 565315)) (node (lf 130307766132963) (lf 9298194943326812946490) (lf 130307766132963) (lf 130307766132963)) (node (lf 140204578824383) (lf 13959856148) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 131404458745999) (lf 1035935128222482476) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241755205) (lf 7822320292945868685340) (lf 6241755205) (lf 6241755205)) (node (lf 128108608659657) (lf 9372081019704308629600) (lf 128108608659657) (lf 128108608659657)) (node (lf 3408153) (lf 130852890460196) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3277083) (lf 13288128554) (lf 1161964990027153414)) (node (lf 1071961176664227982) (lf 1116999921515298860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 893005) (lf 900805694897848348) (lf 893005) (lf 893005)) (node (lf 136904835899593) (lf 1144039658134306916) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 117110136283283) (lf 3391829) (lf 846766893926006820) (lf 117110136283283)) (node (lf 4362543145) (lf 954868683447631936) (lf 4362543145) (lf 4362543145)) (node (lf 15101255833) (lf 9297996775047603634216) (lf 15101255833) (lf 15101255833)) (node (lf 1657395039200706664) (lf 15972810803) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 120956816408724) (lf 3506557) (lf 1062952877964492860) (lf 120956816408724)) (node (lf 139100906021037) (lf 1026943873429831776) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811344028) (lf 9298113870836938735660) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445854497302812360888) (lf 14765113436) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15503515783) (lf 1116978478823964700) (lf 1071977671552778332) (lf 15503515783)) (node (lf 1859779) (lf 1143997876692451352) (lf 1859779) (lf 1859779)) (node (lf 125909316706469) (lf 8265042170506912530496) (lf 125909316706469) (lf 125909316706469)) (node (lf 9445881518900173848766) (lf 130851816718356) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 15973351534) (lf 7158066364012550996100)) (node (lf 1482931) (lf 95666840666158) (lf 1482931) (lf 1482931)) (node (lf 15034097864) (lf 9371909845535072895004) (lf 15034097864) (lf 15034097864)) (node (lf 16846266603) (lf 13960110222) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838725143) (lf 3162463) (lf 8781496945983028166692) (lf 5838725143)) (node (lf 9150449853405299277976) (lf 1144019867797536832) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1117015867253227672) (lf 9298167911833444024360) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056403) (lf 135802975027270) (lf 2056403) (lf 2056403))) (node (node (lf 999903581552427150) (lf 810731505138958360) (lf 1062977067220303976) (lf 999903581552427150)) (node (lf 9298010295745849426076) (lf 125357412712548) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202699612319) (lf 9150620983040286703660) (lf 140202699612319) (lf 140202699612319)) (node (lf 9372081034554964132026) (lf 130851414065194) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1044931881915957412) (lf 86870747643934) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 47833655336967) (lf 8486258964412544385052) (lf 47833655336967) (lf 47833655336967)) (node (lf 9003074085041038983332) (lf 9372081002112122585152) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70926889525345) (lf 8560172037099036901396) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 4899282969) (lf 3506487) (lf 129755526299716) (lf 4899282969)) (node (lf 134702859460757) (lf 1008913530995081268) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916741) (lf 1134992876326748188) (lf 14295916741) (lf 14295916741)) (node (lf 139104127590605) (lf 1112511164086730778) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 50031738724379) (lf 3309929) (lf 13960085546) (lf 50031738724379)) (node (lf 1548349) (lf 1135017070347386952) (lf 1548349) (lf 1548349)) (node (lf 14967070875) (lf 7084360466799689891884) (lf 14967070875) (lf 14967070875)) (node (lf 16980582645) (lf 135803646296134) (lf 16980582645) (lf 16980582645))) (node (node (lf 10773348927599370608674) (lf 1116976279800709144) (lf 8781541999571487998020) (lf 10773348927599370608674)) (node (lf 17114341567) (lf 138551552344176) (lf 17114341567) (lf 17114341567)) (node (lf 15101305041) (lf 954858786031042606) (lf 15101305041) (lf 15101305041)) (node (lf 139105067180221) (lf 1044942875219787844) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 4094009387) (lf 954870334661230632) (lf 4094009387) (lf 4094009387)) (node (lf 7047028805) (lf 6862972507520915324956) (lf 7047028805) (lf 7047028805)) (node (lf 9076843046387410583718) (lf 9298185943824139583560) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141303956119745) (lf 120956614574106) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10403094675) (lf 3195205) (lf 122060555403356) (lf 10403094675)) (node (lf 2023609) (lf 954870335869190202) (lf 2023609) (lf 2023609)) (node (lf 1761367) (lf 9371846796239801221150) (lf 1761367) (lf 1761367)) (node (lf 110621361578709332567834702) (lf 13289021510) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8043618172539877081226) (lf 3539315) (lf 1062957271447273514) (lf 8043618172539877081226)) (node (lf 68723839311901) (lf 1135023667417153620) (lf 68723839311901) (lf 68723839311901)) (node (lf 105181121531399715726917660) (lf 9298023798844391161900) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2089207) (lf 9933275156) (lf 2089207) (lf 2089207))) (node (node (lf 8412490009117514285188) (lf 878304192388087836) (lf 8781713136357328388164) (lf 8412490009117514285188)) (node (lf 141300197744817) (lf 6641584554839210524696) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139264549) (lf 9150449853951027707962) (lf 57731139264549) (lf 57731139264549)) (node (lf 9335178535360133824700) (lf 84672327663636) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1433647) (lf 837764098019508268) (lf 1433647) (lf 1433647)) (node (lf 1679555) (lf 8264979100320919928860) (lf 1679555) (lf 1679555)) (node (lf 62129454227497) (lf 1144030862041284692) (lf 62129454227497) (lf 62129454227497)) (node (lf 3383707) (lf 9445777885523826507802) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 15570108458) (lf 1335429)) (node (lf 106114751766697) (lf 1144021519279570988) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832738501) (lf 7896161312436369653788) (lf 14832738501) (lf 14832738501)) (node (lf 1117020816129425608) (lf 9298276032309361573990) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117110136316053) (lf 3359063) (lf 1044925280483098660) (lf 117110136316053)) (node (lf 8120639529) (lf 1008911878976176192) (lf 8120639529) (lf 8120639529)) (node (lf 15101239497) (lf 9298023796645367906344) (lf 15101239497) (lf 15101239497)) (node (lf 1007699) (lf 17181335680) (lf 1007699) (lf 1007699))) (node (node (lf 1302559) (lf 3408255) (lf 1044942877501489220) (lf 1302559)) (node (lf 139101174472885) (lf 123158389456992) (lf 139101174472885) (lf 139101174472885)) (node (lf 1826911) (lf 9298122878036193493036) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 15973073006) (lf 8389615675) (lf 8389615675))) (node (node (lf 3825541157) (lf 1144000076588236828) (lf 1062977069367787624) (lf 3825541157)) (node (lf 11953940561512800755778) (lf 7379409283991684235292) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 134705812644037) (lf 9298113881832055013440) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023841393) (lf 8560027921910960783380) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 107763146588293) (lf 3408175) (lf 13960183868) (lf 107763146588293)) (node (lf 1482805) (lf 1144009972192886830) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 9150593952646429409308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941613) (lf 16577101844) (lf 1941613) (lf 1941613))) (node (node (lf 14429659287) (lf 3440993) (lf 8707745998485074772004) (lf 14429659287)) (node (lf 67624059232299) (lf 963880280748900424) (lf 67624059232299) (lf 67624059232299)) (node (lf 1794139) (lf 9150611973642008690728) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 882808893070671932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2886000675) (lf 878307490654584856) (lf 8707746011679214305340) (lf 2886000675)) (node (lf 4362592303) (lf 1135032463510175844) (lf 4362592303) (lf 4362592303)) (node (lf 1144037465621479582) (lf 1144008871808729132) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926889492541) (lf 13960085646) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 32438747504683) (lf 1135014319085289502) (lf 32438747504683) (lf 32438747504683)) (node (lf 127008023060679) (lf 9371702679952213475356) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 9298113886230101524552) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926621089857) (lf 990906277163663380) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 368669) (lf 3440955) (lf 120959567364166) (lf 368669)) (node (lf 9002857885867424759956) (lf 1035935128759353396) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 9372080982320913285148) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135037413930598604) (lf 417834) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10404369013426366930962) (lf 3309933) (lf 130853695766570) (lf 10404369013426366930962)) (node (lf 68723839311931) (lf 963886877818667092) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 7084387488397454164012) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 135805256990824) (lf 16980549861) (lf 16980549861))) (node (node (lf 125905692565667) (lf 1143997877564981272) (lf 1062963874422947908) (lf 125905692565667)) (node (lf 12819226783) (lf 1135043454868357240) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942032) (lf 9298276001523035996206) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224719037) (lf 999907978457628742) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7315234853) (lf 1026913083346157608) (lf 7315234853) (lf 7315234853)) (node (lf 14027399367) (lf 8264925057125391384604) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243941) (lf 9371981927318366765128) (lf 62129454243941) (lf 62129454243941)) (node (lf 1157564759124213952) (lf 130852219371546) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 7748434236364146507923) (lf 3342661) (lf 140752253354076) (lf 7748434236364146507923)) (node (lf 1564839) (lf 1026927929907249210) (lf 1564839) (lf 1564839)) (node (lf 12618104419007622332438) (lf 1134993975838375966) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140203773452463) (lf 1704055) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4093878299) (lf 3424633) (lf 1044943972181000234) (lf 4093878299)) (node (lf 68723570745373) (lf 1008923977362178134) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766869) (lf 8265042159511796252716) (lf 139103053766869) (lf 139103053766869)) (node (lf 13872528070710259515496) (lf 1044916486940721172) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1368103) (lf 900827138327379996) (lf 1044949476047650886) (lf 1368103)) (node (lf 869299194305118384) (lf 7379508360984463310872) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139018789) (lf 9150485882748046737466) (lf 57731139018789) (lf 57731139018789)) (node (lf 115457138711704186634747966) (lf 8117261028144852451348) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1360147564766552102) (lf 900827139401121836) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 1794243) (lf 9150422815860589019164) (lf 1794243) (lf 1794243)) (node (lf 66528037642313) (lf 9298185957018279116896) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244301) (lf 107763145932836) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3375401) (lf 12617908284) (lf 1335431)) (node (lf 105564995961004) (lf 900827139535339566) (lf 105564995961004) (lf 105564995961004)) (node (lf 6375989319) (lf 954848890426392604) (lf 6375989319) (lf 6375989319)) (node (lf 1117020815994978472) (lf 1144052852273938544) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7822122132367603810436) (lf 3490135) (lf 114361021792292) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 1035933476740448320) (lf 12416622745) (lf 12416622745)) (node (lf 14295834777) (lf 8486403086197690269736) (lf 14295834777) (lf 14295834777)) (node (lf 2007267) (lf 107764152565802) (lf 2007267) (lf 2007267))) (node (node (lf 105014032031887) (lf 3539327) (lf 990900781484572742) (lf 105014032031887)) (node (lf 103915996946589) (lf 1135030259721961539) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825364418591) (lf 9150593961442522431532) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599019) (lf 114360216305700) (lf 16980599019) (lf 16980599019))) (node (node (lf 128104447402149) (lf 864777999202385950) (lf 1153051260938616940) (lf 128104447402149)) (node (lf 8412670172896167502018) (lf 9150296715071022415900) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134706081079461) (lf 9298167925027583557696) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023808609) (lf 114361021661204) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 129754989428796) (lf 11208351879)) (node (lf 93091568025198314593337364) (lf 878307492533633076) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 1026906484464451612) (lf 51132995510293) (lf 51132995510293)) (node (lf 68726792429613) (lf 1112496870032703508) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7895918115861830975622) (lf 3391845) (lf 1044949473765949476) (lf 7895918115861830975622)) (node (lf 94905178124558541550665754) (lf 1026930675532202056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255168603) (lf 1116985074618597416) (lf 8255168603) (lf 8255168603)) (node (lf 8121131093) (lf 114362364092484) (lf 8121131093) (lf 8121131093))) (node (node (lf 1017911383462019235) (lf 963853892469833752) (lf 8781641074365243818044) (lf 1017911383462019235)) (node (lf 4228341791) (lf 1117019160754192486) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329693) (lf 9150422825756193669166) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658288700) (lf 130853696028782) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10994736874783114616866) (lf 878297596123529256) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 963880284776317062) (lf 7822194192156302082076) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407277777095) (lf 8412724213885960978504) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304359002337) (lf 8560289130689348747284) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 95667109314694) (lf 3350935) (lf 130855172161606) (lf 95667109314694)) (node (lf 466967) (lf 1116999922052169780) (lf 466967) (lf 466967)) (node (lf 16443416773) (lf 7895981169550786134046) (lf 16443416773) (lf 16443416773)) (node (lf 9298226494919463764140) (lf 1466544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 102814874558611) (lf 3285391) (lf 1044938474622779434) (lf 102814874558611)) (node (lf 33539064438813) (lf 1026937272601968724) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057749) (lf 8412553061706957799468) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547829) (lf 1153057309057876060) (lf 16443547829) (lf 16443547829))) (node (node (lf 99517145063557) (lf 878294296783290396) (lf 8707854102468317904964) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 1144052853146370172) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15504023779) (lf 9298023803242437673012) (lf 15504023779) (lf 15504023779)) (node (lf 139104664527069) (lf 127557308629096) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 130304812916909) (lf 107213658914856) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035269) (lf 9150368772665060474908) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642343) (lf 9298276015816687157320) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195139) (lf 114361021710362) (lf 3195139) (lf 3195139)))) (node (node (node (lf 29139004497941) (lf 3293511) (lf 140752387571806) (lf 29139004497941)) (node (lf 2023591) (lf 1116994971498381370) (lf 2023591) (lf 2023591)) (node (lf 14967038103) (lf 7822194198753371848744) (lf 14967038103) (lf 14967038103)) (node (lf 139654017630382) (lf 16577691740) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 6241361941) (lf 3539321) (lf 1044956066809085994) (lf 6241361941)) (node (lf 106115557187765) (lf 117657073221718) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709890928797) (lf 9150485875051465343020) (lf 123709890928797) (lf 123709890928797)) (node (lf 13872528070710259417144) (lf 1153006176532693018) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 11342766243) (lf 963877533110681628) (lf 8191345269503022563398) (lf 11342766243)) (node (lf 1153027620231119024) (lf 9371846792941266337816) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678076773038304280644) (lf 1008908578629353530) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358887615) (lf 103364025614356) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 131404458762415) (lf 1008913530458210348) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925259) (lf 8412580074508629049372) (lf 1925259) (lf 1925259)) (node (lf 108807751488355205487820872) (lf 1144037459111051360) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227925) (lf 122056797306916) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597579) (lf 3522857) (lf 14765391964) (lf 1597579)) (node (lf 434227) (lf 1026916381881040942) (lf 434227) (lf 434227)) (node (lf 123159329734856) (lf 8265105201110486532124) (lf 123159329734856) (lf 123159329734856)) (node (lf 8255299691) (lf 135802302988339) (lf 8255299691) (lf 8255299691))) (node (node (lf 7822230220957885309060) (lf 3244381) (lf 7231970443788607258660) (lf 7822230220957885309060)) (node (lf 16711688377) (lf 1116998270033264704) (lf 16711688377) (lf 16711688377)) (node (lf 16711950489) (lf 954855487496159272) (lf 16711950489) (lf 16711950489)) (node (lf 2023651) (lf 135805524607018) (lf 2023651) (lf 2023651))) (node (node (lf 855771350710796430) (lf 878294296514854936) (lf 127557308907624) (lf 855771350710796430)) (node (lf 7084401006900703232156) (lf 1144037463741677664) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123710025195679) (lf 1026915280557473836) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114816731) (lf 103363622961194) (lf 17114816731) (lf 17114816731))) (node (node (lf 128105521160357) (lf 963857191004717086) (lf 9445777921807710224476) (lf 128105521160357)) (node (lf 8412670172895966150788) (lf 6420223628153316507676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041039229092) (lf 1135012667536048192) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023611969) (lf 8191201126827155750932) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 891803995751956615) (lf 3522869) (lf 13960249412) (lf 891803995751956615)) (node (lf 134702859493557) (lf 954870335466537012) (lf 134702859493557) (lf 134702859493557)) (node (lf 12544308434414017740820) (lf 1035913683719208988) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 110016824868412175078228012) (lf 12013748250) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12416393365) (lf 3408231) (lf 8560280132286187012132) (lf 12416393365)) (node (lf 1126004373065261234) (lf 109964249923656) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16846135515) (lf 9372080988917983051816) (lf 16846135515) (lf 16846135515)) (node (lf 8389566517) (lf 1062957276212330564) (lf 8389566517) (lf 8389566517))) (node (node (lf 55528894308389) (lf 1035911486507892760) (lf 8117459212916736180292) (lf 55528894308389)) (node (lf 8523341855) (lf 1144040762276560998) (lf 8523341855) (lf 8523341855)) (node (lf 123710025212113) (lf 9298023799943902789678) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224768237) (lf 1044938477173276732) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1417261) (lf 864783496760524840) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 774704905331245084) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 9371954905720602493000) (lf 127008828350631) (lf 127008828350631)) (node (lf 141304358772929) (lf 103364428267546) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1543675923) (lf 3473729) (lf 15570960488) (lf 1543675923)) (node (lf 1515699) (lf 1144021519816441908) (lf 1515699) (lf 1515699)) (node (lf 121510330671253) (lf 9371720695450234617886) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826572574823) (lf 16577429564) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6862900449933387776138) (lf 3482023) (lf 114362363183146) (lf 6862900449933387776138)) (node (lf 35738221977629) (lf 116561319690324) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 9371783753541599313964) (lf 68725718556701) (lf 68725718556701)) (node (lf 1040503) (lf 1112519965414375528) (lf 1040503) (lf 1040503))) (node (node (lf 125905692565637) (lf 878297595318222876) (lf 9445732872617296904260) (lf 125905692565637)) (node (lf 1441222253865320504) (lf 7379400274593406222360) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15504007331) (lf 1035926877858742324) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513900345131228) (lf 1062970467868835932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 129754184655012) (lf 1135014319756378152) (lf 129754184655012) (lf 129754184655012)) (node (lf 745549) (lf 8264952078723155656732) (lf 745549) (lf 745549)) (node (lf 66527500754985) (lf 9298185950421209350228) (lf 66527500754985) (lf 66527500754985)) (node (lf 3416479) (lf 8560172040397571784730) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10182981059645553156114) (lf 3260747) (lf 130857722298476) (lf 10182981059645553156114)) (node (lf 4362543157) (lf 1144016569262653498) (lf 4362543157) (lf 4362543157)) (node (lf 16711868629) (lf 9297933724652820332584) (lf 16711868629) (lf 16711868629)) (node (lf 70926084202601) (lf 15570722920) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 121506572230805) (lf 3391869) (lf 1062977062656868394) (lf 121506572230805)) (node (lf 103916399665325) (lf 1135024763170685014) (lf 103916399665325) (lf 103916399665325)) (node (lf 121510330736797) (lf 8265096202707324796972) (lf 121510330736797) (lf 121510330736797)) (node (lf 17249018089) (lf 12617629756) (lf 17249018089) (lf 17249018089))) (node (node (lf 11745419427) (lf 1026927927893983260) (lf 8781695123058330501190) (lf 11745419427)) (node (lf 581699) (lf 9371954879332323426328) (lf 581699) (lf 581699)) (node (lf 128108474425541) (lf 1116994970223247418) (lf 128108474425541) (lf 128108474425541)) (node (lf 140203773386943) (lf 120956211920916) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 855780697969049742) (lf 94567329038380) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7315497029) (lf 7896107269240841109532) (lf 7315497029) (lf 7315497029)) (node (lf 128108608659625) (lf 1035953266137808996) (lf 128108608659625) (lf 128108608659625)) (node (lf 3424537) (lf 140748495257636) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1106053) (lf 3326235) (lf 1703978) (lf 1106053)) (node (lf 97318524526761) (lf 1135001673426501676) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432133) (lf 9150485866255372320796) (lf 14027432133) (lf 14027432133)) (node (lf 136904835899561) (lf 1117019159479058534) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 99516339658901) (lf 3424597) (lf 882795691481841700) (lf 99516339658901)) (node (lf 4362543129) (lf 954870336271843392) (lf 4362543129) (lf 4362543129)) (node (lf 16711868617) (lf 7379562412976084877352) (lf 16711868617) (lf 16711868617)) (node (lf 1007733) (lf 15973376110) (lf 1007733) (lf 1007733))) (node (node (lf 120958896808090) (lf 3539325) (lf 891820490170613828) (lf 120958896808090)) (node (lf 139100906021021) (lf 1035951068926492768) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811278492) (lf 9371900847131911159852) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056315) (lf 14899331166) (lf 2056315) (lf 2056315))) (node (node (lf 8486285992611741450374) (lf 1116999920441557020) (lf 1153042464845594716) (lf 8486285992611741450374)) (node (lf 1613893) (lf 9298275989428408090648) (lf 1613893) (lf 1613893)) (node (lf 134706081112293) (lf 900825486107148352) (lf 134706081112293) (lf 134706081112293)) (node (lf 9408965512754617893054) (lf 140747421515796) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3309867) (lf 17181311104) (lf 11074183301)) (node (lf 1532083) (lf 107214061568046) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 8412724189696705167388) (lf 1728595) (lf 1728595)) (node (lf 16040943843) (lf 16577593486) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268893331) (lf 3211615) (lf 936856485638996004) (lf 10268893331)) (node (lf 1531963) (lf 1144021520621748288) (lf 1531963) (lf 1531963)) (node (lf 1117010369560772760) (lf 9371954888128416448552) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2056371) (lf 13960110256) (lf 2056371) (lf 2056371))) (node (node (lf 8191210140077751713934) (lf 878300893584719896) (lf 1071984266475061352) (lf 8191210140077751713934)) (node (lf 9298023808193998979228) (lf 1117018061242564708) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699579551) (lf 9298194935630231552044) (lf 140202699579551) (lf 140202699579551)) (node (lf 2072701) (lf 140747018862634) (lf 2072701) (lf 2072701))) (node (node (lf 1044936279962468516) (lf 107212987826206) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 98531217821735768226848834) (lf 756690506821730332) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 8265096218100487585864) (lf 1892455) (lf 1892455)) (node (lf 70926889525313) (lf 8707745989688981749780) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1188989886728962054) (lf 3522871) (lf 130855037943876) (lf 1188989886728962054)) (node (lf 134702322458773) (lf 1026919680415924276) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916693) (lf 1144000075715706908) (lf 14295916693) (lf 14295916693)) (node (lf 139104127590573) (lf 11006271524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10404224882845128286226) (lf 3178861) (lf 120958090969130) (lf 10404224882845128286226)) (node (lf 35738222026805) (lf 1144024265844047944) (lf 35738222026805) (lf 35738222026805)) (node (lf 14698569883) (lf 810742498443296812) (lf 14698569883) (lf 14698569883)) (node (lf 16712114405) (lf 1112510067527876678) (lf 16712114405) (lf 16712114405))) (node (node (lf 10773348927599370633253) (lf 1116999920173121560) (lf 9445624786226239815748) (lf 10773348927599370633253)) (node (lf 12819325103) (lf 139647305891952) (lf 12819325103) (lf 12819325103)) (node (lf 17248821469) (lf 9371954891426951331886) (lf 17248821469) (lf 17248821469)) (node (lf 139105067049149) (lf 1062957273729302596) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 59927477723179) (lf 963877533915988008) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912455614661) (lf 7379481341585722294300) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 9371972920119112007752) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1157564759124410592) (lf 122056126218266) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 14161191059) (lf 3227973) (lf 127558113624156) (lf 14161191059)) (node (lf 1564851) (lf 1008908580441292858) (lf 1564851) (lf 1564851)) (node (lf 52232641372183) (lf 954849989938020382) (lf 52232641372183) (lf 52232641372183)) (node (lf 110620845065368920025317422) (lf 16577511494) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1286173) (lf 3252619) (lf 1071964470836232234) (lf 1286173)) (node (lf 33538661785629) (lf 1144030862913814612) (lf 33538661785629) (lf 33538661785629)) (node (lf 105181121517887267174711324) (lf 9371810775139363586092) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2023655) (lf 96766956519444) (lf 2023655) (lf 2023655))) (node (node (lf 8412526037914533249156) (lf 864776899690758172) (lf 9445795923012080205892) (lf 8412526037914533249156)) (node (lf 106115557171377) (lf 774702706307989528) (lf 106115557171377) (lf 106115557171377)) (node (lf 55531981545509) (lf 9298023806540972556346) (lf 55531981545509) (lf 55531981545509)) (node (lf 9445872510601273245884) (lf 6051225691885624573972) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 61026049810471) (lf 878304193461829676) (lf 61026049810471) (lf 61026049810471)) (node (lf 1794253) (lf 8412553052910864777244) (lf 1794253) (lf 1794253)) (node (lf 66527500738633) (lf 9298276022413756923988) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326217) (lf 11006197796) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 15838576682) (lf 1597573)) (node (lf 864788446912544936) (lf 878300895061114926) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15906480325) (lf 8265096193911231774748) (lf 15906480325) (lf 15906480325)) (node (lf 1117020816129425576) (lf 9372081023002843512934) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 117110136348821) (lf 3408215) (lf 1062939679261016100) (lf 117110136348821)) (node (lf 8120639513) (lf 1008913531800387648) (lf 8120639513) (lf 8120639513)) (node (lf 16711950549) (lf 7822320299542938452008) (lf 16711950549) (lf 16711950549)) (node (lf 111830139851395718072385586) (lf 17181892736) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52228882915351) (lf 3441023) (lf 1062957276011003972) (lf 52228882915351)) (node (lf 106115557073053) (lf 1117015862219309152) (lf 106115557073053) (lf 106115557073053)) (node (lf 69825498701911) (lf 9371909854331165917228) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833435) (lf 17181032576) (lf 8523833435) (lf 8523833435))) (node (node (lf 7046766629) (lf 1144021518205829148) (lf 1071984268622545000) (lf 7046766629)) (node (lf 11953940565911115702338) (lf 7895918118056491204636) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 134705812644005) (lf 9371900858127027437632) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023841377) (lf 8707601874500905631764) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1105927) (lf 3440943) (lf 120958896275516) (lf 1105927)) (node (lf 33538930286613) (lf 1144021519413788718) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 9298167905236374257692) (lf 1744981) (lf 1744981)) (node (lf 68727060930661) (lf 806234503185203220) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671546515) (lf 3490145) (lf 9445615761434799013924) (lf 10671546515)) (node (lf 34638576050203) (lf 963880284506996808) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376104027) (lf 9298185926231953539112) (lf 6376104027) (lf 6376104027)) (node (lf 2007157) (lf 1112516663926652988) (lf 2007157) (lf 2007157))) (node (node (lf 6644129827) (lf 900803497686532120) (lf 9445615774628938547260) (lf 6644129827)) (node (lf 4362592287) (lf 1144039659006836836) (lf 4362592287) (lf 4362592287)) (node (lf 1144037465621446814) (lf 9298276000423524368428) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889361469) (lf 122057603006558) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 32438613270563) (lf 1144001176099864606) (lf 32438613270563) (lf 32438613270563)) (node (lf 127007083520135) (lf 6420241642551826022428) (lf 127007083520135) (lf 127007083520135)) (node (lf 108203214782563847118569510) (lf 9371900862525073948744) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 70926620958785) (lf 1153035863749296148) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 147339658756124) (lf 3473723) (lf 122059079008326) (lf 147339658756124)) (node (lf 9002839869819446395028) (lf 98965375549492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832804037) (lf 6346436652957855711262) (lf 14832804037) (lf 14832804037)) (node (lf 1135037413930598572) (lf 1466410) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87421711769747) (lf 3342701) (lf 882808885621522474) (lf 87421711769747)) (node (lf 33539064504365) (lf 963886881576763476) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605909) (lf 7379535393577343860780) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549845) (lf 135805659644014) (lf 16980549845) (lf 16980549845))) (node (node (lf 125906229436579) (lf 1144021517937393688) (lf 1071971073677705284) (lf 125906229436579)) (node (lf 17114325167) (lf 1135043458626453624) (lf 17114325167) (lf 17114325167)) (node (lf 1859683) (lf 9372080992216517935150) (lf 1859683) (lf 1859683)) (node (lf 141304224653533) (lf 1044943974731415622) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7315365933) (lf 1026927928699289640) (lf 7315365933) (lf 7315365933)) (node (lf 128107132035271) (lf 8412499009715336232988) (lf 128107132035271) (lf 128107132035271)) (node (lf 66527500755045) (lf 1117002666804641864) (lf 66527500755045) (lf 66527500755045)) (node (lf 1157564758855778496) (lf 140747824168986) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1220629) (lf 3162439) (lf 127558247841886) (lf 1220629)) (node (lf 1564823) (lf 1035935129162006586) (lf 1564823) (lf 1564823)) (node (lf 14967038163) (lf 9372080983420424912926) (lf 14967038163) (lf 14967038163)) (node (lf 139654017663206) (lf 2023632) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 6241361947) (lf 3449251) (lf 127557308317738) (lf 6241361947)) (node (lf 95509714830349899919622172) (lf 1026938372113596502) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 121510733455517) (lf 8412616112101741101100) (lf 121510733455517) (lf 121510733455517)) (node (lf 113643749955258445950943288) (lf 1071938084704993300) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3154452519) (lf 954848892238331932) (lf 1062963874557165638) (lf 3154452519)) (node (lf 9445602264933595545776) (lf 7379562404179991855128) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 64328745918533) (lf 9371846811632964010042) (lf 64328745918533) (lf 64328745918533)) (node (lf 115457138711704186634616894) (lf 90169885884436) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 97318524477583) (lf 954857688331354156) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925315) (lf 9297996768450533867548) (lf 1925315) (lf 1925315)) (node (lf 66528037642281) (lf 9371972933313251541088) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260685) (lf 108862657576996) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597575) (lf 3408169) (lf 13154779204) (lf 1597575)) (node (lf 105564995961000) (lf 954870335063883822) (lf 105564995961000) (lf 105564995961000)) (node (lf 7449731143) (lf 9150539909450900865052) (lf 7449731143) (lf 7449731143)) (node (lf 1925227) (lf 9372081032898448162936) (lf 1925227) (lf 1925227))) (node (node (lf 7822230220957885309074) (lf 3539287) (lf 990888686051360804) (lf 7822230220957885309074)) (node (lf 16711622837) (lf 1035935129564659776) (lf 16711622837) (lf 16711622837)) (node (lf 16711852185) (lf 900812291967615016) (lf 16711852185) (lf 16711852185)) (node (lf 2007251) (lf 108863664209962) (lf 2007251) (lf 2007251))) (node (node (lf 122606218076303) (lf 702645114081869848) (lf 1044943977013116998) (lf 122606218076303)) (node (lf 139100905971885) (lf 1135030264486920288) (lf 139100905971885) (lf 139100905971885)) (node (lf 105785658228184424664186958) (lf 9298167914032467279916) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599003) (lf 1044925283033743396) (lf 16980599003) (lf 16980599003))) (node (node (lf 128104984289447) (lf 878307491057238046) (lf 1153052360450244718) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 9297870667660967264284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497435301) (lf 9371954901322555981888) (lf 130307497435301) (lf 130307497435301)) (node (lf 70927023808577) (lf 7231970434992514236436) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 130854501072956) (lf 13355835527)) (node (lf 93091568007182266614972436) (lf 900818890849321012) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308438262509879364) (lf 9150611967044938924060) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 110016824881924623630630988) (lf 1071955127537877012) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1253401) (lf 3457381) (lf 1062963872275464228) (lf 1253401)) (node (lf 105016045559963) (lf 1026930679290298440) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087579) (lf 1134999473396514856) (lf 6376087579) (lf 6376087579)) (node (lf 8121131061) (lf 1112510067393658948) (lf 8121131061) (lf 8121131061))) (node (node (lf 1351717) (lf 1008889888743620632) (lf 8707908141265799938108) (lf 1351717)) (node (lf 8523341883) (lf 1117019164512288870) (lf 8523341883) (lf 8523341883)) (node (lf 193522637217886) (lf 9297996778346138517550) (lf 193522637217886) (lf 193522637217886)) (node (lf 114852675792889672121417788) (lf 140749300678784) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10994736881380318609451) (lf 810740301231980584) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1035937878814244998) (lf 8264916049926136627228) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777063) (lf 1008916275210747976) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002305) (lf 90170288537626) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 95668115988618) (lf 3375425) (lf 140750776959046) (lf 95668115988618)) (node (lf 516119) (lf 1135006071473012788) (lf 516119) (lf 516119)) (node (lf 14295802005) (lf 8264916051025648255006) (lf 14295802005) (lf 14295802005)) (node (lf 1135037413527748780) (lf 2023600) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 120409073885339) (lf 3309935) (lf 1062952873400696874) (lf 120409073885339)) (node (lf 68723570860077) (lf 1026937276360065108) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767837) (lf 837764096207568940) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443416757) (lf 1112516666208354398) (lf 16443416757) (lf 16443416757))) (node (node (lf 125906229469349) (lf 774704907143184412) (lf 8781641078763290329156) (lf 125906229469349)) (node (lf 11806492703664705601592) (lf 1144052856904466556) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772459235) (lf 9371846808334429126708) (lf 15772459235) (lf 15772459235)) (node (lf 139104664527037) (lf 140751448162432) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 130304812884133) (lf 1116985075893731368) (lf 130304812884133) (lf 130304812884133)) (node (lf 15638012101) (lf 9297942725255005323292) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243913) (lf 9372062992111659581512) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227907) (lf 7231970438291049119770) (lf 3227907) (lf 3227907)))) (node (node (node (lf 46731190542357) (lf 3162443) (lf 129757942218856) (lf 46731190542357)) (node (lf 2023575) (lf 1116999922454822970) (lf 2023575) (lf 2023575)) (node (lf 14430036119) (lf 8486276985408123666472) (lf 14430036119) (lf 14430036119)) (node (lf 1144045712696983726) (lf 14899634270) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 51131384569877) (lf 3187075) (lf 1062970465587003434) (lf 51131384569877)) (node (lf 106115557187757) (lf 117660831318102) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218701) (lf 9298059827641410191404) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249018101) (lf 11007016996) (lf 17249018101) (lf 17249018101))) (node (node (lf 11745435815) (lf 1008892087766876188) (lf 8560280150977884684358) (lf 11745435815)) (node (lf 1153027620096901296) (lf 1008889886931681304) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 107598678076773038304280612) (lf 9371954898024021098554) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358756543) (lf 107762072190996) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 131403519221903) (lf 1026915282369413164) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053962173263921290) (lf 864776897878818844) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 108807456308923179341512744) (lf 9298276029010826690656) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277077) (lf 127554355527716) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335443) (lf 3162411) (lf 14899609694) (lf 1335443)) (node (lf 483379) (lf 1026927929101942830) (lf 483379) (lf 483379)) (node (lf 123159329734856) (lf 963856089681149980) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449960491) (lf 1163315) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080579607) (lf 3277149) (lf 7305757420083579682852) (lf 2080579607)) (node (lf 12416524441) (lf 1116999922857476160) (lf 12416524441) (lf 12416524441)) (node (lf 16711753881) (lf 9298113868637915480104) (lf 16711753881) (lf 16711753881)) (node (lf 2023635) (lf 135805658841130) (lf 2023635) (lf 2023635))) (node (node (lf 999886538786652302) (lf 774702708119928856) (lf 129756332163180) (lf 999886538786652302)) (node (lf 9298023808194401697964) (lf 1035953267949748324) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202833862871) (lf 9150611975841031946284) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 13959807018) (lf 17114816699) (lf 17114816699))) (node (node (lf 128105521225897) (lf 1008893187278503966) (lf 8781695136252470034526) (lf 128105521225897)) (node (lf 1630279) (lf 6862945485923151052828) (lf 1630279) (lf 1630279)) (node (lf 8707908163813707907236) (lf 1144019866925006912) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70926889590897) (lf 7305793440084505690132) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 335897) (lf 3359031) (lf 120959433146436) (lf 335897)) (node (lf 101716973625493) (lf 963869285632622644) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726246480931749908) (lf 9150620974244193681436) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104127639781) (lf 16577151002) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 101165338640532) (lf 3424615) (lf 8707854084876131860516) (lf 101165338640532)) (node (lf 9224227824150620029082) (lf 1117002668079775816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853147) (lf 9150368781461153497132) (lf 14832853147) (lf 14832853147)) (node (lf 7852564565) (lf 1112518863486812228) (lf 7852564565) (lf 7852564565))) (node (node (lf 55528894341157) (lf 1035935126880305176) (lf 8191246189211708604484) (lf 55528894341157)) (node (lf 12953575611) (lf 136348770959472) (lf 12953575611) (lf 12953575611)) (node (lf 15101321425) (lf 8265042160611307880494) (lf 15101321425) (lf 15101321425)) (node (lf 141304224768221) (lf 1153024868230365244) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 33538124898341) (lf 878307491728326696) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259987013) (lf 9150359765465805717532) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 8486529204579442917448) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751841) (lf 107762474844186) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1812111379) (lf 3522881) (lf 15839395948) (lf 1812111379)) (node (lf 1564857) (lf 864793392365174842) (lf 1564857) (lf 1564857)) (node (lf 134705007206549) (lf 9297942726354516951070) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856897071) (lf 13154803780) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8043492070650799079562) (lf 3359091) (lf 990899676335603754) (lf 8043492070650799079562)) (node (lf 68723839311925) (lf 1117009265149542484) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121531399715726983244) (lf 7379562415175108132908) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 974951) (lf 1153057309863182440) (lf 974951) (lf 974951))) (node (node (lf 125906229436549) (lf 810733704162213916) (lf 8707908145663846449220) (lf 125906229436549)) (node (lf 1441222253865304120) (lf 8412417942723020161048) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 8634112179769926238370) (lf 1116991671688364084) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445872513900345131196) (lf 1153042460416409692) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 129754989985965) (lf 1144006673658003496) (lf 129754989985965) (lf 129754989985965)) (node (lf 876621) (lf 8412526031313100505116) (lf 876621) (lf 876621)) (node (lf 57731273269289) (lf 1035944470044786772) (lf 57731273269289) (lf 57731273269289)) (node (lf 3449251) (lf 8781541976481743814682) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10182981059645553180693) (lf 3293515) (lf 140753327095916) (lf 10182981059645553180693)) (node (lf 3825639465) (lf 1144021520219095098) (lf 3825639465) (lf 3825639465)) (node (lf 14430150809) (lf 9371720700947792756776) (lf 14430150809) (lf 14430150809)) (node (lf 70926084186217) (lf 16577790056) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 121508719730843) (lf 3416479) (lf 1153049056546455594) (lf 121508719730843)) (node (lf 103916399665309) (lf 1135024766928781398) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103053717661) (lf 8412670155297269645356) (lf 139103053717661) (lf 139103053717661)) (node (lf 141303956185273) (lf 13154500676) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15503515811) (lf 1035935127148740636) (lf 9445777909713082318918) (lf 15503515811)) (node (lf 1614019) (lf 9298185917435860516888) (lf 1614019) (lf 1614019)) (node (lf 128108474425509) (lf 1135009369001164858) (lf 128108474425509) (lf 128108474425509)) (node (lf 9445881521099734106334) (lf 122055723565076) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1071961176731410598) (lf 94565516730412) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 630853) (lf 8265042150715703230492) (lf 630853) (lf 630853)) (node (lf 136904835915977) (lf 9150621013826612281444) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473689) (lf 1441834) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p40765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28fc37086e3016a0064004825d04be0a74151926d0932124c04c9227150a2a3449586c300f202849438a5f1f6a2a9415787130f0614348e2888d0fca1fe405c42af950a1b0c54683f307d6012c2808aa109aa3ec47b68f93055e475a7dac6e108ca0fcc3b4850f066e14a48eb8fb4a50f012c16187190e3e2a843c78aa4a44f00fc91348df8fca237c3475285911a4712941d27f0ff54a062aa85c4a4db0a8c93689d6a4ff23fc41a52618e3e1e0a8ebc27f043a063c0c591d7046d49263f2883f04b528fe05a86e3147e4924382481990b623bc40c48bb921622ea556cae30f522a1251fc9d70d962ab451f848709162bf651b804512492ab600d86cb00121b1c0b386c90d8a275c05a83f307d6006455684870906122c280809924c22bf493bd27f12652bf657e813d217b24ec0228ab495fb2bf449d8949125e13542f590bc95fb01e47c584d524ed2ab636289d715fa2ab457587a515e92ab624e8499155a011449a527f808a2aa2924c9d7007e492293ecb1924df1e6c585524985460a7449589350906489e49b87b11281275e05a89d7244e274a91fc7fd11de216a913d23f0dc61ec43d289bd13b60a744e0c6c50e0902d691380b513ae4924937891b24fa12644e0527d87d6108c93c48db91ba236a93cc0491e0549be371849d091627243d887a5137a276c933c3450e2649969028782a493277c3cc923f9392127424c923e938301044e040b5a44e02d49248b510f322c3c9279263893648ca92fc7b10f322a92924d249093a127c92f879924c5497e0218ac69fa7012c4c689af145a282c7e98a7ca49300fc4a68799126e126492452598626041a05ad259246a49e4937926724be489c05a924e9fa7030c16a81ad1fa502d61a283f507e6007400d80190e061be42ff86050926121c2af842d24c61e941b880b504260c4493240b58dca0fcc0258049016a14ac08e826b04e61ab43bc8204a4f71a9c13c47ff903623743ff5279a4de49b293bc045158549d638986aca4df499c92f922724de0d14372849f09122c3c90287a50f061c4c5a6526fa4be499c1a286e5244e48cc24592050f061c4c93187a500862b0a583caeb160e0e8c558520587e6012c024801d00360044004852b240a0472933d26724dd49ce2db8278a4e31b54127526fa49e1264936c03f249149ae372834f0f061e1435381f104f149a64a28045157d499e24d849d2465498649b80451561497e913925f24b649843d89263808600fc558849f126d4986021803f1502127c495525fa4c24964913923524c61c0c37c849d0906086405a925f0f4e499a05ac34f0dca1e0c35380b4a4cf14ec92e9265807e2522931c34f0dca489c54e87a7169a1c4c3c087830cda14ec30786cd24ba0862930d259042e48d292fc03f12554976389875d03aa1d8292dca9d0f622c3a92cc3eb24a502d60258049003200441a78785024607c405a8278a4af03bc7be525587463eaa2d7c6e10cbe0e8c2d7525387b21082400c7e1100149465a6922114e9493e01f8944a49b089c372871f0d5948fe91f89c0a1bb45340e490dca497099c3565249808624ba923c2250495093e112824ea48b006c004816702ca0c5c0ef5243926e25243d4892aa483443c395910aa47f010448d523d95de0e245665083a10648ee0e081cd219548e60e790c0a46f0ccc0d6870d0567087c1595083a1320724841523580923cb2919c9d700862afa918c79d153148be20281c90c3618ea913d22713a62cfc55d849f245b00fc4a0522b92162232914c7130f01489e02189d28407010c4eb4201840209b410152258262061a3fbc86911aa1fda911c4bf01bd1d9e11382bd0d3609e2124c22504911d8e3b386930ec5488611387190581487e11382ba8b4b1b3c3b2459f8dce05fc2ae85c286ef167c34a85a486e70ddc12f8372a43b365c6fa87ad1bf1486e12f826d034d48666cd8e110f22384a90bc6d30b3548563de83450f05484e14f81a8a4230dac1b28278a41f0e04906c4730769231643585f70fb31f64462520b9196219e4738866a41307b4417c25b105e23bc42143b787020eda903cb51161e1e7454e483191ba20c20d5c17b0b8d06960d282610355481605480a70a560fcc012520380920152900c1830aaa170a8ffc29f238147f647b881ea3f70dec3f48863071610bc02780e70a1147e61bd83fd0ad20e328fbc3fd0ad218e28fac29106e147ce27291f18fde47be46a889ea3db0dec1fe8571071947ae0bf817d0ce147a636686ac904f1f6441351e78c420fda8f2c37b071a05148f1c86b102322ac40851e189821ab28efc6210ca1208647c8820a3bb0a6c1ba51db88d61a3c44791d991fe2382437c8f710dd475e12d8833121620fa8eac81f11ee1fa28e9c40b0841470e1a88713238547460e98650900723dc40151cf919a22ac3f851cd8fda203e473880ea397095412b8358a393135435d8734915f22c445751c78656087c0d682c905654716214846aa3871b9429187b50f054706373817b04f146fe1a5871f057d46f635f8631235d46ee197835ca3731b9433691b7830617228dad1b51c0e179465951b58b9a174c65a51b38b9a17446e751b182f6170a8d7c5cd0aa215da8d6c27d043a04fc16d8232a357067c0cb82789a6b0cac1968d34a35300e41dd51a784fa0b1c1ab51a58aa216b2376c6db0dd9) (ReplayFast.packedGroup 6 0x3d9e0258f8b01de3d9a94fc66d04094a7600c80090e261d8436786d101314a6e3668760a5332c2c3c98b18a52f1eac3ca8b46a52b20044794251844a0942933d26701692bf6025822715f94a4e389875ea4cf499c49b803f13914a4640d88dd11e1499e3d59265928200fc4e95263844a0a4412650b5969a3e3654687ad16152d363d58ac38f5e2a624ebc28d0db6087435b81390fbf1bcc11982afa4fe23aa101cb430f422c2a05ac04b0036002405a89d7055e080c529821d04fe2b0c26692651f1a42d4587926308a613fc2278103169a0b1435e87a9153a0c3c17c8a0302c229d409c870d046620dc3ef89010e7218b431a8377164d498e4a28a5307e60fac025801b0032002456f80990a0201e4081831b1406058409c8f6ea16b2514529821d0096012400c80090a7613ec27a811f169a2b7c04c89a90d7a01e4081809f058a3ed411a4f8d855e2b0c93283f307d6012c7c690b50206114c9318500a16b2b0c7c682af0406294c5a686bd13ae09fc10e80b507e60fac00d8009058a4a445018161027208cc419883b0fca1f844468889216a140424a8abf24ce3fda85ac4cd009601242a2853b0922126c242811f15be2afc57c89a90dc210a4052846d086e0efc85a5291a4ca0c3c1578f8d251f2d3454e87a7167d3e364eb82af0406294c561926504fe087427f8adf0d863e341628313060e0c6c54e8a7514060cac09c8233251b20d43ee885906a93e361578ac324ca13ec587820314a6012c0819221017a29d47c682c7153a0dc41a29277967e1e645a84f8d855e012c93289d70406294c561810300de13fc56f86c3099a09fc10e823510761f84444843b08523e3457c52659586080c93280190012114c04d41238686047208fc11f04de048a932c2af130a2b0c1018a53016a01249328ee4a4cf17c459f526580960074008807b00ea2b7c4a2844f08fe12541da8abf01d249467e48fbf077e3f02561c2af00962b0c927c10524672614913cf9b1f2703d47c94f9b809642f2561cf9b055e275c9138abf1586275c15782031f36489c55f923314a60fcc025801900122614049849108fe2c3c57c92512486493c2948b512442143c53a82d1206149462489264a49f2be45878a5307e6006c00483111406058409c92430a522d442878ff4a4871b949335233803200245a68ac30126124458787a5167d2b0e0448ac2a44f3e6c4eb82af092a493a7cdc9d7055e080c529827f009600640048adf24663e6c5a690ab0132026c24d810706264992855c04b020a261403d922721553e6e5298adf0d860874025801900123e6c082810700de0264162849b091208d45878af91076135421487e1111210ea919c2af24653e6e56f8a53003200244c2809b00f613748554f8d891248ca7b4c98514a6012c7b482eb05a249427b4c98514a6012c00c8009128a024c03a8a579ed203bc7cd4203a4ee0abc921898504062afc52b89d7016a012c02481031f1a0b1417f830b0936120453a8a9d128a2be410f828506561b84050835510ae1f9441f825b03163c22945cb0f07e6012c1488371068a0d0c5a8852d1352144c944d031250f3f1c155900aa4ef275c157924324ee2612942c6d10ec149de043924ea4d3225c1aa885f8fc6217a921c2af04062afc52b8adf13ae02d41f983eb0096006400480e72486025424d8b0f0a06135c7e280ed20ce40bc0c782411fe5490e07382af04062afc52b8adf07e60fac92185030a12126c4a2807724d203b47b88f75062e1d6c501926d83923e0a934c04b1ec9490e1578203157e295c56f804b248542ae02590aaa44f012c9135265a4b62cfa921cf93244f135c587849b128a01dc85ed2571ec942ae92b8f6c9f27012c7be80e91f893e361f983eb0096041408183190a01080e15782028ffb23bc3fe4a57855e275c52b8491091a49a257ec33f05752b0e022894494af0abc59f8b0f0dae08943d2879924b62d345a88291061a1c4c12684530ec1230603780b8855f02d415789d7158628fc52186e311821c1414e8a330f62293a460c6c514ae1e945274893912623744604ac3947e127424c8afc955b1b8c363928104c21c1251fc6e30d960a5c38242af8dc6275c05a83eb003a006c00c8009045a0abc38286c70d920e740b38a3f093a126404c9277217a04f4855892f00f23e342f28aba947f006c1168009016a1b8c15787050d8e059c36486c50d5e275c51f8f93155a2b8c3d28ada955b02d44eb8a3f0dc60abc38286af0d8e1b14364801b045a00240b38f93155a0fac00e839d0d262b0c59587a516452b0e1f583f30a021194371813d2156489c24f8ac30f1e2b1c1a29264a44f04f413f822d0032002404c922712921e944a05227843a1b840508079046e3e2c41985350fca4a127c9c3eb07e6140400e8009073a09fc116821d0dc200645688b03162610a409e90ab1562127c04c893700f208dc7c58f8d1f1220cc394856311bd2ab600e83eb00120e7413f821d1f262ab45688b03162604f416f8233106a1f743fd90ab1562127c92180a123af01e405c4aad9f2600741f58009073a09fc3d48aad165604f48eb9243093e2b0c855c5eb071242aa8ebc21d014201e411b8fb5a50602e27c9c3eb07e6140400e8009073a08b400c8a85151a2a44550813d09aa42a41c48a81093e026492180791f150abe4eb827f045a)) (q (ReplayFast.packedGroup 6 0x172c1f583f506221944004830d003605a417d82c512923e645218a53164e04fc31890b694871eac5338a431606087c35b8b0aa4630fac1ec841ca40f43c40e090b69f33280c3d589f2929302d44a482029ecf3d9c1ba494987d620fc305841d24f120fe1f583f506221944004830d003605a418982fb053225240d1820b08463e6441f90c78dc627027ccc009003605a45278a71164627f4512813f035a3f9a41fc83f14062c9c318905e92930fd4136827502ee05ec338922924b227044a44b0f96a21e645874f8b88e614aa5a6c4430d592c2e09f87de951b04fc78a47df8db60a0c3ef49d38e261e04925871307e63e4c8638780926f05dc1024203816a080c11282930da2092c0ab8151009648841fa83eb0ca21d7c3899259126e2b0c9458a74926f0fac51f860b083a24da101c04b244202d41fa83f307d6012400e801b003200241018f990dc60a8436287050c16181c1cb841d240e24dc5468b0b149e29c456d8abb1646274c1c48f8b13fa0b3c09f909c951b0fac20e8b4d1f16274c546879b1631481e15086c50dc61c1430087130ebe2724216846f216b1e0c7c98f9d869e19c27c5c20d126e07625a6c00907d600741cb804b24420fd400d865102d21d7c7c587130f32282c5978ac714fa296c57382cf0c620e248964ac3969a2c2c5618b3e969b496c5a687ab15193e6605a8f9d1f322c3c92d879905323e445a84f99816a49645a687ab1f322a327cec0b516162cfc3d7925915323e6614c8f91868a0dc27c5c3eb07ea19445338a4316162c0c4f9813f059e18c48514b4d8f5a1ebc58542038d9e080c27f87610ec61a6c3898b4d24b225227b3c26d03412d3605a83f507d60a8424987050c0e1074328893703b20834583c9d324fa2a324e9d25f24622d1a49bc19b2469080e367804b244202d41fa83eb0092007400d8203126e1c4c3b0875f088627244c28b3f24b60a641a2836f041a013450149c98dca0a8438286010c0e157c32886ad04ce09a43c08671040e07f249bc0b507e600640048937240e1b8c1508493092e11f438280930a5218045a689d324de2a3249bc0b507e600740088299139225243718493092e11f438283b50a5218045a689d314ce290c4bb8937160e0b4403a8f98969b004400e83b514fa296c4c68b01158e253459d82d100ea0e8c7cc49d38f32250457a8a4f130229c403a850f05a23e724e4c0190012024c24b8949a4ee2c3a101c019001242d4101809308fe4992101c2030e264962101c6cf216a012c910875f24b202d414c83f507d6007400886e5068a1e0c3c0836f04160834338865102f617f4940920d092a3e2c101883f8f5625dc02689f2840728944a08a71130227f40d6807505a23e4205ac0b5169a272205ac949016a27243ca87ab04063d9c41f829b13a62d1c1a28371058a0c4418689fd13ae3e2a7c6c6db0d6a47143798b431119252605a89c90f5e1e543d582031ece20fc54c89d3168e252424492429393080c7b3883f016a27247c692990536490c1a2848906e22ac41628311061a17cc4f989d714853e3605a8f671f194a5e05291c4a4cf296c03d8ae6a4cb490c92cd2972531080e7b38203016948b61a592a49fa308740258835110a08d421d82c5099a041a41ec21d0d6e1bcc15782348fc71f8c41e4f9b843a08d27b3c83f09363d9c93c4f938dca1c4c3bf4f6787d6108251dc8ff110926f6284806f1f2520fe41f80b5137a25343c98940942301ec95649bd907e02d401f89bc93b713ec4ed49df844a0c3414886d10499276e0259258937b277c3c989d2936f2b1c3c98aba929317bc2f98aba8213012c03b89490212259a4a4c07700f24ac248fc04b0032002404a80990632041a48dc0190012025448f483fa4ce02d400c80090dca2524389883f0a7613ec2799215012a246c48fc967150a245c495491b8032002404a87ad1282260456d891780ee4ab241fc0b51292012c508883f123626f41a28917253a0dc4083829112a6276c4db4917923600640048313061a254c4db809313b520fe05a9267129220fc2918a1124ca17bc48b92af1266247c94e4933809604149138966923f012c48f8a3306320c0418b824112ce297c4f480c31f7207047db491f858a0064004822d13ae024c18d89e8922f00fc38983450096247c94e8371020e1d8414889170d9e24947cd807b1265247e00d801900120b14189830d0622024c48b8925123e05847b3495f94764aac4af4a1186a61eb49168a10907f1c4c37292150f061dfc194834b06a20d3c32c92af142220fc49587ad128128464de87ad13a520fe04f828f0db620fc36687610eba191c1088a110f5a29c4512821f02de4822508c2c514be284454c89e90bde3f444eb92b192ce0c64519483f8db64ac43d685ef14be2844548821f02de20fa958c6db14e22894591821f02de17a441fc6b3107d4abe4ca87ad13494ab60248ee4907f096c379883f1687242c4744aa195421e8c3cf8a9895432d0c3d68aa0a47f48fc05c481b91ba206a955c0771f354aa60258049254f148c08f52a580964a8e113871f0585276e03a8f9a929302d44a4803f13b61e7c4e9494992921e7c4a052a190b623b647788ec969b2d3405a50c786a211bc2954fd1809606b486380ef1fa1080e101879f0f562c4a7c5ca430f56293a7b3c13913ae17bc7b380751281) (q (ReplayFast.packedGroup 6 0x1f9430089a90686047c08e80a91d2d1f9600e83eb00120e744ed83f5009200643378575107e02544ef888d145a253452d8ae7165e2cec32f80790fca20f2446c9db0032002441f809513be0044442883d077a0edc3068483111a109c5238b1f15aa24ec03c9254911b00640048095003a0fac1ce893512e62b3491e80771f512216330865d144120fe24e849b0c1920f64ed804b00920064004809513be20f424c89a91d2e047a41ec0190012025451b8aa9125e01e47c24427803a004423283bb07d600241ce89db00320ef4306849d012a277c41e83a30cba109a41eca2114962b6449e866100f21f961c48fa88aeb082c1004427809645147ef8fab071203a44b741098aea080c05a83f507d6007400880090fca04244ca91c3154a1e4c54e860b0c02123c241860715020ed41cb8a950cde2a145448a91074619741c4914482131f942ba8203016a0fd41f983eb0092007400d8019002200240868109153a182c300848f0906181c54083b5072e2a545428a89107e2a441d18aa50a620e2428a913e82131f942ba8203016a1e4c55286e50e26042423d8a890022007424683b51502124427986cf0eba1d841fa83eb003200244998447084e2c1c32883170125109e2fe86470b1615ec54a89e90d5a0e8c4e441098e261b942e583f507e60fac00e8019150a0424544842d014a109c286853b1f1a0a0c51986d10ec21d7418b8651044a15ec3564427950a04245448429003a00641f9842d0d6a1b6c2e5804b151a22cc2fe86030da22a445408a3307120a0c37988eb0fba221421b843d099a01bc03d810512cd042635a87130dca1b6c2e58481090a147c540892b0f063e4c546828f04de16d42fe86f308f22a44475842707121f744428437087a133403781088fcb15d410180b507d6007400c8009122e2a7436d8793154a1b9438991c3132a20f434a86af0d9e1b443668a8514660e7454882830bc21bcc47487e5111a246c3c18a8d04da17141cf895f151212042428a81125602641c480791f49257e052842908d9246e286851f252e2a2241ed1c3132a48b452f87130dca245c54e891b04be0a7c3c1853b107a24cc2f6891f091a2a0248dd22d14be1c4c3728917153a0fd41f5804b003a002448d8a810bda20f43c18a8d04ce09b47498399166a2a4427d84f312ce2a1406183891fb920f636d804b0a761d84162895f12ce041418c806f14660a0c41e495f80962c3a48dc48d0936246c29d891f1265246e246801d00320fcc240842d09361c4c37283f507d61e0c546826704da1ab42aa8b3509f6246a48bc6e3138115d610180b507e6007400c87ad0aea1b94389922d12be270453a832b1562123424d848115be251457c842d050e028437084291d2e1e0c546826d122e1a5436885c514a60e7c163926908d93a5e025853b123e493a48bc6e51382251456f871307ea0fac00c80090f062a3412f826704da1ab42aa8b3509f6261404a8916966b1c4c3b08e970eb92ac6372895f13822ac40bd8b349d2f19440eb925d03453a4e00e80110aaa4a04356847107692cd65588abf245a29d438986e5003a00640088009255226a459a920d076a1e0c7c9847b090a11c413385bb15be251435686d114a6026403c92ac966b012c2e292810d2a2c9c2f18b07130a2c3e0618fc8960f0fd41f5804b09f6041c3ae8ac386361942558ca8d0a3e274a4e0c2a11381274e00883b7157e2cd457c85d7074641424afc7130dca0fcc025801d003200444af86cd0c0e17f43048abf166a0edc546853b0a3e1d7457c86470b1615ec1d18a0313921ab42168447249d272674981c11d2d257e389804b13a61264246849b0c062b7c4a28a8d0a76272448f81050da242ac4af4a8d8e261b941fa90b493a70fd41f983eb0092007400d8019107e180455f922d14ea0cac10f8b2707d6002400e839913a61abc36786d115be294c1c482c7151a1d648144a8d84fa2b7c946827d009646b411a8a0300f6261418d810693a72c9c38983f507d6274c24884f308f625143b0875d15f20a1c05082c50ca20c5c18d8a53130a1b04521c07513e73ed47cd49d3964e012456f83891dfd27261fa83eb0032002429d87610eba194418b831b013648ca459c7130dca1e0c7c982670b621ab241fc7130dca157c30686c5091e120c21689c90d5a1d74133853b0f0515d63cd87ad040602d41fa83eb003a00440048b510dc60a8436287050c16180424e848f090625242e58399158e0edc3378b3b129a2b9c5808b2f0dbe154435f8429074602841c4846d228a223433d87e5116615d2101c83f160e004405a883f15860a8437186c50e0a182c30083b7003a0fd400d89490abe0fac00483992462080c0248713245a274c338834f02ee07f40cd82070ca21d745218319151a2ac458589f30f6227a2558ca810f622ac2585d0dd240e0f0485881c321d52a360248a4f16462a344fe4a4387e60fac18e850308a6093a41fc203016a0a64189883f0d9a25245218b3f13022c2c92c4a43816a0a6441f86cd1292080c1898a43161649645874b0b8d9a0c3418983f50092007400c801100121b9438983450f0648a4533867102f617f42aa9281241a11cc1e492430b36024c3ad922694cf05dc10581fc948725dc3d5898492931b8c3038704907f080c1898311107e27f40268980907f02d4101883f2462) (ReplayFast.packedGroup 6 0x101c1cb4ab18092131408b8ab09d2740bc0778fbc8fd723e43f54cbb87060fda652c37f00560e625a8d1290e5644ba510c04b14412d1e11391be913f2a3c5538795153d21a644f88d510d12ac655880de968703b407c8fe296771c743c14b3587b2109254eccbb194a1e5465e481f953a207a587c77503f619ca583ca710a0d0afe1138349057d2be607c80ed1f8919de35186290b8a19da57ac227057d2b9e29e840908452b7e2298500857b089c15e4adb8e5a1cc483648bf91de22fa55dc00715752b6637f82789533150454c48e191c21a3a566c0a9069a047255fc01502c92aee00a81609563004c0294aa5881a0dfc280845b08922a52550c7cd0f8e0a741b647f591ce1fd2456c8ed11592a7647b8862912323bc4484a998dfa1f1a54ac3f7151b18a431386ac80af012402b4a8982ce2a1611f8278950300841fb4a7d8ee619ca53ac6c50ec929c638c82bc94cf0fdc52fc3850d59296e14d836c94a714d42724a4f847e0262525d1fd118d28de21784e69467150c21147f390aa1fca516c44f0a05226e47c889a944b012c03292229443019426280de94231ba4372853094170f9c501c6e90dca14a24fec2690d56170a4f9c3e90b6a19c2462c8c50719201646a88048e831d043a686ac841f074410749e987ca0fac4f2c22b045200924edd1cf0c75233645588cd0c75274e22984a4939300a4206845d072d27060b891a4936f101402791cf0c7126a645588cc934b00ac1cd499587e214aa4c6c6e5069649823c1c6e50f05259e18287190ebd258e38486dd0f1a19843b6494d844a021c14a824c928b012c15dc22705752506550928e927b03bc80e488191020f8a15dc349057524d61a2836e926701243f2492f925e258c16b8956925f0b6417689e4925707f40c1866e924b012477d490996862422464c8f91191247e0258049068602cc08e412387e6012c024852d0a5211d4091491b87e648141a28528856b087c06182b4911b087c15a488590ae2196485890890931b8c1508704907f23e443248378192200c3f448358fe6215443647e180923cda3eec8ef106d182603c8f9a8aeb242c424442782a20762125c0ef1ed508d602583012441080e0bd85c48213080c05a804b021208d454c824b091e1b3c24884f308f62cfc4a08af5051e1e5c0508b470e261d8416284270632293c35b810500de27ca213d1c3134a48b453884f3091a2aec4c080c3244e1b3c27987130eba1d84372847b0022007424683b509220fd41f5804b0032002422384570126089418b86ad0ca215ec928424b8406092c2a292788497012c12581050496042405a8203046a2a640378adb0096041c48f82c50632127424d8485149e2cfc55d8af504fa1b0c7cd86db0f2e10a47e8883b168e1f743f091c3111e23ac44489a512be1bcc1df843c8497042405a8203046a2a641fa83f307d6012c00e8019002200244c09227012a026c24e849b090a08943688b3f072e0ed455d842d0f2e2d1c3728713245a470c3b0875d0d5a29c44d283170ca215ec0619250846b012c4ed8981046a109c9108a710aea1d8c14c83f507d600640048371244e099c04d86d1049515d614c804b009214ec1b88373023e0d0410689a5144a27f406181ad1f71109e4ed8981062201344fe423593b6260400c8009092213cc304849109e61b3c4ed898107ea0fac00c80090ec21d8c353824b0ae9042610180b507ea0fac024801d00320044004810913b608d424786cf092213cc246847b076a109c41a87610ec61a9c1258093107d1f961a08a6684970a643f2824b02a2194241fc9db107e13cc913483593b620fc00c80090c130c342bac093244d109e3728713068a1d843ae8a6724520c4432886710bfa05ec94042358212080c02482350dca1c4c90a853f1e0508d605a81090532080c4ed83f507d6012c00e80190022002411a8917084e0894368830d13be1f94910824b012a054424d84850ca20ed41b983710ebe082c0c9827106861a8c2e28fd30f26274a213c9db107e0064004809b084e1e4c93392ac884f2b7c5088a52846b080c08489db016a0fd41f5801d0032004400485cb084e181c2fe86090cde0e5c1db87e5013620d444685751ed21e4c11a45758096488402480b50aea080c4ed853b06e6047c1068fd30f262212446c9db107e0c4491385450eb6223491a483f930a1e4c4c64835816a042414c820307e60fac242883f062220d421080bf111a02a43ad88b38a62153241ac299106a0dd2446c19b111a2afc5858a02911b1e4c4db8b0b141520fe14c883d86e220d613780be8fcb1b3414c8225061a055c12544278b9602d408482990406276c1f5801d003200241ce84270f2626345738b2f046a126c4db83890fca026c11286d1061a092c0cd83728fcb277c9338f76846b2b9c35a898d0db6012c00c8009012a25344ef828f00ee296c379821d11d61f7441a8235058a0b449108a7c884f276c1fa8049003200243f2883d0cde20fc2ba809513be221430584831166223456a8ae71552109c56648b387ea19bc4ed897b12d626342138972911b4ab403b807b1249221600c8009012a01245a88adf130a251444280771ddd20f600e83eb00120e744ed8049003218043018adf164e261455f8389107a02544a280771dd120f65a8810d07e6121457c85310a2a41023f2c04b0092)))) (q (q (ReplayFast.packedGroup 6 0xd2407153318992131c9975313822e1314029805707ee004c0f9931301c94cbe2c085930d594cb6227932b87920e5a473d1fd11cd4ca629d8500a64f1fcc0274a678972104429d85030a0e1144221874325ae299a992c4b72647106442151ff80a647fc9015321852a093296cd2d9009d4c7e1a382bca63b112c96b531b8232046c13c51ff869a47fa98cc4ad07ed4c5e07e806501c54c5607193138e420af2988c397073215f4945530f84f24c363818614a617053c012530984be0482983c5470a01293e05e8a4ea60b187c0da5303806600d413c52e3881e4b8a8d2c41723493f4e08a8fd2a6030194583850925ff038c08a8860a5fb10a4235843b1476223a97dc34b0e3e0af297cc02925ef103c22b8396a5eb00540b352f3817a02ec13c52f1804e491a977c38123cd4bb6217809aa5d700ec13c52e988de10b2973c6190cbe18e222fc4110eaa117c28452e5a5861ab2971c59723a14b860bb81fea5bf16d430852dd8b720ee21d3c4170b520e9a96dc64704314b6641a838ca5af189496ac6230d594b4e3688654a5a33f44356862507ed4b3e30f8876a59b179c5d452cb90ee229a964c37f081e0fda93cc41724f14b1e9008670a58b11c4216512f881e44ba961c06708594b0600f8164a25f165c652409da25e093204bc09d0016025a95dc4110b2a160c95d4393881e16042c983931fa2142431f83f6a57f131c3564577917a21fc2bb52bd8822193465dc7550e863f4465d86aca5773f4428385030e862d3295cc34710c1474631091d0a5630fec95852b78e921ab295ac74f0c994ace2b6838ca56310d41c552af8056165c1ce52ad8fa21f3c955c7130f0d4aa61a5871f0f0d4a962aa85c2a53b00cc13c529988ae0e72937c40f24dd4a5e0cc8218a51f1894311928b888a115435652798ada0efc93c528190de218a93ec56d078a0e3293cc38d0b52218c43783aaa4ef162c328526f8b2e1942934c6cf0ec1499e20785890ca1292e2b8812b0c7a292c0da52658e460afa930c0af0162009292fc12b0369496e35485a2a4b316d41d9525788e60eca92ac7db110149461e0838aa49f06d44148880a4970f441db52438f0e1f2291ec7e9009d48d60988024a467214448a523181ea013a914c0290739488e2db86708b3316142cc86aca3f710d41c751c58bf246ce2aa859ca34f017c06651a58b520eaa333c66711ae21d2583c06501bd29c6206802908ba0e724e0c1f72405257e8d58216906f12dc41b490b83ee015a47fc03700b123f62da83b691f300dc02948f783360862477c227160d239e1ff91fa918b0dec46246778d3619da3efc6b70fbd16be2eb85ae91cb152c21148e38dc2257a470c6df138123760749256916f1b7c8d245ad8dbe16b21c5c37b07150e3e1bd838e871b0dec1c644698dc211a2235c6e108d51dbe37091c48de31b6c37846f58db61bd2377c6db0ddd1bce36d86f288db1b8423646dd8dba1dba3b6c6dd0ed90e9e1be83a687570df41d548b18b9e46ca119c21d046508de10e823687530df41d448878656469a430c22714e121464308850903b218440e487b91de21ea420c8ef1081215647788868fb721543ed482990aa20a2409c8551025201e42a880690ef23e443b400591f20012406c8f9101922564588894911322c444448b591ba22da455c8ff11c1229647f88fc90ff23fc45a484b91fe212a415c90b10552026485880890a722ac42947d791ce1f5a439c8e710e5210e47b88428fa723dc3e9487d91ee2292347c8e50d1d21ee471868e87c721f41f1487990f60f8a43bc87907c5211643f83e2908721dc1f1425b908a096a420c84304b51f56420825a800b1f5400247db8fb600123ebc7d700091f4e3e98004a42b012c024811e92c70cec4b142038dce080a903c6e5245125261508948934b0dfc4d24aad8bf22ab2900c6e7250147e63729214a36f012c91151b18dce48020d5c6e70355038602580e081bb012c06e40e38096038a072c04b01c946b61e291f887770e041dd43b387020eca02cc04900b146a61c091a88eff1b943bf42c3844e0b0a160c22705811e1e37287868f031b943c040df8096037a216c38308591c163718704872f0dfc1cb47858dca1e12036c22b00d90936112824c8b8b1b9c2e249fd8dce46da2e4c6e70b91170637385c093931b048d648d58dce46c22e1c6e70b85171e37385c687730e041dc43b587020ed22afc3850abd0e561bf8394873b0dfc1ce439b86fe0e6a1ccc37f073104d6114813480a7012402944798dd211e2469c37f240d1a8635089fc91530dfc4e441098f12042205ac789016919a6334851b11a62354454483781d2017c41b804ea44f16cc35652078056103422d859907393f4625e8fd0a40b0e041e489c8945b103451651ff83de09e246bc8ab11ad47662be858d0d5946fe206837f089e0e728a2c76b0cd144fe0fb8670a25f009c0b250eba41618e23f3c8550fcd4376366875ea16b10242a48422a1571cc427241f987b212a20b5c25b0d1e4764420416382d600340b14055809200d40fc80549fc71b343b24fdf85220a6c0494fd3822609e27e8c4bb0d593ed614d829101313eae0768fc2908f096c430884694eb1f3453a87ce9f531bf42554f99803e02627b4c29906d93cde255861523fe1832777c6150c2615542e44ee98c1e121c3084e9786fe) (q (ReplayFast.packedGroup 6 0x642a3fc297049951f614b86cb248d51ee0e98652a8f30fd41f5829302a2078492386d50da21932a3bd21f0582097c3499246a8eb079410b54738dae023c9314b1385ea2bf2568d4691626137456854718ea2194a92ac347243d06c60258102835f06bc0d89254a8df1d6c329546d839251ae202804ea8d351a426b84d915c551a64b784d5131126762878513133924d614e87bb1269519e1e68424a8cb0c3c1b954638eb21ab2a30c0370049067611c819d02c1517e08a8065262923be47780e2a7a70e049e953c9805e4f22a2ec10d00ad516e14a8248a8b30fbc012545783ee4ea2a2ac1cb009d514e365894ca25b43940e2912c957f001c55f5451802a167c1db544f882e0eaa333c4170cce0eaaa26c5550b81512e0e090e4a8931a8c3c05447904e06e2a22c2ab01e20332a21c293049151061208160a87f00dc47e543d81f62882a0cc61f283150ee2ca85830d5919a60299203021a0794334537787ce4ddaa1cc283046d50de398861913b5211e10f8335108d2a0602584c905722a02652c407194950d63108411271a2cec1fb41c78c36071c15583e3108a201441380cd00064f02a19c53f083d50c61ff838aa8070f5c2279402a85f10249df542d8a8a50821d5c031075550ae2c085931fa21402a14c53d083d509e2a58424a84b162c327542380d610b2a10c3cd083d48361c083c924194d763a8864ea52f0d9c94b444188224d7221cc4410d1610e28ebc28123ad507e052876ea83b0a0c37852dd80764b72975c03925d54bc604b80650d960a5c9788094a8370d4407254198ed61992a09c3cd28253e660138f9902d1505e0c89415a5221bcaa09c47309415046214843aa81f0d14a04540d868604841318370a81700dc1da540985360dc2540ca8101c54bd600392f4907b0a6c41e5407855e08daa02c0270132007c0b35403881a0e52a00c75b0eb2166a9ffc6b50de14f8e27986cf0eb93c662918f1786a21e12789d3e31e263c5c2b48f18a7c74f8c2b685711ec14f8e7a3856b1e8944de2cc908f80560e72662c1cf198932669f18c990baa3252679c1d3272533be6798cef0bc233d2842d08521fa073c86a50858392071489b4ccd838a48e48654cc9839a07248424cc5838a072c8474cc39986339466482c719b5330e6618ccd05a63312661c2cd05be330a91cc1c924714ff628892fca7f702947c653f7811a4fda053c0ab014e00929fcc6e90dc612929fbc6d7049d4fd638493a70e6a229448653f388a23f429f8c7e30d1d4f5e287876ea2770f141e1913a97bb2f745f282d3185d4f569eb93d4a7df18bc5e053438d6e4d0a9f6c6bd05d63e6c39d93eb8fc6241a9f4c8ed11b14f9e2ee8c3ca7cb15d447d53e38bde17646e553e18bae17b42f88cb2a7bf1b9c372866ea7bb00e41db53db804e024a631cd6b180a030c63153d98bf64802031c027012e02541128062a7af4f5c9ec85f10bc632b29ecd3d7196a17ac70053d78bda17cc2f38caaa7ab4f549eb8dc10bd2373a9ebc5e50bde370a9eacc971932178464943ad88f20eb425553d3806e4832064c0ef09660322285c83f2561141628283e70a154f4638c82bea627045c989801700a54f3e071937901bd4f3641381b6a7970a7c0d349db880a276c02753c983ca480a9e3c86909cd4f161c5886909c14f0e11d8092a783186c0dc43a980620ea29dfc545083d195e35986ec8c9f193c1f48656a77b1c4c28f91f8834705dc30381a28ff3028414080b90ff21fec915927f08d61a2c7cd53bb898a03824f2c02513ca05f413c481990320d729dcc7150e2e0fda97bc02907924bda9dbc33b0ed94ed61bf840d07ed4ece38987b50eb94ec635b86f2a75f1c444464af5867e2bd29d6c6bb09ba1cd29d5c30b06e14ea601b9202a74f1c243b653a58d760a1c16f8608a74741dc83d872b20cd4a5635a80b9252a1bc29d0c79106620d629cfc32f06b14e7618c894ca6df1ad43cb936ea7371b444a65399813e475a15fc0d1057d4e5e9cb8c99192a173c6495397a72e17a42ee8dbea72f372c2e98dc2a72b1e8c144936fa6de1bc29c9c6210ca54e463898782a71f102c20e4a53895e294a9c6c4b907ed4d6e015935aa6bf0df49af538b8ee619d29c4d1a5270f17dc3ec8874a70b0d443c35383885a4b529aec54726b94e0630b87270ca54dfe21692d6932b265429483510f014df6310864ca6f7206c41c5333a6662c1a9bcc34910c14dde1f88650a6eb0fc42815373806648429b8c6ef26df4a841ab536d8886114496b536b897e038a26fc3e323de137a9b4c6e30c1d4b5632b86510e2a4b529b3c19b26cb074c10c5363838204ac02787d70fd94d86312862308b6112435648139026233a9afd1a50c3221ca9aec74f0a014d6e2cb91be828704ac0a15359898a049298ad31507ed4d5e31086729443045c51053478daa4d1a031c06304f14d16393865490531c6457a48078c36220440388292689478e8f18142a59f105c9675355a3fe046608c8052a6a715543565345a68a03229a8c4c309824cba9a7c01300a54d362b8838ea697186c421487390e621e29a4c47707694d1e0ad9246a657115c99541b58c3606d29a2c00303694d0e14186eea683207c1c6533f88e64cdc2e183baa67b0ff41c5533b8a0e140c36787150d594ce61e888fca66f0e041e8920ca66b1c7c1a58780a667) (ReplayFast.packedGroup 6 0x424595922114d60cac05a8789298e1d2c2a38b0305822cbc3d98b2716460a2437886f50d6e1ad42f78a4715aa273414986dd88a60932160c0b50f121a2c2868513242a2682091c109165602d402487c30f6e2c0c59782c1123e048c4d085131e750b0605a810916560da41888751061a52ea12ac0b50f120cac1ad420180960424595922114d602d43c4832b06ae09541448287164e080449d42b182122cac05a87890f861edc48f8b03165e268419b9484821302d43c4810905622a443dd87bd164e2c0c59186b10dba0b0448088ed10aa1bc4376941d04f60a3c14685cb0baa17b4523893b139a2c7c55a817b092a12249098ad515de0da44de84d528211b763938109016a0ac454887bd245a29ac16282d305b2291ca45897a8583042405a82b115221eec59386b116461ef4581922d14d61c343c4804b0e6a1ccc26684d90c6625ec4fb830f020d0ac61588b030e4e0fcc1f5800900220b0436e893b092e122c24f839d15aa14041da8ab5083a13548a483c122d51b761588b03021202d4160922d14d60cac166870d0f120a1c1ac8859114a472456a849300822ad2160c109245a29ac19582cd272a2c9a158c109245a29ac16680b50f121ee43f08255164e216c35888ed0de108061f5849f083a40b2084c1091522080450e82b1058a0b3416042b182121c9c05a87cd165e04245488331016a15043f092151342095442b8865293e1454577847b09062b549b78b2684ab02d42a0921513421f843c4939e84032cbc0848a9104021b7412a87e105624e823f0c289050e2c9c24e893a8dbb0b8c3f089f684ab02d408487270f962c0c5488b2f0e121e2436e8255050e24ec24b848b15aa2bbc8e493d7245623ea3f0c2c505be51e452346dd816a042439387cb16062cbc54883310e121e2436e8ad50ffa0d5c8dd87e08ffb2cbc0848a9106621c2405a878910ae216443288a5293e472428987e1858a0b344d0894514d51b765818b2f15220cc405a878908fa2bbc287835d110a1b72100c9cd0ffa25ec0848a91050a2cbc1988727016a1e2410082c50fc11ff60848a91050a2cbc19880b50f120b943f0c3570563215c4328963164508061f983eb0096041c081854715bd0426100810914390806393834112660fd41f5864d04020824a56420187ea0124495820082132cbc39383f507d6079419d8b230ce619343308963122220c40848925016a08341b489f715fa18cc53581ad2201042605a89cd02de24940f5836915fa29ac0d694b713ed02d61588109165602d43f08b2e816b249402482b1016a1ff43f28a1d245a29ac0848b2b07ea0fac10689f70caa2c8c31981ad1e451ff6158810916562a443d38b228fc31e3459142c1a4aa29aa158c7e1299e27dc02482b103a23cfca6789f70562074402594d102a227343fe8a6b292a2c4c90f82c1128a2cac548825f06521a4c4d082e5050a09344bd806f010e24ec04f923e8ffb3c9c15594d485633c9ca6789f70096012415882c50ffa2a44a5e8a471dea012ca3b47fda99e1ff44fb4ef594d60aac77a42b1a99e27dc1588a910ffb08344e687fd03aa52ca3fed4cf13ee52d417b8afc85630ac4195833129890ac6a6789f700923d8c52382b112f60c5479f42b1a9aa3d8c5238f27299e27dc1ad885b10b21ff44529039062e0bf45958a6b05624eb456a86d7272a2c9c14b849708fa093c49d8aef00de0a1ca5854d58096012477a4f63809601247b18ef4a9a7125c0494f6384fa0d5c42d87fd0fba3d8c0748f9b0d6e1b0c5938ad5092e11f449d8aef2963028405c4f6384fa0d5c42c88a510b61f7479394cf009225ec7b181891e7e27dc181831b14d62cac15886bd04661ccc7cd8735080a48c48e6d1cd02853d8e4bd827d06ae2164452885b0fba0d4c79394cf13ee01244e69475164652c459394d3205a0754181831b14d62cac7b182b10d7a10141198f9b0e6a04ac91891d50369534e1f584210932108aa68c01b0012291c0b394bd041a2a42a67d4cf1e4f012479354cf837a0fd41f58651299d525e35b9496a99f01240e48f62a97b0b1ca5e54b1850a17bc35b87ad26e152ae4fb94b12955533635885ef0ddd532e0b78190a9931af47cd54c78096041c4bd82cb1d255316535922d165d530e35b8232a9830a44a5fc6d1248d52f616f8a6b292a2caaa55c01b001227dc0b494aaa977006c00489f702d2420aa5cc087020526f61f983eb009601bc081824d12f61b4436b89bca96f273400d80092966059c1848b13296b29ac02580491df23bf41558ef0a967012c02481dd03c20bdc1b0830f14d625eca5989a101863bc2a59c04b00920474054803f127552b64fb94ad29630734a57c1c1201d2b360258049159952b64fb800900360594a55cff9295307247f354a78f5e529635b941ca94719843cd8711276d49560259254a9430d3c3c2549f8f22527638486dca93700fc4e654998d8a4972403c0ef100d525e950941ca92b012c1829220a927215c432876c819b47f440181b703660f8400180cca9232294475548fa39a05129cac6b12729247e0258049023e0fcc48f87c30f6e14a2a46c2730409522e1f983eb0096040c083808f0a011a2e38886dc88d71a2c235548980960c6427d8106a90f0a4c36a8157049d521638885130db9520e1e788fca9030d0c1b8523fa47e0d7240cc2851032))) (q (ReplayFast.packedGroup 6 0x6643eb4325844a089c1924e1b8456089c0714e19815e02a49ed42239fe603bc7db422180a6044c8ff40b18162387a10dc815036720ac0f640b1816206f4111821f04420ffc1bd8e4d0366086c02741b38fe21fa441387d3279206ca10dce59288239a47388411009202c40de821b044208741ff92b901e638a47298e191c76074c8e984bf1c8e0ef470d91e5070a0fbc2b092bc9cb3510472c4e71a88202c40de8223043e08841ff837b1ce23a1402787f10fd2209c3e9802f240607940d98e4ca88302c40ea8e52a53b045c0294e8b914a20b2058c0b11ca53a1607c8e589cf7019407d80270482026a70ec4c9257d386e0248a2501fa517a058c0b11c3d357e1e684209abb00d490147f7801e008c0b047d78472058a0ddc06501c902c610d94ab0fee06ec10982150532088c10d822106f6015c9018343016200bc01a82790fae386c74241bb843652ac70e83ff03ca35740dd4cd78daa491a0ddc1f303ca1fdc10d94ab1c3a193c430821f07fe3a1473d8e4d1cb206ec0e28cd71cd219f42f091011d161efc66c47f7843652ac70e87f70426085414c83611c325104901819325391fde10d94ab1c3a0ffc0f287f71abb15840ddc21f04423a1473d8e4d0c3e06ec1e293409ab71a4c35185a08fef086ca558e1d0c9e1fdc10c830d02c651023fbc64f0ea21d6c10d94ab1c3a245c734840b23a619441de862311aa510410e8e851cf63a2c3fb867d0482356c6af85cf1ab951067428e7b1c9a510472354ab83ee188489f89c10ce6084c10a805701620d4414c91c0a937110c28453698dd202cc13c532d863e03441934e638dce4da270ece630426085402b8343043638648d580b12405386e4118e1b265a3872731c21b29360794111821f04420dec7348e4d1d0a474c30f81bb079e208c73180310fad527e08991aaa93707dc31093df138219cc109805701620d448d554858426085414c81a6a883088410e81c10ada5214a20514588324512a4ac3bf071952362d4867d0ed6382aa45c6cd0b4152261b38218a90b208c40781448fef39c43fb8e28a8ef02a48ff54378482058aa0cc1cf286d4c461eb93109497070c52547e18d861f8294ac41928310a3e1479294a7330a049cc494585062512093c6b9024d5116259944495a3039c56854138f3e53329f0c53f282533361628ccc99334f8464c4cc9839e33229d5c2912755068e15081a2a4ef074c93b47df843a1f7a2d7c1730b5d2cae2038b2aa8e70d0ca0442b18b9a0ac2345c3370d1550e635b9438a69b0ff49a653b185064ec29d7c337275d4ba626092e8a65700a49955231880648c2470c5d311c143ae1fe90eb071951be1859472a88f0c34a6053f7852a4fda9cec6d1273925263638948a883087c110942d8c3e06e2a0ec41128dd027604e8162a65b187c99653a1877e46929cdc7f10c3e511a9b7c3cf23a54cb610f8221038a06e2994c3c107194ae60768e58a55f1d6c90a529f895e1462916c1c1249d1fde07a92b10fee48b294cc7830ce5499605e93c2a47f1b542cd4f9d9f3a19ba91ac5550bfa2352919c027288148b6111821d086a01f2512c0fd1449488625c9328a42b12fc07f8508a3c71024a1651c9869a07fa8e3c8ed109945ae1ec91d2a203102c2114f638102009279fc47307a2496279dc03726712a164998a849e4f237c47d87349deb00dc99b4a5f8706297a54ac47b076913ae1bf844909d62a52749c03724192cbe1ea859119492cae1e38420964f0df4257841510852c8e338867506a218a458fc5230f052c4e1e1935e960715841ca4aef80524a6256fc58928052b5620792ae956b10349964a9181b64992535d1e30719291e07080e500ca042a50ec40707a610824fbc4af264527361e191a4937b186433c863893430c1495c497b866e1c4415992330ed92516a6182af268524ee03280dc92670e0401d923488eb11d4295492b8e1a1cd248fc6c11f35048e36082cf0245042635c8108916f012c442caf91d251ff6288941e8fc301ec26b94108f9b1b5c04693208363021c0d842b182e6197c45b42558d6617a4100c28d0ddd049e1748123827e08ca084c6350e1a0b5c39940b5809602d43c481091656048c162922114d6049c4fb82c9059e0b545488a4712f61f04100947327362c9c4878ad5127623b411ac28f27fd049e09182c502122cac05a8789024e2a443e08b23164e080448788ed040a2734a3c94a5148d081614685ef0de9080602581091656048c1629221056229aa093c1091656048c162804b244229ac1638a47059625ec9cd893b28f2526a091c109165602d43c4804902462a441008127165e48b43d98a6b164e2c8c12a828910b6215c47685750de21bd434386b70bde175452389cd163e0c5c0bd89f7238e28741a7929e824f02d40848b2b04021d440938a6b292a08d4a55412782462a4419880b502122cac10087510f12012c02482550e22215c2ba8865275e1a2c3b6850d0cb21f3450e82050fc226841a6948d024d1f860848b2b0a26030c581897b291252aa102c7cd143a1c4405a878902462a44198820104aa215c432876d0cb215d49d781091656012418d8b2312f619740618b1f1342060c1a682048f9b1c4405a878902462a44198825510ae21943e6876c858319643b6420182462a4416082008f9b198459142c190ae219442d88ed0096) (q (ReplayFast.packedGroup 6 0xffc1bd81e5200e55e42b0838d10d6218c436954d104e476c3f99059036e013c15380c5262e3f0aabcd00700a207bc0f2802720c239ac7378049286e55ec816905b019a48f47e190591fa6019407e823f22e24f6c4fe9578aa833c0cac48e6b1cde0ffc7f891ed10da1fcc02780e72a8241840fb89c100aa085c02b8013000e00cc1a1827906ce0a6c148902d01264c2aaa0c3ff150a412cac48ff123da218c437886b104e26a43169541289e4b9ca759006950b3c0c01b8a8513824182542c3ff2b121864ac58ff111f24ea40f281ef200e2a142b0838d29d2482c435886d20c61c9c41387f3036e013c15380e705b24c36816832383a20da41914a8587fe5624ac58ff10c3239ac737837b2af6416c5428f7b264a3f0c7e983d126192a161ff95892b163fc430c8e6b1cde0dec0139437205a033491e8fc3150a4162abdce6b1cde045c98d8fc30fae55eaac5d1ed10d64ea441381e51cb2401aac4c1c9200d4f360e88212950b2a1498b842f054e4f3499e5225806a4892ac3c0a9017d56161e09172aaeb0f14aba4807895e201a875c6190ad219e48754b5d974200fc5ae523d9c5203e491e481fa3da207c72c55238d461e0a8a2c4192a4645128c8c789232219fc8c755838332085a0e3c4b701da071a31dc72d0c751f5e0e887d6ab0305c4a0bc28d282d55fe39583ff06f6186433d863b13b6231c465884310ce134499e557d8ae2482aabdc0cd205955e6151860eaaef07240e6908aaaeb0f048bf5131878244c2ab9c67b2a71137e20c84deaae31cac31d533783364b7e2da933924b24b7c30984710b1e1c0c5468f9d25d5464633c867b232118de99b9257000e00e401d86e702c20674112827889bf1cac30c83ff06f614d425789f709be231c1c48636aadf1a943ae46378c3219ec31b556d8812141aab5c6190cf218daab4c6e50ce9559e0268c34aacb0f9c21055638cf61864ab05475a9d651d40a155618e5a03cc4ed52df87a24b7a31dc67b0c7553a633d94e8aabf03cc027543783a250daaaec6e30dca1f3a993c86d01ce4c9a9eec93304f1134e435886310da26a442187f30c7a134c02746ff8b6a1bfc9ee87752355556e70e80e4a83303e4a0c5559aaa21b3430a5557899e210aaaac1431e3d554e2c786d102c51bfe2da88fd0c264f7401d86ff04f21dd60fa87750ce9554630a86130aaa168a066c2ab01da033491e5475831251d2aa7c3e5084555361ff886d0fe6013c431837b0c32476c269920a969b11445a6554b8a02141c21780e71069552625f80ff0a0d551e83689f720e9551637e86149f53152c7d4477786c61ddc3e7530181fa12fc980554381fa535a763cf7d1d8d54261ff838d28621584a84532581d24c9491e5541a0be15c47f8553f87e210b4546553d81da40d2a4ac3ff0ad25252a9dc33f05f62182a9cc0f50e56276a527c027149d54de20a8e3aa9ef0794a7b461d8c3a463aa9acfd311fd45c61c28133004918761df9170896b187425a8842aa67060c2e35531897e0392a97c61b0c7954b636685a2aa570a4413c51c9806e0edc9d4818323914f369e6886a88b311641238098aa5319b430740eba56221a4259843501d61382a93c23f012d549637486e50a5d548e25b887711a154863818278a40f1edc903551f8f9a09343688504aa3b0d041b7551b83da20c441c520b87fa0e34905863caa33024c7bd55178c3227da8edc619082e210a219c619082e21da218c4330862476aa8ac5470a0d54461a28784888f111ca8855138b7e0eeaa88c06725d1543e37e860eaa1b211c44b550b862e025aa84c42f280953162298547298a140aa83c03708e60eea31dc6190c7554163bc8724aa07026c00f81688aef15442bb85acaa0308fca0248e1915622f447054ff91be23a2a7ec31502cd53ee2b88a6aa9f315c42b48ff69497186c52554f7825206d2a7ac2250452059aa79c15105260c5412454f186662232a77c0fb01c553b60548278a99f02bca6754eb8c36070c92f42af855e5292a74c61921d5539e1559032a9cb0d1c0ff54e3803e0582542c04901fa2894032809b0226045454254e1822e4d3c07254df8c36050c409863ca9bb0f048b754db8ee6150429654d980ca03ec04a406980d20392a6bc4bf0a1148962db9224a9ab212c3ea41bb898a06ea99dd33b07ed472647c91c9275153460f293a8a99f0d2406c8120a99b0f141e0916ca98f4fcc28187591fa153169f9874b1fa14fce28393f30a094c5e25f9316a61703cc7bd50bd83e6015c1a1821491bb237485e80f51f89057e0af930aa987058ca60c9df04314b0600592c0a97b402c80893251f7152ee07c9058a96f07140e5908aa96b042c0dd8106a9630ffc07794b1296747c4027411980660462a58c4b301de1392a56c05900260392a55c3e707e2194aa2fc03523fd4e6e0f980569efb1b9c374803707753dd67be80f901ea3dd27bed02f01e63df286cd03701f241aa41ac04f106a0e2a852c3ff01da0aac9cd804ea123436485281c5212143660e581c121b151060ea93c98eb6193a991d2b1106a48c2982c5230a4e129297fc56d025629aa968d06701ea3e0295cc6e707753a160ea941c9ce33fcc804906b1cb304ac9824e5388224b42726c4110c9a0fc428043a9882e0ea2723c06525fe2c1a71dc4b7108538a6257861f2645387e01893a08faf) (ReplayFast.packedGroup 6 0x12d42b78e19150a38b47388561071a53a42698b8920d939c6062846703e607bc0f292df0c3219641bd83ff096a15bc70c819b009218b473183d9284e184430a85a713fa1c0c37c86ab0d4609e43ae803300a608840579171004e39c446e81050cce30243178c0093d3066c01394f51cc60ffc4f4827900ca08fc8b889fd0c1e0a8ca84932727b527a61ff8027286e27a4442810704f2013c11f87ed02ce219c00f92ed26794b7e51280c49c5b105c20c904e9513009ca7a801500662a2270cc19b07fe3df41e788f927521524a0584252aca07bc0f98409016614840908e191c5a013c3f68867071a158424186149c5b039c7ba8e1b03a24a5c7e94e19879e502c47c80b3084a148423d93a903e6048401b8f7d070201240138065149e27922b7c37b07fe031423384b50ade38642b891ed10d621b440888270fe61f9c02780e71fd6015c9018013000e00d4512802f25be06240cf8147008e08b405b8075012638b47158fd311b94b7e90180330026015c109821721b30d0c07383d9284e1084212956507d214fc09080e3131a0bdc33990d8a53f084c10b8343024212fc1fb80e30e420bdc15e4feb83ca07dca7590109c330ffc7248e4b1ff607dc02a89c100ae00cc5128ff31c3221b43f9804f044603e408a8fd31fd646ac8a2c367042d38667258e4907fe0e342b083d908420fa43398351197b46ac987456f86f60ffc23384b50c3215bc65e8e190ae247b4a74886b10c621b440888270fe6289402788dd01ce3dd4558954706d251d4738954d201139c67bc9323209938667b78a2526463fca65ec4670ade186432c837b07fe12d465e857123da21ac431886d1352209c43787f3009e289470c954d289e4b9c7384e1981ce41344fb80ef209e28847e04cbd9fde105c5128ff32afe3ff45c4c3d9284d15be30c837b07fe12d41e788f927521524a058425021a079420484650a4214cc2b791ed103e218c80489f7201515be7f98ff5095e1064965929e896b06f40e681c9039e42f47f3819b042608640f281f703de39448008e4f20224a5c1b4861904f2404c01981190cf6088480591451f71119e25a8ee508ce4c8c5128f048a930f3c21044b587fe119c25a8f010ade3bdc0cd8549009e1fa477c861b144a3c145938f07150b0f6429f8424944b10249294549950a21ac41385491e1a3be430d8b891df23bf407c80ed1e0a3bc45129317054e0d2497d82bd036e1c840f286728a932a1443588271352218c1ff837b23b612b477c8549171307449e694f7246515261ff8efd01f203b431d8f051de23c3c2048a25262e15249bc954a950b0ffc1c6933d0ac210bca1b8efd01f203b47828ef10812163e512931726f2550a2b7c4b51e02119c03783ff0ae247b4435886d1022209c3f9804f0ade3be430d812b29d6050c9058145278205bc0c682eb0d7a3e6c199951a8adf0ffc8f6886d0fe6013c07388630ae20dec30c94e923b655349058f0f095a3c1439385492ad912d62338e211c460ffc1e784212aca0fac2048f05096a3bdc0cd856f009e1fc43f689a910ce0e342b09437284e4b7c77e8f0f0c763c322b7c4b51dee009c7108e2301ce03e40778efd1de207449e6824100ca037c94b834d1c324f7225ac3ff23da21ac43688270fe6013c07c80ef1dfa3bc403294ef1df205ae153816a88cf072477c442b82ce04be112952a818b0ffc1bd80c50ad246b4435886310da20443f987e71cd639bc781958921d6013c83081f7138201549d480570026001c017904b08563fc4803861b025e06647e9931b1f8654dc82d442b81ce063c0a38047045a01d405b9518818b031482e432786d20c9a0b5c12b278103161ff80c50312066c7f881cd29f604b60959006818b3c0cac49541018a07dc912812f0ac204b402b412fa00e186c0fb8e6b1cde482c4e08213042e00cc0e89211205a1cb4831412d83ee48947358e6f1382085c003801500660d0ca958166818b55047818a85209656247358e6f07fe0dec8308619025a04bc7bd932320b205ac2b0858f0afe0e347e8886b10c621b44d4882710de476c3f9944f009e03149738cbc818b039c15380c501c23f0a0b5d589025e3dec1ff816b03a22afc029412f80ae18b41ff81e5200e04bc0e89233286e04a42b09341036904be80381e500920ffc1c3837b205a03347e18a250826416491e931320b504b6542904b1e065624aa0906107fe2e247bd812d025e15841c6886d0fe6084c02781d101e640b2097d58907fe04bc0b5d02d01e6013c3f4886f289e169cab1950f20c504be0e88abf240504b630c83ff03ca401c0968561071a53a4905886b10da418c39388270fe606dc02782a701ce03cc986412da00e07bc0f284170c3239ac7378e6d1cd20ffc1bd957b20b64c947e18fd304f61f5c81680f3009e1fc43f487ed104e21bc8ed84b510ce06dc0da83a908560e34154812f025a119c2b7816a97132a148258f032b125504830861907fe55e45c48561071a482c435886310da26a4413886f0fe64f34a27804f205a4b9c16c8cbd836e401a5c4d541150a412c7819589082e39ac73783ff06f650dc803902d2b16416c0e3923d1f86416425f811300ca03f472380e325f62e2483182171aba48425c4c72d0ed632f46ec803f1712114cac6c49b0a09562e0139203002a00d40b3823f263555e683086192096))))) (q (q (q (ReplayFast.packedGroup 6 0x85aab8c4012ae155368d692811c3d513e1e08046a70f16a433c83c3031e15ac9c3944ea71300c420490b5285e494caa683bd208616a40c7856b271155b61468190aac70704879522d8c3e04ac916462b8aae18ac349859ca10f07340e49086aa9b19e433d9162aa97278c09e89f8aa931a943af542d825650b2a44c1d52911523e0798231291e013aaa3c1c3028545be8c683bf22dd46662b69198aa871a742d050d5870a0f941f7865329161942850c867071d4236329864f0c4616827ecc0e91fb113461ff837b0fd620fc43b84d1009d3db686a908d038a428252bca5701da03e47b64e819d023a0c13c51f783aa04048fb554199ae52fc327446783aa119aa9ec8d70cc954de3ad9548a8c70c1407151d5a3aa39623a3c74728c554ae07280df05f20c0c10c551ba00e416482d8e2920c149ee34d927a999307841094cc599923312a8cc6fd281152dea5b902caa13301460185d5180d4de69bc8f048197090406555039932373c6e485dd192d53d60e28ef88197009ca7a40c7818e032c00183e103714d66a9e8fcaa1af4d6407150a3862a0262662ccc521ae070485154fb888610b2a7bc199032609e2a7ac38d0716158421795029e47071479154e985f2039286ac1c103964352a61c53f220152f62a29100a95f158432754779fe241647f59322a7bb074c9ee547593ca060413c53dd8336162ca619424a79b1b143b052e58822117c284874325c94f0609590a4a7074e0c78453a383aa193c3ab92d4a707482c8b58f02a6f303e477e534187b24cf629f938ea64f0ffc989c0f929664c3e3978a52a61b185c326530b83aa4d72976c2230ce14b9e1f88508a5bf14fc7c5529f83963fda905c0471e1547de3ad94411d0a52ac311845f0b4143f60e090fc9ca3392c0e08e50a35341a40778fcaa1ef4ddc9c150eb80ca0e341c58561085e4ddc32780e30602026a86cd0f7038242fa815cff11fd707048034f6fa95e3fe2738c58b286d38b677b81c11df138663ad84110ca932860e08f1e89a313441c54c899942329c3cd8c8895b70c8c109821906824844a04489391261ff24f4c2790446085c40fc3450ce51f9e985902c844707c4111456f81f62c1a269c6e70dc6184a039c073009d119e1b48218864708941148160844707d413c41c780660d0c21541b7a8ee014a0dac38d07161584217802703a209040809502818b0dc410b40b7a356084a023c047018a06d40e391ad10da1fcc43588271352218c2b483ff016e013c07381b72752015c90180350066088c30d91f7241619fc39384b506463dd44428a21022a119c07c8adb1ce639d413c92112b05119e817902b164e40c2191c1d1064a4a5c85e821504f20da47474223818a06d48d6886b1352071c02380b707fe21b43f9804f104e06dc901803500ae393c72884b5201203bc07c8fb920024f340cc8fd2836f039c875856903ca07dc111861b23ee482c0db867f0e4e0a9c16c9081064640da05bc1bd0392073c05b8223240600d40198e4f1ca2400494b90bd04f1088e0fb9010816f073c0e481bd235a218c43783ff06f6387c05b93a9200902de30c865903de393c7289001200a23e494b8fd3263652f2023c0c5036a071c8d6886d0fe621ac413881110c615a41ff80470392186ca3690eb016e4ea425a83271fe6088c9918f6e864f063c0a1422381ce3fbc7f98223164e28847fa40b783ee3fac7fd404787fe06d48d6886d0fe603140e38327009e039c87587e710d620442b48fe72022063c4e08147096a004c003802f045a40240239323016e024c7b84327839a3f9a0e3d1ad10da1fcc43589a90ad2071c77b8ef90392186ca3691f72416039c33f87271e1e42d4782932301f23b9477e824103a20c9a0e3d1ad10d620442b481cd031e050c77c41b58c5a0ffc1bd81b51cfa39fc78484670ade4ea402b920320a200d4019880709a6419c9918f81201a186c0e3825f0332085c54492110ac24e8c90541c79cfe39f413c931b1fa642f48378fc903a210540e39032900f0724806456f9cfe39f41ff837b03ca07dc0f781f3201a41e40e4861b09a6419c9918f810ade15841c6920b10c6553439889f720a240cc83788f903a24a5c98d456f839241e473f8e7d103e414420b856f033209e4019811900a60884837810d100e3f222b7ce7f151250dc029856f2065207e01390791cfe39f447c856f2066074412087d702d209e49b4859f235115be066923d1f92045c83744d3896a0312233c0c51cfe39f41ff8ff7039a47b443687f3009e039c23380572406004c0038035096a419c96880ef01f23f2481992651fa512d620485450845119e8f6886b104e07947f5881f201906d606283ff06f6119c02484b50ade066c70c84d3036a015c9018213042e004c0038015002e00d40198343085615841c6886d0fe6013c07390d90812108c29e929e836b066c1bd83ff08ce12d40f281f72022186c512906b26463e144f48561071a482c4358731104e40dc0da81d1025248ca4f4c1f706f60ffc25a906b26463e14744901103e607bc0f2819b0092494ca1b8a89206e014c4f480cd02263f32269c56f03360dec1ff80c508ce12d496f84d300ae480c10982170026001c00a8035006607441a1842b0ac2056c1c6886d0fe6013c0738f7501262e24a39442b9cc610aa269d2df0c320314233837b07fe) (q (ReplayFast.packedGroup 6 0x50647f885ab20b101867378e6b00b6001420b837d200e187c03088e7136e1f6c7f8902b20be4164095840500e6476c422924f118e1fa441381e52ae251b4a16906301ce03bc15383691f86085c49d8197033e3f4a039c4af0966416ca1e8fc280c3401c30f8e6f1cd600a420b837d009240b40e2807320be103c2c4839d14e21134230905929764b5c201804f0fd201844214073a00e40b40e2861f080a01cc82c94bb0e6251b43f889a90c7a158470f4073880a401c81681c508ba29c420693010ac216447d581451fe1018625692c880b700141be839f0cb240f41e083ff008e417c02d802703a6401c030905d07b639642d480b119e221c40e2883f259e40b406581b501f641642598fc280c3016c81e83c1008e417c00280610fb201ca02dce6f00b63fc2039d0590782011c82f83ff1cda39a400281e7205a3fc4a5d80270b16074c0cd8165200e04a40e280a3009d018681e83c1008e417c7378e6b000a0e7c32c804900c20c8c0398ff0828b51540a287f086471044013819b03a649dc2c58e63284a0c8c1f783f10c46059496095531ca604c4225842d0b923ba272cc1ab289a167c0b24e4780ca041a70fc02908ae0f5c1cd41bf837e497a5edc1e51cb12d9638c8760939b54f443a49b7881e00a42c4839d089a4e8a1c9c37f020222a41c98a7091cf066c2c894368fd7090408088a908ba29c420680970b0a126ca6347db87ae22a23ecc19b1ce11f562b0930a8fa70dac3e84777889e1402387d281016117de03594fa8beb0a54a8f4573a5f614c21d4c11700b100161d4839f000a5334023905d20be387c43887eb107e53342b983ff071a15848039441205a1f9c0e2804e8ae73dec9589058800b0ea400285730b57133420b903d20ba16a41e180b110e221d446488d70fb24d6c82f8619080a19e458986670cca0cec387857d0ac255ac2fa85f70c721ac43c5818b0392073c39a8e8b03d115f601591be8ae73dec1d4857320ba416405880f510e21faca3690068ae70ea4002837d009240f47358e6f20ba416482f837f081e2b54058840310e2401c967928f2631134685087ec87530ea400283c1008e4f7482f44318aea53c21d5c02b081a0e621d4c005033640f47bd802b0b224f74803905f0c3e07241d483bd07321034aa290592ae6418a1d4c00527ba417c2c88f7b033610c420290070392105c1be865920b248c43f887e9135221bc8ed951b2ae20eac1d484ad0966418c2d384651f86183c08b852b0f7214c223ac06b25d110c62c89402800b3fc400283871cde016a1c5c74f1c9909262a3874f082239349b6864c82d71044a9b4005800a3fc2096c2ad251e499a03fd4ab0881017e3a7864e800b40f48158e6f1cd63dec1be800520b2100c91887f10fd226a443780b120ba0f5c02f82f120be18648ed957113ee12b4259906320b63f0c1b486fd0a82045c23a87cf0fa21ddc29587130e9a46ac237838a80bf3dec002905924621fa443780b120ba1fb43fa87f1102203d41cf86590216017c03f905e816300c44e6407f9ef640b411883d7055a10bc124900700fe2f6c09580450281017e7bd905924621fc442987e9080603d41be861923b627dc259905b1f86045c05840059ef600c41be840d089e05ac82e83c3031e4e1c8d2905f10e22034218875b242a3f0c02f812d000910c67bd902d046204b40a0416b889e10347378e6b1ef619641eb9403055a0e5c2b0858d0afa417c0058fd10c32101421890630cf626dc31c80e701d2231c7e191fd01c605ac80344b191da195a218cfd10a8e1bf428084ab09421cfc05686ad017e4ba412f829b25590e2e356857d0c29092612886d528fa094412482930c1e1a5413085c885e3103c2c482ad088a4e8a156c40f07ae0aa62c48394831b235c94a40b1a05a042c398823127760a9c178405ba07a4e2402d818d0161028e30f80310782105c1be87e90fda21bc71488430fa6219c1d583a909620e2c2d580a3086102c682f803107fe49e40f3905d20b239b473581d501620f0420b837d0cb240ac803861f02560aa407380ef1f86288482d951b095e218c92790eb03ca001ca4f42a98782105c30f84d110e20eac2d583a907fe00c41be804f26c61fa43f680a31c52210c43384b108620e2a0f3d02d0396105c1ff94bb28aa1fa43f8882706fa1964803951b0c3e4f04a1688431f860a9cac1418d80b640f49c4804900e6040482f81d50eb60c9403091f680e70f04816905f0822072c80393c11f8612fc98b80fd054e391c473942c80c31d6c08081d508224f2474294ab0af6161c1f785090896394a02dd03d00b60f04a3b8f7a80bb131408b80de80b740f49c4837d078200c482f805b03aa3dec1ff93c91fd615841c6900710da04ac3f987db00e6479202dc0310782105c1be902d1ef639ac7348e6d01e60ffc0e5927928aa41743f887e90fda209c437886707560e341c590070b5615cc30f93632782210c0388fc3095a08c40df942d1cb20a9c15482ad03ce016c030805d01ca22ac08981150faa46ac13d818d049202fc5b2549f842a084c02c8343293d06ee08b81baab0712b4a70557f971240e2abdc06529dd0516095861913522044413863d028a0b4ca165389a89e0df47f6903d271240fc9c39043039a100430c83d9284e2a1482490412ae227dc4634b138062105c589557986d2) (ReplayFast.packedGroup 6 0x27745a786b52ada44d694886ec9db744d476d8986a26b1ac437688e911e2219440d956d136a27544b189e09db72b845a98a05168228a426e866105da44d2769c7c7044a53dc0ad849b0c292a6614a833f057a49ec349824d044a0db434d94f70e421a8c97d88611cba2c1ca04876715fa08240c081ef013a05e4092837f07ca194c54c859a9d5f3b4c76d8c1d1d5d3976adc894c960f0a5419f82bd243e1a4c583824c983b073c3988bc0972339d407c8e5c960f2c1c1f683e726292e3e5c78b91183a14546184b918a2614446124b8f97222e3c2878b98ab7b00d40f78058ab771c6457a55b98d260af2adbc5cb0b8156d6052828d1f1915de32f857681ef1cc407b843518312ede5db8bc109aa2ed2ad9c295017d533e19f8767024a533c01a8025004e02fa3b3c1310ecd3d8e0af8cd682f3022c7b1417582f205d2ad8c8a510961ac4386873303860acaad7c333035a07ac159882d909620b2ad6c62907ed56ae3958a5294d715b40c78a6aab530ffc1c655a78c4201540fb87d927b2015c33991c30c9956960a88aea82eb05d401245598ab20092ad1c6b30bc21bbaad0c71b0efd567e1bd83fb1c51567607c92d8905f20bc0f4559b878a011a8f3c04923cd56662038420a6eb0fa49ba40af931a0d4408f8125167602bc071559789f60c4c3b155958ae215ac8a955938a965082ac8c3d5084155fe395957eab1f19845804fdda1c60aac7ee5553aaa6410a09ac5590269132e35486a30995562e1c394f92aa641daac4d1f9084531be34986a30b45317e6368c5f0cc231baac1c5d9195955ceab995831956173c65855838bd217746fe4b0196021bbaab9c5ef0baa17846545553aaa63fe42b69044aae31734a9e55538ad215ac7f655458c02080aa9ec65d21fd54de87f952f8cb227f2a8fc6610bde2c04927551b8e22545633090ff8eda1a0c488c8db12213f9681c8fe5055643fa9f4c17f0aba04d29c4c5eb027a3fda98ad21f057a01942649314a62309b412f81a0a557063c97f52218c424b2290cc6730cde060c2e24d51898a3e2a687c3d328653426228922098bb0fa498841fb83f6016262bc9a92a5d2c6645f88d896034fa43414aeb852652fa39bc7370d0e1cea36ec2970db926be2fc92a486bf0894149827886b70d3c955425386be094c1ad499f8f3637ea4cec2e905ae35424b9c97316322bac28a899e92e726745808511135d25464b989510a2225da62acc551a12315c28a8d1898ab343c62a850f18b9343e28885131a1d354e16482e305b6354a666d38d24324e246cf457b999a15ea9c6c769271913461ff84d08b0f0b4c2c35225850e4e7a86ac37f21a906560ca92249f530f647d44459804e1162075c3fb01d54a5e0e89296a667019499942378d8608da815c337205550a62049428901b0da440645f7897617da030c4c700c1492e01b924aa827074ca12535f851a504a8fdc3fb23f519a620c866889d713c4275531580964c5243ac41726bd21ce30f88730161063605885a9031a21d2a7ec71b07ed53ee78c94a100ad53c61df920aa9df121429854db898a045ca6d5239879e10928edc37d23b544161e693d28af748e488241e78af6079aa72c38d10d21392852c5bb2149538637e83d70c254c4631493108dff0f4437f40b7938200cc0fb90bd016d4dce4e0805526e54e1e0149386a93f0f3c20e547788f60ecaa30c72b0e6240e28f9c72b2961444607a91f324614436887910d0cfe4442a26c0f928a95116a7e8164a85b0d3c3c053dda71248649e4d38927914e369ee921927124e329eec7930f361e346d053c98f4e385a9c4c7ad0f2e4e229c6c7930f1636729c4c7a31c291346268804ea70f0f4c22b8e96a6db00ec0a15363897e03f428141b5899206d29b0c74f2a294c6623c84a4a60352d49dd52efa6c24ed2967c00700764a941cc52c1a53a045c2d5803529ca015a956c1170a594a064838732a4cf05fc2ae85c4a49f17bc9a1523da8120dcc1a08212846f0a0403c823691c31b7c2a888e0a42b09c413392d4a3ef311c6218795185546fe8df91f71b261e6c6fc50c18396070486051f78f321ec46d151bf8f5a1eac3c98d96a1d7009c1208168815702a40558052a14b188c2af50a1a4060d34029502b8e220aca774c3451d170cfc3924e71806e0eda736c1d30336162c0b14e6987a216d43094e59809208a4115838128c138ae310841127192036113822503aa203270dc40f0b120f2c1cc49b7881e16243264461844e118407c80ed1c5639cc98b8e3c91cf191c2d1484586d21d923f5c1010fd520363a8831e88c3039c07a80e91ce6118471e42a9881e0f2c15447eb8eb60c923edc41125dd1f660fb86210ce116ae26294e08b0f1af44954461897e386a1d5c3ff038a013c85287e90006200ca224393838a48f2191c40307fe4522153c41125aa1d5432741e78b0e394a0a2c0371efa064c0cc8144836b019415c94ee828b4c6c02941298252141a0a1c55b0b8504a623d8508819716441d540a384720d9c1524073a6f608ca030c4710bed016e90892ac800b016c030800506fa01247358e6f20ba02c443880a3205a032c82f839320b2100c03992cf200d032e7378e6b270e10145898ff100e61fac82c40a3a0ba02c4438880d070e0014051905f081e2bbc2b085971fe2063c0e58143200d028e82e93870cf2))) (q (ReplayFast.packedGroup 6 0x347614a9247001208941b28d1d033639fca7b4d1d801234742698e7e9a3b08949088d1d1bff07bc6ae4d1da84e3c0a5d0d4cd2295260689590e31fba23560e28bb08013061c3e68295044a172c46a80090dc61b2c51f849f093a09344a6836524221f04282808129ee26045d08c03910a517c86b4ba19a3a30145d0896d0bb22bf46014d1d9a3a260c5d38afd0bbe30f268ec5f10bae255457e8ba4930322dc4c0896b0be2254a658cc0917c20b5c5d94c999a3a540c64c85db0be632c26d8cdb11b962e942ea8ba69b9717bc9f34db19752310c2ec8c3e9adb194ca55937e9a370d0c68d49898a5e2e3c818492f925e281c53c82d5131131de63b85db0be62e9263bcba10bba300a5f4cbe10bb62fa2459ce97072e22a41f388b28e4b10b439286ac93d31b941a2812e82ab2f9c5dc8bcf226a06b478e4009801205544f488d518ee084c0ad82951cba052c0ac80b527aa35b40c28dcb02f236c41264dcb939e17bc5924db191aa35e614a8247017d35b637388d50b960894097921106860ebc41e8d41810245c40bc83810b890ebe1d78d2380ae00f263bc9e902aa08246b58e5d0daa253463b85ef0bba348c0268c3c98ef35042ea8ba5009a31da6a0cba7009a31e24f4c15513d235ac72e86d5129a35026b5c3410dce060c0974d4193d208240aa85cb052a08946a08d6b1a4a31ec2ec8d289ad735ac6b685d9009a30fa6b5c04d17513506373822323613476a818c991c0e177c65a49e982aa27a41094d1ba1ae0472656c34312762212631cc071752177c61f41ab8356347a4f4c155001223542e58295044a052c0ad80b516524f5472e86e72b662bf40bc83af0b8a171c31389e898c30a5463041558012235414a820d02ae055468f81ab18c3021c05f41ab809a30da0aac8d502ae08340048295044a02fc0438155068632b20aac8d5052a02fc04387cd030e055c105820d211e05240c981550012089463186e7238248441a281ab052a02fc043893b00de172c3e685ed1a36126c2428c011b5236c46308dc7110a1ad40528515099a4bf268dc295017e02d468d8b051b6a05e41d793149a370a5405f80870f5640e468d9315084a3eac6004d1ba752519c7ab4c6391aa0a5405f808702ae08340048c62995b4704631c1ab0baa346c0268c328357559c68e4009801208340c3820b11aa05240c981550ac21f3414a8225017e02040438247211e06ac9d48c63093612241e68cad23820d7c86b86e5023a35ac6a085cd187e34946ff8d78995b0f341388343068a0d9449d8dc90a5e40b47d58b8f195a462a6b5c5e11a8314bc6778b8f25122faa677cfab2059318e2b088b123820d0c49d8d410bce17846778d6b18c6301416a8fbc9a8315846a085e31a5235b60268c429a8333bc6038d411ada06b416a90009b9319cc1f892c5151906ae14a820d0416172c1129315116247040d58203068a189c33948b191624fa46e585e11b914c5614a80bf010e020424d83db2a9e108c1f583e72629423e14a80bf010e02040c9814902aa0dfc847839b07920fac1f3849b262b0094071803d217a015c1af8a0b024146262b08e5c80134624004856111aa4c540a582091cba1b9c76995b302f22bf41d7812f299f00f476dc34300ad3b4e2b08edb1da54c5646a9315004e56ca98ac8d50ac205940989315281209c456d5397821654c408153158ac2089490886e71cb946262b093d49e2703cc52b4e018f16329a5a1cb43173e2eac16b8b9a968714bc5a18c5505da0b546424dff85aa40b26e1cba10bd2301a654cca9272d32ce126869700d932b68fb867d231100262b088d50f9a002400d83eb07e606c4659816503a6397465689df0a1222da656c6e703620fd41f983eb11aa172c3e68295044a091c45b85030a121f0ca04875f04da1a8c4f485c291ab0a5466b947d11aa39743e68cad07d6516c14a8cd7245202d402485cb041a550478948d58f9a511c65683eb28b6021c1f98509052a335c05a83f5248e1a54a3e85cb044a332410591c1103e2352664c087116e32ce4c285e912a532b66649314995332a42e885eb0bce32ca654cca90bb6177c6564ca9995217cc6ff4dbf9b7e370c6fe85ed1bfd370e2ed85d71c0136fe6e18dbf0baa37029f4c5e30bce381a98ac2950b96069ca2d8295248e1a54a3e8cd70b9639742e2838127aa0ebc9f4817899930a54923869128b60204045944728fa335c1128cc902ea2bf472e5291987e174c5d451b597ca2fb43ca8bf0a1af435c06e513598722f9c16b8bb895fb05fc57e4cc9802e0f941f78cc9041a19348ff9135198a27e289ac37f0b963c4a664ce5d03060fbc1f2864d19913b6e2f485e113a93b4e4ec8b410bca2ca20c3c295067e061cadc92469cbb55cc8da8e012b0637fa64bc295044a0e049758178960f137426c8ad295fb06140bc4187867e2bf414a94091cba2c1c548886125f60af493d8187002e533c2a087c7091614a264ac7312059324eab686b122692a664998cb10ba2325a499c5d30bd637223b3c767126617642f88dbe92671d9c64985d719511d9e2e685e50bc632520c3ca9915fa0a5419f82bd24f60db472e8b07243e0364349824d011624cc0b682250d3653dc39086a325f6218454887670f9a05e40c383e50a1219ccadb829506da0894a7b94090f1204dc3e686730b8254647698edb15ca) (q (ReplayFast.packedGroup 6 0xa5411295b30102021c49d931701c651cc1a18d1b07da0f9c1f884c70992122424d849f0872108c2af85f5242246ac01a8afd1ec6543a2fac6910dca491c3e392770ec9157e11283db24521b5466b9347226e165c3b28eae887308947be8037125e0eea0a7c0f10012039c0a784390abe4b4221cc5f5030e4c5c21c45f5829e00244c0457f81da3efa2afc49b0be9053e57580f1052a295c36a8cd70c0a162c0a782710d361b9445b855f0eca1f1ca04455f852a2bac52b8cd70daa09340a785910b1603c41de8187262e4d640238e6083630f941f68502829f0a545758a570daa093466b857f029e157c0d880e70f9a08945c88fd104260d04097818102f20f9452f85090e7e48f25c8c29515d6295c36a824d0102157c0738187052a08941098341180604ba575c0e701e2061c3e68295044a066c575945b248e126c3488505195a46aa52bc0f114ae127c3074a578abe324a38bcf1314ae03d47ec455f81ce061c14a855f07ce1c5c0718081017d1c5e442855f07ca082410681b101ce03c400487cd052a260445b85050bea52fc045815b029605e424f83d10c1e2bf4a67842a8abf157c38b88850abe039c07887cd2b191c5e07387cd29ae10e614a80bf01ce061c14a8225010232b45c88439025d157e0738187052a1b44a5f89df03a602042af931701c613243b2455f81ce0a54a5f814b116e074c0ad89df0da208340d880090f9a08944c088851cc6140c9ba83ed0e2e3f443af855f125f2bf490848b7893603c20d8c7cd01e20fcc1f5804b0936039c281888481e303c40d883eb0012061c14a88b712d6108449794791e4524be81683f507d6255c49794bf0086254c0ab819b0ca24212791c04312a522de07881b107e60fac02580090f9a0a5479183f307d6140c45b4f23916e260428494bf093a3eaa78ec16f282d3a6e0b7956d051a1ad4a0a4d79839e3c8a5fdc9e9025e1ba4a928e9b1dae071462a4be79756010c60444399276517c68d442d87d24b9a0d5c043173503c600481870f9a06ac35786d10d961b54216945b00de022c043839b01e2133498b8be717f6310c6028c15186a31141c48439147623ac37687890f1650241a28c4697f735e478e820d17f6193c65891351e6e0e24853914d03964fba79bcbb517c60b5c60c4f1d8c2a2fec82e4d79a05a2fee20495650a112f9ea178cee8acf1454a0f4155a3561852078c155085a516c0438081011606ac36a86cb0da21a4c3488009030e1f34112856706ca1f1c79b8be701e224ec86b81bb26e64e125f3c1ab0daa1b2c3e68225030e002434886d1085a516c045808702aa159c1b28f37242210941cd8bfb1742325c0bf842517ce2fee212872523012f9e5d08e711e05159ea048567041a1854a048345195a26bc83d456786820d14194839b0c9e32b45ff89af207232c45f3913482ab06ac36a87cd085a516c045839b010e1b2c36886910012061c11285670c2a082c10691ab0c9e0ca41a28365195a2ffc85e815517ce33145d94567885a00240d586d50f9a516c045839b208610b40048ff703561b543e6945b01160e6c04380810d961b443578691030e159c1a09409025e509c0be81ef0302325c86b8179174226044b645678f9a061c0048081010e159c6568885025e357486b4567890a35e4a0487890f7a509c78e8bfd1816301c6008bfb17c2302437084290e121bb42b3821f29fd3c7678e94cc9af30ca41a2836520f6306c68e8be7186e30d43c98c3a9a3b302c3c58c06885b35e40d5c295248e06ac2168d1d1f56122c24e8f589f57066c30a861302b6324a7acc187052a1f344a68505285e093498b84a10dfa51cca04875f068a0d0425e852900ae33bc5c78f069e3b502c7814d1d835650bc004905c992735ac109442d852a09340d58081129a491c3e6822503a610b24c0cfc901da40ca216c4111302193c9bb874f0a065024242842d242926062c18981281209c47e892bb090a4b924c0c411298a1d3c2a384cb8dc61b943e341ab9a3a06aca048341052a491c4c084cb0c2a056c1094c1d99260b5c5f68bc5183a2e7a649cb9b175e2efc60ec16f19252ffe3b18bff18362d4660e8b5120693076397872d22a9306e6228c490f2631325ffc7632072456460e9166935f47dc4d787a50f1a30c24d7cc490f5630ba4d2c1c5039e4392265c187129a3474a048295049a0d141a081ab130232b4a39893b0102022c92387cd091612745c789890a5e132c0e9821289971d8c1a0834504e20894265953f0ce5132e1a2826d04e2132c1f4841d20b51c965fd8c0909aa2ffa265c225134a0e5c20e87250996306c0ad89af19620ecc7038f1d2b0a457278ec72f250e2fba703d1750782454260dc6110b92502c7ac8fc7201641041d590728e4b0fdc1c28724934b0f9c392857f134a109420940f1a0663f24078906693030a5438281ab28120d141368271030e09344a694731276022c92380090f9a32b483d8c1b15b606f40ad89a51f92381c4c090330e5e52c47ee4e07a2660aac87a4c1b97d62fb43c98bf091ab3f248069033055623524c0c533236a3f24a73900c835750241a083450652061c14a824d129a51cc49d924700121f3410681570336423c4248cad130206ac5f38c0517c2301c7038c0a97cf0e2460b8bc9182a306c5f187932a3506ae0d58c3517ce30ec703c7931fc9) (ReplayFast.packedGroup 6 0x52e429580f113d200240c389530ac2405448483730c9e1e242bd8bef178231140d68631219515ee2bd8bc3177a244633089630c5e2444340496f988a0b5c5f549538012405407b94b90a56061c89a829519ae055c29580f7297204c41a189e900120dcc4a987c512b71bf424589578a5e2e3c837495380120dcc09b87cd030e14ac07b94b91e6e03c445b890912a6312478e8baa92a71e2460e4909978a2f5c16b8bae916f1ad435d8c489163242437648ab851a4ffa3b2c5ef04011a266248b971756308cada8c188bd72e8c60085f11869167e2f5859e8beb31dc63145eb8bea17ac96645f5986e17cc5d140f782620d0c0c380f707e217d207bc1310686061c07b83e70beb318407040f798c203da2d6c4bf0a01167e6e18c0081ef03c40c381310686038406e801300b20a5449d824d0daa1b2c34a87cd00d61324138822528b644dc25f89df13d20024339864d06e61f1c24d84850a960ed42e4860d0abe447c8848eed1e7a03dc7ad455f916236fa295c0e702620d0c00481872b6624ec80a80ed1f7510e621c84d709b2377221ccddb09ba37b20a7c3e70a5904c614a800906d903c6004829506820db2028c05303f900260c38295001203c40a7855f0bea01441f583e507ce22dc2a88489093e1d947b185ad1a3614ac0988341041635ac307843913d204bc5c78ed6887304c4028876507ca0fac0be859e826301441f380f1091222dc0c385f50abe15442d68d1b0a560f941f582950eca127c1f4843904da04c4a2d9247288e05e434994090f8e47ac3c34131887201442af85510eca0f941f58131032600940ac8212887317d445b85ad01e2053c4f4849f077a00243e682950872083434494472a82069c9c185050f8e0f5c5ff443993d201441f48673030e17d42af85510b5a346c0788489116e053c5c783e70a560f941f582950eca3d8c24f8009044a084c45592110b3e052c2ae94470c1e10e22cfc29502f202fa2aec55d0b3e0f442e448d58776183c1ed45ad8eca480c02883e507d60a542af85510eca3d8c078849f04120d041058d6b03de183c2d6476581e2122445b805107ce0fe42fa855f029e1d9401a89e90a5222fc02b8b8f131207940c08e451d3203360e280cc917f0d0c090476581e200241de8f0307b20f4c497418186820604097468981e2083410583bd0012061c3e68157033616b485e908f125d16b602883e701e2122445b89e90a5217d42af814f0012048445f4551852a02046594439935e4682028c29500a2491c3488225087248441b286932b661f3466b9229288e51f4078849b09121f1c2a885ad0f0e1a24ac483da8d1300eca8945adab660a5402892470d221a5421c8365044a48442a8944728fa03c424d87c70ee6122448d85ad0f9a335c9148689192e108c1ed4689802a108c1dd83da8b5b05fc64b85c08aa310e4028944728fa03c424d87c709120a549238691044a48441b2869319ae56cc2fa814f00121f348d5950f0b6e1e1c48d8afd07de25f44c385ad12aa193409d81e112b110e6028944728fa17d40a780f128e6126c2449409068a26bc5c7852f20e910ae60d879f0f16311a0c2c7a1188905269c18f4880a304dc2fa814f01e200243e685510936108c028838106fe16b40cd83da80a30614a3995b3030e02042fa8d1b01e2126c211804900a212243e68295044a10e40bc8f63029204c491492111cc60f6a0c2c0512b6603c4244849b0aa21bac1238137010217d42af814f0012061c3e68295044a06142d6842b07b240b446a876502f23d8c0a581310d1227a45c7852f038a073c74c90f721f523561048d6b0c1e057c2c580491af2255a215c42b041217d42af814f0012061c46a48bf93d22fec4c4442b8f9a00240a785f5026e15440c380f10abe56cc02881850b5a122424d86eb0eca05e40a581310d1227a44c48b8f0a5e071487c40518bea157c0a78009030e01440c2c20d03362352028c017002a0044ad980f10912126c2a886eb0102022c2fa81870f9a01449148abf030a51cc1a18d1b087200d4211842b07b50616ad987cd245217d40a780f1077a002445f89e9006a0614307892fa706410a45fc209002e0044244849b171e14bc83783d10c1e2bf469148ab9cc63b5a028d5b301e2122424d8081011617d40a78187052a4d1c455818115b627a445f80511a3522fea928b8f1cf122ae14a9347042516b64aa89710b5a1ad46b5941702e225fa344cb9b176a3a6c5d745ad92ba255474d89708aa356cc2fa855f029e03c400481870f9a126c244849f185a308460b8bed125e27a4625850f0aa21a2435f8c3702ae2ea44559409025e1e24373868b188630fc487865d02e222fc2d648ab985a3084625850f11562fb22a8c5f5029e03c424f849b185a1224610892f13d2312c287818717da157c2a888ab8686262429792868aa3053c0c385f501e2127c5f6892f13d2312c388849b185a1224610850f043e1f3460b84290dc2261c4c28081052a502409787890dce1a2c61f890d121e22ac44885510ffa30dc5ca93471ec6055c68d8051042524be0a781870bea03c424f8bed130e26143e68c170912308424d8c2d010201bc1368131281205e43c480351a362e5405287fd0a222254489868b18961edc62486bb09aa4bf23b2c96f130a254c74d895a8beb52e42afc04b029e03c400481870f9a)))) (q (q (ReplayFast.packedGroup 6 0x308a295c22500120bd418595b30102022c3718295068614ac097457baac642e2295cd1b006a122c371857b115a22fc32b852907da14aa234c48b00de1b8c16285eb180a30546158c4517d6307c35d821f0e1a1b8421494111106222491588df120a1ff42a7873917262afc31688bf238a143461e83a308d1195e1a287bb06e917ae60a8c2b09aa31122f3cc2f185a1e7c61540b5816a0234ad9453b8a761c922f1c343068a0d8c499459fa2762e822bdc93b2af6346c7e983ed0aa114ee29d84dd09ae36ea29dcdad09b2369a21cc8e90aea40aa1cdc131275a1c2466e4109a07e03d47bb40b5852a02fc08480b50872022c1cd8009048214cc2f5830b05ea0a54242853b2036152c1ba8343068224ec02b857a8a77002412080810bd60c2c17a836906c214ec86b857b9dee3bfc7858f0f1de207348f9453b80120d8404085eb06160bd414a8225281622b40978e611d02513c73341098a76002418582f5052a0894ad980811e0a39d480e8361115a04ba05ac00906160c2418680b514ae2e3c17a81091a4233fc66a8d1f1a222ee43d086bb026214e629c88af12090426004830b06120c3405a8a57171e10e417a82c5052a08940848ced1766333c6748cf719ea1c3435f87a10e6a240447d88ed0aea1bb445581870b9e31cc6288cf106864702084c00906160c2418680b514ae2e3c21c853b05ea0a5411281090b3e0e242bd83611222454c75b81548af714ec2bd910a81ef03dc32b459f94ae33f46828cd11a061e8435c865711da2ed448081308af710e414a89108213178c2f38d28816b2e3c21c85eb00120c2c17a830d052a08945a180b5009a1c945cb839b02120e245db83610af6167c2e891c127d115ee02680b50af618d43188c44976f0134084838907362e622bdcebf221e457c1b08154821330645f18c170af6179c08494910cad2e6688781c921852e5e04595b2968714ec2f58b43026e073486c491192220e6a5c8c70d030e4f940984b8f887200245c78a3f06d2509c80d4b8f8872122c24e86e30a7617ac004830906160c3437e95b304822e3c1a1834506c2420c2978a5718aa448a5c7c08100120c2c17a8295044a0dd409788ad135f10947814439893e002421c8295017e0904040830d0616126c5c780b50612295c1b083690bd60bd4112804d172222b44f4812f135e3a3a456c8ad2b792e5609d8ff697230ef49058f0307b20f4caa94b8f8872002418583610a760bd414a8225017e020473a812f115a56f478248ad915a346a5a1c009052a02fc120853b1fe52bae65f8d6b1a4910e624d853b0bd6002480e843915b70a5405f82411fd110e6004830b06120c3491d8a56816b10e405a4a57976e2b6c52b8d1695b7137426c8cfc957f55ec0da92be94af135c682498987ea51624c0c615238218324b7c00904822bf40978361210514ee004895b05ea0a5405f93170a8e151429d88bf12de0dd41a0896c92df0a54004895b093602fc120849d0a8e151429d82f5262e22fc4b786150012256c14a849b017e0bd498b849d0a8a14ec45f82410a8e25bc1b089812b7a3c0a4c0c12f0dce32a473f496f9ece082c4b6c0571e05256e004830b061a0a54282808d017d254e7e480ef20cd24cea77854c9223022c05f48ad84ea517a2f5c009061a0c243274551806a14ae136827500922794901439d881e0e7205acc3918221354613400980120a5405a826d06d9109e1f583e502e90ad61fa83ef02e9061e19a82b482630b6449540f791e622bc29c40f1915a14da05ac009030e1f3414a822513d203c40988271068614ac07b85512972109c2e580b50d9651f451f848b0f8a1f0424f89890a0a06a42f5934712222d0c2f8896f177917ae2e581a90bd6254c2ad8133013a077c326840b00ae3cb22f5c5eb0ece24cc5d340b5884e00244bb80b4922332c480a48b192d625b401243af875e4a4461b43af875e2e8c2e78ba4875f17742f48c32816b109c07b94b90aa214ac098827101e21f3414a80b50daa244466b40b5884e4f5405a89e90012126c45840b58f9a03c409882710a5603dc2a894b9084e1b4414a94bf13be0024488897727aa36c42e5834313d208944ad895306e604cc3a783af199202d21d7c08b075e35024bbc5cb2425256e3e680f1026209c429580f70aa252e421386d1052a52fc4ef80091222022c2e589e9044a36c4922895322e2077c55f49538b8637242e249118b9627a411281571b6248042aa8dc90b85109e0048427121203dca5c852b02620d0c4f4891112a6406a4abc661276d254e21284891712255a488c00906e524263e183728af7303c3d08c16884f00244f484270af622c63e383728af7109c07b94b90a5604c41a189e90012256c1b944b1a8d225da213c2950af64d1c07b94b90a5604c41a1832901e227a400481870f9a0dcc3c487c5096222c45e48b8b17b22f545e786bf084e2e7410088e910ca527428a8485179522c614a87cd06524d1c25889091876304461a8c3712c622dc4584909852a0ca49a384b10d7224246218beb1726311c4888427174d244610f86db02de0a3410088e910ca4924a4e810f1f75242614a8329268e12c4484891117e1242635c8329043e24446258b990db6109c5d6816f051a08044749249014a121461244b197de31345eb8c39188a312438886610eda12c4487457b81ee) (q (ReplayFast.packedGroup 6 0x1c242f58187189d07ae24883b900120c2417a830d18fa34bc6828cdb051a17bc35a81eb1a661e4c49d88e90ddd07ae004830d09220c2468283b91a5e1ad42f7828d1412281c14a86e513d2121468686f311d202fc24d88bb0116020457e8cf71222349c2d78cc08343137463a8d0319a24d7c3cf870d11d215d4432818718a60d0c1ba85eb1a0e148c9358212821f00241b48e5700120d8c097830d06120da4087892509220ee405a86d5052a089405f849b090a0204120872515fa184c64c9020821f14ec08781eb09ba00241b48491016a1b54184830d052a08940ab94870936022c04081a1034a12142a58275084e4b743928d6d072e05d44f78b0b155107ae0048369092202d4186829503d62b8c57285d7121a327a2ebc009058a0c342488789021e07ac17a8d730f7a37a42eb88e907720acc6f341eb92361ef4004878907720c2417a830d1156336c6c08d8312ee07ac642497780120c3417a88ab14f629e41b480b5052a24360ab9487011602040ba81a09157246c3de800906c60da43c483b9016a1b5418682951156385c35a890d025e1ba4373869d1bd6383c21485d50dda23ac51d95b300de090421e83870b42068424d84d2921b0a5405f827500120c345aa8b57061234cc14a808b01022bf44888e0f0cea353c32f81ad219922ae48d810f0a761ef400483630f120b1419b8711127623a4455876d121a212c4b6c0ef275d22ae1dc8009061a198432e896d115635346b58e0c92db0024184830d052a25b40268d2692db08946b591c1190124ee2ba88651275246e087853b0f7a1e2424883b900120bd418682c512da246c474857510ca25dc26e8e15127635fa4bbcde51ae21c449d7868b030e030428688bf18cd25b670884dd1bc1246e087853b0f7a00241b1878909220c2417a830d058a0a54112882b123625b46b5897b09ba377c24d89771b5525ee41587891c12126c6e889778bb61bb24b6c97709ba34ac65b8d4b1c2a35fc8e081ad12da38224bbcd01193a35146f28d71238206b46ef896d8cc625ea48dc009061a12443c482b290571ad43588de285670a3424d86f10dea1ad435885f31b59043e3de800906c60da43c4849107720c2418582f5061a0b1414a822512d620ac6218bbd188a311c358870d021e23a41598bd3035a25ec3318c3d2382246c5d342b380120b14185878906d20d8c1128295061a0bd418483b909221ef44b5882b18862ef46238c450e1a043c47486b11ad60acc5d3817712ee1bb2159cdcb0401043e19b86db043e15d443282b3275e1a2c3b68bd30182143432c88bf03fe2e4c0b68177021e2e9c14692489057089414a8009058a0c3417a830b06120ee4248878906c61ef44b5882b177e2f045e186b10e1a0cdc4b688e910ca1db44b1865d175e35ac5dd496d977e1d944b68b9a905720ac112829500120b1418682f506160c241dc84910f120d8c3de896b12e6312460c8c4d116e27944748abf175625b68e0849b12d9279638883370aea2194159876d17ae19746b58c4092e71c343198733116e1ac460b482b844a0a5400482c5061a0bd41858309077212443c483630f7a25ac48088fb120623b42ba88db105606244b98abf0e1a4d7c1598bd51ad636c44f24abf80121e2424883b906160c3462488ab183127969af8633187e312c32e868092e72efc9af8bc0905723ec4328225052a0024162830d05ea0c2c18483b909221e241b187bd12d625cc4158bc317360cdc9d391c10cba2eea4b9cbab189a470419b87110eda1974620482b91f621942ba8225052a0024162830d05ea0c2c18483b909221e241b187bd12d625cc5d6882b066e4e9c6b5865d174925ce47d8865044a0a5400482c5061a0bd41858309077212443c483630f7a25ac8e0849b12e630fc62583370cba4e9a4b9c90111da1ac44b6c6ed0bda54224b5cbb117d62fbc5f88be317da18cc38488b70e662404476935f173e470424d8be90dd920ae5d6882b17390ace0d68333056520ae0d6902a83d717bc45588e911e220ac40d88db03d634dc6b58d7b12a3197434141eb8bde19840b7833b03d61a040e1956c9277002418682c5066e1c440c393af0d161db4060850d117e317c6368d6b0cba31aa48dc28d0de1175e388857510ca061c9d7868b0bae31a22f5d3af0d16175e060850d117d1546a4886ec87371aec1cd453b8a8e00241b4901c8773127400480b5093e0c241dc85510a761094796455187721b8c2a88edb025d1546004830d2b66023405a822506121b5437180810482122c392808b052a154229dc3691292084a295c345096319c43c04469868a1e0a1dcc3b9044a00241868309016a1b5437195b3011a0204120848b0e4a0c2c282808b093e0a541a0891107d6246c5688acd20ca35b41cb897318de1eec3c143b9844a00241868309016a1b5437195b3011a0204120848b0e4a0c2c282808b093e0a542958469096235ac0c0891107720fac48d896b12a20e5c70344b1884a25b2234c22500120c3417a830b016a1b5424f95b3011a090423483090dc60204245872501160b1414a853b096210944888f03281617ac2eb4911868206044f2472586fe0e141f28d6d0b4517ae2fc91c525f2167a2ebca570bae30bc5f28bcd18521c3432f81732b5d175e2f587250746175c889916d0c0e084a392cc1309aa31022f5cc0d09aa) (ReplayFast.packedGroup 6 0x171401e89890ce106869c693dd1b4906160e48e9483030f1490540b5879a39c2046c3c71ce1020642d88ed0de901b6293835101661e0c3528478801300241868309016a01b414a80bf048206140d5836106160204046818105ea089478188ad034204bc52b8e7483574e1c8808b3506ed0686004818506c20a5405f824101020c2c17a82251ca204bc4568e2c830b0024184830b052a02fc046818100da0c3480e8a5715b607047ff418180da256a087c38306fe0f9428384628117179c0458c490f4a310a045c7ab030901b60c080b500da521c040808b052a126c0ab810f09223d9c0d08427032e0e5c1bb41a1852a01b400480b502ae043c7b38361290e022c24d818109221b54097869d0b463a5c737418180120c341858309092202d4036817d2956521c040808b0342102c21385e303010686004830d06160c2424880b500da05f4a5594870102022c24d86530842178c15a81819cde04ba036c29500d904d609a9009039241a209ac0f524da3dc2036c0bf09360024120808b00da043c24883b9016a1b54184830b05ea0c3414a818103420dd41a183450356155409a85a3090a22ca09ac0b5052a043c004830d05ea0c2c18486d5077212440368241030206841ba8341035615541a2834304da0204045822505664d5c09a86531ada17241d8898883031b9c34e84d3193206042ce41a180120bd41858081044a0c3418480b50daa12441208361090a068468d8049025e1c9457e81aa8343022c0d0810f092209d41bf839711660fac37281ab081e25ba0d5c009048201b40d0849107720c2418582f5061a06aa13ac0090482020424883b9016a1b54184830d044a09d41598d6d09a64232159c00906120c34a55830b016a1b541dc849104820acc03681a1021e0bd41f583e5081624cc4f48afd03550ace21688a9283a09d6aa8837683d30dfc1f286530b4506ae3098c991fee06040e690fc830352acabd895302fb10b4a0e415f8e2256ba036c1a1021e0ee405a800906160bd41868295044a06ac1a08d6b06ea36c40f48c49130e261462182750f1a312c37289e9073649ac0c0822302fa4eec3c081790d4a49c4036815e84eb0024186830b07723124621863305ea2fb424882c512e6240c0f5c8db0d0907a61dc8009061606ac6b58db10342124417a830d058a09d40f48bab173e2e9c3cf855112e507a6004830d06160ee42488275052a043c0d58d6b1b62068417a82c503d22fbc62281eb0856313410089e511d107ae1a08375090a0e6c935850d0d1107a61468009061a0c2c1dc849104ea0a54087834106ea35ac18482f5058a08940f486e513d212141cd926b044605b428687810e0e07ac3cf8c15183e4fec5c941eb851a0b1410088f111d6206c4528191039a1cca0f4c28d04ea10ac100896b11e223ac40d88a512e6311c61e833702e256c40c841ab80120c2c0d58b9d03d2126c5e341e9892200241858bc907722f541868bd70d6210fc47588a5147623c440d88e9245617cc14686db05ea2f14386821f021e02d436a82c5052a07a40c88137017e12140378bcb0852237c21e854f070e0f042d188e30c5a2e2c399839b0f162f620f4c30d06162f5c0b6817113d22f445ec86e70f1604bc1b09026835706841dc800906160bd418682c5035631245f68ba9066606b491b816f03d106ae0d08009061a0bd418583b9092207ac19a849b058a06ac159804311d230245f08575246d0cd60f58009061a0c2c184810f17562eb43c58213204d07ae004830d0616068414a82f5021e0b144f48485073605b424d81eb17562e7c19981ad246e07a6427883103d107ae36d828d008607aa13ac8b70d6230620f5cbe1171a2ff410f8333035a029441741ab83562fbc60c8c09189a06b445b8439087d06ae68e86b10f162fc421f91c7246d0686004830b061206840d5849b176506860048309061a068463e849b008633da0d0c3b900120c240d08c7b07720024184849b008633d20d0c00906120bd40d08c710086126c66741a183d60684004830918f21c3410f86db0d7613740048309058a0a3413a8335030e213442888ed120e04c43c5843f0a7627a4242816d1082029424d8cea8a770024184849b19f110fe14685f30de509d6248800906120c34162853b04ea10fa29dc10f00120c2414a839b0086126c628443f8936010c67c42758e1a1e2c13a93ac83d712441dc800906120bd418682c518ea340c668828d0e1a14ec683878b087e25b40f5884c8a77124400482f50612334410f83b91a061b6c08782c5052a27a4242839b02da33ec6298335030e0294a6a443f8922002417a830919a20ee468186b1061a04c413ac90103d723b415941a1821e12441dc800906120bd4162829503d6068413a8c751a0633449af86b10f3e52440984275852a002416282f506120ee4248810f03d6068405a86bb04ea27a4242816d073610fc3cf853b26be0a342f788f111d6206c51d88a5032204c409b8cd324e201bca08453b98e22e44627443f8d760ee405a800906120bd4162829519b2342c10f870d0dc210a462d8187109a214442a887b120e153c39c862d017e1b540378241087e0e1c2d1439b868a148c3c188bf036a02fa13ac6bb0772002418482f5058a09d466c8d310f1a0cdc9fa86610cba2baa13ac79f0736240447d88ed0aea21949af8c7f18e2))) (q (ReplayFast.packedGroup 6 0x5a246fc8b31c42388c46f81d31df5237e1f2838325a9233e0eb90ea91930dfc77f88a92415226e44d88b39e163bec1bf8eff1152011a44dc89b07de0f947118e21116622de440865291673bf444d94f513d5226e1bf8eff1df622a40ea81d31dfa3bdc9c1889b0ada2a8c3238a92915b1cf43a48a5e91571264541445f9df63c3c77e845f0e5a3c2c1bf8eff07de0f944548653113706f40e98ef91dee0ffc9c192b3025615b443691e50fe60baca2a445f9dfa0dfc77f83ed070a3bec44d81bd1152011c78581d31df23bdc1ff9383256604ac2e5856d10da523c596959d0fe63b942d08f0528aa039c22f48a986fe3bfc1c083c11e01226e5048d7907de0f9432948818e8a1d5c52f487ba9ea013a43cd3111ed121de136825f035121561fd86530ca21c9c2b094e4909f05bcab6470b810e516a347c3430249154e35c870b0aa61a3a426c89b10ee4e042724843898a037a418c4072b2120bea7b8216905310bc58147358e1a061a392c30f06e1112e035955a80cf019c22546679c463df4733444b804e0404120844b013518ee1f8845f263918de85081208b7f102c8ef4571807616fc1db451d883a16d4a3b408d811a3eea277c4f509de13fc552408d811a3f0a226c6211d0902362268fc9011a0f4c3338fbe889b0f64046c08d1f8211347e595990c6d13ae22d84ea811b2cac0468fb7089a3f2c39283cf039a3efc2b883fd06f614747e6942f1f8a1cd433d863a8e6b186431c88c71de227dc77a8fc68e4b11347e58fbf2b363f2228ecb2b1f7e14747e48667811a3edc2268fcb0ae20ff40c7927d10d62044aa38fb88a3b0f3ca1f8ef0811b11347e5808d1f9a14747e0866716563efa333ce3f1c7a566c0238fc9077a4cda28ec44d1f9602347e6839f0cce3f243468fbf06fe101c2118ef1009207dc02a89c100ae00cc28e86ab82420d4433a86a58d4a19ca28ec5430a3a2c8c1fb86a58ab61712346c3bf008d199e2268fcb165e18dea278fbe811b11347e5808d165e3efc023863707823f0231bc08d0c6e18ee5c48fce8c6f02342268fcb03362cbc7df8047077a50bc7e2863b0b7216cc32c84df0cf63f1ca0c933f08e650cc29f8fbd002a0f9c29481d10c6e0d447c5463b877a184c92b86fd1f8e137c7e7408d889a3f2c32c8fc90c763f04acd8fbf078e3294778808d23624ea231dc44d1f963f2433c86191c7e38f42d4863b1de20f0c33381e50bd518ee0de81d11f7a11347e58679080a02c4a0c88711f8a232485a863b1f9d179e0189278889b11347db91d3077a3ee40e0812b0bce3efc1ff8a6b07b23f222f3c3d323a511360e991d3077a4404299868d1f9a102c71f8e3d1de2179c7df83d51656165c56a8fc91f82193c328842f0d9e02c439384f325ae21c47e2844d1136100c46e84e88d1b3bc4344c40b220210840fb93a92b4d179e0e9840b1c7e38f488084211f7242f42f581ef03ee3f34a5e8fc50d123f1c08c94f704f2086494b829b1f7a221408381c50bcd1a261ff837b1c520e4c4318fbd25620e34a188f650ac210bc120849b1f31071e7b781cd295106560fb81950336270402b8217000e00540e345eba40600cc10990bd29ed179e5cd803f16b5178e175807b0761175e19f87c305f60dc22d7c7c528110446289809f022116763e184f324d1159e14486b527324a0c304428f80ee1e8c9ca8257051d155614e870481af1c8c06b8af48aa30d1459d40e186e2520419f80e08a9f0d34a76453b8d7a0b7c119443d885201e421e4521846e4a0c8eb451586324a12230c515067a159ca4e8895122510fe1a987c927ba40e221cc6cb28fd10b606882ba849f1b2c14b824e8857021c18586cb2641109e106946487d722d441c43b9860e20a21d8c6bb1f3620ec3f18889120e10ec3468734873756847c9865284d70acc08e8e5e845719340e985a083f30f049c1411d9cd60474134826704ba09ac0fc853f22023a02114c3bd270507e61148e7d0d5608a413481f9079a171408e826704ba09ac7408e651c9e08ac2a59100845739dc35382670f063a340c68e870c4219ba0c6c67d031907e608e826904ce097413581f884530474134826704ba09ac1ec81f9a3a63a0208ece55008e0ec473583bd07d61a9c133825d04d6089c1158229220a3cfc23994330a7e0f9c29492df0f02047437e90d703f24f8404480be845339ac8f1822910ce0ef41f583fd06f639cc73b84af084e10ac43c42299cee39ac8f183bd07d60ee41fe862d05663954355869904ba08a41358225073615842d1838f033610bc0b08007004e23f405f8fa91ce647ec71b84df1c710e6e73591e3077a0fac1dc8e55044a0e6c1fe837b1ce639242578571039a4d34213842b1102210c3f988c7009e137431e442b88323884a1f8e86884f186c72743b9884e0ef472a82b30d561a6431683b90b4607442cd85611cd650bc73981bd1cd610ac398957e88570ff4727861b0c7a233c3f9946d08c2396a213c0471ca90ee61dc83eb9caa566c73e43b99caa08a411283eb0336059c0038e55008e0ef430a8e6b084a120c1da83b887d739ac31683b9079e48e4ab28e210566099c135822711f2502c72c81e10a4200b4abd81208773395402383b1878239921cdc19b02c50cd61ff82b583824bfa159ca1d1cd509d63938a3683570f4c212403d8d5609a4114826b0456) (q (ReplayFast.packedGroup 6 0x246126814b1aae02440438dd71b160a243d1934311ea217c1708d6f060610b49cf8c6485c31e8c9a188f510be221a126cdd70122021c12683031ade0c6c6ec8d8b06564e52126c0871b1609346eb414b8122021c6c58dd7062a052c126cdd3049a10fa0a5c091062a021c6eb8d8b0512374c21f87ad273a2dd4040922506ae319419593d11add02460438dd71b1602446ec87a30d620a2437887a315a1024660580870122375c6c58dd305c2052c6d742e1849a1eb414486b515a21bba126c5e1049a1b346e3424d8b9617bc2f085d51936371c6e681530c8e46ca0a5c7ad0512052c6ab8aa919362b4456d414b892211ec5ba8db3014225aa043c0911b16375c0438dd90296302c12684f31b5e1ad46e982cb1ade26846a182dd1aae2aa464d832d05121eb40ba8764849b021c6ec82cb1ade26846a1832d0e320b1451d824c8297375c6c58091010e376416284fb1476052c9ce8d57058e35bc4d087191a860cb4126c24d1b8e27bc6e9424d8c8e3f8a0a5cdd71b16021c6ec8b75029635bc1638d57155208d601f8c9a8297021c6ec8a3b1342350c11a8d571552052c64d4235a94a0cb4144817591ea056642f835c810f0b1414487a305ca0b7c1668c0b1aae35bc0438b750296326c149890102a2023c9238daf0d2608d415f88f318ca20040ac414b858a0a240a58dc70daa056c128808f1b5e08d447988f51002217c52b8d43049a31940acc09f1181052e144825511ea217c52b8d43049a46ec63240f7885a3192043cacb158e0a54043870b02b2052c053c0a7017d02466eb8d8b05122b346ab809111e2206c0ba829505c233e407b82c5268e371c17e8dd905ca0b346058d6f010e2534a79870b0d26326c09b85e929964c7c6a142fd852a0b149a38dc705124e7455494bf1816326c09b82cb0bd227a207bc2e119f22b346ab8175052a375c6c58dbd0f5e0bf49ce8aa9062e302c64d87cd268e36bc6e384d70bd203da17ec2e119f2375c5668d57012223ac4528d8b1b7a1ebc6ec87cb0d6240e417e83151ade302c26c892a85c305d46eb8acd1aae024447a885f1b1636f43d7825305c60b846ec939d181505d60ba8732849b268453c8dd905ca302a0bacdbd1b162dd46eb8acd1aae024447a885f11e620043d7829302ea054467c825305120b141718abf1bb23194368809f118209320bacacd1aae0a4c6de8d8b1bae024447a885f0f5e094c16292470dae12aa048cd8b1b7a1ebc1448acb158e4ffc6d786f10dea1acc2e58dc715b6326ca43829302ae02140488175034d2b6e1028dd2959b375c6de8d8b0f5e52946eb8d8b1b7a2b343d78ad191ea217c1294acd8f5e0a2416d82df058e33e46ec8d6f1342350ca5288f510be295a55fc2e31bb20b241708d6f18160ee6068834907712aa618b95a494f30c0c2164a57865a0d72503d2371add24060a8944290a30a64106836e8e67281c64d41a3853208341b6413186d21e2416287c50f8236f46e98dd90d7a04c467c863310a229e46a18c0b05f235bc386873312021f7409382331b8e04dc09c81a3193504c635e82c5061e0bdc6058d6f09b204c448087dd2992238c03a8a5690a31af4162863314f2302c17c8d6f246e1c34428928094f313649f6807500f6295e5ba84971b5d290e196835694771eb46e94a3785220c241b64a07807e2dd24fbc341062208241b649ef85120d7495095a293d3532c4f2cd6f1342350a4e6c65f05622c64341498999f20cfc1a08d6f1a8606b48004985884a40b2157c6b70f2a0abc7cd497b8d9215524bbd30300b125ce14094c892df24947bb496d80ea53224b5c6b71485211e04f884692b719bc0c186729277499c2e28385004923268aa9595215122ce02580e501be0fdc97d830321a918ee46488b287e70fcc8f3459982ee153a0bec75b02f9019e53880670b3105f6a0e863b02f924ce6f88df30f463642492c0e90119246e3b584190b5227340584443a7e6531c221874692270f04905491188923f4499d490d8dd21b9c1d94903a3b2500a47ecfd108922a349da48e380f63e6a46fc29f054212a231fc63f0c8a0fda464c8c919ca1e2c67148c98f2e1e4469748b39a66339c3d18d309153428c04a43f389760fcc0f3489ba6a2488222fcefb08be232243dc2910532059a22fc37f1dfe0e0478083c106fe3bfc1ff83ef07ca0e1400e8e231c4221ec1c6886d0fe6117c328864d257a06f4440889a88bf21ec1bf8eff07fe0fbc1f283850706388c710845f0ca622043668efd0d5a1d0c7828ef9038a567222fc37f1dfe0ffc43d838d10da1fcc78181bd0c8e013c77d81d508be42d49bc487b8ac221ec1bf8eff07de0f947118e210ca2193418888ad06e64e0c0e9856d1ded226e9bc804e90f73be445988df11520dfc77f887b1dee226c09581c11df60ffc9c1838d23ca172c43690d50fe6075402782dd1df918e630d81c30c71237e43d8ef706fe3bfc2b688a927063bea43dc87b1df6074c464487b91be15841bf8eff07023c041f783e50706388c71083ff11520e34431886f10f6055c77d88c9032639b49c1943b240202c43298f0d0e2619ba43dc56106fe3bfc1ff838d10da1fcc431886f07023c041f283850046003c1c18e231c42058436a8efb0d5a23249c180b11e1a33cc3a287431dfa4de443d48df9166237c1f783e50046003c77d81d325a6) (ReplayFast.packedGroup 6 0x5cc1588d6f1aae31944618281108d027e04881270aaa172c04f807f16ea0a7467c814d01ae25243008dd31b8e37341458d430562057445e8dd924fe0c3417d8d571ade0a04091428b86820b820aec6b90c6205cc1588577117a04fc4258d57246e0572117c6bd027208cc9bd94ca82bb0bd46b7414d93120dc2093c09f0f8a049c4c241318c6240d2093c7c51b7a374c3e08dd90f12027c0938d5706160c246058cf909b218cc29c8736824f01fc5ba82810261027e162807f16ea027c3e08dd9024e355c16982e91ade33e419f81a30469049e04f8dd30f823764162829d28fa049c1b6833f1ade0b5c67c815b02a2371c64d85e50dfa4082093c2c528fa027c3e28dd30f8237641b280d70346055c67c864f084a03de319905e813f0b1403f8b75053a02442aa837329020dc42e58c650682027c6a180f71aae10e4a3e806f026e066c64d828b02de02e43ff819081ef0b1403f8b7506e608d404885550b96083410589490c02374c67c8d431b8e373409f86310d8205cc2bb40d780fe1cca053c30b24c501fe24e8dbd00fe355c2158009181602a40568c650a5e36cc2888497017636bc4ef84d70a0a419203fc49d1b7a01fc0538c9b04fe035c3e081311bb21af43c4827f0916125c6d98daf0852135421d83b10bc6220c1698c0b245635bc3fe80f681af035c0538c9b04fe01fc24e8dbd053a125c1b8848b1b5e0b146d986c31f3620ec44487e12822302c26a83131bb1035e0538c9b04fe12746de834106860cfc6a18c651ade05bc24b848b05fa36bc6d987fd0dc25432053c0a70122374c24e8dbd053a155424b89490c02122c6d78dc71b9a36cc06b8375041608340cd8d430cea109467c865f027e42e206bc3410686350c63288930561029e03f849d0f82376419c89850f82376419c86bd0f12374c24e8dbd0916125c6d98daf0852135421d8889120a1cec2c38633024e35ba03fc49700de36bc03d8c0b00fe1f04189883c80ff36bc03d8c0b0d8612746ec80a704fe08bc64d89851bb236bc6de84d5061e0be467c8d6f0e1a01fc6e386350e7223ec2ba92371a86082c212864f223d01fe67c8dd91b5e36f426a89491ba610941b48633223e01fc88c40a79b5e01ec605806f093a0d646e380a704622614098830f1292326c09c8cf8814f374c24e8dbd0f4a36bc26a86c3014e08cc3f189070b0e35bc17c8984814f02446e98daf053a2b2c56382c505d20b4c19c8cf91ade326c19f80d706e216bc6de842509aa1bf4053814d1fee18b42ec91c51b99053605390b3088242da053c14d02ba029a1accdaf0d8602442b083590aaa1e243e281311ba636f431784d507d610fc19c8c9b0bca0e2a21fc73727d608ca1f5c23113090d6603d8c0b0d8610fc64d83390c02374c6e6862f07d604fc67c8427061e0d621f5c23307d646ba21fc06f027a1b0c14e848b017e127437e8db3015236f441e8c65058a1ff411987e3112d0e2e2129181071646321acc7c513090ce616282e905a633e46b7820d067e296a0c5c7a706ad052e965851a824f0bdc67c40918d8e371c3658d570d9236bc3628dd90d261bdc0488b75024e362c21f82c505d20b4c1758cf91ade302c19f82bf10a2319464d82fd027a1482093c6cb1aae02445ba82810d9236bc03c86f70df208743638dc70d8a37640c582df274a20cc41d87e32456222423584831b7a13543d483b081231bdc37c86cb1aae1b246d786c51bb212742458dbd1b66154c63287fd112e217c0938d8b04fa0cbc16f809106b1049e3648daf0d96355c2a98c650d8a376437b86f9093a36f426a848b1b661abc17e93fd00f6302c3fe888f109649fc44a85110a5e1b8410e86c71b8e052c6a1833908fa049c12d8cf902de109c64d447d84fe08bc64d9031084e11f22a9c6f7093a36f437d86c71b8e1b2c6ab86c91b5e1b146ec86af0d3202a42a985991a8615946c5834328e60b14378827f193647046e68dd30f4a17344e646f1824e238c67c8725181515963648daf0aa6122c6d984290dc21b146ec86f70df212746de84d50d96355c10e86c71b8e1abc13e82df012214ec4e488e3207233e460583031ade1c34793856520f516663648daf0aa61bec37b86f90d8e371c3658d570d8a376434c86e3029616646c58c9b04fa04f429d45538152122c6d986c51bb212746de84d50df61abc41d8889282201bc05f447d85f2281c67c443f8d96355c10e86c71b8e376435d8b7500f20a047cd883310761f8c9158801111210fc23584831b7a13541d887a51ba511ae5ba86bb085e2b246d984a30dc210a4050876f08da50442998553082a12bc28d84db259510fe36593991aad062e51f8d570502087417e810d065e10fc6d786c9091e11f44248dbd1b6614bc64d86e10a2211ac6ec82df0f5248948d0885b03162102235c2810de21fe4818807518160c6c67c813906aa216c3ee889108d608ca378c2c505ba0b1c6058d6f09fe2d9221fca3f1aae0a04361852123ae1fec93f8609274a0b6c1638dd919f235bc362891712ce326c323813d1b8d0bf604f80a516ea122c6d9414b947e0d0414e85550d8e052c64d82e184160dd20a5cdc70682355c0c4813d02963fdc0b1824d84120dd20a5c5e51ba50246151849d218e36f43d48dd8810f375c6c58289010e052c6ab824d0122376451d934311ea217c4438a4313c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1714136886111520bbc7ee8989a53a3d12435c1bd018a0fbc7ce86710cde2184104886b11521eac54f498591860dfc115803d07de0e141c082610b8a44fc7a2473987de0f9432982090ff108ae1f793df07ca0e141bf8381147e07c439c826105421bec2e28a5f109619bc389822a90970f941c2837f07061fdc2d092d48e730fbc1f290c70e0a1b1c32641f184ba1a64382403d87de4f7c49783e506fe00f42d38671227e19bc97d87390bb217542e68b2913b229dc10387e5272628140f88a9e8e7300f42d3892f07de19bc97d913f0ce24f7c1f2837f168229cc2e785dd164a275410387e52726280454d81f192e60b24756403d87de4f7c49788c3018a0e141c0803d1666080c2e28ed304d2262201ec9e30d1224bc461838506fe003c1c0884b044a089c12e826704d23ab401e85c506e207c439c8a6e90970fbc9ef80c5070a0e0442582030b8a3b4c130826d12b627a44c28b2890970fbc9ef83e50cde212c9c9897323bd27a6062879f0bde273c4b989dc93c724bc461838506fe0e0475a89e31e861f641ed859f0406279656085ef1385278e1f793df018a0e141c08b3304061714769898984c209b44ad8b25130b25cc1b887f892e70fbc1f28385003a32ec389929a925f230c06283ef06fe24bc75d897327be3b024b9c37f07023acc373896b8b5219f4599494d87464502497c26b0e6521ae1f6800f00421c4c97d92691152026c4358a8e92571c4c42c4907837a03145928907153624ac5a0879716961c4c97d928511522942495d47d0d8a294452f87191151241e106944713aa04f452848c38f9a230a482c3ed07ca125c24e850092030fbc1f6829d1dd20dc23fcc7f9168a2d043d18a9a91f7005c104920291870dfc81e48bd917a2c4458b879f161923064c589830f3e261a45ec8bd168a1eac5a748bd8f4a1e845a048b795662b143d28abc9153031416389e714e61e6c3d68a7f293229da179c727018a278c1798a510f361eb452e949914a92296389885916961e5c5a04897948a1e7452e4893941a28043c98a0490b321643cd87ad16a522463c98a2e911f223c3cd87a716ad223e5a587911689220e022894290d7470ca5a4859954e1e4c54f4847808a252a3fcc7f915461e7c54f47f98f5a1e9c5a747378f5a2c42378c403296613920a4c3ed06fe00840738149279e44a40778fd682930fb41bf802101ce03e407693cf1fb503161bf9049029241fc813811d0de20fbc06283e50ca2162c3fc8847078227b421087372175211e08e86f107de03141f286510b1615842e583bd0bf656a49c1886b227e209c00b8ffd20264204901873717b51bc6813907b029241fc3fc811d108e00c41c09575018a0fbc1f283830ca2194c86a85612b52218c43791a50de21ccca1d90390e2607142829102908f41ec22f87f9018a0e1400b8381240627044fe89fb0b5242020a4c381204e211c0a49575008d211e0a4902707ca0e0402392532b09031e15580c690830a6414540c5829203141c09057204e0754a27907e82930dfc82440c5a04e05244208385018a0e044fe82070ff6418c1f2842107b241ea0a4c01724060dfc0a49049077a0314813884120c640e40de838507020ffc9c185cb0b82553c25a84991ebe56742f085cd166d1fee2e5838506fe21644e885e50bde2c844238b368293418c1f28420818b409c420906307de0e141c0888302921fec0f8867104061714130826d018907c61f28385070207c4210954f0b8a126442547fb8292409c1bf9163111e07dc3fd488f86fe458c00b92030ff71fec9c14149a04e418c1f2837f002e172c44792030291223e83190270b960f941bf81f7029310841de81489107409c83183ef07ca0dfc2d3913f0ce2081c21083bd1106172c0a44883a04e21041bf88592706458a42cc38506fe17542ec85cd13b2211c4e748518baa17644ec484b87de19c459b82070bde2742423c6c70499210681390632a9e0f94210801708be480c10389d5100300fc3ffc49b12851fee1c095748ff30e0482b47e182f617223edc6d102cd1f361f292528f971b5c128477d964a273c2f78b288e77120429847398e7227ac1678a348e730b2416389e28de30fbc37840038006050239bc3ef07ca06f40e581c10ca640e475088808e670fbc1f281d5116d1bc69ef8ee28ddb1ad437644e7809e47c427345e38d9a166a2efc049098656b22d7c1c329bd16660e68ff68b0f103422783c9072915de02584bf0fb5159634b95488ab3102ca3d45538a02023c28345398816357a290c0f51ef5092e492824b1f41144624083ba8a0b256c900866e89b3109482e44c1800e11c41da447d8f821552235c4c128750fae5a692e887630ec41f58d190f26345221fc6e3094110ae4978f3087d71e643d58d30876334a469687951a250e2e08e8eb486b309b42e28f9c8673226c207839885fb0e142ac42f98b8a171c2ad877d0ce50b8604c88a928f909362d081d30b3508d654c8dc11956177c6fe415d8e261b143d9875e829b0ceca8a41278506568a091c07912e5035e94688e281730a24ad192a11485027e80381c920bd024626292ac80eb01d416e8f9b107649fc4008859239602e203fc29d024e027c03f8d430682093203fc07f16ea08d404f8091024e155403f8b75053a08344a486011ba60dcc1ba8dc71b9a0bdc18483430dbe) (q (ReplayFast.packedGroup 6 0x2e6c4b788fb176125be500837f12de066c5cf496f94020dfc5d08a0107da0dfc011802105ea0c2c0718983173e48cc4b74b9b8f9a00f41bf8b9b033a23ec1878bb387ca2ec69298f028fb7008c00786cd0fb52ebe47d8f0295fb0c348fa47cd818a00f41bf8afd0f9a0c3a5d0cb8d173f421c5d04b8d83361fda5c5c03f12952d961f7881f8682207a57ec851033a24be00b891f93823c0a428d14d0cf6453a295c13f21590bde31789f881fb03ec07e837129020cfca5a419d818a0fb41bf800f00420dcc0ce946506120bdc18880e30a560dd414e829b16c914ae1bf80170a5506761bf8017033a0dd4295c34115f906761b9830f007a0314011800f04ca097414e829b0522067442890830a55214684187e5941228143cf8a008e6b27d44e58a1b148a08bc58b463581860232295c38506fe003c1c1802106261d1c4ac809302110c969018f02861f24bc1878325062614ac500804d130514ae01e80c506fe21445c6432586fe0c9448f9042864b0fbc187892f064a0c2c5cf803d018a0e141bf801707022d145a086350e6a1e2c2cd8b8f00a62d2c34982030fca14aa48fc03d018a0dfc428c67f20891cd64978325061603145cf88bd061e00f41c2837f168a2d0431a878b0b362d2c3498b8a864b03145cf88bd061e214449783ed00420c9439a80e301be2e3448f8b4516821e2c5a58bad8a46263248fc92f007a03141bf8017221a0d9c110867f1e8d1cd60628b9f11821cd45d546358c6a280239ac0c5173e230418788bd0e6a0134500473586fe00f406283e5001e00845cb84210e6a126c04a473587ca1234210430f973e24bc162803d018a0fb41c2837f001e0084184830f05ee0c4407188c1175601bc049809b0536485c39a910d041a1df45c64735818a22f45288b45168229cc592878b0506247c5a58833068a15d41ba873511f64a9c4d34bab86fe25ba5d4c00f0042024c248809a973f24bc01e80c507da0f941bf800f004228fc2aa829d218e1b245cf830f05ee1424071809b04962e9c5cb8982973f1554363829d218e28fc01e80c5173e0dfc5d38b970c6b2d1431a8b24974f0f945ce46358046003c0b4837f0c6a2e86a2590ac973f00f406283e506fe28045cb8b9daa9e1264210492f86fe410c062803d06fe24bc1b980170cfe19f48b289c11e8d24be1b9837f173a23ec79c8373173a23ec104820d007a03141bf8b9f125e2d143968f46925f0fbc1c28381125e2ccc2e086730e2605743af86cd0ef92e7e1b98b9d11f60dfc7a24b9d807a0dfc5cdc9a5140124be497822b164a1b1c2aa4b97a29a19fc8a549a5a25a07244d290ce972727745628b2d271229625c8cb250c6a2d123beced30ef92e3e1c2837f0046003c1bb859b04860582177c3850702098414c85c505dd2e361bf90429717148c2344935853a0fbc1f689351d160dba5b2c09312de23025adc79316512d5636784629687294452a879314b92cbe56d804512592c660618fd6961700fc4964b03aa9604e409d8a4895fb0d0c02c8f2895eb2a8c06283810ff22a6c55687a5152e2bae54783a309062a2a571c0e304952b6e54186050ff12b463fc86051579211e4238ac486970d2c95149e993d22d3c3d78b16959b008c007858b02cd00f601e8acc95932b244e54acd86fe405a564c7b113a92b1e16380791f2d2afe2468adc95332d4c3c88b4e94af1b8c1f783e5070a007438c8cbb2799290e42c8a9a94771e5c5a549e3940e278c4ee4a0793aa0a6454d49fb8f422a3a4f4c7a30f522c424f1c79f13b126261c28381152e080c4df4985966e1784590497387de0e141c0835892d700fc4a1485187de4f7c4b5422b90a208ac5a0492f8b9a174c4ea49078dca1c4c52f453b84fa14ea461c0791f11177636385a082930f6c4e1403d918624bc01e826b07020e142e080c507de0f9400e896b0292194495e864d03a617744838973164a173c2e98b41122e27524b9c5cd0ff6175448b8b28920f06f4062896b04d60dfc895916121c63fdc8a98907080603e432f91d528a917761f783e5118624bc01e826b0292194432680c512d600741c292bd070217041bf8379002e2ccc59085dd225645848719153080603e41c9897f22b6262408345dd8ff6178448b8b3682930fbc1f280c5118600f42ee865321aa25ac4978383287625cc0a4496b87020e142e0837f1d663aec4b58ec08293230c062803d0bba435443583ef07ca194c3a1814890d7008c0078a3f10a725240b0414987de0f9406288c3007a1774329871907020e142e0892f07da0dfc010889302922164454885316a629fc2ea912b22c20b541678fdd0cbe263c52e80e5145e0d349d5485386fe1e4c4358a770416214c51448a9966e1e4c59e486b86fe1e4c32e89d90bb245820a4c0c5118600f42ee889307de0f94329871921aa0e041c285c1125e0dfc5a08b33169629cc3cb8a9b10a6289c1a0820b0fee4eac0a4898290a706b433190e68bbb0e041c285c106fe093432386c70ff2083447d8f4505e71fec177cb41166608ae2ee89d4807b24bc46180c507de0dfc1c093df045600f475c898505de14144b98f910ff10bbe4c288c306fe08ac01e8eb9070224bc89583ef27be03141f28385003a005c32892bd23a219340de9153297e3fdc39389070292100ca2a87f10fde214c8f782f314a608c48ad8fa510d6) (ReplayFast.packedGroup 6 0x2b94447848315fe10a421b888b0fc6272450488c3120a49344a58a7b058e18221d0cbbf01890de603883ed07ca124c24c8500863f06bc35c8185018a1ea43d38071099a13945288b0d090613d457b8add085210dc44587e3274a12744a141af830a01c4272819d007a03140d787f917722cb43d38b24835f0e141bf84fb035e54b458287af165106be5dc8b050f622c920c2c19d007a03141c2837f035e06142d18bb90d9a1fe20c2c19d030a2a4a121c795154d06160d7807109ca067401e80c506fe0e0454d818515461fe43179143215a090c4df813d027628d44a689ea848706740628a9b0f4a2a3c01e837f06f21264a178b96830b0e141bf838309f62a3c3cc87ab154e2a7c372815d0e8e0c6c75e818513d506be2728023001e06bc121831f06320c6c0b4424384860c7e0ce81af15262a8c35c813700e2133427280c515361fe43d2862f151e120c27a8a8b150e10a418f85cb0af222e44448436863f00f4062837f0a8a2e5a121c07109ca067401e80c509f62a3c54d87990f562a9c0ae8a9e835f01c4272819d007a03140d7824309f61b343af8a8f0e260b8655387991535090e0ce803d018a0e141bf87f912921b1c48289bf165e166a0d7c4e5035e0c6c0e8819d007a03141bf83811536443456d8af5220d06be272807101fe067401e80c5070a0dfc1c089eb035e2a8c17082430b362b6c54d8af50c66450a170caa3018a008c007831f02c2252454f878b06962a9a0d7c38506fe500418c8b8d173101c6272819d007a0314011800f05c201c4551876306320c6c0d7816102d21b344a4875d12562a6a0d7c19d00e22a8c01e8763063622844f54071833a00f4062837f00e206bc1bb8a9311921cac8af8a9b0b9a17944c441af86fe031401e807117962e3c5a8819d178a2ee45498379137e04f409d81ae86f318043058a9b152e2a0c3d28aea835f27ac18a8a3480e30314393819d0ff2031401e8b8f06fe2d44393819d06f20e0c54d87a5151e120c545886b062a090c17f8241093a27ac2318a61093224b43198a8721ca2a0c8aa8fa7074a0e8426d84cf00e206ba435c19d153600f41bf8023001e258488681d110d605a24b0c0c50046003c4b08adb1506182c0b349618046003c57a83a302ce180454b42e189ca00f4062837f05c22d444b08315178a2f1c0e89240978f0dfc062803d17962e3c3d487a7070a0e045dc8b0d164a29442418af7027a275424c8bc9157a080c5e34bcba15a1cac8544bc98932180455e8bc787462cca5c7c37f0702450c395913c92c303143d3803d12c20dfc062803d16a21ea43d38727033a008c0078bc7288a2e3c56887f913aa2c3424e8882978f0dfc062803d0f4e008c0078bc5129205a451f819b173228025e2c0c50e4e22960ce87f885c313940ce803d018a008c00782e1178a1d8c18c831b178e05a436688a50eb92f1e01e8763063603141bf8b9f140a1eb45004bc585c22f060ce8bbd8ff20312563c38506fe04e409d8a59165a14ae36a85a285c313942958ac7087a0b844a6c31528f90b8621e80c506fe003c010838114b22ef446188490c02182c5a28b39158a1ec458b849d091e120c4a582e115ca2bfc03c83a31f3d230e01e8bb9165a0dfc00780210d922b944a6894b11860b8403c8fa70ad61be47d2494d870a0dfc1c086f9093e122c1018ac515fe2ce42e8894c977b296401e8bb9165a277409e837f1fd9230e4a5837f001e008457282e111852ee61c2837f177110f601e80c5070a0dfc21e89490d8e27742cd8605168a1ec458b849d108d10f609b8b2d178229643608bbd162e123c572849d129608dc41d8889090610f457f4bbd977a03125e0c0c5062a0544a2989dd17762efe58b8bbd8f622d125ddc499108d2b1e295803d06fe008c0078a09158e2eec596816902ca28fc0cd8b450c62443a5ddc137018a0e141c1838110d6252455686c70b96277459c888f168a0a140b886df249a1ec40c88a7b162e205410f832b093a120c924894b01422bfa5dcc6c70b452b1e2958a09007a2282295c4e5007a03143b1852b0f360c6418d8023001e1b14466816912c32804450c37f173d14ae272803d0ec60c6418d8023001e1b1446681690eba1c4c1bf8a0d14ba228459886310a5523361c2837f0b36168c30387f691431b1401e875d0e262d2a272c19d007a03144b48ac71772261c27287a90f3a262c4c786c50e261d72272c19d12d203142728bbd1315139627289611772261c4bc86cb158e06744b4803d018a4ecc4c7879b130513964bc8bb9130e2b1c0ce8969007a03141f783e506fe003c1c18021045a09f45dd891901262efc4c587630d8a0b14231875d276625c45408719131e1b0c03c8609063a25943cd8fa71f423dac41981bd080212cc2ba84e52056228430d88cc977f06744b480c5177b1e9c4c14bbb977212744c34bb9833a25a45dc80c4958f06744b480c5158e261c5dcc7ad13052b1e0ce8969018a2b1c4bc87b113052b1e0ce896917721b14371838506fe003c1c1802109e6127404a89711232151475a874714be10e438c8961158e25925dcc0c507da0f94283898b0a121e8c2478986925324a401f89ba976f2d045a5878b16892ed601f89d497631e545a04ba185a240b25cdc3ed0d92043a4b7c7a512f11f367198746861f123c04a419d861e00f41f2819d0f9a))) (q (ReplayFast.packedGroup 6 0x1e9454d415d818601c4073800f0042057418ad4d3013505760ce831f05a228d455180c300e2039c01e80c5070a0dfc1c1831516a20c8492686c9150e13740ae431f818600f41bf86c50e26241c1bc875c85a3030c03880e707da0f94007802105a20c7c24b85090136136a18fc07101ce030c168800f0042024c26d831587da0f94283848f0a110b46061807101ce03141f6838507060084365924d01c603a40c24243808a27720c2cbbf0f4e1ea458640e9818601c4073800f0042127424780951755030e0ce80c50ff20c54038834b05a229dc16582430042039c1f680e3018a0dfc21b87cd238626ac0618e41120e03a4368818485a30c541218bc105a210f411286d1120d0c560ce80c50ff2067454f8243062a09ac48386cd0da22a4c27285e90b9e2622168c07101ce003c010857f0af1090e010807101ce0fb41a580e3033a03141bf8853153e2a9c3c58aa30e6e0b44121824a85a306744298737146a2a7c0628aa70f162a8c18f807101ce003c01084f301360b4239bc0c5033a214c54f8aa70f161cdc5514853818a067442c8a3b10a5047e4e0811e90a703140ce885916810616073837f070606143678ba908c503a603880e7070a0dfc0078383004203a4279874714aa026c570807b1c691f3603880e7007a0dfc00780210ec603a42798a5501362b8403d8f96869701c4073819d007a031400780210696216418f88530f9a1c6426793e3013610f45a04853818a06741a58a42863f0c7c44f434b833a03141c28383249a0d2c42989e9153e27ec551485380e2039c01e83ed07ca0dfc0078021099e1b3c04d850302110d2e03880e710a20d2a18ac0c5062a2292428c3ed0042038c5d680de8f9b2a643d1879716ad0c562e5831509ca1cde2bf802100e2039c1f6803d099e038c5d5457f807a133c038819d018a008407383ed01c60dfc39b857f062e09045cf89ea8aff0dfc2bf837f20511cde11286d1120e0dfc3cb8a7f059640a4353c2250da2241c1bf831704822e7c50644e580e2039c007802109ca15e604d8453048701c4073800f0042026c367819d007a03143ae8ba90e260c7c1218a8e89cb01c40ce803d06fe0e0c21e8a3505061adc1688763058a4ec4475927f11c62d5454342d1818a0674038826b06fe0b445538795151e13cc543807b1eed0b4638986e501ce0fb41f2838506fe0e0c010874714be1b3c543850300f6470c7cb80df05a22d1c530443d818a0dfc1c187af0f2e1eb421e86cf08c613cc586443d887a136e1bf810900e110f603880e707da0f941bf8503087a3ddc07383ed06fe008426d91c301be2d1c2728579146201ec532457985962c62272c99300f6266a21ec3ed07ca039c281838506fe0e0c0108759087a136c37291c3249a1d1c06f8e41134e030c53944db95d201ec52e443d870a0dfc1c18e350f990c5603880e7033a03141c2837f001e0e0c0108a9f086e0c542798ae101d2295404d82dd00f638d471984da81d30314038819d153e10dc2798ae101ce00f41f6838506fe0e0c0108225099e038c53b82cb087a03a44a380771c6a136e3a38f9681d31b44112838506fe0e0c99087471c8603a471a44cf8da21c64180875e887b0dfc53b82cb20520dfc21e4315818a01c40ce8a9f086e039c01e837f07061d8c18a86cf08c62ea421ec31704821a9a18ac03d018a01c40ce8a9f086e039c1f6837f001e00845a088592766470c36880df0136092a0c2c0e7001e008404d837f01ce0fb40108ae282bb01ec7d0407182ba061403884e5033a031418a87f90f5a1ebc27d8b0c862b05740c2807109ca031418a84fb086f15e4588431582ba2f020d7c38506fe48fa0aec315030a01c4272803d018a06bc27d815d074b133c3d8879b163906be1d281af030a01c4272819d007a03141c2837f0046003c21b831902ce10f436387a710a110de0628185074a0c540d7807109ca00f41f683e506fe10e4a2985530932269421b843d0f4e250c4ea8045157910de50487a714010e960d78071074a28fc0cd8a2520350e9606281850312136c4a481af026e01c426684e5063210f43d387a9086d0c5639b8185018a13941d281af062a0c6421e87a700e2067401e838506fe008c00794450d8e21462cd890515a2250c3f1c04513a91cde4a48185018a13941d281af062a0c6421e87a90f4e04dc03884cd086f29445868b250d8214ec27a848310762b7457b8889085210da18cc023001e214c0b4431589ca01c40d7819d147e0c5451288f7203506be03884e5035e0c64a3e8101049d0c660d7818500e213940ce803d018a1fe406284fb06321b44949831e8d4f2e7c50241af833a03140d787f9035e061403884e5018a13ec300c5790e6e2c322bcc7b10f5e2d0218fc31f163a1e5c588431f8f5e1e745a941af863e06bc26dc03d074a0574272807109f6061406283ef06fe2b2426789170c0228943378850899f2d2c3ce8b0c874b1b8c038838506fe0e0c1d0c74706f33ad451281f0835f0c7c36284e500e213ec0d78561030a00f4062837f06f21a9c748875f06362c0a1bcc6c50dc60e141bf83830e8e297c0ae8719112e04f484e82c714d21e7453f431f835e15840c2819d018a0c7c52c837907422e4c1bf838113ba04f42b08385111e18448dc821721250e86360818504fa01c426684e5018a0e141c183a109ea) (q (ReplayFast.packedGroup 6 0x4f221fec3fd149505fe0bf855c883b1f0cacb43ab880e343a1c9c6c508f90de61a292068633047475140458e4e0112185c4bb29350c261fd93c485eb100c1c94035806a2a22177c4d31ddd0bb62019110851703b41d5424f838a4f02125c37d086508be02289dd002e27040c28aa3007a2d141f783e5070208bc329864d041219c45568b4f0bde010c9c1422f802e2704022803d01420ef490540a181422772091c38507025512050c043158901160628045014222f2087c379128d02be09e8b30814301142678243018a005c1278345045e1e7c17680a114a20bd49d58a731182214431a89a71e32148c4e080ae814308bc08780c50f3e1ffc117810f018a090c022824f09021e7c57b82ed0dca00f408e84cf068a0a2c1b88733058a1ac436d838506fe02840918833107649fc915888911d64ec42e5848d15ba10a403c876f08761434394846904961a4c2cd8b24851708bc08780c504860114127879f05da133c14d829106ce0a2c4a18a51276223ac93f812305a64bec539412382462afa176c0c50f3e133c1218045049e0d140c2837306ea0b1413d829b0522281c4a18a510516275c9d887e511d6519493f896d11810a2e2e582ee845f133c0628243008a093c1a28185045e0a2c022810f077a133c01e83ef07ca005c90182ed0ca6482a176c20d05d90a2e022810f099e0a2c10582ed85da27620dbc017053606da176c03f0936251a145c045099e0314121824f068a0614117c37505320a6c12d89e2821f011411784cf07ca005c14589d90532043a145c22f008a010c560422f818a1e7c55e822f00862752117c4cf018a06143cf8abd045e0a6c4418a06849f2d4c3cf8b4a814f00fc0218930808b029c24784cf053a1b8c121803d008a24041b88267068a297c363824189320c3a022c0a70932011203fcb03139e26e409f89b2808b029c24784cf048600f4120807f061e252424e89e1008a253a120c3e50842133c053829d0cae1b8c01e811d0e6609041c2801707020d2c10491b9049e18442aa8f030d264d548fc424f814e133c1a28023001e005c01086c7119a12749d5885109b6246402088b084830a74117c3e5002e043e14584210649029e267829d07ca005c127841d014e0a2c19240a7899e029c36485550b96125c127829d018a090c17686570dc60d141b8803d023a1ccc16283850702043c272830917361c9421e88cd0c2246e412087a5128627545138281045d0c2606284cf04860bb414e834506e2195c371803d023a1ccc0538497021e003c01080930e4a10f418c81c6848324e41408734821f1b241f6830b0612043c21e8241038d029e062824f116e133c14e824305da195c371834506e200f408e873307da0f94011850109aa2ee40e8894924660c6436383ed070a0e0c010924d014e038c46e896f1305135601e80c501d21e940ae8ad2849f127c267829d0926031412182ed068a0dc4011800f004213542728a3f06160c243058605012a059412744e5948a1e9452844d5845a133c14e80c504860bb432b86e3068a0dc401e811d0e660b141f683e5001e0084280809909aa2b4c49c8b0d00f21394583872b12f21c9421e831917723e3c09f8b0489cb3ecc317867f160a18147d844d58d7a1e9456e894309aa048c03c883b1112121ca088af6883f107c78144cf899e2ef2061c37f0706023c27a80c2899f061401e80c515361e94547848f093a1264543892d15060e245498949099d136e1f683e5001e0084247849d012a142446e44cf808a26fa236c041150510f64fa87a514010bb65a587a516390b5e16b895905b2279a16bc2ed05ae259221bc04d14190e8e4a7803f13c10e865da894286f300fc4ec425b807e251a121c0c50ed2090c12d8bb685eb0a4419f82f506e10d2e00b8324862b1234248884684b71e4c3c68b4e8487031412d848f062a0d2c01e8499093a2b144a58389165a2524121434b818a1e3412d831f891e00f424c849d157a250c07489490fc50c56572878d15b9096e12d878d0f1e2c3212dcb450f322c5a125c21d0ada158c9f88236830b0d4c06287f90496031412d894913ba061424e8bba84b7092c01e80c5165a061424c8ac50712123c572424b818a0614125848f04b603143d3803d05c303a4170425b818a1e9c1a9838507060e044a486c7155a12744478add13aa250c5998483249a1aec14286df02e22bdc53984290142087c19582cd2492096c41988950c1211b452883a315a228fa187cacb16620e2457442e189322af2168c94f00822b2a125c0c506a61fe20cec351163d05761c48b0481d32c941c48adc81871b5c231407b95ba01ec528403d818a03a401e815c80e30e94170403d8496030c371838506fe0e0c1d080c30d8a067403880e7007a0fb41bf80210ebe1c6407189251f2e03b47b5424b81861b140ce807101ce00f41f783e506fe1d8c3ae8a81049506760ce80c300e2039c007802106290676061807101ce067401e80c507da0dfc01082d1099e038c18f8763062e092c3538241173e0c3c4f5879d13e90c3e0078021093a0c3a18fc2d101861b2c11286e300e2039c1f683e5070a003c1c180210e8e10e436e8095093a140a168c0c501d2057644780e9033a03145538aa30f1a2a6a074c0c300e2039c0ce80c507da0e141c18021063e0b44551815d0d96493407180e9151e) (ReplayFast.packedGroup 6 0x47c103818307b6167c562863313d9060e07b820b06fe066c3038c6f0f921f445d9834f0a8207dc3c3411f84aa0d2a07bc3e5023e01140c180f703160da41b583650dfa494c14787c70dca06dc11082ba85af0e141bf86af0d721ac42d18b2884430dfc1c580171e06480c02981ef04424da408189d3020d0aee1bf838b008a0dac1b480171e06014c47d822105760b5c81641b786fe060c1f292530716062c08f80450dfa03dc14787c70dca06dc781428f86fe0f94929838b008a1e243de854105e6126c242849109a606dc147804315962abc555846113310bce02287bd07ca494c37e85cb007e01143c483850702250c4a3894f26be23a4478886511b6258c491820912423c0c31981f70d0227f432e893e85ab082450d428f81521a3a134c65f1679062e08f804507ca23940c54201826e18b42d141e98dc62b820c5c11f008a060c10b80f7070a0e040f487d10f9246e4309880103d2060c08f804507020e1410b87c92372184c3e880f7008a005c24d8541040200fc4968947050a4d7c47a885f12520cac166818a8403247c95441e9823e011437e818281ef047c022818303d203dc10081eb0fa1080608f818303d203dc4df804513aa172c3c483e5040210842a1826913b21f2435882890dde2c0447a865910be4aa44dd832b059a0d5a134c5cb008a1e243dc85ff13c2274438483312a79080608f8045030607a407b821704321bf44df85cb008a1e241c28017070227643e486b1051246e4377861311ea217c24d848d123a3c0c4e2828f00a60d744aa8a79065624a20f5c6fd008903de07b8255008903de4ea8baf01ee26ca0f4c11f008a060c1f783e524ee119c32981e92a9e40b40f58baf137d07ae022835305be1f44a3e89b883d30f9408f804503060fbc329864d08ce49dc31689d50b9607ac0f489be83d701143c4836b0f8a1ef4104934713b227844da89b90d620a0cac741e993aa172c022878906a607a416f82cd137226eca3e92fb0f9107a612981eb10b9060e0c1811f008a09540a4c37f0702167c0a44183823e01143c483ef07ca0e141bf838103d204dc134862d030619342d0822f0d5e09542cf83db157a2b0410081eb11e109a60f48137023e060c022825506fe04dc1bb83810b3e0f6c55b8abd0c5e4632126c25507b507a61f783e50046003c0f4824d02ca058432981ae849b047c022824d04ab152caa7424d83d2047c1c2837f002e0e04126920303ee23ec2cf83db13fa2af45418ab90ff60a140b88191102e49fc43f853b1472056c55b86b90c5e46ba126c1d303a2047c022837f070209341348c9504aa4532134c37f04d109361f683e5070a0dfc011800f0a8e0934283921702ce154ca3784390fa109a68a4837f0702167c9054255a2de482a126c3ed07ca4c1a0f4cff70307047c02281e907de0f941bf8183049a0ddc11782f30ca5093659285d9164108be1c2837f0bb9060e08f804507de0fb41f2838506fe0e0c01083810dce17142e0827304d209b40c180550ce629f409282170f7a1dc41b487bb2a9e1ab43be86d306ee140497d88b3205a52d457c89870bde260a0f4c3ef070a0e042e985e51da62ccc2e285c1030619cc3dd8216823f047c5a789dd0142127c5c541878b9606440b88043167217fc562413b86fe005c1c081e50cbe480c8b0861d2415047e4ee813b023e1e240c38a2b02de2d1410b82130bde0da41b5934714b2493c478881b11b655b40218137007e2b144a581e90bf62ce432f868283d30dfc1c0837707b6126c8804187823e1bac0c382090fa2277401f80431296126c562418793ba2d142f7811f0f1204ec1f783e5070a0dfc5048653049a061c0f483770d5e08ba0c3c11f04320da44ee83e507de194c504824d168a17bc3c4813b0dd61fdc36a81af030e1f1c18a8ae50d6a08be10088f10086206c562956d0bf605c459c4187968a17bc3c4828d070a0e0c1c087bd23724934aa78b3914f605c4816956d05aa20744c588f528de4ffc572411f8276277414686eb070a0e0c00b8381018a00f40c28243023a2a8c5ab86e5068a08bc10491b9117a2d1439c8a09167217bc0b8824d2ada205440e857511ea09543fb86d527561ab4926898b10a21c1c53d82d5030e26b4291811f1e3109561f7838503d21abc379424d826e2b1a117ca2b04862d5c117933514f60ccc10f818515460d143c086930f0a27740b780c502760a3436d86eb070a0dfc45e8b4504263c6428f824d135a2bfc05292090cbe010c59c85fb158904ee4ee828d0dd62cb42f4813b018a0614117824315462d5c1a287850a1a22f478c851f135a2bfc052803f1f1a252c2488ae48277277409d8a2b02de2cb42f4878904aa23c440d956d026e04f401f8a591296085c9fb83ed07ca00841b480090e1602a428480df110a262a09dc9dd165a17a437583850702136c3c4825511e2236c09d816d02e22ce42e491b90cb22d143e48681041218c4504413b965a277437585e909b61e2412a88f110360e141bf8017070255b409d804314122b1410487c90fa246e4240854b11a9136e59689dd070a008c0078381030a090c5518b57041246e43078a0902ca2e5226ac3f11329133e0e7956080e314cc038447d8d86238a19ec5ef109d0b960ea947082230cf4088428f85ca0a3a21ec4012b5510ee205942085c70b8c4ce44338f36)))) (q (q (ReplayFast.packedGroup 6 0x57c4ac428f851e0bde1a092e0851f0114147831105f60b14121837905ee2d0459b8b53145229dc502815f8cba05cc0af42f7802e480c17b428f848601141bc8299002e5474901828f05ef2e9c796428f96822cdc1478b5285e727e41c489ec8277047c09d89e105e6272c022837f13aa553c3d589d90d8a0e2c48342f3808a04ec4f08345023e1e249c8853f002e011409d89e123860bae0298f028277047c09d89cb13aa1e4c4ec849d123a126402089c282771e644ea407380e6144c4c8411f808a031408f813b0f8227642e586ed11e2236c4ea87b713c20bac4a889d085d703143e089d90dda23c446d89d50f6e27841c283810d06196433089fd1369065e32c86828277011406287c32a9e0e141c18299032e04ec373824316ca0db4174cea70e8104ee02280c50f6e0fbc337819702760ba20edc8ad03b504ee00b813a85d3011406287c3045f553c7814197808a1f0caa78017045d047e02280c50f86553c3e087b7002e047c0cb822f84160c920cbc381070a061c2e089d513c206bc4e8865d231d047e0628381070a01143db81870b821f041bf8383204206bc15d82990d9a166c2d0873d0ea2395ca1d826706d901ce286850f0166271a022c19700e6095402240f782b60bca039c07301ee0a440cb954f023e0d143de8374823f065c12a811e83d72c4478e8a1a83bf553c80d407387ca01cc929819781ee406a039c0f72042077c0cb807313aa17cc1174073832e01cc2f681ea832f077c03989d916822d3c2f8819713c908be5a28197157907ae0ef89e50bde065c4ee41af8456274459985ef166d028619f82bc80e7028436386e301ee0e141bf838306321ab40398d5b0b3604dc0d7407381ee01cc16280a10d8e1b8c1c2838306fe0c6435686fd126a01120d7c073174e0b1407b837f0046003c00b8021070206bc1ed859f158a28e479682eb05a6014c458842d14c506be0ef80f7159a4252050c073058a077c07b83ef07ca008c007864d02ce078c0d7807f213101ce0ef83e501421fdc5ce807281430fbc1f282f700e61084050864d05d1061e1f7800f003a005c010838112b624ec33740a18c0a08ba039c1df07de0f94039864d045e18140f580a080e7077c07b837f07022ee403983db0b3e05245c98187157901ce5dc81eb00e5061e55b8a39027a18bc84c407383be277452c8b2d04fe1b0409e8073030d0bde0ef80f707ca0e141bf8023001e059c363901503ae166c302842120350b5e10182d683bf03dc0ef901a85e70e141bf852a85d303dc0ee42df8dc61b943e442bb85762d0416bc2bb1666173c59242bb930a17342ea8b2883bf077c12a884100890a3e32e8f34849b480c79a4243870a0e043f041df802e480c22f41b782f6180c2e2415184c605420c2c36303bd054e1419407294902ce1c18381016611e20a8c273035104ee90190a125c101160c280451545047e022824316ad03de07b83850702047c2e582030276054c0a885cb045206dc2ea8ac1032e2d3a114c3e5070209320a8c15302760e041c280f7023e172c10183e502a208a4126c3bd08425332114c5cb036e173455b8197165906de59c8ab9032f048c022418b8b960dfc1c08a3f024609542cf8ab90b9a2ada0a9c381070a03dc08f85cb04062d145998045032e2d040a88b250ba2062a0a8c3ef07ca0e141bf822f0d8e054c0a84197968a01141c0838501ee047c2e582031666176c0c5c123157904ee01e8381070a03dc08f85cb04060fbc1f2837f024610842cf8abd157217542e68ac1156e04ec363820702a3194c2cd413b95722af41f2842107de0dfc3388a150cbe453a091c37f0702093208fc0f7023e05440d78207041a04ec0cb819b07de0f943268123008a062c3c4954f0842150c30586030f920b5c33892a9036e18bc5498a1f16522c84144865f160106de02287891536289c5a08a73065a0a24166937082472d145968aa3145606140918789139a2ce20c5c11f02a2062c0d7415181ee04ec1f783e5023e193400b81b702a2082c15d41b786fe41120a8c1b702760fbc1f2811f0c9a08a4210860d02a21bf40c2422981ee04ec1f783e5023e193430587f9018a095482f41b781ee04ec0cb83e5070a005c1c085c90c0627040c1c4211e05048e0c28789070a0e0409185c9169e19643598289160105461c094dd150504ee1f783e5023e193483b80f7036e047c09d8b45164a081c00b920306fe3d141068a9b070253e40a881d114a20b7c898938282770fbc1c0838501ee080c0db82070ce2005c901811f03061e241f2864d06fe0a3c5908a1f0cbe458409d822908410a3e1c0838501ee080c3178b39139a28aa0dbc11f07de0f943269077035f06bc50482f7140106be5c886330c622cb20c1c381070a080c1f783e50c9a06140228b4515462cb459c820d0416282451586710c62197c8d1411f81ee0fbc1f2838506fe0e0408f8789030a01141218aa316ae083410583450ca6060c101859b0ce21a4c3c0418387de0dfc0cd85fd18de12c208fc11f168a03141f783e5070a0dfc0c181b70ca628041bb859b035e04dc37b8a5116820ba43ef4183818a005c0c1411f818a005c08f828f0307060c15dd2031765060e07b83ef07ca081c3298182851f09541f783e5036e194c8c641b784aa062e07b8017040e0c9208fc0c50c5a03dc1bf838104aa) (q (ReplayFast.packedGroup 6 0x25413780088273003c053811f085e008404d813912d601143e1883c8273003c217802101360114053811f03120fb401182fb0622038c0b080af0272237403d8385070638bc71887468273029c4c140af94a204e450040a7823e04ec057849d0932029a0aec045062613ec08540af82ba172c08f804502761f0c01e811d085e0fb41c2800f0706008405781970402295413f821f007e251c14d940902e2175c18986e5238603941264171823e011409d87c302ba172c01e811d015e065c1008a5502e22d4c10d8a2904fe087c0c4842f07da0e14011800f0706008414d91dd281227dca95831302c2392c126c987013606463a388dc82e32d4c10d8a2904fe00f408e80c5049a20e440d819102da05c401f88a9128e1b9c14d854e849b1b0c1198237058a51cc4a3421b84fe05bc19d86610435087e1c2838104da0ca41a08b65068a28a42e4816f04d2086e10d81908403065c08f8045027607ac137800904b507ae3e18afc832f011408f813b0f8600f408e815d0b9602bc062828d0f2607ac0cb86d1120e3a6c147834115f9065e3e18a5d068a4e448e193bd0a1a065a0f5c04502761f0c0628793023e00f408e815d0b9602bc0c483ef07ca0e141c081eb0d9a1f6c3078201037a194420e821f2372263c17387de843f06f410990828403172c3e1818904020d141bc9391277a54a428686b527623a6ca0b88e914320964915876e8403031450693b11d3623ac100828e83d71f0c06287930d6a00f408e80af120e4ec474d81eb11d60a3c5068201a4fe0d04104823723ba253a0f5c9070f260e141c194170fbe05c416788a914fe1b9c38c86ac815f1f0c062838506fe04dca2381eb015e1b342d189070c8e2d0c09c889283d704dc1c2837f14aa04f409c8b29140a060e36688e682bb047c022813b0f8600f408e80c503120e4c0c3815d026e511c0c186cd015e295409e8b28815f04dca2387c3018a0a343c980af068a4e448e193bd0a1a065c09e89a327f62bc20cbc99327f62902057c0af1685060e09b838506fe241c2d08b43027a2d6c598415d808a047c0c4813b0f8600f408e8393030e03140ae8182830f0e141c181af0efa1b9c0d686cd24e9060e02287c3007a08a41c9811d018a3fdc3ed890716a6061c0d688a90cba449c0228907030e3b743e1803d002e011c9c191a3214223ec57e884a82bb06242f786b51fee1f6c48381ad2b0222a209dc11f008a0dfcaa7838b027605742f786b5030607ac062876511e2206c0cb81ad040255b402181710247048c55c4201808a047c1bf954f071604ec0ae8183032e07ac1c28137288e522c062804302462adc09e8a38832f047c0ae86b5008a0dfcaa7838b0276060c0f5876511e2236c2f78385032e1a143168201026e54b41bf813b008a047c0ae85ef2a9e0e2c0c181eb0d6a1d9447888db032e1a143168189040204dcaac83bd288e0a3458086190cb21c9c1c280170702183c58189fd037a480cabe8f42840317bc35a828d160219643b288f1103623a49158189070a0e04ab6803f02da09640b885c905de2cf449f93d709122bca0cbc11f02ba1ad4022837f2a9e0e2c09d818303d61d9447888db103623a4432828d0bde06241c28b1d043e09340cb82c1161205c432e819104021a02160c38507060e0437389fd0d5a286c383814c849b0e141c183811cc6183c35687070e32255c5348a1b066e0b044fe421f823e057435a804506fe553c1c5813b030607ac3b288eb24fe23c440d80c503120e141c0874d0d9a1b44582860f148a04f411b833d1272286c1a089fd125e296a0f5c7930f562c720c1c6b50bde06243db8379120e031436686d10fb61eac5828a45027a3fdca9481ea82bb04ec08f837f2a9e0e2c0c48045002e05741bc89070d9a1b443ed8b2914aa04f484a89c11e29057609d8b11023e0dfcaa7838b031201141c2838316a61e64062815d0dce06b42e5818302be47a430a41ad870a0e040c385c083070ef408f837f2a9e0e2c09d8b1116a61e6406280450312057437388ad070a0e0c2e585fb1652057c35686d10fb6295409e9095216e011c853415f870a0e043838719029a29dc51483372a6d05765a9837f071601141f7866f035e2cdc32e91211d9e463c8a788ad0c26464c1de80468277047c1bf954f071601143e086c5018a241c09d879902ba2b2c24f803f129d0576021811e82770dfc1c586c5120e1f041c9813b0dc60e141c186ad0e321c1c58e8b0914d2197410f815d0c0a010c559415d96120e4c0c48611160a121c35f88e108522bb209dc03d018a10bc1c08aad0bfe0c3c3cc815d1565047e1f783e5070a005c1c0811f0f1204ec0af81ad0416270433882030c06060a0d6cb6505320dd20afc789008a0de4121815f035a0bdc14782690f12057c0d6801703ca09320d6c6eb048601141bc8017041a082c44992032a760a3c1348f25035a29cc3c98a7e851f2244513415f848601141bc842f002e0a3c106820b24060bcca9d815f0dc62cdc5a98a2914ee198c0d68e9e82bf0834105803d023a090c1bc815f062a289c5148a2f1446245c32e819b21210c561218379062a09a6192826916950c96330866316650bce01e8a05122e182c30382f2862b42440cd839314ee06b4792415f87da0e14007838300420b1418683130e8e026c07188dd12ba260c4b2897f131e) (ReplayFast.packedGroup 6 0x196491588af00e6143429b407387060e043c3938504de265c23c87fd151501c6004804500e201e4039410f80120114aae88ac81fb29449ce8aa9074102ce52a82db140902be198832b14fd01ce3008073151d02ae58589be80e301c41d28a8e814f196432e80a193fa2a5a04ad54f1cd501ce54f87ab153500764d089f08013029c00e80172142099c13883e5001e01cc0048045070a0dfc1c18021061a0c443a380ab0d9e118c0498ba9092a107a00ec01d00e601141f683850706008405382fb0622038c057837504ca097405080950e8e23744ac40af814e0074022838507061f0caa78e5705d102ae4b8804d13e1029e00e8045121200740ef40a1801e00847ef409586220c34132829911021fdc841407b81c6221200ec045003a1f0caa78baf06fe011400e87c32a9e0e2c1b4836500e601ec4ac902d039e39bc456905e80f70fb41f28021205a33bc47794ba803b007406280a100f602543cc8793162102565d88b0c80f7028400e8095018a125c24980a70f3201ec4a140a79272010455940a1803a00f408e8045012a1b3c48380c5163a2d2c3d58b53092e124c1684095803a00f408e80c5001201145698add0f321eac5748ae100f31b14483401d807a04740078073001201141c283830042007403c8ae912e21b941a2939110a207ac04d8a3d032256ec38b8a650a7a2e8203cc01d007a0474039804507de0f941bf838309e61b3c231890717521234186944700f22b2a00ec03d023a03140078073001201141f68385070600840508793003a0c3417d831101c602543a380a7091e12744b8809911b9029e4c38ba911b902563c987690dc6261c0268892803b011404a801d0ec502560398009008a0fb42798ae112e20a745d380e119dd007601e811d001201141f783e5070a007404a84f303d232ea04ac03d023a003c0398009008a0fb401080a715c225c424e8a57012a038c38b40a7807a01cc02283ef07ca0dfc1c1848f0d9e118c2468ba91582511c93b8228814300f40398009008a0fbc1f2837f07062b7427986cf08c612345d48abd061a511c03cc22924ee1d8a039c04507da003c010831300f200f408e807309f610740ae80af020e4eaca0480990b3a1c6424694b523a61534044c1171e0501ce03c803d023a031403980450626002456986cf09fe241c3b18b1d015e0dc414e8b110f262c3203cc0a100e6011418980090f121edc3e187c106ca2c3458e8ad3162251bc36780790112291403789390502529435b88e911d6219493f8f9b014e218453440a78e220b3c4ab82d513e902860398045062600241b987890f861f045698b1128de1b3c03c8089148a01bc49c86b702a604dc01f8879139501ce29981df0a66553c1bf838b014e01cc0228e6f115901ce022837f0716029c057807301420c4c0558370815f0c4c1f783ed07ca0e1400e8271067e0d0c65d94b4814f01cc0228313001202bc0538365068a1d8c27f8ae8815f01cc05080ab853202ca053c073014214cc022831300120dc43db87c115d213fc07e85a480e70284022831307da029c27f810701561f0412a810f296a0d0c03980af06d614cc07ec69b044102be02280a7062613fc08380ab04aa406a039c045014e13fc18983ed021e52d41a18073014251bc367807900de041c06080ab0f121f0407e82550b4a18b4057836d04ca097445640af868614cc1f6838506fe0e0c00b838b0d5a1b9c13b8a03024a480c10580af035e2364342410f808a029c18984ff020e02ac12a80170e320afc17540fd9402250c5288b410502529415788e9059e202453981110e320afc4d340ab8d9e01e41f680c501fa1e643ca829d1681029e00480a7018a1e6456e40a7801201cc4f88533008a553c7358e6f115a027a050c533008a0c4c004939d011228f40508ae9021e1e243e0954f15c2529405588e910ca029a087cae90a660fb40109473281214b44cd833f0a2603949448a6481431edca074073808a002408f807305364e744fb810f0f121edc3e0808915ba04e457440898112028209cc9c5147a285ca8f8ae0821f01cc29980450626553c00483ed28e6502419f8345296a13fc0558ae880e7011429983132a9e01cc5d7837280e714ccaa78baf008a0c4c08f80b3070a0e0c087836d146e099412e88ad03c61f6c356871900e5047e1898427041a068c087c27104ce22b40c240b3802e14cc02283132a9e0e8c3db8379123e0dca039c3a10a6601143cc954f018a1f043cc80af121e236408780b3137601cc34540b38f3217bc3418661203600fc1048922815f23b408794a5040a26e2055c7690a660fb44cd852d0a26416a053c3b914ca1a2c286850f01662b3a050c6cf00f101ee0208abc80f30dfc1c184ff08c5002608f8079008a00249ce80a712d50026022807913be04e4217800f0042025400480ab045d01e6007842f004201e404d81390362029c4c1807b161a553c26b8fac80f3029c08f804502e204ec0578a51008a029c03c894305360c4c085873f2b0e0114189802101424e5a09dc0a7023e04ec4b54171808a029c08f806f02e202be1c2837f0f121f045288b410d86054c09b80af027a060c5924171801e00842178099027701141899473002e014c1178139885e01141f6800f00421f0c09c831309f605740838fb501f904e62178045001e008409c89df03d6))) (q (ReplayFast.packedGroup 6 0x8403f82890f1201e40ba807f00e2007402287b5169617540534079808a008400e87b5065e0cb405789b1145e0ee44d08437131d01ce03f80710042007402287b50f1201e45a58a5d0baa4d0c47a885f110e29fc03d832f13620ee4039898e80f30084198807900420cc403f82890f12525c1ae4079804201fc1448071003a01143da878914a2175404080790d0e05d437740818512056448a407f80e2008400e80450f6a1efc3c48b4116a61974198807f14aa020453b87112926221a040c021003a01143df807f0f6a2d4c0388b410cba0fbc2d3866f0f120e141c182270e32023c18289a11452020435686cd05762734594408f8e32089c52a827d06621e241f783e5070a0dfc1c180b3140a0d5c42d88570fba21944e4876d16521a1c36682330d5a04dc7558eb105ca168a03fc01d008a1ed43df8b5300e22d0432e80210f120e141c182250da201fc53b871906021ab4040c271057901fe19887110eda245442f835d050a27645548a050592094a038c01d008a1ed43df878900e22d045a98b37035a172c0af801d008a1efc0388b370dce0e141c1807f14aa089436886ac80ff007402287bf00e22cdc373802116821ed45a98789070a0e0c116807f14ee089c3a088ad0d5a1b345948081134202cc0988a04810301c400e80450f7e1b345948b41166e1ed45a9800907de19cc51482430cc21f6c10b89d9027a426a03fc331070a0e04443871110ae2194a51876d2a5e28a2038c0711666011400e87b5035a172c0108b4b06620a243c4808080e3008400e80450f6a1e24038808f014202a4061807f14ba0cc404a89ef149102564dc85fb008628e203fc6e701860084022878907ca0e141bf8383268623d442f888700fe1b342fd842107161ab438c8a63008626ea03fc789268623ac93f80c30152008400e80450f7e00241bf8023001e059c30a83bd012a086403f89452872424c16d82dd2646256427d9096812b00843c486b705120e141c080f7012a27f207bc023001e059c373804500120e141bf8383042e0c643a081da818702a40108789048617f432c8289018629243598b0081871adc58040a9803a01143da80210dce1b441c28383044a1ab438c80af05121e240ba80a7804202261448088814301c40108289003a01143da8789167a0cc4040c08106b9023e03880210512007402287b50f1206b459e833102ea02263c486f480f70a240ba934280e3007402287b50b9617b40d681228043007402287bf00122a6c54f80210b9617542f78988804300243c48045003a2a6c3da8aa700e21efc54f808f070a0e0c05086ad0e322984044890f11da1cfc3a083ed00424d0c51a86ed150e030c03d89688143002400e80450f6a2a9c3df8a9f15361e2436786cd0da22a1c5498a35024e23a447888bb10ca22d40448a6101422a5c1588a13134227ac09f91bc81431e24004801d008a1efc54f8a9b0da228d43668a93024e23ac93f86cf150e01c43da8aa7011e22b41bf81ad01421f6c4df9559027a08dc24d892c8143011400e80090f122a6c3df8a9f0da228d43668a93050617843578243012b1964580408f844a089c51a8a6105061adc044890f11da1d9437785cb0baa2622044c711066e0e141c089570eda029c50940718012007402287b5154e2a6c1f786e727be2a5c32e8e88803b00743c4803d023a01c400ec01d008a0e141c180c50e961cfc04a86ad00125574062407981122942039c2dd04a500760ef837f2a9e0e2c03880c50012043c00e8073002e014c3e786fd06fe0e0481e904b29e23c22039c04506fe553c1c58071018a00240878383070a55743a0801d14ea1c6438387cf0d8a0e040398a9b154e298419b80790b96053487f953d142619640504079954e2a6c1c2837f035a166c54b9571152501ce00e837f2a9e0e2c03880c50012043c1c18045070a55743a08a750e0e1c643e786c5015e01cc5398a7f0dfa06b42cd8a6f2ae229b2039c37f2a9e0e2c03880c500120e0c02283852aba1d04816804505960b1c1648073130603f4500407383be00741bf954f071601c40628009021e0e0c02283852aba1d0453a87070e3202bc3e7807300f2249c143835d10ae2194044ca5d070a0e044ab876d141e196432e89fd149901e61bf838b002e0a8c05491ff1e0501ce0ef801d06fe553c1c58071018a00240878383008a0e14aae874114ea1c6405787cf052e51f409b8073273a256455480f712aa085c4be854f0bca05b440c407386fe553c1c58071018a002400e87cf070601141c2955d0e8210e40878023001e005c010838100f201cc04786fd0926167c4584079808a00243e786c5070a0dfc24386fd035a166c0c584d880e70dfc1c084a30dfa0f6a00ec073008a0dfcaa7838b120e1b44366838300e203141c280092aba1d0408787130b4a1ecc044807915c22b7451e8ad713de40b4196832b05b6285c00e8a648113553c00b82ea80f301140ef954f0e26005c1a88079123e1e1a03cc073008a0dfcaa7838b120e1b44366838300e203141c280092aba1d0408787130b4a1ecc29380790112041a03cc50d001e008404d8f751306261c4be8975051217844f782571f1901ce022837f2a9e0e2c48386d10d9a1abc1c18071018a0e14004955d0e82043c38985a50f662a3c54d8a9f150e2a4c51a85e10506049c58088e911e6) (q (ReplayFast.packedGroup 6 0x49c0f58387223a0f1410d412787fe515c00d818f078a0ad478f401ba8ae3d5200cc44d0c42049c25c801b02ae00642c9858124aa089c3a1950482af049c00c862127be10449ab86710ef216ec0ab82268037049c00d80190c424f7c208864d0eaa1d0c852822787d61ab2110d33900720882112d20d0792001c008833884434bac8d587031cd1087e31b8052818b0fec062421d80a2444a08fc11f213e071484440c5a3f621a406240f381ea0872001c23101e6000a08fc1c103964342028c6211e06014480d81d303ee057c083d3df0bd5014680d8f0300aa0124083839f03ee1f6402b935724020d44028859f023e3fc482e9059207a401c20181c1255501460838f0300aa0e7c3ec85c50d52057c4e08007240218849ef8049081e4b240288aef073a19349d184ad037a10bc39384ed1eea416420184e6843b14d425784350611086e8849095223a0cd486241d9a05a076484a90c51faa43041558c70840f1a44aa142059ab607a43c18504840315b40bac3ff25b105262c581492035041e80d80959e0607dc02b935706a2057c02a80af138200cc13c91ab042e0a749b980b703aa06f404a80490c4240b4831810702ea15449649059207a4c9c82d410799de041ca0685230a4a022c325813080fb1e5c6234003800601f20bac1f7022e13149ab92fb148d057e159838a823f057c08f41678aa219ca0a6c175029904e62db95208137019407d809a826719c47ce81fc810b07a459d40838ece08d2031c04b2662044201ac133004e012401a917102ce04e4041808500c507c601380991c8e018a0f5d11d031e4252004c131001211aa028c7d90dce01420f4c26d24023e720f3c1cf0392434a0f1c6251699077e39f930683b7104495741bb83ae38620dbd4f7286d06c63bc8676835f0194527415f8822057a0d6c50b10e1068e1eb912e832f4cbc1ca41958ac256a20c8c66b27690326064810d0a5d062e39e87c8830f03e49874185a5160ab20c1c6270885018ea93806282f32d448ac4177a87a06ec26281170ae505d62618629022105ce999827882e3075c9ae415f8c424ad20aec74f099609220acc4b90221055e3aa8d0882a707dc057414da7be47840884149832a3c0a004c0090bbd04fe004863e827700249304139801205e2098c00923cd049e0048e2a824b00240f341238012394a08fc0092869047600493b8822300241fb402580120092087c0ef011903f626294e9108503de0eb942481d31f541c640d780ae00cc1a88120818b10d427040c3833e451205cc00911a610340248399072e161427784eb122102ce2c88194815f1b9cab440958c421f649ef85b1012902ae1a287b7272102a607c9028814f4c6c4bb40a589761124a1140518012103c8ef9393009207dc3ec91e711364ee4900932f04e6098413684c700a1028607c90aa812b0024310804908220fcc95e408f8e7a4ada014c00900ca00a4012408982f617f490040818712011a03fc7ad017101ee004834f28e901e60048b3b29fa1e0a039d3d524023262038c925009d01460908976808b24f4046403d880a26f2011c407078e0ed496783b280430f34a05401d8dd210fa00bc1770ce1003e386832b11190026004801d153601140078017003a2d040118021007a03143cb8b4b023a241a011c5cb070a0e0434c86cd05ae061a00ec017001e172c010803d018a002402283850702216408e8907030e1b3410182ba802f003c2e58021007a007402283e50d8a12640f888490842241c1148149035a2af42ec8ab8801f008401e801d001201ec0078a93002e123c54383891155005e0048071001e28d410e807b152601cc010803d018a007402283ef10b22a7c38991c30db60a0c03c8997150e0e245418481151602947c6850d27623e4c3c188e906520d3c4b98f9d2492284c301816f137d003e03d807300e2008401e80c5003a01143d6811d00fe1c4c8e1890700f21abc3628ae114aa2ca44d58389043a09f41978ac109022bec37080a50102022459b809514520d3c007808f027e28144d0820714ee0b1c06b90150636261a007c1770046003c0b48207002e0142047c045004200f408e89070d8a2ca41c48017003a470c0299383011d02560b9865f2411023e022801d2386005c0298f1081130e141c081b6810301cc01080c50f5a011400e807100f601fc8e1803d023a241c3628b2914aa005c0298009070a0e043ed89d9027a3fdc30791b9042e3c4203fc021018a1e6c01e801d00122164247824080f701cc010803d018a007400480450d9a04744838859093a2524055879b074501ce01080c50012011454d807316821e5c5a5807b0d9a09ac483407b80122a6c022801d004203140398b410f2e2d2c8e189a7065e1c4c0388a5104fa00f403c8add01d22af42408af7014a3e349d8850d11ea263442f8a73058e0d5203cc021003a01141f783e506fe0e0c36784f308c64f8c3b08ac3175101ce010803d003a123c170801d093a250c0108949176901c601080c5003a002402282250da2241c0388a9b16961e5c18f8b4080e301143688225120e0084062801d0012216424e849900e21e6c1684071803a1274004846d12590086022801d0f7e01c403986d10102008403f82890f1201e4198807b06b902062d3838506fe172c11582bb02ae168203dc85b11da0084044807e80f3) (ReplayFast.packedGroup 6 0x14482e827304fa37d2119d02d082200241348232810b10441bd800920c210647378e6b0eb607547429441010a401c11986170c4a158482e81c107fe3fc4a1d830b01fe023471d8863078a56a2117c2270012418433e905d082239bc735827d1e060124002904b07a2492ca0585b308e20494117427d9cde39ac00490611e060124002904b006e0f441da8477090611c409290a102a909a60e2900681ef0e6c68c408586f639bc735800920c21d6c0ea8e8501ee401c04283f50c2e3fc47bd826907fe0704992808c844f406c3c4854d04aa0024830876b04fa089c6fa835325523e4c6ba8df3046a0b3400c902d282607547f88feb1a2509f6004906120b20dec13e902d05ea401a13ec00920c219f482e9059095e0fec3c4837b08321dac7818005209609f49d49367200e07949168ff084fb4184002904b006e416425783fb0a9a09541bd8e6f1cd654441b0836704fa07bc0d4427d8832351c4bb865b021a052a139d5a10efe1c74088426988221d6ca2080ff06160492133d4af2b51092617a90ee84670e6c696422fa57a048c15383f10c86114428042279bea54446c8421d83964c4a0abc157223907a656a926f0e2a49a20efd1bf044e077c3d7879d1c25077e11391bf1b3e1e546cd41a987a206a412441d988e20eca0c9cdb71b0a1e6c6de41879b0e373c3cb8dd280fb310c03e8bf682fb373c6e9878b1ba1055e33e91208293055c90f804b022100663c2877f04be1a4c382400980320524004417b9efa54d20b3c3f102cd05762a3815c80e7172c03940a188020282042c7eb010901fe20b807e82e31e94119416d8f4e08ba0a8c3ff106905362018186820f12f40ef410188224d82014c04b005102762a5843a80eb0a0403a4085820205f203fc37d10e501461e28a6a802f562caa9400983b20144889801903a601440ec8ec30012005c3a487510c4201fc3db836b010a19bc9ab926704160272042c01700fe01440ec8ec300121edc134407f8032074c0b881f70429005e02881d90032005c9719112802f006402881d91d860024781804900fe053400b407f83b2014476180091e06021400c801780fe041c1c9862107b645b400b93d4810b191404241078c42074c0fb8106829b18842c185950c8a0532093c6950d461d8203fc16d00fe18849ef801903a601440ec8ec31e0607dc3ec821902f60be40cc80a680ff006410e8127003201fc20891d102d901fe02881d9222601440ec8ec30012054448b8127003218840e9826707b605c40fb854d04aa34fc3398db719da36e46da8d85131a01fc1648d6882e301440ec8f4a82a305b49b28018826f26341a38674824f07640288127222502163108131010a1412093c1d904fa07640288ec325b60022044c1e9272100260ec80190c4204dc04480090ee6207c2828171032605442a081268327074c3274009803204dc310819319e609cc32681d90032014400442738032064c6798f2c832702240ec801903263c0c0ec840f07b60064044813700a2188440f82730c9e074c0eb836f222e0a749ea42738c42207c9ef81d9081e0f6c00c85950a0a15543bc943b088e11bc80d81f70fb248041398261017e25dc29184a88327188400b81d30416064c963864e843b4b8c80d40898032022432781d3203500267528008811300642ca8583026e3c0c0248621029a192480d81d90fb2022410c41378032076409b81d3043904de02881d9222604dc31093df0c9e09fc10c93731e0509fe0ec827d81121f6478142759b3a2fdc16c8d6284d318842824267877a44bc2cf4137826e05b60ec821c826f006497181d90b3e0f6c0e9864f0b0633cc20881371e061f642a6825501122ab42e28c911b7636dc6dc816d0d6217bca0b421b947e155410d425b8eae1b6212ad06304aa416a07ec11701f909066f882411be508de3d2823684b315c412bc90d0491095629a905884a7446429a911a849b37d46f987911b210926975934904f1090e00594e2802f21dc14c801684831e2c6fa42378f561ec46d04235926608d46fb87ad1b2908d63d387a50f3e364a119c7b10f323692117c78d0f4a365a116ca9d1c02328a0fec35100f107ee08a81fa83531ba495c418b83164adc3e4415192b607f4339401782a2005c0d4422b86a20d343394017a382005a0ecc1d9203508a66028bf30f5a301a113d1bf243a37c43cb8d90844b11cc298421b8436330c1718d55059e359a0d0d38d03423334219879f1b45086e1a98d5319850766a2b8f0282c353dc0b041b9878a4ac20abc7230579025601b8094824f18845878aa0812b1444738401b86a24e4200cc019212a006478a801900a2515c858401980320144825401980323cec04a8f2c8033055c00c844d203500660ec8f2d0032063c00d401982ae18849ef815f024e00640ec902d0aee3bcc07681cb1e3e3d4c09582ab096e0894a2a83df0372208c412880f100a086a112c7f10fd22044401821baaaa469c2b08a711dd5049e0ec81271e8507660ab945703d6515c0d28411026215dc47c8a9103b1055e80d81270036063ca2b8f431ea2328431093df02be055c1128f5282af100c31084af02ae3bcc077804f0fe21fbc40891ef2aaa15841e4821a82af057c1e481568437103c32682750729055e207862127be012c03192c90c9a0e641ca80070d9e0edc2dd8e1c824f))))) (q (q (q (ReplayFast.packedGroup 6 0x1932122c24504b50a065c4902682b3100c1404011a41e00440ac42a99c360aa40038a9486170f4ca144301888a11d20acd257241e4db40ac42f98c3219e448d41cf87b2466a0d6d3a1077e06b20e6d02d039e43c201ec1cd0ad600f402742f7a9d63fc2171d04b000a418216bc2e305550b4e18185ab020907d61e98407277d0326201867f26961cac06441d9879a2434a4185b524b20884009800703b207d47ce89f3151a527c16986f9090a183436a8098854f00242058621054e0b0432682d72a150bce1e190428447043c81f40bb817602f4979822324450b561f48a32830b1b340c2408980120afc2a28009081623946af8088826f074c09b42cf877a14cc07541278a8a0afa044c621024e0b5404482ce85e30f141e0917a82730f6430a81390c210bbeacd906685db4174acd901a85bb186c0e482dc85d715a40624183809603fc0c142e9838a0542043c087030e1e6c102c7931b11049e31082d5040a0b040ea812724320d649c842e78d2e55ba050c731039e0aac4ed87ef07c247bc05040a591a6029435642e3a3e20282170c69724b504ce0e48ffe807716d4a418549007604ca16ec67f2a710b6e33f84ce8097012c25f811085af0024205862105820c6c32642a78c42022410281d7054d0226044850485ab002420586210ab2081432642d3879e14720e1c56b03860c9a168ce11167e0aca01ed1cf007904de26384c928764dda076cf3f026d000e0e58002818f03b406340f78a1a03da126c40d04990a9e1539392859f0a9c8e842c9898e508a163c68900110b062df800882630a9c09842bfa202002215dd1d300110ad622d88fc806b1a7401a40b9805602e2000c67900010ace08e875c85631f3c1ad87d0855f100ca2642ad89d20f74271427f880a09fa155c1cf28d50a9e2058008851f0f548e9428da66a0832120c21904820852144c70305dd017e208805e850f0c6ca314285902618e210fd0eb246a48ca0a3c829028d078eacf889880bf1d3c02f85470ca652ac26585010aae078a03dc6e500f504ee01b88f90456087c1da83bb02fe04ea141c53310a90a06257807e80b71c0402d427f839e557a113c22704fb09fc3c687931a5d09a623d940a84a712dc03f4251a4361e12127c4bf09f64f3a126c45d26c5092e37e818a832f103c312928f032d04f662e813c8193231c917400186fa12cc30c83e3100a092c46888710b5221d41d38665000211943b480c8845f0f241174249921a018e207859300c5052615e87210291090690d893680c74b5c03142338792502a117d40b045700dc23b8473043d04de2da933904421bfc00981f5026e3e7433a83f128350876242940a841b131498041eba6961fa4a3641b58d221a7c23193f883470d7c19041858ec606d43ae4171a696218a0b6c6792831041e3e883450f8d00761e58ab50982113c2068547020e007448141578626037209ec671045649ca099c3e9026504b64658867235903de028815715be03dc129813d0e4e03dc0288157223212bc09681bd0b12387c1768f94825b01440ab80f71d520acc096413d80a2055c4db80f705663aa43118625030903de028815715be1e2412a805102ae05c43b580090f12093c2c4816d1bde2c6c07b81d503a640b40d1820d288e329c6ac813d21660bd484541a38f12077c6cb86c528fa1d846ac8719058e35da07bc15700a200243c481710ed6103c07b81a3296e0acc2c482f107ae07a637386e30c1905c615980091d9e05c4096416da826193c0ea902d02e21dac6fa8def1bf605b43cf872f041a37e48598ca728fa04f46ac4171801208748c2415780a21e24004817102ae08bc0f4876b04663e4c9ad81a503d632e2119c0090f12055c00c8051081e0a1c3bf871d0eed08be004817102ae07a43b58253003107a6004912102e301443c4800903d209343b581711f261d6c3aa822f03a6191c538825120ba19f46b08e05046604f465c8917041a077a119d08b0b0e0634858422f80a21d6c81680090f123e4c117839307624d6c94f867d046505c6126876b00a207a4159824902e21b9412041718f120a1c3d281710f5609a470b424980a20acc00482810cfa3b34120c44f050507a63c4825500121e241208f93049a1dac00c8b1b0cfa46040f481d5049240b20f4c0090f123e4c028840f01ee08bc0268c31062640b40f4929e84831e2412a824d0ed601440048019048219f40ea9181205a43bc3978b1505e909360049060845f1e2411781de843b100c00481d503a640b410e90b88483193c2c9840f0f120e6c13e824d0aaa090213ec64f0b26103c3c4839b050a05b42aa827c850f1e2470a87a90f42367c1348e12850b103c3c4839b0c9e05b46fd85930f3e15546fc4283881e50ac72642818f1237cc00c824d0f1609a46f8427f9a561e2c694427d8f1a1e4c6fb426992f615542c98e4c80331e246fa95111f260062126c789049a006600c8234849f56847c989b682db05b44cf8d94845f245c10c40c7838a031a028c05120b5089e6738bc3275613ec0688ccb1a660b4c66e408587a2502a028d01b207a1e2400490610ed6089c1178085205a10447378e6b07fe09a42998233037a074c7f89007049e04ac781808d0092001425f904b00a2018482e8111024a4b5c32184511c9909a61ff8411001208cc0de81d31fe2401c0958f030092) (q (ReplayFast.packedGroup 6 0xec78180e9000609ac00881d91e0100ee78480e900063bec0a68f0300224e1c77d94c3011100460088f030756004477f803b1e123c0c29f8efb024e060201dcf03150a00460a38eff007600440a38f031df602244898f008077004478183cd0576072c01d8f03079a03a40a381d7284e3c3c797901701ea12bc785853505d5075e77381cb802200ec78183cd057605360a3814c807700ec7848f03079a00442b8890d04d616d401c822104be0ce4210403b80223c0c01d8f3081d303a478241479e060f4cacc8f0281d303a40fa8f0281d300440748eff1df63c0c2a2920b077a26ba008c0111e05049e78182bf002103a60938f02813b15ac14281c2804706844a080788023000c78294bd013a151459a80030046004478680e9028e05347a781f91e8905360c08efe828f3cc47998f2b2a9a3ca2074c3d3284e3c3c7838f0b1e020be4784409d80063c12011d1e31e09004600180111e063c1429e8efb220206041858efe80233c0c1d58011000614fc0118f61028e4e3a011d341144a3d72008c53f000618b40118b351eb63d14204891300223d3a011c02307b24082011c00328523c12001c0231e0e027400180e91dfe0eac78140e9ab363bea04ec0231e0e3c0c5428f0880473c340018023013a3c0c77f80e901ea51b477c40e9a70e3b9204ec0231e063bfc9c38ee508061fa43f791ef095e476c07a850d1e020c5419e40239df6100c1bd951710c646b402384df1e123c0c5c48f0e8007008c7868f0b048e0a3c0018f090a7212bc20183551e55008e0118f0d048e0a3c0018f09095e100c1e68f0100fe3be2011cf0b01d2000c7868247051e3c240ea8ef9095e100c03f861f081610642868f0128420274299839b1e1e1dac33e8b4906b2374c23283c500463bfa074c28f048e3c340748f3d03963d141bd814c8397000c595828f01d23cf478682471e9e0df40a6c2f51e4103a612384af08063c3477c807f1e023c2c00182471e1a3be420184af00fe3bf417a837b01f2071402787ef23de05345958f49013a3d02001c2470806000c7ab80e9205a03e40a688a30fe6013c0e28f1e81d3000c7ab828f1eaa091c7858f0d01d2072c89783c91e3e06347a541cb9e1a3c2c123828f000603a47aa8f571e2a072c1de92f91dd63c7c33e81c124621fc440888d7064e174494a41cb9e163c34123828f1eaa000c0748f151e5a07540c78f570ed6143478f818d03823d2c1e48cf904a231ca074cf570a1a0142001c28f1eaa091c78584031e1a000c0e58f43078a3c7cacf8f2d10c603a20e5cf0b00061d447128e27051e072c79681d506d209020e5c40f03ae165c56a928f0ca9000e1478f55048e12bc78584031e1a40b41888f4300063c5489783c91e3e01fc7a54003881e063c15781cb0fe21fa43f6881110de1fd40588f4b25ee0f240018eea862340b41bd8310851f0a3c781431185ea3c7a147d16b1e15091e7858311048e3c0c2e5828f03f23bea147c28f1dfd0c461238f0126de3c0a123c24706223c1c0bb836f1ea9091e7838f031e1a4cf40a383d30062100c0588871107e388c77d8eff24fa06b4928830d1dee091c772431186223d321c2c0310359091e2178561048d0d262e395331ab9036e1a480db02410e0e1e791c8870323946ff81f70846015c59185230d49024e04980fb03c107260e4856b239a51b2040c61b039251b43f887ef135247bc04042d585aa29f2000c40300010dfe31385c486f34844a7b821886eb18941954373822e024497d820c866b0dc40d042e59bfe1d440ea82e506d2119c85e8625034e0a84921411d823a47a2195c04902210c660a4811506550a9e24d82a6818f0ffc02780cd0fe21fa40f288271006031a174c54b0355020620082ad010218f20bbc3110b96530c0aa8319006e11cc74993d3077640f41de817f2036401c0bb8ff1043f063c19a4177a00e00dc1dd86a103a605dc2908f7b086a0ba481693a926aa46c43eb4177a00e41840bb821f011a0a2c8164319a986412a188cf03267a0f347804247888e14fc135840b03a6193c9bb865125aa0fd4123874906220c621b7c3cd2679000620b800086db4f1c92842c183ae0b021b2c37b0fda219c3f484172aae49421b1c403080a460a1aec4b300fd0d6e2d593350121046e08d939a818f51740634359a596145a1abc0bd2a010d5603f8f1a828f0ef41e9842a800708c40a38002869f3df4977434da70a1e1c1a780568697410c824903b291a411a1a3cf871f023e14a468f78864b0d1c01f832517090d1e65c8cb50f1632da075d03d00a209547f08faf01d6461a1a1c56126f907b641681ec8113102c9298088868303ec04b433d9e0e10f4787433b8e021f4a19cc3e925d90ad616281cd838a07320ffc2b5081a189c02541559efa3b12092c12502aa07fa19bc1f71382015c9b98033022a20ba197cd991b160e246c7432d80ee3dea042c22b01090cae1a380568127004c0038092865301540fb938b28ae4dcc02b8a7d0ab6085c98d819f0b890c965c1878b17010c6618c8110863f09dc13280bf27f100461e680108633135429484c30e360442062c0c510aa0f047bc430f86f60df481d412d825a0c3a01cc26304de00e40d44315880e564a188c4891f310c3e2b4956a861b0fec994417380ca03ec932817284b74da43818154848b091496b86ad0e8a) (ReplayFast.packedGroup 6 0x25c33e867f20f9025e83c867b20ed01f613e8c7f007e2daa017c003002207ac205916b005e044ca61807d03ea07541638159069a474c8808dff04d6357c240848d0592031404b826506ce0a4c9d1932d027e034c06d831c812f000c2e38096818b000c0f5916b058e37fc2058d5f0b8e09ac0178113298601f40fa8159069a522404bc04d1fa501f60018159005e044ca6181eb22d6474c1de910108160b1c6ff826b1abe1514240848d07a6152c24d84990b8e0b2403e80c504f2037414c812f02ae025c30b92d703f20804a4281e5023d081e3cf83248403190432186d8823f0ffc08f8ff71eda013c3f887e9104e497c87690f5164e43e208fd18902ea56a4848870f023d07e6001801108160b1c1398dff0b8e090204bc011000600bc880854523a6123424d8dff03d6102c8b594c307a6152c24c82c71abe171c03e80c50226056406e812f02ae09ac13c829904e60ef419580d31b62025c837834b1eda05448338435068d0566001840b09920dd206ec0030022530c20582c72202152c139916b1bfe357c2e391d30932126c1e9848d0a8a03740d08727250a055c0ac81e38482419c837900d20f20fec0f18a5282b3004400191010a8a474c246849b0a961264a61840b058e09cc06e81a1250a055c393807d22d637fc6af85c707a60ef4120815920ca41cc8278ff507f6179a0acc15907f6294c44e886725663f9c7f7818d1ff50566826948d20d5055e07380971ee9037600191010a8a152c81c94c320ea0b1c2058d5f23a60f4c187906d21020bd480940c584ca1a4434d820706e2069c3b08e5d00463b7a03ec0032202474c24c854b0a8a102c6af94c303d645ac16380c504ca1a4434d83710ec201f2062c00303a644048e98481091a0b24135802f0226102c0f58dff026e53dc19582190c4a04bca1d8162809b0804747402f8006530c0f5916b0816014c009802f0632037407283f1097e1324026407d80460562026c003058e0d340738053000e004c6ff88f90b8e474c1de9101081612341e9854b093612649cb80990a2a4eac329864d004606f42b0907502ea0d2a017c00300a600cc0f58dff03f252f4017929704d609e2017c00303d6102c8b58053006607d402681d5005e23e48e982c7018a52ac2b783d300f90316001804d03d6102c8b58053006607d48e9910111f20754017800700260b1c6ff815704324f2c24683d329b201f683690491f0e41ec84081ad20ad0136001801108160b1c0f5916b00a600cc0fa82730026015c03e875b009901f60ea94ab0c9e54ac4a4820b03410136001801103f2102c16381eb22d6014c01981f504e6474c88088f9090207541628007002637fc2e383bd0a661d5c0ab821903124f2c24c81a706be097424683d30592536487b92d70ac204fc256822100fa19f402680e704820ffc46280c50b524132120c34b208101f683590471f0a03d442a404d80fa013462c8ce116ce34a46808567198d0886833904325a221520fcc00303d6102c8b58053006607d41638dff11f2171c0fc875b044205620abc2fb02ad0886008840b04e608063338e791d12523473f4159a0ea3b2c76f8ea11dc6056476a41f980061b8c0f5840b22d6014c01981f503aa004c02b94ab2a56082c0118e8e83eb000c16382e5101a119c3a8836905be53da0f5c00303e6076608a8056836b03e4378414d809e0ffc81f4105880a07aa078c8c929f2466485f40898112000c0a6811b023214fc1d581b504d637fc13c81170b562ac4048805702160ae418381f706761e02044c00301120eac29f814d166a530c00b811b023206d41358dff04f20ddc882850d020a237461380f11746010c01f8b5f05460a6c0e585c7075e0602078c35f05420a645ef8c3717ea529c3d780f08397072c00141b584ca02fc0da41618006046c08c81050216045c26285ab253a0b4c50881608113000c1358119011204140858117098a16ac94e82d3029a284415b816185fe001c00a8160829b000c1d59105029a40747b99017203203a41e093228113000c1d591051562023446e8089029a408c7b99019203a405c2028435096607641b690210e560a020ecd0231ee615a421a813309a1053600183ab0a7e44149a082bf203a3dcc80b902120320e148124089800614fc59a94c30756441408c814d017e066414d808903b2072e0fb82168113000c0a68119017e0a6c0cc853f166a530c558808d075644140008089037a08620a6c0030a7e2cd408d8dff29862ac446e808d075644141358119036a53dc13c81cb07d2075c2e3814d03b207d4000d045207e40ec82182f3000107d604481f5100e41da0fac5a92b36414a0ecd04720fa4154346907883af000c6ff81f71382073410b8007002a10949ec887a839b44fc00141cb8a7e108a0dcd047008e41f20c0d043008e41da0a7d03b008e414a0a6cb61007e2e920a3c421059e108a093d2c1000503a6099902280bb000c2d58ab101aa0172063c1cd20590176001805d01fe045c26280e506324bec27c814e8113000c57391050a7e2cd401d810f0112566c02383c120a1022600183ff009e1fb4433853f166a441408d8dff023241dc740808905e206e41009251061a3e0c7fc842f0ac206641ab408980064414829404980060714063403b85de41a2008c04900073bec7818011270e3bfc01d85cb03f2))) (q (ReplayFast.packedGroup 6 0x3540178075016a515c6ff85c30d2a1a8c3ae93a923620f34a288b2b03560084242847b018a09ac0f58f7d04f223e401b80bd00ee0f14067802d02120092067c3c500ca293c5cf80a928c2078404cc04116d101de00184cd01aa00bc03a80b528ae37fc2e186950d461d7459581ab0042121423d80c504d607ac7be8279079a02f403b8065149e0264054c23b06810266200946103c204b467b40778006133406a802f00ea02d4a2b8dff0b861a54351875d275246c41e69451165606ac010848508f623e47be8037017a00b401281090ad2085426e8da8805b1334a30813e804b000c00880c51bfe09ac0f5827906ce1f5c0168025019e03640d180d080eb000c00881ab099a035403d80bd005e07ac6ff824704f6094406987850b8e02a424c848f093a0a7437d82a1052e02641a0807501ce07c410080770442566c06e820b21c20b747d1420b86fa12bc17c8415020a439a100ca1d040107c6266807b01aa06ac12881eb01a602f40f88a1d041507c60018011035602a4247849d048e0a5c04c834105421bec14e849904a237fc0f584cd01aa01ec06985c7017a00bc1e283c301ba01de2038e970566001c03b40dd84423e7c16e90da80ef000c0178053265a074450e8377010501d616280d125a201d41e28a1d021101d606e803f191e321c6418c9b00ee1b0c03a8f850ed63dfa06ecb7316da2dbc5ba847d06624a32068cb5d008701040218b588133000c12380a9052e1bec0d5849d091e12640f584cd01aa01ec12882650a6602f40178dff28c21d8c09f806525e207c404c80e7000e014c06881e1043640c466280dc827f042c7ba8c0900822d8a054c00304a237fc0f581ab099a035403d80d30b8e1e141238533017a03140178a1d015204fc121827d0e560974140821903421d8c18b9297054a3fdc24d82130086021a140c36705361d8c5bf803f195d0976266825d06ce0a6c3b183250c6219ec8b0919f264e44e213ed17f289e458a12ec1a10ec64a5c00b4243848e09440f58a1d005e0314132826b29ee005c00180bd099a01ec06a81ab048e09440f580d30f0a37fc2e38a1d018a04fc132826b29ee3fdc0c4907b042702f4200872b0b5e4032054c003143a37fc2e38785027e133450e8377252e1d8c3c280a9034241ea054c0030022133450e8377252e1d8ca30826504d653dc2b087851bfe04bc14d80a90412090c55d825d04fa116401382fd0b3502a6001929728c2287426692030426004c0de825d015210bc527827d8216306c83d40a981520ab212ec0e727b64b42054c40101510946001824704ca06ac29984cd01aa02f4200826b018a07ac6ff883124a60f648d5870307ce0fa40e28615138207dc33981cb016e1584009805701862eb414d81bd00da518407184a701ce10bc15680a9913a228c43387f3071e02a2123c00304d6031401781eb1bfe09e437386910d3a1b8c123883107b2134c0fa860c848f000c26680d5005e03140f58dff24f609ac13c86910eba1b8c34e86e7035601ec05e80d3143a166c0fc82210abe19fc395841b05a238242e78e02815302a4027412d934a04b48484221880241d4257959b228e2c4c8b44215878a15a46e2420ba08655d41e0917d09be45e2100c047208507e60018f7d1d76513c76441b5853e0a8425241ab800637fc0f58b35099a035409c94670b8e10941de807b0f0a06ac05e802f030204feacd82408273000ca2b813e81ab000c03d826b018a00bc0f58dff0a9604e406a805a82731a4434d955d108a132a03dc003022e16ac29f809100ae1c7c0fb807b285902f601780bd02722e24a1382e902e504e6001802f143a04e4882802123c6519ca2b8d5f08ca14cc1fc907120d241fc257900f20fa411430f876b08320dec1ac41398006287405e826b018a00bc0f58dff036a14cc29f854503f227040fb80af01a6004c02b82792356494c1ec8139016e257c086870301860fe41f383e90ac219cc0de947325f61da403684a701c610bc073820b040241c2105c4d122a9080625784e11132227443e88670a360e3c20a914283f3000c50e826b1bfe41dc1ec81c504ca1a4434e86e309a626040fac19b0b45071613c91ab051106d650e80bd005e2cd42128173877a060209fc00308460fa459a81eb1bfe07dc33981cd00ae171408b9522817b12d40179069099a02f403d813f01ab000c2a5842307d20f9c13580c5005e07ac6ff89c103ee4f7c009827924220cec10a8287023d01ee00180110a9609ac06281170b564a74558809106e6015c06a8307000e0cec03d413f800602f42a5826b018a00bc0f58dff00b63a74770813f1db1016e02d8278827f12bc05e9427079a0ef41748403005e01fc0a740d3800637fca2b81f700ae2c8c2e286a30c4e4a6205ec003017a034c07dc117027d034e001802f017a06ac82283c520fe403c741826b018a37fc8388097095e14d4079842313823e0c1f3800702e6034a05ec003005e41fc80780c503d637fc74085330a7e41c42578a1d208a0f140798f83017a025c4e080fb01a740d406981c50369025e83f85cb012e000c83e900f20fe41c430f876b031a12bc29a8669006e414a0abc0030a7e0d6a09fc05703ee0d6a07dc007002603ec9e1411f842e0854a7b81e081bb12bc37840db8562557456c40d38e5e1cac81a40c5800600cc0898052812f) (q (ReplayFast.packedGroup 6 0x57c00e86fd07ae009425084ab015a02fc130825f06d6067c0e287cf03225382054c02900b61d2c39f805f002e057c737905f018a513c825800300c2489c925407b80061ab454685b1227d016e00b805f005212fc03d903d02be151c01280a900b60316176905e80b7000c37e924b0dfe3bd42dc8039020e016a054c017005212fc03d903d00be417ca27904a80f7113c206930680bf00a425f801702be017c220815d020206f4217844f0ac2039c268903c8053000c00b815f00521bf4012807b001202a4062924b07a216e401c85b328164844232847103161da404787d10a660aa4191903d06f6416482d9061200e12bc20c861f06b1031600b807b000602f600482e28153000c00b807b00120254014407b8006005c014807b29b6025677a82e280f7005c82c8003002e057c0148025012a07dc04c807b03b246aa03dc003002e00a482d802502be0254076904b082a0df4257807b03ee401c08294bb2af240b204cc00304c609bc0898976812b000c00b8063021a044c08a905f0006005c014802502be46ac37e905b20b212bc04a841905c600dc92583d10b724ea48ff86152816484406d81e5200e119424282190a66146415288a702b6208417b4095802e4182031c003002e23e417140298006005c01481170a82536c6a882e28053005c014903d00c6024e00b905d1fe2401c1e2821e8107005c82c40638006005c031807b00120b8c001806300f6005c01280372406000c0e9801702be04dc00481f303de020c2e191b10d464c2c15e837900d3000c08980688107000c0f781f3006e02541dd847700b501ee00b905e80c700a403140778b3e011a031c01700c6566c81e4063802e0bb48a54029800600a4a6d806300f601dc001407b8006515c014407780aa000c01e81f7002e00940af807506d601dc10b8003002e002414993cb1382024c82f80171ef64164825905b01ea12bc1be8415020a401a03bc00303ee521203ac0031fa625da031c0030052005c012815f066d00f6001826d161e0dfc3ba4029800601d400b806306c601cc01b83c928a200a482f905d20c2416482d8679083205b42578521205a00f47f8809f200e07444ff810480c7000c00b802502be01dc1718003081e0f24119847108f6018c1ca40778022000c00b8025081e01d40af8077079208cc738847708e2065c03192c9072a23e4264928b022a16f402d407785c6000a03ac0031d2601ce0018065802e0b8a017d05d1fe2027480340258006055400281531d9d008e0aa80051d9d005e00b90b501a9005e0018017017a09ac062802f03d637fc0118073285e01ec03b8025106241b403a8279235601941b381cb29f501d60018eb7289e3b1a032c27923561c0c1b392972ab20682012ca1d03d601dc039942f00f6034c00b80bd00ea01948bb80250782454a03ac003017a005c039942f00ea01ec0f5807701a61e14011826b005e37fc05a802104ae170c24183670d2a1a8c3ae81a080ef1094039c017017a07ac1de83cd07a60f64039808280cb019403a407387b20f4c1e683bd0a7e1514069807680cb566c039913c804b011c8a940238006004400b80bd04d6031401781eb1bfe00941e983d9013214fc2a284990936106c069876300ea01e4032802304f20a64192867f0cf6073a04cc02507b20f4c1e683bd002e02f4041c13902ae12d403bc075008e44f48a98073a2a20be48ab4025884a000c017942f0ec6005c13580c503d637fc039806523560094a048485039600840e2406584ca1b8c37283351da900960018073004a07ac06280bd002e50bc03d802f0ec628741358dff04f246ac38180652aa231bc17086d50da61e0c15284a708f24ea410481e700fa41b2032c017285e41b403980250ac202f4a178017005e1d8c50e80650e5a40ba032c00303d609ac0628dff04f202f4a178405002e04fc032823f149e4f6c217847b01ce00840e280b7037a13440a690df18ae1fc2039c003004a07ac06280bd002e50bc03d802f0ec628741358dff01a601d41bb8785254a025403b80830e5a04fc03284590b361a7413c94f7149e123c03983250cf6466a041d1292b3644ca03bc49d1cea4bcca7b810b1eea2f9c2fa8076804b07ac06280bd002e50bc03d802f0ec6287401a80d300ea00943c29409093a068203bc72d226500d6001826b1bfe00b60f48cbc804b005ca179067000607ac01780c504d602f400b942f00f6287401280d31bfe01dc0168003006a170c654848f147e501203bc003017a005ca1781eb00f600bc3b18a1d00ea034c3c28dff00ee4f5424180210b8e020a03bc1a705420a640d04075a2b2566c8ce402d9cea53da012c76302163dd409f80d102f20094078856903f253da012cc0100822d7a00bc003099a02f413580c5005e07ac6ff80d5035601d47be8021079a23e413c847b090a120c00b88312356096c012802d06ce4a5c152823d2aa100b626694610ec604fa012c4cd00ca02a40c28a4f28c20784662809919ed005e00181ab00ea0084242847b018a37fc13581eb1efa09e4a2b93a9016a133406a80bd005e2cac2e191b10d2a1a8c3ae8077004a01940548a4f28c207842cc80171a4100960018077099a03540178075016a515c6ff85c30d2a1a8c3ae93a923620f34a288b2b0356008424288f91efa00dc05e802d25a2009203bc003099a) (ReplayFast.packedGroup 6 0x9240cb93450de10066007801700da006c00c876b231e464c04e90f2803746448c9867d2319003e001800f00360192016c003003a005c02c91968037000c9d48003002e057c92585b9006e01040d48703001e008c77a801d0f0a16cc01e806100361d1c1b381a100d9006e008800307a2005c0af803d00c2492c2dc8037008206a4381800f004600e4092801b23563bd400e8785281616cc03680c700ba0a6c104802d075a01f4008805a80bb000c00783d1002e057c01e8061249616e401b804103521c0c011803900da3bd400e87850b6600b400881a103be016e27b811c80370044001801702be492c2dc8037008206a4007802300720f44a0585b3007a0184217844f08a611fc2288123003501569d48002803740f41ff87030046057c8d5802d2aa215841c7886d0fe6028c81687e70556417a007c0031e76000c01e81f7015e007425f805d001e006c33a85b10ce618a400b815f169a026402a80630b6e3f4c03a800900b60d9c14d856508f21294034824e80b7000c0fb80af002e057c04c803d097e015402d806280ab000c0fb801d007a12fc02e800f003619cc31486750b6216dc05780170012057ca9d8b4d00aa01e403d806b0eb22184127801303f501ae00184fb0c52005c0af81f7015e0264004801d151a1d7c03582c9056e46dc240825a80f7437436685a30bfa083a03cd4030b1a17f403c40558006005c00e803d00ba12fc0fb800f003601d4339862907d202bc004815f03be060c02a8565120640f203ac00303ee007401e84bf00ba003c00d86730c520fa405780170012057c362807503061d7a03cc9670421006e4c6801b00c5003e001805d002e057c0fb80af013200f425f801d00da003c03c83e90ce644fc4c685b70bf217fc0318115005901e600181f700da003c057803d002e057c02586290c4e01e403ac00303ee02bc01e801702be120c37c85f700f501b600b801d20c5003e001805d03ee02bc01e801d002e057c007806d009618a423486750b6e022c19f82bd06ce01d2045c00303ee007402e800f007a01b4025862908d219d42db8627097e0d4c00b815f015e02640048063022a3f4c0978367205a022c5a6850901ce02b405480ab207a032c0f082b5044d02b600185b703ee02bc00b815f09024f642fb86d900f502ae1e0904a815305f40548dd90f263752054c78d0f3e375a045c04b0c4e18a400b815f00f32d342d6406d80060174007801703ee02bc01e84bf003a0fa4339898d08d2018c054806d06ce0a6c03c808b09fa1292045d3170fce022a03cc00309f24dac034c0131381003e0018011002e057c0fb80af0132196401e84bf0b960074060803f0342263498b8063022a06740fe91ab0e0e02a427c84f104f6003c0348d3d1b1a36846468d670d6a01e2034c27b00d21eb44158d7f196e352c03cc6f3066605bc0d988e880d336046f38c49065a0b2c5c3902d052a0c82007c0690f461e9c69a8d49196a35f40b782cd03da003a034c0690f3e1ac43798d6304ea34e421888e880d334ec5fc8d6519160ccc16c816f03da2232031d4ad0005017602e803c807f08d411b803f0f521e846cd403f846e36743d78e10807b000c01e8117121600fa02ac01d002e02aa01fc03d0006005c04a403d803a005c2a6803d00aa03dc831403d8006005c01f8023007a007412a815f20b641642578069205a0d841b3806300ea01cc2dc924a8047008c00140638006005c00e825520b2416c2578069205a0d9c0af81ef00c600947e9406981f20b5c82f403f800600f400b801d04aa15340af800903ee02bc04c816700d219d42da85b700f20d9c14c829b053a1d8c02f803f207a02ae8b9944f232901e6001801d002e057c7e9827906c20cfca5a80e080d3000c008801702be07dc0578009003a11a41a280a900f20d9c209805f800607dc05780b70166078201fc22d007e2de41038b7a80b300148b9403d802e416c0018017004a00742a6815f007a3cec92583d1281611dc2dc80410f0a09e438180588083000c00b815f04be07cc0bd403d8006005c012801d02be00f48b98005232e07dc02f403d802e009401e801d04aa15340af80f70082077c11a8f9305ce4e44389807b04de1b3c98c40418006007400b802502be1be4020898d00d21dfc3c1807b022a1aa42254069800600744c68703002e0094264806924d60b8c054c0030e36005c0af913f0ef616dc03a4041803a005c2a6803d04aa02a402081930c1600fc6444041803a005c2a68255007a0104054cb7716e21e6c5be403d800600f40fb80730006007400b854d007a07dca5083d12816122c02cc1df20c5015600b905a807b000c00e8017004a015402c848b007a127c04dd40b05c5016600182550a9a08d40ef801b27223e4c389805904de097c004875d000e02fc3b186cf0da2026a02ac003002e00740af8055232e017e04c890b00b704544af40558006005c00e8005275245ca01ec49709160b241518017004a057c04c80bf0df22a3403d86730ef602ea014c0c5207900760148547002e02a481e844f049a0c7c0018017015240f4014805b0e961cfc0af801d079201842c393531ce10076001801705c6000c0088017005212fc054903d0a8e093400e805b0ea6017c0af81f729b600f49da80990c4e015433a80ab023d015600180550b890076008844f0a8e)))) (q (q (ReplayFast.packedGroup 6 0x5413580290302053c9298b3507f20fa429980270372105c01591a9208a41c4834907f201e12dc079876b2b3e012430f8f8302961fa44319035021a013c186805700a6071c2b081f3006606da015c005011a011c8208223200612dc0824029800a02340128015005a00a4015904f2076413482b80ef0a6a1cac040900480570014016802500520c3c04680150782410411184b7082a04148014029a08a0f048294027800607dc014802a804b007400a8005005a09ac205910122d6474c47285450902123424c802700060b1c83c8011000600144a982c723a6102c1398025077a37fc2e3808d2086419c83d900d03c60a2cacf87272066218c0ea8266804f004400182c723a6102c13980251bfe171c0138035291a00140468241202612dc1ff807e806b000c16391d31bfe171c013841506fa0ef4880853308160014046904720d6404425b83ff028e03bc0248347206e075442a861707e2188c71d92c310c606541224027a0aa0ef481d9005209a415cacf876b0cfa218c7058e130b9e56a2012d04f20e600140469065201641bc201835c803b000c00a80050dce09dc13886e50242015c0fb801d081645ac472804c803b398413b82710d3a1a4400e83d909a607d401a401d9d06566c0fc401584d614fc1d580011416108a000c003000240f400a8ef52a0e031400193d3077a3bd41cf801d004a41742b68ff0804b004c82e8177004a401c01e8174804b00440738a6720b10076001801327a605fc77a8145003a37fc952401d83a6193c0b28163004e530200ac0030002004c17140018006530c29f9105084a0ef40a780030a7e108c1fc8013150a441457394c3002a00140468001208d00560098005289e023483e9077007612cc03f900e8027000c00e802502be07dc16380050232046c6ff89c10652029c0098015016e257c0cf80c3037a50241488cef03c2017c97a903d0ac213440ba842f0086293c0814015800607dc00e802502be37fc08d80a70652015ca2b81b1002a00fc313804b0b8a085c5918675053a0d9ca04804080970a7c1508203164619d4020c527260a12a494583da807f004408885250055005600189c1002a001c0fb805728ae37fc16383e9227e00ac90085230a4e00fca4281e106ce085c0da88df07220f6a01fc19910f6085a017c0772079007600181f7058e0014135853f150a0eac88282d50232046c6ff8423084a12d401781b1015e007405383e707d20ef416194850a5207340de81e10b8a0d9c34a81cb24ba06241af82a1036a0c8401f842f01ce054483d9167215e0724874401d800607dc0208a8503360072020c003138200cc0fb80af000a00b41358dff00460e0408d853f014e0fa4a7b81d6805f000c0fb805700460e0429383e9005500b6001822b004100ae0158002803b000c002801c805707dc33940298006001406b92028047000c6ff800503ee270402b80330d550076901821700ae00cc45f40178006126c10e400f84c64c22002c005002e003c00e800900510076001801705c6005c002903d001e0314017800300da005c002811700a10016002801d002e057c011840d0056010401688d30afa1614039804b0c521d7c02d80591da1016e0018011081a012c31484bf017202942408aa480b3008c2068041002e001402c804b0c2e40b4007905d20be0b6c7bd402d801e007400b802c80b3103422b858e805b417c202802c8083000c0158017017900ae00880030046103425f8017000a40b4007815f240a012c30b802b069e2b5482e8f7b1fe2401ca5b818f025608c40a0880b23fa53440df402b8006515c01184bf001e00aa011c0030022018408a801d002e057c00280410012008c02d854d00b2103c81694bb00ba4cac1e482330292042c89784710492065c1ca81110f961154264876117b9018600188f900bb000c00b80bd0081016e0088003081e045c2628301041a044499a83730e76065a02cc0030a66095404881170519010600b80590082417a02cc003003a005c29980fb04a9010600b801d000a40b400794bb20c6417482c867f014100be47c8002800b001401780ff0006004425f80170012003c00e815f1cde417c0628405005a40f446980b903fe4ed45468a2d09020b22017c005002e0024007801d005e418c82e90591ef6401c16e905e805f000c0178005002e0024007801d287a418c82d905d20964164803905f095e0df420a80c8805f000ca2b8004805b418c82e867f005d0066001848d04d10016002801900e612fc0078017005200ae0088ab50b0e4ed4015862a8033000c00b800501fe12fc208816b0eb6076c094848d0135001600280190006005ca1e84c5022e057c016816101bd00b60018117269d006600b801d0a9a095400c807320b2000c00e80170806418c82d9061095e1dac20c8b1b11f204340a5801b8c3e401a00cc003003a005ca508f1711fe0b8a002c0830006007400c8117098a001400d81f303de01cc01b822528924cfa00dc003098a045c00e88ff075200b400980e501be03f499a8307060618ec04884830a610016001800f002e55dc2bd800520be05dc7fb81c121dd006600b8019003600f60e08ff08037005c8034019802e416c2018017003a12bc039854d04aa006c00c8ff08037000c00b801d04aa3df4007815f03aa024c81e83c90466103c97c84710a42) (q (ReplayFast.packedGroup 5 0xc342b0916b006615b40068015009201fc02382c1004500c60138029003a00e401887ed0fde219c8f791ad00662e24021843d150a00aa01cc02907820ffc1bd804501f200bc023802b095e105401c800d23da0184431403980520dec73d842f002a05c4928403180520ffc026804e805f039c01d8044802700c4009805f00de0074044802e802700740188039096a004a01cc039008600c400e90b5004d00e602e8031004e00cc01c8023031a005201cc01d0a8a1024014803907fe09ac15f8035292a21b43f9827f008e060c000807080bf12d400e405d8062009c512801c806300a401883c1002100c6266801d00de022401580292562218c1fd801d06f612bc0088031082a017c299853500862e2401981ad00460afc02e4061a696005202fc029086a03d4184405d802a4d2c01a40298052287400e405b8a96010a02cc3c50065000600080e880070d3400140578002049a029c0010706000a028c0b5000500860108002808b0004022404d800204ca025c1310005011e0009014808700048134041a142000a01fc0012392000a01ed43f000500ee51080028073000472b40378002449201ac001204500ce0009020805f0004891402b8002407a014c001202d009e000901c804b00047b940238002409200ec0012035006e00090c8802b00047ff401380024452008c0012031003e00081a4801b00047f44009806e000a003c349000500160ee800180060054000800520b6004c04a400580060004002808d002a39bc135850d096e001c82f800905c6418492583d1003a10642dc85b3281640f4028803908ca11c41bd83ff20c61bf4908808f04961f443b4853300360d62003c0030a1a000400a8e6f04d6001400682e3209607dc4e0944f00ae001c019903d001e04f2006c08500050006001801504d6000417180130006412c82d8415000a023425b82e3058e417c017840506fa07dc82e8e6f1bfe480c02b8033021a027c8038121106e4d2c08283511ef6202c0878cef0cee070c82c80671fe1000600180151cde09ac006905b1d260002006c011000600dc00a905d000a023428684b70046417c004801d20c240f420c837b07fe0f146ff93a9045604ec0f2900707760034066922d02864a948168ff103764c2c46780ea8047000c00a800505da08bc81e401d800600141174015943a12d4002802d003a00541e283c32075005600e8025002a0014016830f029e009c011959b208210540154023a0d2172c0118096804f0094002802d029e0c3c046801d0b960054472802307f206e420b802b20e2094c807401d804a0074a138b8902e500760018005005a0c3c0468025003a) (ReplayFast.packedGroup 3 0x63cd800119f1001e001801d079a00fa001c013004a017c014801d070e00440138031006a102c006804501f200bc0ac804722d6000c15d82bf11ca12341534003803a45ac019802b0816008c00180070846523402d400d801a023400a84ad095e012c02b802a802b00742058029078200e415f80150a6606f437881750e4e0d0a01cc01d081600a41e083ff0046108c01c8533037a1bc40ba804f0e4e158498683648073105c00e840b00520ffc1bd84230a6621344388038801b0074205802907820ffc259800d10c621b443787f3009e06f400a8023007302c48b58032802b188414182be801b12cc01483ff003a))) (q (ReplayFast.packedGroup 2 0x60018009003a010402a8029070e09ac00391e3004201441e682590b7619b4a13842500860064241802d035e003405480010ec6178c005801f047205a443d8086801b0164014400180860074ab28029070e02a43b185e3001a038c182953b030e08a4000813519bd003605483130636061c0008205065d) (q (ReplayFast.packedGroup 1 0x1441e68007007a0aeca13866d001e0ddc0219467000a071c00b848300fa4f543938ff7006e0ff400d40018006007429c80010006002400e948300a5) (ReplayFast.packedGroup 0 0x4001805503ca007401483870042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40765 : (runProg 6 (evenMask 217) (s40765,get4 s40765 0) p40765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h68 h70 h80 h85 h103 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u72 := (R u8 Z353 8)
  have u7 := (R u8 (R u6 (R u4 Z354 4) 6) 8)
  have u16 := (R u8 (R u6 (R u4 Z364 4) 6) 8)
  have u24 := (R u8 (R u6 (R u4 Z365 4) 6) 8)
  have u40 := (R u8 (R u6 (R u4 Z366 4) 6) 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s40765 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R (R (R Z7412 u16 16) u80 80) u85 85),(R u1 Z9 1)⟩,⟨(R Z1197 u85 85),(R Z4356 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1913 37),Z5151,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2682,(R Z5857 u120 120),Z2682,Z2682⟩⟩,⟨⟨Z488,Z3670,(R (R Z7488 u16 16) u80 80),Z488⟩,⟨(R u27 Z1397 27),Z4514,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2254 108),Z5338,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z2881 u24 24),(R (R Z6338 u16 16) u80 80),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z716,Z3876,(R Z7630 u85 85),Z716⟩,⟨Z1533,Z4646,Z1533,Z1533⟩,⟨Z2376,(R Z5477 u120 120),Z2376,Z2376⟩,⟨(R u108 Z3097 108),(R (R (R Z7073 u7 7) u16 16) u80 80),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u91 Z979 91),(R Z4174 u120 120),(R Z7804 u40 40),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5051 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2573,Z5705,Z2573,Z2573⟩,⟨Z3259,(R (R Z7198 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u65 Z32 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4402,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),Z5169,(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R u101 Z2729 101),(R (R (R Z6110 u7 7) u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3747,Z7518,(R u27 Z522 27)⟩,⟨(R u91 Z1429 91),Z4546,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2270 108),(R Z5399 u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2938 121),(R Z6448 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4064,(R (R Z7665 u24 24) u40 40),(R Z773 u80 80)⟩,⟨Z1549,Z4676,Z1549,Z1549⟩,⟨Z2415,Z5497,Z2415,Z2415⟩,⟨(R u121 Z3149 121),(R (R Z7103 u7 7) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z1036 u68 68),Z4230,Z7845,(R Z1036 u68 68)⟩,⟨Z1770,Z5078,Z1770,Z1770⟩,⟨Z2591,Z5750,Z2591,Z2591⟩,⟨Z3276,Z7251,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3574,(R (R Z7448 u16 16) u80 80),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1350,Z4440,Z1350,Z1350⟩,⟨(R Z2143 u44 44),Z5185,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2786,Z6254,Z2786,Z2786⟩⟩,⟨⟨Z618,Z3789,(R (R Z7567 u24 24) u85 85),Z618⟩,⟨(R Z1498 u85 85),Z4580,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2313 101),Z5429,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2955 57),Z6564,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z904 u2 2),(R Z4106 u120 120),Z7737,(R Z904 u2 2)⟩,⟨(R u91 Z1584 91),(R Z4712 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2467 108),Z5548,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3188,(R Z7128 u7 7),Z3188,Z3188⟩⟩,⟨⟨(R u6 Z1101 6),Z4274,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R u4 Z1822 4),Z5100,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2641,(R Z5775 u120 120),Z2641,Z2641⟩,⟨Z3303,(R (R Z7298 u16 16) u80 80),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),Z3620,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u1 Z415 1)⟩,⟨(R u91 Z1380 91),Z4472,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2163,Z5271,Z2163,Z2163⟩,⟨Z2815,(R (R Z6312 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z668,Z3835,(R Z7592 u85 85),Z668⟩,⟨Z1514,Z4612,Z1514,Z1514⟩,⟨Z2351,(R Z5460 u120 120),Z2351,Z2351⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6704,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z930,Z4140,Z7764,Z930⟩,⟨Z1634,Z4916,Z1634,Z1634⟩,⟨Z2541,(R Z5649 u120 120),Z2541,Z2541⟩,⟨Z3207,(R Z7167 u7 7),Z3207,Z3207⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z4312,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u37 Z1885 37),Z5128,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2658,(R Z5811 u120 120),Z2658,Z2658⟩,⟨Z3337,(R Z7376 u40 40),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R (R (R Z7417 u16 16) u80 80) u85 85),(R u65 Z20 65)⟩,⟨Z1229,Z4364,Z1229,Z1229⟩,⟨(R u101 Z1933 101),Z5155,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2689,(R Z5864 u120 120),Z2689,Z2689⟩⟩,⟨⟨Z498,Z3713,(R Z7492 u85 85),Z498⟩,⟨(R u27 Z1401 27),Z4522,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2258 108),Z5366,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2916 57),(R (R Z6344 u16 16) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z722 u70 70),Z3880,(R (R Z7644 u24 24) u40 40),(R Z722 u70 70)⟩,⟨Z1537,Z4656,Z1537,Z1537⟩,⟨Z2380,Z5481,Z2380,Z2380⟩,⟨(R u57 Z3106 57),(R (R (R Z7078 u7 7) u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z989,Z4182,(R Z7810 u40 40),Z989⟩,⟨Z1726,Z5056,Z1726,Z1726⟩,⟨Z2579,Z5714,Z2579,Z2579⟩,⟨Z3264,Z7205,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R (R Z7434 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4412,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2067 57),Z5173,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2740 101),(R (R Z6173 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3754,Z7525,(R u91 Z544 91)⟩,⟨Z1449,Z4554,Z1449,Z1449⟩,⟨(R u108 Z2274 108),Z5403,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2942 121),(R (R Z6464 u24 24) u40 40),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z830,Z4076,Z7691,Z830⟩,⟨Z1553,Z4684,Z1553,Z1553⟩,⟨(R Z2429 u103 103),(R Z5503 u120 120),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3161,(R (R Z7108 u7 7) u24 24),Z3161,Z3161⟩⟩,⟨⟨(R Z1040 u68 68),Z4242,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1787,Z5085,Z1787,Z1787⟩,⟨Z2600,Z5755,Z2600,Z2600⟩,⟨Z3280,Z7255,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3589,(R (R Z7452 u16 16) u80 80),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1354,Z4448,Z1354,Z1354⟩,⟨Z2148,Z5190,Z2148,Z2148⟩,⟨Z2798,(R (R Z6294 u16 16) u80 80),Z2798,Z2798⟩⟩,⟨⟨(R Z640 u5 5),Z3811,(R (R Z7574 u24 24) u85 85),(R Z640 u5 5)⟩,⟨Z1502,Z4587,Z1502,Z1502⟩,⟨(R u101 Z2322 101),Z5441,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2975 121),Z6588,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z911,Z4114,(R Z7742 u40 40),Z911⟩,⟨(R u91 Z1591 91),(R Z4719 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2475,(R Z5581 u120 120),Z2475,Z2475⟩,⟨Z3195,(R Z7136 u7 7),Z3195,Z3195⟩⟩,⟨⟨(R u6 Z1105 6),Z4286,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R u108 Z1846 108),Z5106,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2646,(R Z5779 u120 120),Z2646,Z2646⟩,⟨(R Z3312 u120 120),(R (R Z7303 u16 16) u80 80),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z443 65),Z3637,(R (R Z7476 u16 16) u80 80),(R u65 Z443 65)⟩,⟨(R u91 Z1384 91),Z4488,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2191 u44 44),Z5283,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨Z2830,(R (R (R Z6317 u16 16) u40 40) u80 80),Z2830,Z2830⟩⟩,⟨⟨(R u6 Z676 6),Z3858,(R Z7596 u85 85),(R u6 Z676 6)⟩,⟨Z1518,Z4620,Z1518,Z1518⟩,⟨Z2355,Z5464,Z2355,Z2355⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7043 u7 7),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z934,Z4148,Z7768,Z934⟩,⟨Z1647,Z4964,Z1647,Z1647⟩,⟨Z2553,Z5665,Z2553,Z2553⟩,⟨Z3211,Z7177,Z3211,Z3211⟩⟩,⟨⟨(R (R Z1169 u7 7) u24 24),Z4326,(R (R Z1169 u7 7) u24 24),(R (R Z1169 u7 7) u24 24)⟩,⟨(R u101 Z1892 101),Z5133,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2662,Z5816,Z2662,Z2662⟩,⟨Z3372,(R (R (R Z7399 u16 16) u24 24) u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R (R (R Z7421 u16 16) u80 80) u85 85),(R u65 Z24 65)⟩,⟨(R Z1249 u120 120),Z4378,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z1939 101),Z5159,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2696 u120 120),(R Z5869 u120 120),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z505,Z3719,(R Z7499 u85 85),Z505⟩,⟨(R u91 Z1421 91),Z4530,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2262 108),Z5375,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2930 121),Z6362,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z747 u16 16),Z3884,(R Z7651 u24 24),(R Z747 u16 16)⟩,⟨Z1541,Z4664,Z1541,Z1541⟩,⟨Z2389,Z5488,Z2389,Z2389⟩,⟨(R u57 Z3118 57),(R (R Z7083 u7 7) u24 24),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z1011 u24 24),Z4192,(R Z7814 u40 40),(R Z1011 u24 24)⟩,⟨Z1749,Z5066,Z1749,Z1749⟩,⟨Z2583,(R Z5734 u120 120),Z2583,Z2583⟩,⟨Z3268,(R Z7216 u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3540,(R (R Z7439 u16 16) u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1324,Z4424,Z1324,Z1324⟩,⟨Z2122,Z5177,Z2122,Z2122⟩,⟨Z2766,Z6180,Z2766,Z2766⟩⟩,⟨⟨(R u91 Z555 91),Z3763,(R Z7531 u40 40),(R u91 Z555 91)⟩,⟨Z1467,Z4562,Z1467,Z1467⟩,⟨(R u37 Z2284 37),(R Z5408 u120 120),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2947 57),Z6528,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4084,Z7701,(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),Z4692,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2434 u103 103),Z5507,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3178,(R (R Z7114 u7 7) u24 24),Z3178,Z3178⟩⟩,⟨⟨Z1051,Z4252,Z1051,Z1051⟩,⟨Z1811,Z5090,Z1811,Z1811⟩,⟨Z2621,Z5762,Z2621,Z2621⟩,⟨Z3284,Z7279,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z343,Z3596,(R (R Z7457 u16 16) u80 80),Z343⟩,⟨Z1358,(R Z4456 u120 120),Z1358,Z1358⟩,⟨(R u108 Z2155 108),Z5212,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2802 u120 120),(R (R (R Z6300 u16 16) u80 80) u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z647,Z3820,(R Z7579 u85 85),Z647⟩,⟨Z1506,Z4594,Z1506,Z1506⟩,⟨Z2336,Z5445,Z2336,Z2336⟩,⟨(R u121 Z2979 121),(R Z6628 u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z920,Z4122,Z7754,Z920⟩,⟨(R u91 Z1598 91),Z4726,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2490 57),Z5587,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3199,(R (R Z7146 u7 7) u40 40),Z3199,Z3199⟩⟩,⟨⟨Z1132,Z4296,Z1132,Z1132⟩,⟨(R u108 Z1852 108),Z5110,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2650,(R Z5784 u120 120),Z2650,Z2650⟩,⟨(R Z3316 u120 120),(R (R Z7320 u24 24) u85 85),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z463,Z3644,(R (R Z7480 u16 16) u80 80),Z463⟩,⟨(R u91 Z1389 91),(R Z4498 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2198 108),Z5315,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6325 u16 16) u80 80),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z681,Z3862,(R (R Z7609 u40 40) u85 85),Z681⟩,⟨Z1525,Z4628,Z1525,Z1525⟩,⟨Z2366,Z5468,Z2366,Z2366⟩,⟨(R Z3075 u44 44),(R (R (R Z7053 u7 7) u16 16) u80 80),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u27 Z945 27),Z4156,(R Z7774 u40 40),(R u27 Z945 27)⟩,⟨(R Z1655 u80 80),Z5005,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2560,(R Z5676 u120 120),Z2560,Z2560⟩,⟨Z3239,(R (R (R Z7189 u16 16) u80 80) u85 85),Z3239,Z3239⟩⟩,⟨⟨Z1181,Z4336,Z1181,Z1181⟩,⟨(R u101 Z1901 101),Z5137,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2666,(R Z5847 u120 120),Z2666,Z2666⟩,⟨Z3378,(R (R (R Z7403 u16 16) u40 40) u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3510,(R (R (R Z7425 u16 16) u24 24) u80 80),(R u65 Z28 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z4392,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z1972 37),Z5163,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 Z2703 37),(R (R Z5894 u16 16) u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z509,Z3742,(R Z7509 u24 24),Z509⟩,⟨(R u91 Z1425 91),(R Z4538 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2266 108),Z5379,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2934 121),(R Z6432 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z768,Z4052,(R (R Z7661 u24 24) u40 40),Z768⟩,⟨Z1545,Z4670,Z1545,Z1545⟩,⟨Z2404,Z5493,Z2404,Z2404⟩,⟨(R u121 Z3138 121),(R Z7092 u7 7),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z1026,Z4216,Z7837,Z1026⟩,⟨Z1761,Z5072,Z1761,Z1761⟩,⟨Z2587,Z5742,Z2587,Z2587⟩,⟨Z3272,Z7239,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3568,(R (R Z7443 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1344,Z4432,Z1344,Z1344⟩,⟨(R Z2139 u44 44),Z5181,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2776,Z6230,Z2776,Z2776⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3782,(R Z7544 u40 40),(R (R Z588 u16 16) u44 44)⟩,⟨Z1483,Z4572,Z1483,Z1483⟩,⟨(R u101 Z2304 101),(R Z5414 u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2951 57),Z6554,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z894,Z4096,Z7728,Z894⟩,⟨(R u27 Z1570 27),Z4704,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),(R Z5538 u120 120),(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3183,(R Z7118 u7 7),Z3183,Z3183⟩⟩,⟨⟨(R Z1067 u5 5),Z4264,(R Z1067 u5 5),(R Z1067 u5 5)⟩,⟨Z1815,Z5096,Z1815,Z1815⟩,⟨Z2630,Z5771,Z2630,Z2630⟩,⟨Z3296,(R (R (R Z7294 u16 16) u80 80) u85 85),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R Z352 u103 103),Z3615,(R (R (R Z7462 u16 16) u40 40) u80 80),(R Z352 u103 103)⟩,⟨(R u27 Z1374 27),Z4464,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2159 108),(R Z5218 u120 120),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2806,(R (R Z6305 u16 16) u80 80),Z2806,Z2806⟩⟩,⟨⟨Z656,Z3828,(R Z7586 u85 85),Z656⟩,⟨Z1510,Z4602,Z1510,Z1510⟩,⟨Z2345,Z5451,Z2345,Z2345⟩,⟨Z2998,Z6680,Z2998,Z2998⟩⟩,⟨⟨Z926,Z4132,Z7758,Z926⟩,⟨(R Z1629 u16 16),Z4905,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u121 Z2523 121),Z5637,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3203,(R Z7158 u7 7),Z3203,Z3203⟩⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z4304,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u108 Z1861 108),Z5114,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2654,Z5788,Z2654,Z2654⟩,⟨Z3326,Z7347,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z475,Z3663,(R (R Z7484 u16 16) u80 80),Z475⟩,⟨(R u91 Z1393 91),Z4506,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2222,(R Z5323 u120 120),Z2222,Z2222⟩,⟨Z2860,(R (R Z6332 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨(R u6 Z691 6),Z3868,(R Z7623 u85 85),(R u6 Z691 6)⟩,⟨Z1529,Z4638,Z1529,Z1529⟩,⟨Z2370,Z5472,Z2370,Z2370⟩,⟨(R u108 Z3092 108),(R (R (R (R Z7069 u7 7) u16 16) u80 80) u85 85),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u91 Z970 91),Z4164,Z7787,(R u91 Z970 91)⟩,⟨Z1659,Z5039,Z1659,Z1659⟩,⟨Z2567,Z5699,Z2567,Z2567⟩,⟨Z3251,(R (R Z7193 u16 16) u80 80),Z3251,Z3251⟩⟩,⟨⟨Z1193,Z4348,Z1193,Z1193⟩,⟨Z1905,Z5145,Z1905,Z1905⟩,⟨Z2675,Z5851,Z2675,Z2675⟩,⟨Z3432,(R (R Z7408 u16 16) u80 80),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R (R (R Z7413 u16 16) u80 80) u85 85),(R u1 Z15 1)⟩,⟨(R Z1198 u85 85),Z4358,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 (R u6 Z1914 6) 37),Z5152,(R u37 (R u6 Z1914 6) 37),(R u37 (R u6 Z1914 6) 37)⟩,⟨Z2683,(R Z5858 u120 120),Z2683,Z2683⟩⟩,⟨⟨Z491,Z3707,(R (R Z7489 u24 24) u85 85),Z491⟩,⟨(R u27 Z1398 27),Z4516,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2255 108),Z5342,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6340 u16 16) u80 80),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z3877,(R Z7632 u85 85),(R (R Z718 u70 70) u80 80)⟩,⟨Z1534,Z4650,Z1534,Z1534⟩,⟨Z2377,Z5478,Z2377,Z2377⟩,⟨(R u108 Z3098 108),(R (R (R (R Z7074 u7 7) u16 16) u40 40) u80 80),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u91 Z980 91),(R Z4176 u120 120),(R Z7805 u40 40),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5052 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2574,Z5707,Z2574,Z2574⟩,⟨Z3260,(R (R Z7199 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3521,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u65 Z33 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4404,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),Z5170,(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R u101 Z2732 101),(R (R (R Z6112 u7 7) u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z528 27),Z3749,Z7519,(R u27 Z528 27)⟩,⟨(R u91 Z1430 91),Z4548,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2271 108),Z5400,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2939 121),(R Z6454 u24 24),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4068,(R Z7673 u24 24),(R Z774 u80 80)⟩,⟨Z1550,(R Z4678 u120 120),Z1550,Z1550⟩,⟨Z2418,(R Z5499 u120 120),Z2418,Z2418⟩,⟨(R u121 Z3150 121),(R (R Z7104 u7 7) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z1037,Z4232,Z7849,Z1037⟩,⟨Z1773,Z5082,Z1773,Z1773⟩,⟨Z2592,Z5751,Z2592,Z2592⟩,⟨Z3277,Z7252,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3575,(R (R Z7449 u16 16) u80 80),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1351,Z4442,Z1351,Z1351⟩,⟨(R u108 Z2144 108),(R Z5187 u120 120),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2788,Z6256,Z2788,Z2788⟩⟩,⟨⟨Z621,Z3792,(R (R Z7568 u24 24) u85 85),Z621⟩,⟨(R Z1499 u85 85),Z4582,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2316 101),Z5431,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2956 57),(R Z6570 u40 40),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z906 u2 2),(R Z4108 u120 120),Z7738,(R Z906 u2 2)⟩,⟨(R u91 Z1585 91),(R Z4714 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2469,Z5550,Z2469,Z2469⟩,⟨Z3192,(R (R Z7129 u7 7) u40 40),Z3192,Z3192⟩⟩,⟨⟨Z1102,Z4276,Z1102,Z1102⟩,⟨(R u4 Z1828 4),Z5101,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2642,Z5776,Z2642,Z2642⟩,⟨Z3306,(R (R (R Z7299 u16 16) u40 40) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z3632,(R (R (R Z7467 u16 16) u40 40) u80 80),(R u65 Z434 65)⟩,⟨(R u91 Z1381 91),Z4476,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2168,(R Z5273 u120 120),Z2168,Z2168⟩,⟨Z2824,(R (R Z6313 u16 16) u80 80),Z2824,Z2824⟩⟩,⟨⟨Z669,Z3837,(R Z7593 u85 85),Z669⟩,⟨Z1515,Z4614,Z1515,Z1515⟩,⟨Z2352,Z5461,Z2352,Z2352⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6712,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z931,Z4142,Z7765,Z931⟩,⟨Z1636,Z4919,Z1636,Z1636⟩,⟨Z2544,(R Z5659 u120 120),Z2544,Z2544⟩,⟨Z3208,(R Z7171 u7 7),Z3208,Z3208⟩⟩,⟨⟨(R Z1147 u70 70),Z4320,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5129,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2659,(R Z5812 u120 120),Z2659,Z2659⟩,⟨Z3339,Z7383,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R (R (R Z7418 u16 16) u80 80) u85 85),(R u65 Z21 65)⟩,⟨Z1232,Z4366,Z1232,Z1232⟩,⟨(R u101 Z1934 101),Z5156,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2693,(R Z5865 u120 120),Z2693,Z2693⟩⟩,⟨⟨Z499,Z3715,(R (R Z7493 u40 40) u85 85),Z499⟩,⟨(R u27 Z1402 27),Z4524,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2259 108),Z5370,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2917 57),(R (R Z6345 u16 16) u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z3881,(R Z7646 u24 24),(R (R Z723 u70 70) u80 80)⟩,⟨Z1538,(R Z4658 u120 120),Z1538,Z1538⟩,⟨Z2381,Z5485,Z2381,Z2381⟩,⟨(R u57 Z3110 57),(R (R (R Z7079 u7 7) u16 16) u80 80),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u4 Z999 4),Z4184,(R Z7811 u40 40),(R u4 Z999 4)⟩,⟨(R Z1734 u2 2),Z5059,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2580,Z5716,Z2580,Z2580⟩,⟨Z3265,Z7209,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3536,(R (R Z7435 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4416,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2076 57),(R Z5174 u120 120),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2748 u85 85),(R (R Z6174 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z546 91),Z3756,Z7527,(R u91 Z546 91)⟩,⟨Z1455,Z4556,Z1455,Z1455⟩,⟨(R u108 Z2275 108),(R Z5404 u120 120),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2943 121),(R Z6488 u24 24),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z836 1),Z4078,Z7693,(R u1 Z836 1)⟩,⟨(R u27 Z1554 27),Z4686,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2430 u103 103),(R Z5504 u120 120),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3172,(R (R Z7109 u7 7) u24 24),Z3172,Z3172⟩⟩,⟨⟨(R Z1041 u68 68),Z4244,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1788,Z5086,Z1788,Z1788⟩,⟨Z2606,(R Z5757 u120 120),Z2606,Z2606⟩,⟨Z3281,Z7263,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3591,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1355,Z4450,Z1355,Z1355⟩,⟨Z2150,Z5191,Z2150,Z2150⟩,⟨Z2799,(R (R Z6296 u16 16) u80 80),Z2799,Z2799⟩⟩,⟨⟨(R Z642 u5 5),Z3813,(R (R Z7575 u24 24) u85 85),(R Z642 u5 5)⟩,⟨Z1503,Z4588,Z1503,Z1503⟩,⟨Z2325,Z5442,Z2325,Z2325⟩,⟨(R u121 Z2976 121),Z6600,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z914,Z4116,(R Z7744 u40 40),Z914⟩,⟨(R u91 Z1592 91),(R Z4720 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2478 108),(R Z5582 u120 120),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3196,(R (R Z7137 u7 7) u40 40),Z3196,Z3196⟩⟩,⟨⟨(R u6 Z1112 6),Z4288,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z1847,Z5107,Z1847,Z1847⟩,⟨Z2647,Z5780,Z2647,Z2647⟩,⟨Z3313,(R (R Z7304 u16 16) u80 80),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z450 65),Z3639,(R (R Z7477 u16 16) u80 80),(R u65 Z450 65)⟩,⟨(R u91 Z1385 91),Z4490,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2193 u44 44),Z5305,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2843,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z678,Z3859,(R (R Z7597 u40 40) u85 85),Z678⟩,⟨Z1519,Z4622,Z1519,Z1519⟩,⟨Z2356,Z5465,Z2356,Z2356⟩,⟨Z3052,(R (R Z7045 u7 7) u40 40),Z3052,Z3052⟩⟩,⟨⟨Z935,Z4150,(R Z7770 u40 40),Z935⟩,⟨Z1650,Z4965,Z1650,Z1650⟩,⟨Z2554,(R Z5668 u120 120),Z2554,Z2554⟩,⟨Z3219,Z7178,Z3219,Z3219⟩⟩,⟨⟨(R Z1170 u24 24),Z4328,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u101 Z1893 101),(R Z5134 u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2663,Z5837,Z2663,Z2663⟩,⟨Z3373,(R (R Z7400 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R (R (R Z7422 u16 16) u80 80) u85 85),(R u65 Z25 65)⟩,⟨(R (R Z1250 u72 72) u120 120),Z4380,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z1957 u70 70),Z5160,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R Z2698 u120 120),(R Z5870 u120 120),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z506,Z3721,(R Z7502 u24 24),Z506⟩,⟨(R u91 Z1422 91),Z4532,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2263 108),Z5376,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2931 121),Z6366,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z761,Z3885,(R (R Z7652 u24 24) u40 40),Z761⟩,⟨Z1542,Z4666,Z1542,Z1542⟩,⟨Z2392,(R Z5490 u120 120),Z2392,Z2392⟩,⟨(R u121 Z3132 121),(R Z7085 u7 7),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z1016,Z4204,(R Z7815 u40 40),Z1016⟩,⟨Z1752,(R Z5069 u120 120),Z1752,Z1752⟩,⟨Z2584,Z5735,Z2584,Z2584⟩,⟨Z3269,(R Z7221 u85 85),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,(R (R Z7440 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1329,Z4426,Z1329,Z1329⟩,⟨Z2134,Z5178,Z2134,Z2134⟩,⟨Z2768,Z6194,Z2768,Z2768⟩⟩,⟨⟨(R u91 Z557 91),Z3775,(R Z7540 u40 40),(R u91 Z557 91)⟩,⟨Z1469,Z4564,Z1469,Z1469⟩,⟨(R u37 Z2285 37),Z5409,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2948 57),Z6536,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4086,Z7719,(R u65 Z866 65)⟩,⟨(R u27 Z1564 27),(R Z4696 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,Z5508,Z2435,Z2435⟩,⟨Z3180,(R (R Z7115 u7 7) u24 24),Z3180,Z3180⟩⟩,⟨⟨(R Z1063 u5 5),Z4256,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R Z1812 u103 103),Z5092,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2623,Z5767,Z2623,Z2623⟩,⟨Z3291,Z7280,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z3603,(R (R Z7458 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨(R u27 Z1363 27),Z4458,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2156 108),Z5213,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z2803 u120 120),(R (R (R Z6301 u16 16) u24 24) u80 80),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z648,Z3822,(R Z7582 u85 85),Z648⟩,⟨Z1507,Z4596,Z1507,Z1507⟩,⟨Z2339,Z5446,Z2339,Z2339⟩,⟨(R u121 Z2980 121),Z6660,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z922,Z4126,Z7755,Z922⟩,⟨Z1606,Z4728,Z1606,Z1606⟩,⟨(R u57 Z2493 57),Z5596,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3200,(R (R Z7147 u7 7) u40 40),Z3200,Z3200⟩⟩,⟨⟨Z1134,(R Z4298 u120 120),Z1134,Z1134⟩,⟨(R u108 Z1855 108),(R Z5111 u120 120),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2651,(R Z5785 u120 120),Z2651,Z2651⟩,⟨Z3317,(R Z7321 u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z465,Z3645,(R (R Z7481 u16 16) u80 80),Z465⟩,⟨(R u91 Z1390 91),(R Z4500 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2201 108),Z5317,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R Z6326 u16 16) u80 80),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u6 Z688 6),Z3863,(R (R Z7610 u40 40) u85 85),(R u6 Z688 6)⟩,⟨Z1526,Z4632,Z1526,Z1526⟩,⟨Z2367,(R Z5469 u120 120),Z2367,Z2367⟩,⟨(R Z3076 u44 44),(R (R Z7060 u7 7) u40 40),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u27 Z954 27),Z4158,(R Z7775 u40 40),(R u27 Z954 27)⟩,⟨(R Z1656 u80 80),Z5012,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2561,Z5678,Z2561,Z2561⟩,⟨Z3245,(R (R (R Z7190 u16 16) u24 24) u80 80),Z3245,Z3245⟩⟩,⟨⟨Z1182,Z4342,Z1182,Z1182⟩,⟨(R u101 Z1902 101),Z5138,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2667,(R Z5848 u120 120),Z2667,Z2667⟩,⟨Z3380,(R (R Z7405 u16 16) u80 80),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3512,(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),(R u65 Z29 65)⟩,⟨Z1254,Z4396,Z1254,Z1254⟩,⟨Z2048,Z5164,Z2048,Z2048⟩,⟨(R u37 Z2710 37),(R Z5902 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z510,Z3743,(R Z7510 u24 24),Z510⟩,⟨(R u91 Z1426 91),(R Z4540 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2267 108),Z5381,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2935 121),(R Z6436 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z770,Z4058,(R (R Z7662 u24 24) u40 40),Z770⟩,⟨Z1546,Z4671,Z1546,Z1546⟩,⟨Z2406,Z5494,Z2406,Z2406⟩,⟨(R u121 Z3142 121),(R (R (R Z7095 u7 7) u24 24) u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z1028,Z4220,Z7838,Z1028⟩,⟨Z1762,Z5073,Z1762,Z1762⟩,⟨Z2588,(R Z5747 u120 120),Z2588,Z2588⟩,⟨Z3273,Z7242,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,(R (R Z7444 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1345,Z4434,Z1345,Z1345⟩,⟨(R Z2140 u44 44),Z5182,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2777,(R (R Z6233 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u108 Z595 108),Z3784,(R Z7545 u40 40),(R u108 Z595 108)⟩,⟨(R Z1494 u85 85),(R Z4574 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2307 101),Z5415,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2952 57),Z6556,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z896,Z4098,(R Z7733 u40 40),Z896⟩,⟨(R u27 Z1571 27),Z4706,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2462 108),Z5539,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3184,(R Z7123 u7 7),Z3184,Z3184⟩⟩,⟨⟨(R Z1068 u5 5),Z4268,(R Z1068 u5 5),(R Z1068 u5 5)⟩,⟨(R Z1817 u103 103),Z5097,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2632,Z5772,Z2632,Z2632⟩,⟨Z3297,(R (R (R Z7295 u16 16) u24 24) u80 80),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z406,Z3616,(R (R (R Z7463 u16 16) u40 40) u80 80),Z406⟩,⟨(R u27 Z1377 27),Z4466,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2160,Z5219,Z2160,Z2160⟩,⟨Z2810,(R (R Z6306 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z660,Z3829,(R Z7588 u85 85),Z660⟩,⟨Z1511,(R Z4606 u120 120),Z1511,Z1511⟩,⟨Z2346,Z5452,Z2346,Z2346⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6692,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z927,Z4134,Z7759,Z927⟩,⟨(R (R Z1630 u16 16) u24 24),Z4906,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u121 Z2525 121),(R Z5639 u120 120),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3204,(R Z7159 u7 7),Z3204,Z3204⟩⟩,⟨⟨(R Z1143 u85 85),Z4306,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1867 u68 68),Z5117,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2655,Z5796,Z2655,Z2655⟩,⟨Z3327,Z7356,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z478,Z3665,(R (R Z7485 u16 16) u80 80),Z478⟩,⟨Z1394,Z4508,Z1394,Z1394⟩,⟨(R u108 Z2250 108),Z5324,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2861,(R (R Z6333 u16 16) u80 80),Z2861,Z2861⟩⟩,⟨⟨Z703,Z3873,(R Z7624 u85 85),Z703⟩,⟨Z1530,Z4640,Z1530,Z1530⟩,⟨Z2371,Z5473,Z2371,Z2371⟩,⟨(R u108 Z3094 108),(R (R (R (R Z7070 u7 7) u16 16) u24 24) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u91 Z971 91),Z4166,Z7791,(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5040,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2568,Z5700,Z2568,Z2568⟩,⟨Z3252,(R (R (R Z7194 u16 16) u40 40) u80 80),Z3252,Z3252⟩⟩,⟨⟨Z1194,Z4352,Z1194,Z1194⟩,⟨(R u37 Z1910 37),Z5148,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2676,Z5852,Z2676,Z2676⟩,⟨Z3433,(R (R Z7409 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3446,(R (R (R Z7414 u16 16) u80 80) u85 85),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R Z1200 u85 85),Z4360,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 (R u6 Z1915 6) 37),(R Z5153 u120 120),(R u37 (R u6 Z1915 6) 37),(R u37 (R u6 Z1915 6) 37)⟩,⟨Z2687,(R Z5859 u120 120),Z2687,Z2687⟩⟩,⟨⟨Z495,Z3708,(R Z7490 u85 85),Z495⟩,⟨(R u27 Z1399 27),Z4518,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2256 108),Z5361,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6341 u16 16) u80 80),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z3878,(R Z7640 u24 24),(R (R Z719 u70 70) u80 80)⟩,⟨Z1535,Z4652,Z1535,Z1535⟩,⟨Z2378,Z5479,Z2378,Z2378⟩,⟨Z3100,(R (R (R Z7076 u7 7) u16 16) u80 80),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z982 91),Z4178,(R Z7806 u40 40),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5053 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2577,Z5710,Z2577,Z2577⟩,⟨Z3262,(R (R Z7200 u16 16) u80 80),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4406 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z5171,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u101 Z2734 101),(R (R Z6138 u7 7) u40 40),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3750,Z7520,(R u27 Z531 27)⟩,⟨Z1446,Z4550,Z1446,Z1446⟩,⟨(R u108 Z2272 108),Z5401,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2940 121),(R Z6460 u24 24),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4070,(R Z7682 u24 24),(R Z775 u80 80)⟩,⟨Z1551,(R Z4680 u120 120),Z1551,Z1551⟩,⟨Z2424,Z5500,Z2424,Z2424⟩,⟨Z3155,(R (R Z7105 u7 7) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R Z1038 u68 68),(R Z4238 u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1774,Z5083,Z1774,Z1774⟩,⟨Z2593,Z5752,Z2593,Z2593⟩,⟨Z3278,Z7253,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3578,(R (R Z7450 u16 16) u80 80),(R u4 Z161 4)⟩,⟨Z1352,Z4444,Z1352,Z1352⟩,⟨(R u108 Z2145 108),(R Z5188 u120 120),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2796,Z6276,Z2796,Z2796⟩⟩,⟨⟨Z628,Z3799,(R (R (R Z7570 u24 24) u40 40) u85 85),Z628⟩,⟨Z1500,Z4584,Z1500,Z1500⟩,⟨(R u101 Z2317 101),Z5432,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2973 121),(R Z6572 u40 40),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z908 u2 2),Z4110,Z7739,(R Z908 u2 2)⟩,⟨(R u91 Z1586 91),(R Z4716 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2472 108),(R Z5555 u120 120),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3193,(R Z7133 u7 7),Z3193,Z3193⟩⟩,⟨⟨(R u6 Z1103 6),Z4280,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R u4 Z1834 4),Z5103,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2644,Z5777,Z2644,Z2644⟩,⟨Z3309,(R (R Z7301 u16 16) u80 80),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z437 65),Z3633,(R (R Z7474 u16 16) u80 80),(R u65 Z437 65)⟩,⟨(R u91 Z1382 91),Z4480,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2170,Z5276,Z2170,Z2170⟩,⟨Z2827,(R (R Z6314 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z670,Z3841,(R Z7594 u85 85),Z670⟩,⟨Z1516,Z4616,Z1516,Z1516⟩,⟨Z2353,Z5462,Z2353,Z2353⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7038 u7 7) u16 16) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z932,Z4144,Z7766,Z932⟩,⟨Z1641,Z4939,Z1641,Z1641⟩,⟨Z2545,Z5660,Z2545,Z2545⟩,⟨Z3209,(R (R Z7173 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z1148,Z4322,Z1148,Z1148⟩,⟨(R u101 Z1890 101),Z5131,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2660,(R Z5813 u120 120),Z2660,Z2660⟩,⟨Z3341,Z7394,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R (R (R Z7419 u16 16) u80 80) u85 85),(R u65 Z22 65)⟩,⟨Z1238,Z4368,Z1238,Z1238⟩,⟨(R u101 Z1936 101),Z5157,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2694 u120 120),Z5866,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z501,Z3716,(R Z7497 u85 85),Z501⟩,⟨(R u27 Z1403 27),Z4526,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2260 108),Z5371,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2924 57),(R (R Z6346 u16 16) u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z724,Z3882,(R Z7648 u24 24),Z724⟩,⟨Z1539,(R Z4660 u120 120),Z1539,Z1539⟩,⟨Z2382,Z5486,Z2382,Z2382⟩,⟨(R u57 Z3112 57),(R (R (R Z7080 u7 7) u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u4 Z1003 4),Z4186,(R Z7812 u40 40),(R u4 Z1003 4)⟩,⟨(R Z1735 u2 2),Z5063,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2581,Z5723,Z2581,Z2581⟩,⟨Z3266,Z7211,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3538,(R (R (R Z7436 u16 16) u40 40) u80 80),(R (R Z87 u68 68) u70 70)⟩,⟨Z1307,Z4418,Z1307,Z1307⟩,⟨Z2112,Z5175,Z2112,Z2112⟩,⟨Z2753,(R (R Z6176 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z548 91),Z3760,Z7528,(R u91 Z548 91)⟩,⟨Z1456,Z4558,Z1456,Z1456⟩,⟨Z2276,Z5405,Z2276,Z2276⟩,⟨(R u121 Z2945 121),Z6494,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z842 1),Z4080,Z7694,(R u1 Z842 1)⟩,⟨(R u27 Z1558 27),Z4688,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2432 u103 103),(R Z5505 u120 120),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3173,(R (R (R Z7110 u7 7) u24 24) u40 40),Z3173,Z3173⟩⟩,⟨⟨Z1044,Z4248,Z1044,Z1044⟩,⟨Z1799,Z5087,Z1799,Z1799⟩,⟨Z2616,Z5759,Z2616,Z2616⟩,⟨Z3282,(R Z7266 u40 40),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u8 (R u6 Z261 6) 8),Z3593,(R (R Z7455 u16 16) u80 80),(R u8 (R u6 Z261 6) 8)⟩,⟨Z1356,Z4452,Z1356,Z1356⟩,⟨Z2152,Z5192,Z2152,Z2152⟩,⟨(R Z2800 u120 120),(R (R (R Z6297 u16 16) u80 80) u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R Z643 u5 5),Z3816,(R (R Z7576 u24 24) u85 85),(R Z643 u5 5)⟩,⟨Z1504,Z4590,Z1504,Z1504⟩,⟨Z2329,Z5443,Z2329,Z2329⟩,⟨(R u121 Z2977 121),(R Z6616 u40 40),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z916,Z4118,(R Z7745 u40 40),Z916⟩,⟨(R u91 Z1596 91),Z4722,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2485 u80 80),Z5584,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3197,(R Z7140 u7 7),Z3197,Z3197⟩⟩,⟨⟨(R u6 Z1114 6),Z4290,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u108 Z1849 108),Z5108,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2648,Z5782,Z2648,Z2648⟩,⟨(R Z3314 u120 120),(R (R Z7305 u16 16) u80 80),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨Z455,Z3641,(R (R Z7478 u16 16) u80 80),Z455⟩,⟨(R u91 Z1387 91),Z4492,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2194 u44 44),(R Z5308 u120 120),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2850,(R (R (R Z6319 u16 16) u40 40) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u6 Z679 6),Z3860,(R Z7601 u85 85),(R u6 Z679 6)⟩,⟨Z1520,Z4624,Z1520,Z1520⟩,⟨Z2361,Z5466,Z2361,Z2361⟩,⟨(R Z3073 u44 44),(R Z7049 u7 7),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z936,Z4152,(R Z7772 u40 40),Z936⟩,⟨(R Z1653 u80 80),Z4981,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2557,Z5669,Z2557,Z2557⟩,⟨Z3233,Z7182,Z3233,Z3233⟩⟩,⟨⟨(R (R Z1173 u7 7) u24 24),Z4332,(R (R Z1173 u7 7) u24 24),(R (R Z1173 u7 7) u24 24)⟩,⟨(R u101 Z1898 101),Z5135,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2664,Z5841,Z2664,Z2664⟩,⟨Z3375,(R (R Z7401 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3508,(R (R (R Z7423 u16 16) u24 24) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z4384,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z1969 37),(R Z5161 u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2699 u120 120),(R Z5871 u120 120),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z507,Z3722,(R (R Z7504 u24 24) u40 40),Z507⟩,⟨(R u91 Z1423 91),Z4534,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2264 108),Z5377,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2932 121),(R Z6410 u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z764,Z3886,(R Z7654 u24 24),Z764⟩,⟨Z1543,Z4667,Z1543,Z1543⟩,⟨Z2401,Z5491,Z2401,Z2401⟩,⟨(R u121 Z3136 121),(R (R Z7087 u7 7) u40 40),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z1019,Z4210,(R Z7816 u40 40),Z1019⟩,⟨Z1759,Z5070,Z1759,Z1759⟩,⟨Z2585,Z5736,Z2585,Z2585⟩,⟨Z3270,(R (R Z7230 u24 24) u40 40),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R (R Z7441 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1330,Z4428,Z1330,Z1330⟩,⟨Z2135,(R Z5179 u120 120),Z2135,Z2135⟩,⟨Z2771,Z6196,Z2771,Z2771⟩⟩,⟨⟨Z560,Z3776,(R Z7542 u40 40),Z560⟩,⟨Z1470,Z4566,Z1470,Z1470⟩,⟨(R u37 Z2290 37),(R Z5412 u120 120),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2949 57),(R Z6538 u40 40),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4090,Z7721,(R Z878 u85 85)⟩,⟨(R u27 Z1565 27),Z4698,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2438,Z5529,Z2438,Z2438⟩,⟨Z3181,(R (R Z7116 u7 7) u24 24),Z3181,Z3181⟩⟩,⟨⟨(R Z1065 u5 5),Z4260,(R Z1065 u5 5),(R Z1065 u5 5)⟩,⟨(R Z1813 u103 103),Z5093,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2626,Z5768,Z2626,Z2626⟩,⟨Z3293,Z7283,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z3613,(R (R Z7459 u16 16) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨(R u27 Z1365 27),Z4460,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2157 108),Z5214,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2804,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2804,Z2804⟩⟩,⟨⟨Z650,Z3823,(R Z7584 u85 85),Z650⟩,⟨Z1508,Z4598,Z1508,Z1508⟩,⟨Z2341,Z5448,Z2341,Z2341⟩,⟨(R u121 Z2981 121),Z6672,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z923,Z4128,Z7756,Z923⟩,⟨(R (R Z1627 u16 16) u24 24),Z4730,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u121 Z2516 121),Z5606,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3201,(R (R Z7148 u7 7) u40 40),Z3201,Z3201⟩⟩,⟨⟨Z1136,(R Z4300 u120 120),Z1136,Z1136⟩,⟨Z1856,Z5112,Z1856,Z1856⟩,⟨Z2652,Z5786,Z2652,Z2652⟩,⟨Z3319,(R (R Z7335 u24 24) u40 40),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z471,Z3649,(R (R Z7482 u16 16) u80 80),Z471⟩,⟨(R u91 Z1391 91),Z4502,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2203 108),Z5318,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z2857 u103 103) u120 120),(R (R Z6328 u16 16) u80 80),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u6 Z689 6),Z3864,(R Z7619 u85 85),(R u6 Z689 6)⟩,⟨Z1527,(R Z4634 u120 120),Z1527,Z1527⟩,⟨Z2368,Z5470,Z2368,Z2368⟩,⟨(R Z3077 u44 44),(R Z7067 u7 7),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u91 Z964 91),Z4160,Z7782,(R u91 Z964 91)⟩,⟨(R Z1657 u80 80),Z5020,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2562,(R Z5689 u120 120),Z2562,Z2562⟩,⟨Z3246,(R (R Z7191 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z1183,Z4344,Z1183,Z1183⟩,⟨(R u101 Z1903 101),Z5142,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2668,(R Z5849 u120 120),Z2668,Z2668⟩,⟨Z3415,(R (R Z7406 u16 16) u80 80),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3515,(R (R (R Z7428 u16 16) u24 24) u80 80),(R u65 Z30 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4398,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2058 u103 103) u120 120),Z5165,(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R u37 Z2714 37),Z5910,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z511,Z3745,Z7512,Z511⟩,⟨(R u91 Z1427 91),Z4542,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2268 108),(R Z5386 u120 120),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2936 121),(R Z6440 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4060,(R (R Z7663 u24 24) u40 40),(R Z771 u80 80)⟩,⟨Z1547,Z4672,Z1547,Z1547⟩,⟨Z2412,(R Z5495 u120 120),Z2412,Z2412⟩,⟨(R u121 Z3143 121),(R (R Z7096 u7 7) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z1030,Z4222,Z7839,Z1030⟩,⟨Z1763,Z5074,Z1763,Z1763⟩,⟨Z2589,(R Z5748 u120 120),Z2589,Z2589⟩,⟨Z3274,Z7243,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3570,(R (R (R Z7445 u16 16) u40 40) u80 80),(R Z139 u68 68)⟩,⟨Z1346,Z4436,Z1346,Z1346⟩,⟨(R Z2141 u44 44),(R Z5183 u120 120),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2778,(R (R Z6234 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u108 Z607 108),Z3786,Z7553,(R u108 Z607 108)⟩,⟨(R Z1495 u85 85),(R Z4576 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2310 101),Z5417,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2953 57),Z6558,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z898,Z4102,Z7735,Z898⟩,⟨(R u27 Z1572 27),Z4708,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2463,Z5540,Z2463,Z2463⟩,⟨Z3186,(R Z7124 u7 7),Z3186,Z3186⟩⟩,⟨⟨Z1095,Z4270,Z1095,Z1095⟩,⟨Z1818,(R Z5098 u120 120),Z1818,Z1818⟩,⟨Z2636,Z5773,Z2636,Z2636⟩,⟨Z3300,(R (R Z7296 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z3617,(R (R (R Z7464 u16 16) u40 40) u80 80),(R u1 Z408 1)⟩,⟨(R u91 Z1378 91),Z4468,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2161,Z5221,Z2161,Z2161⟩,⟨Z2811,(R (R Z6308 u16 16) u80 80),Z2811,Z2811⟩⟩,⟨⟨Z665,Z3830,(R (R Z7589 u40 40) u85 85),Z665⟩,⟨Z1512,(R Z4608 u120 120),Z1512,Z1512⟩,⟨Z2348,Z5453,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6696,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z928,Z4136,Z7762,Z928⟩,⟨(R (R Z1631 u16 16) u24 24),Z4911,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u121 Z2529 121),(R Z5643 u120 120),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3205,(R Z7160 u7 7),Z3205,Z3205⟩⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z4308,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1875 37),Z5120,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2656,Z5805,Z2656,Z2656⟩,⟨Z3331,Z7358,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z484 u2 2),Z3666,(R (R Z7486 u16 16) u80 80),(R Z484 u2 2)⟩,⟨(R u27 Z1395 27),Z4510,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2252 108),Z5325,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2864,(R (R Z6334 u16 16) u80 80),Z2864,Z2864⟩⟩,⟨⟨Z704,Z3874,(R Z7627 u85 85),Z704⟩,⟨Z1531,Z4642,Z1531,Z1531⟩,⟨Z2373,Z5474,Z2373,Z2373⟩,⟨(R u108 Z3095 108),(R (R (R Z7071 u7 7) u16 16) u80 80),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨(R u91 Z973 91),Z4168,Z7792,(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5041,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2570,(R Z5702 u120 120),Z2570,Z2570⟩,⟨Z3257,(R (R Z7196 u16 16) u80 80),Z3257,Z3257⟩⟩,⟨⟨(R Z1195 u85 85),(R Z4354 u120 120),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1911 37),Z5149,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2677,(R Z5853 u120 120),Z2677,Z2677⟩,⟨Z3434,(R (R Z7410 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3449,(R (R (R (R Z7415 u16 16) u40 40) u80 80) u85 85),(R u65 Z19 65)⟩,⟨Z1228,Z4362,Z1228,Z1228⟩,⟨(R u101 Z1932 101),Z5154,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2688,(R Z5863 u120 120),Z2688,Z2688⟩⟩,⟨⟨Z497,Z3710,(R Z7491 u85 85),Z497⟩,⟨(R u27 Z1400 27),Z4520,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2257 108),Z5363,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2915 57),(R (R Z6342 u16 16) u80 80),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z3879,(R Z7643 u24 24),(R (R Z721 u70 70) u80 80)⟩,⟨Z1536,Z4654,Z1536,Z1536⟩,⟨Z2379,Z5480,Z2379,Z2379⟩,⟨Z3105,(R (R (R Z7077 u7 7) u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z985,Z4180,(R Z7807 u40 40),Z985⟩,⟨Z1712,Z5054,Z1712,Z1712⟩,⟨Z2578,(R Z5713 u120 120),Z2578,Z2578⟩,⟨Z3263,(R (R Z7201 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R (R (R Z7433 u16 16) u24 24) u80 80),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4408 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2064,Z5172,Z2064,Z2064⟩,⟨(R u101 Z2738 101),(R (R Z6140 u7 7) u40 40),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3752,(R Z7523 u40 40),(R u91 Z541 91)⟩,⟨Z1447,Z4552,Z1447,Z1447⟩,⟨(R u108 Z2273 108),Z5402,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2941 121),(R (R Z6462 u24 24) u40 40),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z776,Z4072,(R Z7683 u24 24),Z776⟩,⟨Z1552,Z4682,Z1552,Z1552⟩,⟨Z2427,Z5501,Z2427,Z2427⟩,⟨Z3158,(R (R Z7106 u7 7) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R Z1039 u68 68),(R Z4240 u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1786,(R Z5084 u120 120),Z1786,Z1786⟩,⟨Z2594,Z5754,Z2594,Z2594⟩,⟨Z3279,Z7254,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z3579,(R (R Z7451 u16 16) u80 80),(R u4 (R Z165 u2 2) 4)⟩,⟨Z1353,Z4446,Z1353,Z1353⟩,⟨(R u108 Z2147 108),(R Z5189 u120 120),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2797,(R (R Z6293 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R Z639 u5 5),Z3810,(R (R Z7572 u24 24) u85 85),(R Z639 u5 5)⟩,⟨Z1501,Z4586,Z1501,Z1501⟩,⟨(R u101 Z2320 101),(R Z5439 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2974 121),Z6580,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z909 u2 2),Z4112,Z7740,(R Z909 u2 2)⟩,⟨(R u91 Z1590 91),(R Z4718 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2473 108),Z5571,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3194,(R Z7134 u7 7),Z3194,Z3194⟩⟩,⟨⟨Z1104,Z4284,Z1104,Z1104⟩,⟨Z1845,Z5105,Z1845,Z1845⟩,⟨Z2645,Z5778,Z2645,Z2645⟩,⟨(R Z3311 u120 120),(R (R Z7302 u16 16) u80 80),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z3635,(R (R Z7475 u16 16) u80 80),(R u65 Z441 65)⟩,⟨(R u91 Z1383 91),Z4486,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2188,(R Z5281 u120 120),Z2188,Z2188⟩,⟨Z2829,(R (R Z6316 u16 16) u80 80),Z2829,Z2829⟩⟩,⟨⟨Z671,Z3854,(R Z7595 u85 85),Z671⟩,⟨Z1517,Z4618,Z1517,Z1517⟩,⟨Z2354,Z5463,Z2354,Z2354⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7041 u7 7) u24 24),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z933,Z4146,Z7767,Z933⟩,⟨Z1643,(R Z4962 u120 120),Z1643,Z1643⟩,⟨Z2551,Z5661,Z2551,Z2551⟩,⟨Z3210,Z7174,Z3210,Z3210⟩⟩,⟨⟨Z1161,Z4324,Z1161,Z1161⟩,⟨(R u101 Z1891 101),Z5132,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2661,Z5814,Z2661,Z2661⟩,⟨Z3359,(R (R (R Z7398 u16 16) u80 80) u85 85),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R (R (R Z7420 u16 16) u80 80) u85 85),(R u65 Z23 65)⟩,⟨(R Z1248 u72 72),Z4372,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z1937 101),Z5158,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2695 u120 120),Z5868,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z504,Z3718,(R Z7498 u85 85),Z504⟩,⟨(R u27 Z1404 27),Z4528,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2261 108),Z5373,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2929 57),(R (R Z6348 u16 16) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z737,Z3883,(R Z7649 u24 24),Z737⟩,⟨Z1540,Z4662,Z1540,Z1540⟩,⟨Z2388,Z5487,Z2388,Z2388⟩,⟨(R u57 Z3117 57),(R (R (R Z7081 u7 7) u16 16) u80 80),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u4 Z1005 4),Z4188,(R Z7813 u40 40),(R u4 Z1005 4)⟩,⟨(R Z1737 u2 2),Z5065,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2582,Z5724,Z2582,Z2582⟩,⟨Z3267,Z7212,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z88,Z3539,(R (R Z7438 u16 16) u80 80),Z88⟩,⟨Z1319,Z4420,Z1319,Z1319⟩,⟨Z2117,Z5176,Z2117,Z2117⟩,⟨Z2764,Z6178,Z2764,Z2764⟩⟩,⟨⟨(R u91 Z550 91),Z3762,Z7530,(R u91 Z550 91)⟩,⟨Z1461,Z4560,Z1461,Z1461⟩,⟨(R u37 Z2278 37),Z5406,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2946,Z6520,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z849 1),Z4082,Z7696,(R u1 Z849 1)⟩,⟨(R u27 Z1559 27),Z4690,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2433 u103 103),Z5506,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3174,(R (R Z7113 u7 7) u24 24),Z3174,Z3174⟩⟩,⟨⟨Z1047,Z4250,Z1047,Z1047⟩,⟨Z1801,Z5088,Z1801,Z1801⟩,⟨Z2619,Z5760,Z2619,Z2619⟩,⟨Z3283,(R Z7271 u40 40),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z3594,(R (R Z7456 u16 16) u80 80),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨Z1357,(R Z4454 u120 120),Z1357,Z1357⟩,⟨(R u108 Z2154 108),Z5193,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2801 u120 120),(R (R (R Z6298 u16 16) u80 80) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z645,Z3817,(R Z7578 u85 85),Z645⟩,⟨Z1505,Z4592,Z1505,Z1505⟩,⟨Z2335,Z5444,Z2335,Z2335⟩,⟨(R u121 Z2978 121),(R Z6624 u40 40),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z918,Z4120,(R Z7746 u40 40),Z918⟩,⟨(R u91 Z1597 91),Z4724,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2488,Z5586,Z2488,Z2488⟩,⟨Z3198,(R Z7141 u7 7),Z3198,Z3198⟩⟩,⟨⟨(R u6 Z1115 6),Z4292,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z1850,Z5109,Z1850,Z1850⟩,⟨Z2649,(R Z5783 u120 120),Z2649,Z2649⟩,⟨(R Z3315 u120 120),(R (R Z7306 u16 16) u80 80),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z459,Z3642,(R (R Z7479 u16 16) u80 80),Z459⟩,⟨(R u91 Z1388 91),Z4496,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2197 108),Z5312,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R (R Z6320 u16 16) u40 40) u80 80),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u6 Z680 6),Z3861,(R (R Z7608 u40 40) u85 85),(R u6 Z680 6)⟩,⟨Z1524,Z4626,Z1524,Z1524⟩,⟨Z2362,Z5467,Z2362,Z2362⟩,⟨Z3074,(R Z7051 u7 7),Z3074,Z3074⟩⟩,⟨⟨(R u27 Z941 27),Z4154,(R Z7773 u40 40),(R u27 Z941 27)⟩,⟨Z1654,Z5002,Z1654,Z1654⟩,⟨Z2558,Z5671,Z2558,Z2558⟩,⟨Z3234,(R (R Z7188 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨Z1180,Z4334,Z1180,Z1180⟩,⟨(R u101 Z1899 101),Z5136,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2665,Z5842,Z2665,Z2665⟩,⟨Z3376,(R (R Z7402 u16 16) u80 80),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3509,(R (R (R Z7424 u16 16) u24 24) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z4388,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z1970 37),Z5162,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2700,Z5872,Z2700,Z2700⟩⟩,⟨⟨Z508,Z3724,(R Z7506 u24 24),Z508⟩,⟨(R u91 Z1424 91),Z4536,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2265 108),(R Z5378 u120 120),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2933 121),(R Z6414 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z765,Z4050,(R Z7656 u24 24),Z765⟩,⟨Z1544,Z4668,Z1544,Z1544⟩,⟨Z2403,Z5492,Z2403,Z2403⟩,⟨(R u121 Z3137 121),(R Z7091 u7 7),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z1022,Z4212,(R Z7817 u40 40),Z1022⟩,⟨Z1760,Z5071,Z1760,Z1760⟩,⟨Z2586,Z5737,Z2586,Z2586⟩,⟨Z3271,Z7238,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R (R Z7442 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1331,Z4430,Z1331,Z1331⟩,⟨(R Z2138 u44 44),Z5180,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2774,Z6226,Z2774,Z2774⟩⟩,⟨⟨Z565,Z3780,(R Z7543 u40 40),Z565⟩,⟨Z1476,Z4568,Z1476,Z1476⟩,⟨(R u37 Z2291 37),(R Z5413 u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2950 57),Z6548,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z883,Z4094,Z7727,Z883⟩,⟨(R u27 Z1566 27),Z4700,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z5530,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3182,(R (R Z7117 u7 7) u24 24),Z3182,Z3182⟩⟩,⟨⟨(R Z1066 u5 5),Z4262,(R Z1066 u5 5),(R Z1066 u5 5)⟩,⟨(R Z1814 u103 103),Z5095,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2627,(R Z5770 u120 120),Z2627,Z2627⟩,⟨Z3294,(R (R Z7293 u16 16) u80 80),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z3614,(R (R Z7460 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨(R u27 Z1372 27),Z4462,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2158 108),Z5215,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z2805 u120 120),(R (R (R Z6304 u16 16) u24 24) u80 80),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z654,Z3824,(R Z7585 u85 85),Z654⟩,⟨Z1509,Z4600,Z1509,Z1509⟩,⟨Z2342,(R Z5450 u120 120),Z2342,Z2342⟩,⟨(R u121 Z2982 121),Z6676,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z924,Z4130,Z7757,Z924⟩,⟨(R Z1628 u24 24),Z4732,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u121 Z2519 121),Z5616,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3202,(R (R Z7151 u7 7) u40 40),Z3202,Z3202⟩⟩,⟨⟨Z1139,Z4302,Z1139,Z1139⟩,⟨(R u108 Z1858 108),Z5113,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2653,Z5787,Z2653,Z2653⟩,⟨Z3321,Z7343,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z472,Z3661,(R (R Z7483 u16 16) u80 80),Z472⟩,⟨(R u91 Z1392 91),Z4504,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2205 108),Z5322,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R Z2858 u103 103),(R (R Z6330 u16 16) u80 80),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z690,Z3866,(R Z7620 u85 85),Z690⟩,⟨Z1528,(R Z4636 u120 120),Z1528,Z1528⟩,⟨Z2369,Z5471,Z2369,Z2369⟩,⟨(R u108 Z3090 108),(R (R (R Z7068 u7 7) u16 16) u80 80),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u91 Z967 91),Z4162,Z7783,(R u91 Z967 91)⟩,⟨(R Z1658 u80 80),(R Z5038 u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2563,Z5692,Z2563,Z2563⟩,⟨Z3247,(R (R Z7192 u16 16) u80 80),Z3247,Z3247⟩⟩,⟨⟨Z1184,Z4346,Z1184,Z1184⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5144 u120 120),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2670,Z5850,Z2670,Z2670⟩,⟨Z3417,(R (R Z7407 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R (R (R Z7429 u16 16) u24 24) u80 80),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4400,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2059 u72 72) u103 103),(R Z5168 u120 120),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u37 Z2716 37),(R (R (R Z6109 u7 7) u16 16) u80 80),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3746,Z7513,(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),Z4544,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2269 108),Z5388,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2937 121),(R Z6444 u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4062,(R (R Z7664 u24 24) u40 40),(R Z772 u80 80)⟩,⟨Z1548,Z4674,Z1548,Z1548⟩,⟨Z2414,Z5496,Z2414,Z2414⟩,⟨(R u121 Z3144 121),(R (R (R Z7099 u7 7) u40 40) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z1033,Z4226,Z7844,Z1033⟩,⟨Z1765,Z5076,Z1765,Z1765⟩,⟨Z2590,(R Z5749 u120 120),Z2590,Z2590⟩,⟨Z3275,Z7248,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3572,(R (R Z7447 u16 16) u80 80),(R u8 (R u4 Z158 4) 8)⟩,⟨Z1347,Z4438,Z1347,Z1347⟩,⟨Z2142,Z5184,Z2142,Z2142⟩,⟨Z2784,(R (R Z6236 u16 16) u80 80),Z2784,Z2784⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3787,Z7554,(R (R Z612 u68 68) u80 80)⟩,⟨Z1496,Z4578,Z1496,Z1496⟩,⟨(R u101 Z2311 101),Z5428,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2954 57),Z6560,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z901,Z4104,Z7736,Z901⟩,⟨(R u91 Z1580 91),(R Z4710 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2466 108),Z5544,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3187,(R Z7127 u7 7),Z3187,Z3187⟩⟩,⟨⟨Z1100,Z4272,Z1100,Z1100⟩,⟨Z1821,Z5099,Z1821,Z1821⟩,⟨Z2639,Z5774,Z2639,Z2639⟩,⟨Z3302,(R (R Z7297 u16 16) u80 80),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z3619,(R (R (R Z7465 u16 16) u40 40) u80 80),(R u1 Z411 1)⟩,⟨(R u91 Z1379 91),Z4470,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2162,Z5233,Z2162,Z2162⟩,⟨Z2813,(R (R Z6310 u16 16) u80 80),Z2813,Z2813⟩⟩,⟨⟨Z666,Z3833,(R Z7591 u85 85),Z666⟩,⟨Z1513,Z4610,Z1513,Z1513⟩,⟨Z2350,Z5454,Z2350,Z2350⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6700,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z929,Z4138,Z7763,Z929⟩,⟨(R (R Z1632 u16 16) u24 24),Z4915,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨Z2537,(R Z5647 u120 120),Z2537,Z2537⟩,⟨Z3206,(R Z7162 u7 7),Z3206,Z3206⟩⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z4310,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u37 Z1876 37),Z5121,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2657,(R Z5807 u120 120),Z2657,Z2657⟩,⟨Z3333,Z7368,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z485 u2 2),Z3668,(R (R Z7487 u16 16) u80 80),(R Z485 u2 2)⟩,⟨(R u27 Z1396 27),Z4512,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2253 108),Z5326,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2870,(R (R Z6336 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z707,Z3875,(R Z7629 u85 85),Z707⟩,⟨Z1532,Z4644,Z1532,Z1532⟩,⟨Z2374,Z5475,Z2374,Z2374⟩,⟨Z3096,(R (R (R Z7072 u7 7) u16 16) u80 80),Z3096,Z3096⟩⟩,⟨⟨(R u91 Z977 91),Z4172,Z7793,(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5045,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2571,(R Z5703 u120 120),Z2571,Z2571⟩,⟨Z3258,(R (R Z7197 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R Z1196 u85 85),(R Z4355 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 (R u6 Z1912 6) 37),Z5150,(R u37 (R u6 Z1912 6) 37),(R u37 (R u6 Z1912 6) 37)⟩,⟨Z2681,Z5854,Z2681,Z2681⟩,⟨Z3436,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u85 85),Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40765 ok40765)
