import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s19671 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 1026919682161262724) (lf 9932529684) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 97926681115943859833552900) (lf 16040943843)) (node (node (lf 783713206178758790) (lf 107214464090164) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416605737) (lf 122055723565076) (lf 35737416605737) (lf 35737416605737)) (lf 7449747535) (lf 7852433461)) (node (node (lf 1253527) (lf 954848888546983964) (lf 1253527) (lf 1253527)) (node (lf 8120705081) (lf 130854501072956) (lf 8120705081) (lf 8120705081)) (lf 14430150809) (lf 141304358887647)) (node (node (lf 122608365609119) (lf 95663954444328) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697964) (lf 9445732879214366670928) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332689952801) (lf 3277083))) (node (node (node (lf 1204363) (lf 711652313336627224) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 12617932860) (lf 32438747504683) (lf 32438747504683)) (lf 5436416071) (lf 1957999)) (node (node (lf 14161240211) (lf 1116998270033264704) (lf 14161240211) (lf 14161240211)) (node (lf 417827) (lf 90170691190816) (lf 417827) (lf 417827)) (lf 16040714383) (lf 2023655)) (node (node (lf 102815008792731) (lf 783712103512260636) (lf 102815008792731) (lf 102815008792731)) (node (lf 105016045559963) (lf 130855843250256) (lf 105016045559963) (lf 105016045559963)) (lf 14967087323) (lf 70927023808577)) (node (node (lf 53328528793629) (lf 9150368781461153497132) (lf 53328528793629) (lf 53328528793629)) (lf 17114341567) (lf 6778560549) (lf 3391797))) (node (node (node (lf 1105927) (lf 1116978478823964700) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 15973376110) (lf 103915728511141) (lf 103915728511141)) (lf 99740291233317385855844362) (lf 909361)) (node (node (lf 99516339658901) (lf 1026938372113596502) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447573) (lf 108862657576996) (lf 103916265447573) (lf 103916265447573)) (lf 8043744303020015894674) (lf 16846250171)) (node (node (lf 51129505521685) (lf 7822320292945868685340) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738221977645) (lf 7674566188674247294990) (lf 35738221977645) (lf 35738221977645)) (lf 105181121531399715726917660) (lf 141304224751809)) (node (node (lf 106113677910173) (lf 9150611975841031946284) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744829) (lf 131407143526567) (lf 3227973))) (node (node (node (lf 10201645188) (lf 13087014952) (lf 10201645188) (lf 10201645188)) (node (lf 105015240155279) (lf 114358739402766) (lf 105015240155279) (lf 105015240155279)) (lf 1679437) (lf 2007219)) (node (node (lf 10671562903) (lf 1117019164512288870) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 17180917802) (lf 1515671) (lf 1515671)) (lf 1761367) (lf 141304224719085)) (node (node (lf 990895282651873428) (lf 9150620974244193681436) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 103916399665325) (lf 8191345248612301635616) (lf 103916399665325) (lf 103916399665325)) (lf 52232909938719) (lf 3383707)) (node (node (lf 29140078370853) (lf 1144019866924875840) (lf 29140078370853) (lf 29140078370853)) (lf 9445602264933595480224) (lf 8121000009) (lf 3359063)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 3154452519) (lf 12013748250) (lf 3154452519) (lf 3154452519)) (lf 8412670172895966150788) (lf 68726792429613)) (node (node (lf 7600842271574514024582) (lf 1135006071473012788) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362477609) (lf 87971265249306) (lf 4362477609) (lf 4362477609)) (lf 5302181903) (lf 16712114357)) (node (node (lf 1253525) (lf 1116978477548240924) (lf 1253525) (lf 1253525)) (node (lf 12416622745) (lf 120959433146436) (lf 12416622745) (lf 12416622745)) (lf 16711852233) (lf 9445881521099734106334)) (node (node (lf 122608365592731) (lf 1026930672914726952) (lf 122608365592731) (lf 122608365592731)) (lf 9298023808193998979228) (lf 70925010313249) (lf 3227941))) (node (node (node (lf 1597587) (lf 1116976279800709144) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 13289021510) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14027399367) (lf 140203773452463)) (node (node (lf 29139004497941) (lf 1026930675532202056) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466531) (lf 107762877497376) (lf 1466531) (lf 1466531)) (lf 6510223433) (lf 16712114361)) (node (node (lf 8043492070650799079562) (lf 9371729701549977747484) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1126004372998078618) (lf 130856648556636) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 14967070931) (lf 8658067577)) (node (node (lf 4362346527) (lf 8412526040109193527340) (lf 4362346527) (lf 4362346527)) (lf 12819226783) (lf 134706081079493) (lf 3408183))) (node (node (node (lf 4764917767) (lf 864777999202385950) (lf 4764917767) (lf 4764917767)) (node (lf 103365905588388) (lf 17181892736) (lf 103365905588388) (lf 103365905588388)) (lf 1925325) (lf 893009)) (node (node (lf 6641530511650192507012) (lf 136348770959456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702859460773) (lf 129753378816036) (lf 134702859460773) (lf 134702859460773)) (lf 12544308438262509879316) (lf 70926889492573)) (node (node (lf 103914654638235) (lf 8412670146501176623132) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311917) (lf 6936669407425293664276) (lf 68723839311917) (lf 68723839311917)) (lf 139103053717661) (lf 141304291852480)) (node (node (lf 88521290514584) (lf 8412553066105004310580) (lf 88521290514584) (lf 88521290514584)) (lf 106115557171377) (lf 1108012517094375590) (lf 3162439))) (node (node (node (lf 13423018118) (lf 126456924258344) (lf 13423018118) (lf 13423018118)) (node (lf 131404458745999) (lf 130851414065166) (lf 131404458745999) (lf 131404458745999)) (lf 7315497029) (lf 2023603)) (node (node (lf 14429708439) (lf 702645111196188696) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 114361021104176) (lf 1466519) (lf 1466519)) (lf 12618104419007622332438) (lf 141304224522429)) (node (node (lf 52229017165851) (lf 1026907583170281502) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021021) (lf 8117504231320823922724) (lf 139100906021021) (lf 139100906021021)) (lf 140202699612319) (lf 3260687)) (node (node (lf 88255274414891845003001860) (lf 9298185950421209350228) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 581699) (lf 991273) (lf 3277149)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 11745419399) (lf 10738393120) (lf 11745419399) (lf 11745419399)) (lf 98531217785703672605851654) (lf 130307497500845)) (node (node (lf 5436219425) (lf 1026922978950807610) (lf 5436219425) (lf 5436219425)) (node (lf 106114751783085) (lf 103364428267546) (lf 106114751783085) (lf 106114751783085)) (lf 14966989007) (lf 16443547829)) (node (node (lf 1515673) (lf 6862963500321660567580) (lf 1515673) (lf 1515673)) (node (lf 16711622809) (lf 140750642741316) (lf 16711622809) (lf 16711622809)) (lf 136353804878024) (lf 9408965512754617893054)) (node (node (lf 8191075032088930599054) (lf 1135023662652096552) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 4362592287) (lf 15772459235) (lf 3162411))) (node (node (node (lf 4630683653) (lf 774704907143184412) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 13959618640) (lf 1417261) (lf 1417261)) (lf 1646789) (lf 1076488969238724782)) (node (node (lf 83418980732527781374738436) (lf 116557561462868) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661720085) (lf 122056528871456) (lf 33538661720085) (lf 33538661720085)) (lf 114912791199944) (lf 8389615675)) (node (node (lf 1286173) (lf 810733701276532764) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 140752387571806) (lf 35738222026781) (lf 35738222026781)) (lf 16846119067) (lf 8658067521)) (node (node (lf 35736342732825) (lf 9298023798844391161900) (lf 35736342732825) (lf 35736342732825)) (lf 70922862567473) (lf 1099008066820260004) (lf 3244349))) (node (node (node (lf 1368199) (lf 1116979578335592478) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 84671925010446) (lf 1433647) (lf 1433647)) (lf 1925327) (lf 663601)) (node (node (lf 7822230220957683957892) (lf 139647305891936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 12616957994) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 121510330785941) (lf 114852675792889672658419772)) (node (node (lf 121508719730843) (lf 963856088607408156) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570810909) (lf 8117306064141126238228) (lf 68723570810909) (lf 68723570810909)) (lf 1135028616763637916) (lf 3227907)) (node (node (lf 105563922071704) (lf 9371972909123995729972) (lf 105563922071704) (lf 105563922071704)) (lf 141300197728417) (lf 843849) (lf 3195211))) (node (node (node (lf 221195) (lf 138551552344104) (lf 221195) (lf 221195)) (node (lf 1071961176664227982) (lf 90169885884436) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15906513101) (lf 1859763)) (node (node (lf 10330428900450345598996) (lf 7895918118056491204636) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1368215) (lf 130853695766576) (lf 1368215) (lf 1368215)) (lf 14967038151) (lf 9445872513900345000124)) (node (node (lf 88521357615255) (lf 9297996769550045495326) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557073053) (lf 8117504250012521594950) (lf 106115557073053) (lf 106115557073053)) (lf 1144036915530088606) (lf 3277077)) (node (node (lf 125905692565667) (lf 1135032458745249888) (lf 125905692565667) (lf 125905692565667)) (lf 1630403) (lf 7449976939) (lf 3342687)))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 1466410) (lf 2751782949) (lf 2751782949)) (lf 8486466157489704943750) (lf 1067481769849749676)) (node (node (lf 82814444134824463330082835) (lf 963875882702389312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12886352046) (lf 120956614574106) (lf 12886352046) (lf 12886352046)) (lf 16040714439) (lf 974951)) (node (node (lf 85232590831888008332066826) (lf 8412490002516081475612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 67624059232299) (lf 140750776959046) (lf 67624059232299) (lf 67624059232299)) (lf 6241869851) (lf 70927023841377)) (node (node (lf 8191210140077751713934) (lf 1035953265466703912) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8523341871) (lf 8634112179769926238370) (lf 3309867))) (node (node (node (lf 1613957) (lf 954870333855924252) (lf 1613957) (lf 1613957)) (node (lf 59926403964965) (lf 14899634270) (lf 59926403964965) (lf 59926403964965)) (lf 876621) (lf 8657952877)) (node (node (lf 83418980840616371656237060) (lf 1117009268907638868) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568025198314593337380) (lf 11006197796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5839167571) (lf 16980599003)) (node (node (lf 33537051025429) (lf 837755299040804892) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860085) (lf 6493920524759159963662) (lf 68723570860085) (lf 68723570860085)) (lf 53332555767837) (lf 8657838145)) (node (node (lf 53330676293661) (lf 9371909854331165917228) (lf 53330676293661) (lf 53330676293661)) (lf 96718788228421268288176160) (lf 1892455) (lf 3408193))) (node (node (node (lf 13355835527) (lf 105562444922920) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810447) (lf 96766553096206) (lf 61026049810447) (lf 61026049810447)) (lf 1925339) (lf 2023669)) (node (node (lf 5838675991) (lf 1135032459752079460) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 14764703786) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 16443416773) (lf 141304224768221)) (node (node (lf 121508719730837) (lf 1116978477548699676) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187765) (lf 8191201133424225517600) (lf 106115557187765) (lf 106115557187765)) (lf 53332690034775) (lf 3326211)) (node (node (lf 11208532131) (lf 9371981919621785370682) (lf 11208532131) (lf 11208532131)) (lf 141300197630113) (lf 6912811049) (lf 3342667))) (node (node (node (lf 1171471) (lf 954858787842981934) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 107762072190996) (lf 35737416622121) (lf 35737416622121)) (lf 1062970472298815684) (lf 8121131093)) (node (node (lf 1261038684137005078) (lf 774704900767809564) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 3825639465) (lf 114361826410556) (lf 3825639465) (lf 3825639465)) (lf 122609976533143) (lf 115457138711704186634747966)) (node (node (lf 88521357582479) (lf 1035922479140667432) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971885) (lf 8781650087062056714310) (lf 139100905971885) (lf 139100905971885)) (lf 53332690051153) (lf 3424537)) (node (node (lf 125906229436549) (lf 9150621013826612281444) (lf 125906229436549) (lf 125906229436549)) (lf 55531042054213) (lf 7181459499) (lf 3285391))))) (node (node (node (node (node (lf 286727) (lf 3408249) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 12013699092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7822338331541218279556) (lf 16846282987)) (node (node (lf 927828394254614662) (lf 1026919680415924276) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288703017) (lf 129752305074196) (lf 3288703017) (lf 3288703017)) (lf 5436465167) (lf 16980582645)) (node (node (lf 10805780629) (lf 85768349745180) (lf 10805780629) (lf 10805780629)) (node (lf 3825541145) (lf 140750105870396) (lf 3825541145) (lf 3825541145)) (lf 16711868617) (lf 141304358887615)) (node (node (lf 87421577519247) (lf 1026916379263352872) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697948) (lf 9445732885811436437596) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 70925010329633) (lf 3293467))) (node (node (node (lf 1335435) (lf 864774700667502616) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 16577429564) (lf 58827026571307) (lf 58827026571307)) (lf 5436416069) (lf 7449927727)) (node (node (lf 7748434236364146507923) (lf 1135012668542779456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417811) (lf 10737762336) (lf 417811) (lf 417811)) (lf 8781650092566125265038) (lf 2023639)) (node (node (lf 120407194837147) (lf 8486285986010308657180) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221082) (lf 140751448047696) (lf 855787295844221082) (lf 855787295844221082)) (lf 14832853203) (lf 8658083937)) (node (node (lf 2214846489) (lf 9297942734051098345516) (lf 2214846489) (lf 2214846489)) (lf 12819325103) (lf 59930162274341) (lf 3424565))) (node (node (node (lf 1543626759) (lf 1116999920441557020) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577765) (lf 16577839214) (lf 130304007577765) (lf 130304007577765)) (lf 1695949) (lf 8657952849)) (node (node (lf 99516071190661) (lf 1117010364661170262) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 114360215797796) (lf 101716973625493) (lf 101716973625493)) (lf 1744981) (lf 9372081034554964132026)) (node (node (lf 51131384602653) (lf 8486403079600620503068) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977629) (lf 8191201123528620867598) (lf 35738221977629) (lf 35738221977629)) (lf 105181121517887267174711324) (lf 141304291885304)) (node (node (lf 106113677910169) (lf 9150620983040286703660) (lf 106113677910169) (lf 106113677910169)) (lf 106115691323553) (lf 131407143297191) (lf 3260741))) (node (node (node (lf 109961364422788) (lf 125353654517800) (lf 109961364422788) (lf 109961364422788)) (node (lf 131404458762415) (lf 120955809267726) (lf 131404458762415) (lf 131404458762415)) (lf 5436448837) (lf 2056439)) (node (node (lf 10268893319) (lf 1135043454868357240) (lf 10268893319) (lf 10268893319)) (node (lf 2023609) (lf 103365904662576) (lf 2023609) (lf 2023609)) (lf 52232641470535) (lf 141304224719069)) (node (node (lf 990895282853224596) (lf 9298194926834138529820) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 139100906021045) (lf 9445723845626832846880) (lf 139100906021045) (lf 139100906021045)) (lf 69825364418591) (lf 3162383)) (node (node (lf 55528894308389) (lf 9372062987713613070400) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933327044768) (lf 8120999977) (lf 3178845)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 6912548903) (lf 16577151002) (lf 6912548903) (lf 6912548903)) (lf 1630279) (lf 110016824868412175078228012)) (node (node (lf 3288604687) (lf 954865384912748602) (lf 3288604687) (lf 3288604687)) (node (lf 4362477609) (lf 90170288537626) (lf 4362477609) (lf 4362477609)) (lf 7449862223) (lf 16980549861)) (node (node (lf 12416393365) (lf 1134992876326158364) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 122058944790596) (lf 16711622837) (lf 16711622837)) (lf 14295834777) (lf 9445881521099734106302)) (node (node (lf 122606218043535) (lf 1117002666804314152) (lf 122606218043535) (lf 122606218043535)) (lf 1564735) (lf 70925010214945) (lf 3309861))) (node (node (node (lf 1597603) (lf 1134990678310223896) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 16577511494) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1646791) (lf 140203773255855)) (node (node (lf 46732801155093) (lf 1117002668079775816) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 108862389141536) (lf 1466515) (lf 1466515)) (lf 794705) (lf 17249018041)) (node (node (lf 8043618172539944263818) (lf 6862999529118679597084) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548349) (lf 140752253354076) (lf 1548349) (lf 1548349)) (lf 16846151899) (lf 70926889590881)) (node (node (lf 6509830175) (lf 9297969755648862617644) (lf 6509830175) (lf 6509830175)) (lf 17114325167) (lf 134706081079461) (lf 3424567))) (node (node (node (lf 4765048839) (lf 954849991749959710) (lf 4765048839) (lf 4765048839)) (node (lf 129754184655012) (lf 846758101792555028) (lf 129754184655012) (lf 129754184655012)) (lf 1679499) (lf 892977)) (node (node (lf 7822122132367603810436) (lf 136352529055840) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 130852890460196) (lf 134702322458773) (lf 134702322458773)) (lf 14832804051) (lf 70926889492541)) (node (node (lf 121506840682651) (lf 8486457122796149047324) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723839311901) (lf 8117261028144852451348) (lf 68723839311901) (lf 68723839311901)) (lf 1135028616763703500) (lf 141304157634752)) (node (node (lf 864779649745649816) (lf 9297996781644673400884) (lf 864779649745649816) (lf 864779649745649816)) (lf 141300197728441) (lf 1108016365720617126) (lf 3211591))) (node (node (node (lf 13423018116) (lf 136348770959400) (lf 13423018116) (lf 13423018116)) (node (lf 855780697969049742) (lf 140747018862606) (lf 855780697969049742) (lf 855780697969049742)) (lf 7315628109) (lf 2056419)) (node (node (lf 7895918115861830975622) (lf 1026904284635856920) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 120958090969136) (lf 1564839) (lf 1564839)) (lf 14967038163) (lf 139104664527069)) (node (node (lf 34636831121423) (lf 7895981169550786134046) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557138605) (lf 936857579513495594) (lf 106115557138605) (lf 106115557138605)) (lf 140202699579551) (lf 3326223)) (node (node (lf 88255274414894044026257412) (lf 9298276022413756923988) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 680003) (lf 598057) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 16577200160) (lf 15503581351) (lf 15503581351)) (lf 8486466157489772093634) (lf 139104127393965)) (node (node (lf 1204243) (lf 1116994971498381370) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 107762474844186) (lf 105564995961004) (lf 105564995961004)) (lf 16040730831) (lf 16443416757)) (node (node (lf 1269787) (lf 7084324429206577840156) (lf 1269787) (lf 1269787)) (node (lf 1116998273120764056) (lf 114362497499206) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 136353804877976) (lf 2105473)) (node (node (lf 8191210140627843104918) (lf 125351037239336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523358271) (lf 15369789603) (lf 3195179))) (node (node (node (lf 4630814725) (lf 878304192388087836) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 16577593424) (lf 26941055131685) (lf 26941055131685)) (lf 1712329) (lf 1144045712696787118)) (node (node (lf 83418980840616371656237074) (lf 1026937272601968724) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 64325524299813) (lf 129753110380576) (lf 64325524299813) (lf 64325524299813)) (lf 14027440332) (lf 8523833403)) (node (node (lf 18143888236565) (lf 8486313007608072929308) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723839311931) (lf 130857722298476) (lf 68723839311931) (lf 68723839311931)) (lf 9224371956933029675162) (lf 70926889394241)) (node (node (lf 53328528777241) (lf 954857685445673004) (lf 53328528777241) (lf 53328528777241)) (lf 96716463925156082222497824) (lf 1062975421309026468) (lf 3277117))) (node (node (node (lf 1630343) (lf 107213926793256) (lf 1630343) (lf 1630343)) (node (lf 26941189349391) (lf 87970459942926) (lf 26941189349391) (lf 26941189349391)) (lf 1695883) (lf 8657707057)) (node (node (lf 7822230220957885309060) (lf 1035953271707844708) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 13153894442) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14832804037) (lf 114852675792889672658288700)) (node (node (lf 103914654638229) (lf 9371909845535072895004) (lf 103914654638229) (lf 103914654638229)) (node (lf 95507501207548606221221916) (lf 846758097832984596) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 9298154428528259072156) (lf 3260675)) (node (node (lf 1335331) (lf 9298023806540972556346) (lf 1335331) (lf 1335331)) (lf 106115288670369) (lf 843817) (lf 3244363))) (node (node (node (lf 352267) (lf 900827139401121836) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 9932455956) (lf 1450033) (lf 1450033)) (lf 14832738501) (lf 9224480056518695862450)) (node (node (lf 1261025489527685140) (lf 711654509474201628) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 2023575) (lf 140749300564016) (lf 2023575) (lf 2023575)) (lf 14967038103) (lf 9335178535360133824700)) (node (node (lf 88521357615247) (lf 1026907583170740254) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472877) (lf 8191291226307494019142) (lf 139101174472877) (lf 139101174472877)) (lf 1144036915530023070) (lf 3227927)) (node (node (lf 125906229436579) (lf 1135043453861691488) (lf 125906229436579) (lf 125906229436579)) (lf 1728707) (lf 7315742763) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 2023466) (lf 3288670245) (lf 3288670245)) (lf 1646665) (lf 1135037413930401964)) (node (node (lf 10134659219) (lf 105562445185088) (lf 10134659219) (lf 10134659219)) (node (lf 12886352044) (lf 129752707727386) (lf 12886352044) (lf 12886352044)) (lf 13893165199) (lf 974935)) (node (node (lf 85232590957989897477251082) (lf 9150359765465805717532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 120960238452816) (lf 34638576050203) (lf 34638576050203)) (lf 6376087635) (lf 70927023841345)) (node (node (lf 1318945) (lf 1117018059967332392) (lf 1318945) (lf 1318945)) (lf 12953575611) (lf 1876069) (lf 3326251))) (node (node (node (lf 11074183301) (lf 85771235885084) (lf 11074183301) (lf 11074183301)) (node (lf 59927477723179) (lf 16577708126) (lf 59927477723179) (lf 59927477723179)) (lf 745539) (lf 7449976913)) (node (node (lf 99516071190675) (lf 1135023663659057236) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 96768029491236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 5839151123) (lf 16980598971)) (node (node (lf 51129237069845) (lf 9150422815860589019164) (lf 51129237069845) (lf 51129237069845)) (node (lf 33539064438813) (lf 5903651735997144842254) (lf 33539064438813) (lf 33539064438813)) (lf 68725987057693) (lf 141304359002361)) (node (node (lf 53330676293657) (lf 1026915279752134700) (lf 53330676293657) (lf 53330676293657)) (lf 96718788228421268019740704) (lf 7449927751) (lf 3440961))) (node (node (node (lf 13355901063) (lf 107215269134376) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 103363622961166) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1794187) (lf 2056437)) (node (node (lf 5838659603) (lf 1135032463510175844) (lf 5838659603) (lf 5838659603)) (node (lf 1515699) (lf 14898937898) (lf 1515699) (lf 1515699)) (lf 14295802005) (lf 141304224768189)) (node (node (lf 846764701413228692) (lf 1144000075715575836) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 106115557187757) (lf 8117504229121800667168) (lf 106115557187757) (lf 106115557187757)) (lf 69825498701911) (lf 3416479)) (node (node (lf 15235063971) (lf 1026926274868412480) (lf 15235063971) (lf 15235063971)) (lf 7121298999747529801888) (lf 991333) (lf 3277139))) (node (node (node (lf 3154370575) (lf 1026916381881040942) (lf 3154370575) (lf 3154370575)) (node (lf 3288719401) (lf 108861583835156) (lf 3288719401) (lf 3288719401)) (lf 1695823) (lf 8121131061)) (node (node (lf 1261038684137005076) (lf 783712100156768284) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8120639541) (lf 120958896275516) (lf 8120639541) (lf 8120639541)) (lf 9076798001593970114710) (lf 115457138711704186634616894)) (node (node (lf 122606352326807) (lf 1116987273641295912) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905971869) (lf 8191345275000580702288) (lf 139100905971869) (lf 139100905971869)) (lf 70925010329693) (lf 3162395)) (node (node (lf 810742502000967812) (lf 9298276031209849946212) (lf 810742502000967812) (lf 810742502000967812)) (lf 97926090784102505085681668) (lf 16040960235) (lf 3482023))))) (node (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 1026919682631049348) (lf 9933086740) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 8412634141899923931268) (lf 1941613)) (node (node (lf 927837190347636870) (lf 1116991672963498036) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4362477613) (lf 130851816718356) (lf 4362477613) (lf 4362477613)) (lf 6375989319) (lf 16712114405)) (node (node (lf 10805780629) (lf 1026906483658653724) (lf 10805780629) (lf 10805780629)) (node (lf 8120639529) (lf 108864805060676) (lf 8120639529) (lf 8120639529)) (lf 14430052505) (lf 140204578824415)) (node (node (lf 105014032031887) (lf 1035930175722176552) (lf 105014032031887) (lf 105014032031887)) (lf 9298023808194401632412) (lf 70925010313297) (lf 3326235))) (node (node (node (lf 1597579) (lf 83572212629528) (lf 1597579) (lf 1597579)) (node (lf 58827026554915) (lf 13154803780) (lf 58827026554915) (lf 58827026554915)) (lf 13490512069) (lf 8523735087)) (node (node (lf 1220629) (lf 1135014321366990912) (lf 1220629) (lf 1220629)) (node (lf 1482931) (lf 96767761055776) (lf 1482931) (lf 1482931)) (lf 1712209) (lf 13872528070710259515448)) (node (node (lf 102815008776339) (lf 9150368772665060474908) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126004373065261234) (lf 122060555403356) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 16846135515) (lf 8658083905)) (node (node (lf 35736342749209) (lf 6862999537914772619308) (lf 35736342749209) (lf 35736342749209)) (lf 12819325087) (lf 130307497681093) (lf 3506485))) (node (node (node (lf 2617368583) (lf 1135014318951071772) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 17181335680) (lf 130304812916909) (lf 130304812916909)) (lf 1679555) (lf 7449747505)) (node (node (lf 117110136316053) (lf 1135024763170685014) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 120957285662756) (lf 134702591025301) (lf 134702591025301)) (lf 46734814781461) (lf 2072701)) (node (node (lf 51131384569877) (lf 9150485866255372320796) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 7674737325460087685134) (lf 68723839311925) (lf 68723839311925)) (lf 105181121531399715324264476) (lf 1157564759124410560)) (node (node (lf 106113677893785) (lf 9150611976940543574062) (lf 106113677893785) (lf 106113677893785)) (lf 141300197744817) (lf 1108016365720846534) (lf 3293509))) (node (node (node (lf 13422870660) (lf 125357412614184) (lf 13422870660) (lf 13422870660)) (node (lf 131403519221903) (lf 122055320911886) (lf 131403519221903) (lf 131403519221903)) (lf 6241787981) (lf 2023651)) (node (node (lf 10671546515) (lf 1135043458626453624) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 107763951239216) (lf 1564851) (lf 1564851)) (lf 52232641372183) (lf 141304224653533)) (node (node (lf 1302559) (lf 9298275991627431346204) (lf 1302559) (lf 1302559)) (node (lf 103916399599773) (lf 9445732852826087604256) (lf 103916399599773) (lf 103916399599773)) (lf 105784551419033653416149022) (lf 3211535)) (node (node (lf 88253503491431971867082756) (lf 9150611991234194735176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9445602263833815416992) (lf 6778593321) (lf 3195229)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 10737836064) (lf 11745419427) (lf 11745419427)) (lf 98531217821735768226848834) (lf 139104127590605)) (node (node (lf 5436088335) (lf 102263910301754) (lf 5436088335) (lf 5436088335)) (node (lf 401449) (lf 10335109146) (lf 401449) (lf 401449)) (lf 6375989263) (lf 16980549813)) (node (node (lf 12416458905) (lf 6420241642551826022428) (lf 12416458905) (lf 12416458905)) (node (lf 12953526425) (lf 129755526299716) (lf 12953526425) (lf 12953526425)) (lf 16711852185) (lf 9445881521099733975230)) (node (node (lf 122608365592719) (lf 116554675683368) (lf 122608365592719) (lf 122608365592719)) (lf 4362592315) (lf 106993846205060452603936802) (lf 3375401))) (node (node (node (lf 7158066364012550996100) (lf 85771235426332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 13959299123) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 14027399365) (lf 1144045712696983758)) (node (node (lf 46732801187861) (lf 1135017066589290568) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 114359947362336) (lf 1482805) (lf 1482805)) (lf 114912791199944) (lf 1153058410315284664)) (node (node (lf 8043618171440365453450) (lf 7084360458003596869660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 129757271130206) (lf 35738222026805) (lf 35738222026805)) (lf 14967070875) (lf 70926889590849)) (node (node (lf 53330676293663) (lf 7084387488397454164012) (lf 53330676293663) (lf 53330676293663)) (lf 17114325151) (lf 130307497435301) (lf 3391803))) (node (node (node (lf 1171591) (lf 86870747512862) (lf 1171591) (lf 1171591)) (node (lf 129754989985965) (lf 936857586157355078) (lf 129754989985965) (lf 129754989985965)) (lf 1695939) (lf 1056849)) (node (node (lf 7822230220957885309074) (lf 138547794247776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 140748495257636) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14295916741) (lf 70926889361469)) (node (node (lf 103914386186389) (lf 9150539909450900865052) (lf 103914386186389) (lf 103914386186389)) (node (lf 33538661785629) (lf 6051252713483388846100) (lf 33538661785629) (lf 33538661785629)) (lf 995415378645057692) (lf 3162371)) (node (node (lf 105563922088092) (lf 9298023803242437673012) (lf 105563922088092) (lf 105563922088092)) (lf 106115557105825) (lf 843877) (lf 3227975))) (node (node (node (lf 1138699) (lf 136352529055784) (lf 1138699) (lf 1138699)) (node (lf 1071953480082833550) (lf 84672327663636) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14027432133) (lf 2056403)) (node (node (lf 1253401) (lf 6420178592157042720796) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 122057602613296) (lf 1564823) (lf 1564823)) (lf 14430134471) (lf 139104664527037)) (node (node (lf 52229017165839) (lf 774706003769131038) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138589) (lf 7674692308155511570480) (lf 106115557138589) (lf 106115557138589)) (lf 1144036915530088654) (lf 3391763)) (node (node (lf 88255274414894044227608580) (lf 9150611998930776129622) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 811075) (lf 8120770601) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 12013830180) (lf 15503515783) (lf 15503515783)) (lf 7896134315035445444742) (lf 1135037413930598604)) (node (node (lf 1543675923) (lf 900825487919087680) (lf 1543675923) (lf 1543675923)) (node (lf 11879694508) (lf 108861986488346) (lf 11879694508) (lf 11879694508)) (lf 14027448463) (lf 991351)) (node (node (lf 32437673631771) (lf 7822194192156302082076) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638710399019) (lf 129755660517446) (lf 34638710399019) (lf 34638710399019)) (lf 1794139) (lf 70927023841401)) (node (node (lf 8191210140627843104910) (lf 136347495694376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228341807) (lf 15772475619) (lf 3244331))) (node (node (node (lf 1220741) (lf 900805696709787676) (lf 1220741) (lf 1220741)) (node (lf 33538393350187) (lf 14765416540) (lf 33538393350187) (lf 33538393350187)) (lf 647245) (lf 1144045712428351662)) (node (node (lf 83418980840614172431630340) (lf 1035944471856726100) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 130852622024736) (lf 64324987297813) (lf 64324987297813)) (lf 14027440328) (lf 17114833147)) (node (node (lf 33537319477275) (lf 7084387479601361141788) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 140753327095916) (lf 33539064504365) (lf 33539064504365)) (lf 1810525) (lf 8658034785)) (node (node (lf 4362346525) (lf 9298113870836938735660) (lf 4362346525) (lf 4362346525)) (lf 96718788228421268288241712) (lf 1099004218327990436) (lf 3350935))) (node (node (node (lf 10134610055) (lf 107214061027368) (lf 10134610055) (lf 10134610055)) (node (lf 34637770743823) (lf 90169483231246) (lf 34637770743823) (lf 34637770743823)) (lf 1794243) (lf 958515)) (node (node (lf 1237015) (lf 1117018061242564708) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 13288128554) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16443482325) (lf 114852565098911132447113276)) (node (node (lf 121506840682645) (lf 1026906483659112476) (lf 121506840682645) (lf 121506840682645)) (node (lf 95509714830349899919622172) (lf 8117504222524730900500) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1135028616360984732) (lf 3293443)) (node (node (lf 2885984291) (lf 9150611983537613340730) (lf 2885984291) (lf 2885984291)) (lf 141300197695665) (lf 8121016393) (lf 3260747))) (node (node (node (lf 1171595) (lf 1026915282369413164) (lf 1171595) (lf 1171595)) (node (lf 35737416622125) (lf 96766955749396) (lf 35737416622125) (lf 35737416622125)) (lf 15906480325) (lf 2007157)) (node (node (lf 10330428900450345598996) (lf 8412426952121298173980) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361316282518) (lf 107764756545596) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 14430036119) (lf 2089087)) (node (node (lf 105014166282395) (lf 9150611968144450551838) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472861) (lf 8781587036667273412678) (lf 139101174472861) (lf 139101174472861)) (lf 1144036915261587614) (lf 3375385)) (node (node (lf 99517413499013) (lf 1144050653250650208) (lf 99517413499013) (lf 99517413499013)) (lf 1859779) (lf 8255299691) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 12013928496) (lf 3825541157) (lf 3825541157)) (lf 44535120453701) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 107215269396544) (lf 10403094675) (lf 10403094675)) (node (lf 434227) (lf 130852219371546) (lf 434227) (lf 434227)) (lf 16040845519) (lf 2040055)) (node (node (lf 85232590957988797898440714) (lf 9297933718055750565916) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 67623924883483) (lf 122059750096976) (lf 67623924883483) (lf 67623924883483)) (lf 8255168603) (lf 8658083961)) (node (node (lf 2214846493) (lf 1117019159478976552) (lf 2214846493) (lf 2214846493)) (lf 12953575599) (lf 6778806341) (lf 3457327))) (node (node (node (lf 13221666949) (lf 107212853477404) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350181) (lf 15839158380) (lf 33538393350181) (lf 33538393350181)) (lf 876611) (lf 1056879)) (node (node (lf 99516339626131) (lf 1144030862913814612) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568007182266614972436) (lf 103365099356196) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 102157552558725185994768402) (lf 17114816731)) (node (node (lf 51131384569883) (lf 9297996768450533867548) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 720654008523685902) (lf 68723570860077) (lf 68723570860077)) (lf 68725718556701) (lf 141304359002305)) (node (node (lf 6510092321) (lf 1135001672419639340) (lf 6510092321) (lf 6510092321)) (lf 106115691421873) (lf 6912794663) (lf 3178821))) (node (node (node (lf 13356032135) (lf 116561319460904) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 107761669537806) (lf 97318524477583) (lf 97318524477583)) (lf 1925259) (lf 2007267)) (node (node (lf 84023517438318590189256710) (lf 1144039659006836836) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564857) (lf 15838576682) (lf 1564857) (lf 1564857)) (lf 16443416725) (lf 139105067180253)) (node (node (lf 990879889489084564) (lf 9150611967044938924060) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 106115557187741) (lf 8191291205416773091360) (lf 106115557187741) (lf 106115557187741)) (lf 53332690001951) (lf 3449251)) (node (node (lf 1017911383462019235) (lf 1116998268757999680) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 9445602264933595545776) (lf 827465) (lf 3391829))) (node (node (node (lf 81605370723245044522893318) (lf 864790093830291508) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288719401) (lf 114359142055956) (lf 3288719401) (lf 3288719401)) (lf 5436465223) (lf 8389566549)) (node (node (lf 10268893333) (lf 837755296490520604) (lf 10268893333) (lf 10268893333)) (node (lf 4362543145) (lf 122058407919676) (lf 4362543145) (lf 4362543145)) (lf 14430150857) (lf 141304358985967)) (node (node (lf 105014166282383) (lf 1135001672419213352) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905906333) (lf 9445723872015111913552) (lf 139100905906333) (lf 139100905906333)) (lf 53332690051105) (lf 3195163)) (node (node (lf 1026919682631049378) (lf 12013649934) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 97926681079912863791333380) (lf 15906726115) (lf 3359091))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 16577101844) (lf 1368103) (lf 1368103)) (lf 8412670170696942895236) (lf 8389500973)) (node (node (lf 927837191354310794) (lf 1116999922052169780) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 401453) (lf 140747421515796) (lf 401453) (lf 401453)) (lf 7449731143) (lf 16712114389)) (node (node (lf 12416393365) (lf 1035913683047612444) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 114362363281476) (lf 12953526453) (lf 12953526453)) (lf 16711868569) (lf 140203773386943)) (node (node (lf 122606218076303) (lf 1116994970222805032) (lf 122606218076303) (lf 122606218076303)) (lf 9298010295745849426076) (lf 53332555735073) (lf 3178789))) (node (node (node (lf 1335443) (lf 1026904287253135384) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 16577495108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 13490512069) (lf 140203773485231)) (node (node (lf 29139004465171) (lf 109960491696200) (lf 29139004465171) (lf 29139004465171)) (node (lf 1532083) (lf 103364830920736) (lf 1532083) (lf 1532083)) (lf 6510223433) (lf 17249018101)) (node (node (lf 6862900449933387776138) (lf 9297942725255005323292) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126003273486450842) (lf 129757136912476) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 14832853147) (lf 70927023611969)) (node (node (lf 53328528793625) (lf 7084360466799689891884) (lf 53328528793625) (lf 53328528793625)) (lf 17114325179) (lf 130307497681061) (lf 3359031))) (node (node (node (lf 4764852231) (lf 107212987236382) (lf 4764852231) (lf 4764852231)) (node (lf 130304812884133) (lf 17180917879) (lf 130304812884133) (lf 130304812884133)) (lf 1794253) (lf 1056877)) (node (node (lf 117110136348821) (lf 125353654517856) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996881045) (lf 122056797306916) (lf 103915996881045) (lf 103915996881045)) (lf 51132995510293) (lf 70926889607261)) (node (node (lf 88521223397525) (lf 954848889352650780) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738221912093) (lf 8191246159524894654478) (lf 35738221912093) (lf 35738221912093)) (lf 139103053766813) (lf 141304291885248)) (node (node (lf 864779649745649816) (lf 7084387492795500675124) (lf 864779649745649816) (lf 864779649745649816)) (lf 141300197744801) (lf 1108016365720846502) (lf 3342661))) (node (node (node (lf 109961364422788) (lf 126453166161960) (lf 109961364422788) (lf 109961364422788)) (node (lf 131403384938639) (lf 129751902421006) (lf 131403384938639) (lf 131403384938639)) (lf 6241755205) (lf 2023635)) (node (node (lf 10671546503) (lf 1144050654123114616) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 108863462883376) (lf 1466535) (lf 1466535)) (lf 12618104422856248672278) (lf 141304224653501)) (node (node (lf 18144022454287) (lf 783713199668396062) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021037) (lf 8117450188125295378468) (lf 139100906021037) (lf 139100906021037)) (lf 105785658228184424664121374) (lf 3244303)) (node (node (lf 88255274378863047984037892) (lf 1026937269984690260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 565315) (lf 991305) (lf 3244381)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 12013797408) (lf 15503515811) (lf 15503515811)) (lf 98530627489893313900199942) (lf 139104127590573)) (node (node (lf 5436219407) (lf 107214866743354) (lf 5436219407) (lf 5436219407)) (node (lf 532529) (lf 96767358402586) (lf 532529) (lf 532529)) (lf 7449731087) (lf 16443547861)) (node (node (lf 1319065) (lf 6641602571436743295004) (lf 1319065) (lf 1319065)) (node (lf 16711688377) (lf 130855037943876) (lf 16711688377) (lf 16711688377)) (lf 16711753881) (lf 9445881518900173848766)) (node (node (lf 7010483411371519295630) (lf 1026937269984591912) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 4362592303) (lf 15504023779) (lf 3457321))) (node (node (node (lf 2483200005) (lf 107212853018652) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 13960110160) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14027399365) (lf 1144045712696983726)) (node (node (lf 83417800140907063963435012) (lf 1144024265844047944) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286629) (lf 120957017227296) (lf 33538930286629) (lf 33538930286629)) (lf 114912791199944) (lf 8523849851)) (node (node (lf 8043618172539877081226) (lf 7379508363183486566428) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738222026797) (lf 130856782774366) (lf 35738222026797) (lf 35738222026797)) (lf 14698569883) (lf 8658067553)) (node (node (lf 2214830105) (lf 9297996777246626889772) (lf 2214830105) (lf 2214830105)) (lf 1581121) (lf 1099008066820260036) (lf 3178813))) (node (node (node (lf 1237127) (lf 1026907585788018718) (lf 1237127) (lf 1237127)) (node (lf 129754989961380) (lf 81373390077966) (lf 129754989961380) (lf 129754989961380)) (lf 1794255) (lf 1056817)) (node (node (lf 7822230218758660702340) (lf 138551552344160) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 11811553322) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14295916693) (lf 68726792364093)) (node (node (lf 121506572230805) (lf 9298113862040845713436) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810925) (lf 7231862348601457147924) (lf 68723570810925) (lf 68723570810925)) (lf 1135028616763703452) (lf 3195139)) (node (node (lf 105563922088088) (lf 900818887963639860) (lf 105563922088088) (lf 105563922088088)) (lf 141300197728433) (lf 991335) (lf 3162443))) (node (node (node (lf 122891) (lf 138547794247720) (lf 122891) (lf 122891)) (node (lf 1071961176731410574) (lf 87970862596116) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 14832771277) (lf 2056371)) (node (node (lf 18143619768341) (lf 6862900449926877265948) (lf 18143619768341) (lf 18143619768341)) (node (lf 2023615) (lf 129754184122416) (lf 2023615) (lf 2023615)) (lf 14430134423) (lf 139104127525053)) (node (node (lf 52228882915343) (lf 9371720695450234617886) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472885) (lf 8117504248913009967172) (lf 139101174472885) (lf 139101174472885)) (lf 1004422578034032798) (lf 3227925)) (node (node (lf 99517413499043) (lf 1117018059967332448) (lf 99517413499043) (lf 99517413499043)) (lf 1614019) (lf 1925227) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 16577232932) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8486430125394151096454) (lf 1135037413930598572)) (node (node (lf 1812111379) (lf 954868683447631936) (lf 1812111379) (lf 1812111379)) (node (lf 105564995961004) (lf 114359544709146) (lf 105564995961004) (lf 105564995961004)) (lf 14966972615) (lf 1040503)) (node (node (lf 85231410240267290920763402) (lf 774704904257503260) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064422427) (lf 130855172161606) (lf 33539064422427) (lf 33539064422427)) (lf 6376104027) (lf 8658083965)) (node (node (lf 8191210140627843072142) (lf 138546787385384) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8523341883) (lf 15504007331) (lf 3260715))) (node (node (node (lf 1351813) (lf 900827138327379996) (lf 1351813) (lf 1351813)) (node (lf 33538124898341) (lf 16577691740) (lf 33538124898341) (lf 33538124898341)) (lf 745549) (lf 909421)) (node (node (lf 83418980840616371454885892) (lf 1117009265149542484) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93089501971846011145191444) (lf 140748226822176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14027423944) (lf 16980599019)) (node (node (lf 51129505521691) (lf 7822257242551085383708) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504349) (lf 140753461313646) (lf 33539064504349) (lf 33539064504349)) (lf 68725987057749) (lf 8658034753)) (node (node (lf 6509830173) (lf 963864884700430380) (lf 6509830173) (lf 6509830173)) (lf 96718788228421268288241696) (lf 1099008066820014244) (lf 3375425))) (node (node (node (lf 11208351879) (lf 107214463729704) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585067) (lf 9529802766) (lf 61027123585067) (lf 61027123585067)) (lf 1925315) (lf 111830139851395718072385586)) (node (node (lf 2080579607) (lf 1117018065000661092) (lf 2080579607) (lf 2080579607)) (node (lf 466967) (lf 13959299114) (lf 466967) (lf 466967)) (lf 14832803989) (lf 141304224768237)) (node (node (lf 121508719763613) (lf 1035913683048071196) (lf 121508719763613) (lf 121508719763613)) (node (lf 95509714830349899516968988) (lf 846764694902751264) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1826911) (lf 3318163)) (node (node (lf 6644129827) (lf 9150620990736868098106) (lf 6644129827) (lf 6644129827)) (lf 141300197695649) (lf 8121016361) (lf 3293515))) (node (node (node (lf 1269899) (lf 1116987274916986924) (lf 1269899) (lf 1269899)) (node (lf 3288719405) (lf 103364025614356) (lf 3288719405) (lf 3288719405)) (lf 15906611405) (lf 8389599349)) (node (node (lf 1261038683667218452) (lf 9371657643955939688476) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543157) (lf 108864268189756) (lf 4362543157) (lf 4362543157)) (lf 122609976631495) (lf 70927023726687)) (node (node (lf 122606352326811) (lf 94564442800168) (lf 122606352326811) (lf 122606352326811)) (node (lf 103915996946589) (lf 9445669823322025230406) (lf 103915996946589) (lf 103915996946589)) (lf 9371950412022486253726) (lf 3408153)) (node (node (lf 125906229502117) (lf 1144052852273938528) (lf 125906229502117) (lf 125906229502117)) (lf 1613893) (lf 7449960491) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 125353654517827) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145828) (lf 16577331248) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 4899528773) (lf 1135037413527748780)) (node (node (lf 14161191059) (lf 1026926277485690944) (lf 14161191059) (lf 14161191059)) (node (lf 483379) (lf 140747824168986) (lf 483379) (lf 483379)) (lf 14966972559) (lf 2089207)) (node (node (lf 87421711769747) (lf 7822203199355556839452) (lf 87421711769747) (lf 87421711769747)) (node (lf 94905178124558541550665754) (lf 129756331606096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6376087579) (lf 70927023808609)) (node (node (lf 35736342749213) (lf 783720899605282860) (lf 35736342749213) (lf 35736342749213)) (lf 12953575583) (lf 7315693637) (lf 3375413))) (node (node (node (lf 13221798021) (lf 1026906486276390940) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 16577822828) (lf 59926672416805) (lf 59926672416805)) (lf 876635) (lf 909393)) (node (node (lf 117110136283283) (lf 117657073090646) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 107763145932836) (lf 103916265447589) (lf 103916265447589)) (lf 14698569875) (lf 17114816699)) (node (node (lf 33537319477269) (lf 864776896805077020) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860061) (lf 6936696425724523053070) (lf 68723570860061) (lf 68723570860061)) (lf 105180088500219139439820828) (lf 141304358969537)) (node (node (lf 88521357631641) (lf 1144008871808598060) (lf 88521357631641) (lf 88521357631641)) (lf 106115691421857) (lf 131407143526599) (lf 3195205))) (node (node (node (lf 13490135175) (lf 9328918568) (lf 13490135175) (lf 13490135175)) (node (lf 131403519221927) (lf 108861181181966) (lf 131403519221927) (lf 131403519221927)) (lf 8634058124478226382986) (lf 2007251)) (node (node (lf 10268893331) (lf 1117019160754192486) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 15972810794) (lf 1515687) (lf 1515687)) (lf 9003002017000365523092) (lf 139105067180221)) (node (node (lf 990895282853224602) (lf 9298185919634883772444) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472891) (lf 9445669802431304302624) (lf 139101174472891) (lf 139101174472891)) (lf 69825498701855) (lf 3514795)) (node (node (lf 1351717) (lf 1135012667535917120) (lf 1351717) (lf 1351717)) (lf 9445602264933595545760) (lf 827433) (lf 3490133))) (node (node (node (lf 113811198828687) (lf 98965375418420) (lf 113811198828687) (lf 113811198828687)) (node (lf 4362477615) (lf 120956211920916) (lf 4362477615) (lf 4362477615)) (lf 6376005711) (lf 8389566517)) (node (node (lf 10805780631) (lf 900805692213231644) (lf 10805780631) (lf 10805780631)) (node (lf 4362543129) (lf 129754989428796) (lf 4362543129) (lf 4362543129)) (lf 16711868629) (lf 141304358985951)) (node (node (lf 122606352326799) (lf 963865983540641832) (lf 122606352326799) (lf 122606352326799)) (node (lf 7084401006900703232156) (lf 8781650092559614853200) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 70925010329681) (lf 3244315)) (node (node (lf 1026915284114751620) (lf 16577052686) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 97926681115941660810297348) (lf 16846266603) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p19671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c3d082d904320ada38cc4c907f206cc08781a08367008400884d701a1068615e884100ee01d438c88c9036606840dc882910a222843d2c0e1032b0e7c0c7419183220bb40ca4719857a210426483f9110a29bc2298025003202b405488b71052134c280850b082a22ac555841f1551132615e80770d5213240ae88410d8e232438c8779955e1d7e09d8a888e3301dc2c487788d8f01dc36344c989922f4a343c69f17c9132605284c90d52216415e83f9110a0be414e80770042004428584fd10520324461815f01b20cac5ed837511c619fc15d882b0f4113263548859057a0fe444282f900ee008400888b710961324471868701a2057c1ba8bda8d0f01dc0ae8841015a1c6434344c9910a22dc340829d00ee0084008887d02ba057c05280cf0656141415d88c911861e9429b84b90ebe1f7c264487d916e2214010801110820344056853d0d0d212e42c82bd0fc317ac45546a9821e2f322f2c5e50f421d6c3bb80fa8bcb0cac17c829d056e0aec0f0867f10ee238c1b981d087f30af403b86a910821f841fc816106f60db447188a10e6623221fcc7e1057a1aa442083f9054a116c22585e502ae152c34682d1060e2f6a415c75b0eee03da3f0c2bd0d521f8442047fd8d1a1bc23f0c0c117991f7608480ca8d5304c41fc845b08961534354479f94fa29bc0468a4e8ef304cc54c468780ee1a1a354c2bd07f222dc00c80110d521c9e08780608d531aa438cc53911911b1e5ec8a6c8d532abc0db88c88d0f2f645a545e588b6112c03b815d02b60dec2a5459d900e1de2273c39b06450fe615e88c90d260a94397872317b6238c473830706de1ad416884d70de10af615e831110fe1a741fc86ad061e1ce443e43f98d061cbc44443118d3a1a2418586ac857b008c15680110d3a0c44356868504021a1c341867510b222642ce82bd0e5e22ea15ec85911321a7418886ad0cea1a14341868700460ab400882010b3a0fe432d82bd0e5e236215ec44b08b6152c270869d0bca0af428788ad0e3222bc1d08bb8857b078c17c82ad0042004406782bd0e5e20aa15ec29d0d36036405582bd16a21e7c2bd876109cd1676225845b0a960094008840905f20ab414e869b004222c446388cd0972078c2f288a70a1e033c41280ab057a2d445a7879f0d8e167431443f985f20a741fc86a91162231c46681e3068a0ae43d0875b0eee1794453850f17aa036405580f68d530fe417c8733118a23640f186a917aa143c2f288ac8d530a7406c80ab03760af445a80f487f3112c22d854b004a004420482ad0042225c44d889f1146078c29b8b6707f2225428780cf17aa02ac5a846298ec21ff432b44e78fc2139a137c26f0ee90c4644c84e1004a2f5c2848311061e216417c869d08a60064354841917ba2fac16f82dd05b60be414e869b00ee03643ee88b10c52212c462872701f222f43ba86b50ec20ca43d3888b071a0b623eec0d9053a1a6c03b84b90d0202ac07b87750eee1d843ad87e10f421f7427382bb09920cac196857b0b6622325eec69b112e226c41184b90d0202ac06c80f70eea1ddc3b0875b0fc21f74273857b09911aa65eb850906221aa418782df10b20be4156829d11321a745ee8bef112e208c44f8681015603640f180f7057a22d645a877697df1ce42ef88c697bb008c0088bed0b1e10942da85af03f6183c5ee4bed8b1e172245ac8130f4121e635f870c90970b8416e807700ea066c0d2818f109518a61058209116a21e42e586290e4a22f245fc7610f4e0b6244cc69d117e1ab41878bed0a0622625f6c69d117e1ab45ebc31117ad231645d8733112d22fe0088019117e140c2838066917f1a0c462872f117d226644c8739117d2fae39c882490b321644354be98ef2201c3dd485990be1a7439c872f10b221bc1878be78d061ab25f2c3a10d6a2ee65dc870c97c715745ae466f8cde0bd25dcc45b08a601dc03a802500460064008856f1772070c0c74be18d220b4a5efc10f00cd2f765ee87390e5e228a5eec89b0e6223325edc8a10e7223225ecca6f026e29fa5ebc0190022019a167c2a5059d0b4e15282d297ab2094415873310452f4e00c801117a304240334bcf95762b3c11c8aee979b0064008806084df20643f0426d84da0bac1374bcb820a05540e84bc983b2085a3b8c7f90ee12f1e2938128978b0a9c192866305e90b3615282cc8b6f0a9c35d83268b670a9c191438f871e0eec16c8b9b0f6d0f962d9865d0b6d0f861f282dd07c12f0e34785ae97830f541e282f4977f13c420a47f78fee1f0640087c0977b0bac1ee441787e2105a5ddc8e711921c9c450479d8ff61e725dcc0e101be15bc22d802c976f01d40424bb58426163c2e3422980e608a25d9c80b0f212ec618383de975f1fe43f44bad87ce168c1fe479987ce11a42d1803307f91d5e3ab8798975717ec22f4ba9820603225d3c03307ce0ff40f58ba58f8a1e2e3f7878a971f14a43394793971e1e4a5d1c52d08bd2e86019821b0b42079a5cfc8130ffd1f2640587c8973b007400a8064973720643d34b9988e22e5e24984b08ec7202c3b14b9581fe0bd25c9c80b0ef52e463be8b8f901a1d923c4c8010f1112de24a8084896b12d422184b6971b14dc33e86d289cf12e42734b8b893a18d25c4c4a101112e1e1c881ad077526762e685df13392e1617b832d0769) (ReplayFast.packedGroup 6 0x1f5e15388848fab225423e88928f6b127442f42d9900e0b623acc7b50eb11e6e3da879a8f0b1ed43c2476b8f6a1daa3d4c80d0f511d3e406874e8fa7204c3ff4099902602623e8c81310211eb640987ac8b1b1fbc2c644bd8ff212f206ec80101b91d4640087508f9b20043e6476d90161db23a6c80b0e991f3e40587ea8b1b1fcc2c644bd8fb612f2220c7d508811eae3e984408f531f4422047738fae11023b6c7cf08810b663d582d88ea71ea416c40dd8ee6037204cc76d013100363a9800c8e9f1d3c00647598eb200323aac75500191d463a8800c8e9b1d340064b8980ee01d40c84b7f80721012411c3ef10451c5e1cc871696f301dc5e34b758d422ed2095c0770255049e03b8126825b01dc096412f80ee04ba20cc3f10831104e1f88412810301d4040484d80ea2e22044c07501110ca61538328864f0a9c19347118d3e1c42385c69f0e1504a603b812889830fcc260440387de100a387c69f0e1d028e15580a285a30a9416845c98d4217222e2c6a10b89171e35085c68b971a842e5441587e210522ccc3f50b3110261f78408880f0fbc203440587de10120eec2a903b9020e03a8082896f01d425b44fb8d4613ea042c4a1010919a6334884c96cf125442841a18e2606825a9c10d03a12d460298103006a10ac0314b4f8932117a291c5250a452d3608188c89697110c227854c916b097417a44d3821e0742239c03908e60fbc26988b480d7040c0354b4987a6238a525c03b03fd238e02788e291cf0f0c131829891c7014417a406b8196006c030406980d2003c03546578d9e1502102c2d90cae2e7c3d441fd840a00540fe408580ea015c13380848307060c17a45238a4619ca44ac895090a121c5bf48ad915a2ab2468c7570f051bce3a386f30e911df6406877c919b2a9c548813715f51fa63f487f90f85228e35e870c8f23228c3c848c9809a231601a806091871c0c1348632917b22f409a8143153122f6557813d151122ee2c48540900b20142a54325854e0c9245bc10f039d1ffe3ff8656916b10c420148b181c20ea40c748af803a07fa456c135152d22ae18b8ad6914f1d1c3a1830f07b51dbe400876e8d5b11bc356477b8ef6228e40587bc914301345db489b8c061804339489982fe2122043c075010d225e10082c305e922564498b7509162dca449c48108fe2de2445c433096915ce383857291131c0431946f38d061bca442c6bb064921fe22f887d87ea19ca43cc30d07b521de2bd854090df0b0c06747f597661fd23d9c7f90f651f9640687e490bf1484424485980ee02745e3485180ea013404145778d461a7c2bb484d85ce19c42e3484b82ae07423c0c7f90f01212638085729083014c21384169057090414943c7878e0f5c17a482985560aa4016457582f205f417a45718aea113c2b848258d3e0e9c43c470d8d3e1c32411c0390862101a38bc6af0d2e1c5c31286f890430a94060830905a10c8e03b82a706450b061608107019120662d08ba68fb30b8416e81988ec31f642204323874a0c8a354c6a90ec1205e00c8726901301dc5678317151d1e8e13582130c591d863b08aa48ef301dc03a87788ec31c643d1475d80ee01d41cf80e9031d069e0d3889b0eba20920d3c1a70ec2208a0d3c1bb034d065622d807708a601d42b9856d09e60652402c4d702b51fee00880190fc30c34030431f853e0c7a3efc07700ea0b8416e818e8f7f1edc3d3c819102d1e8e03a8a59011a2ba23d0c51f02de04623c7c2ed07c51e3640687be871f03641c74779875209ac178818e8eef201c3d14761835a20823aec1a5037621321b1c07706c616da3adc0210022041406547338d3a2f9a38cc45308961ab621984ae8d0f132c33942bd875618c20d9c69d0d5906860d0873503662f340d0885f0e320af434385050bda229a38cc1a10e6e226a384c2d917361e32363c139028a2a622a4c5490d8d06ce0d981a087670e9c1d942bb853a0aea36ac69f0d6a1c222f2caab15521074556454980ee1de403b813302822a62273c2a506de0c1c34682d089931a845f643f997d203d21d9c077054e1afc19443918f760dd6403880485ab1a2c37842bd8e3a23420d3c1a710910ae615282d4850301dc15384e683c71e3c3fd880883c30a9418382d0836717a442f872b10dd068603b80230022216415e83f9110a0a7417c84c90a6a06840d981e311920a0426b854909a6056c471832b0cfe1ccc450837106ba21dc0fd889303c21ac415c87a30eba205436a86050c120f9446a4281919220a4442845b089601dc0118021002222dc067854b0156056c1ba837d114221dc0fd81bb03c22d320f1c4c903c60af442c845b0896152c28587e083c7216415e83f9110a13240d081b305f20a7403b80750a92232445b868103c60cac1ba836906fa22845dd889310ee0e340f0828105721e843ad87b9076606b442882b781c20eb40c741e3857a01dc0d0885907f2221426481b30212056a0d9c2f9053a01dc0cd815711922f340df81c510a2228439983910512238c2a485b7116e224c340832d07661ee43ad87a10572077c0f081e310ee2354307824e8343132442c82bd07f2221417c845b089621040d981a1033615342a88719105202a42f2888501520be414e80770b6e224c19b8a4b16a62d242f5831b115613f446180d901ea1dd43bb87610eb6)) (q (ReplayFast.packedGroup 6 0xf7a625c00f189512be24884ae9363009c10049a7806a31dc030491380721022487c489195d0d3633c8694868f0d1c1a6833b138d0d0e1a18337121e0cb4489433786860cc419b89a6935b090c64c49a588d2118c58f4343922226941a189ac87070a9c1528382935f2af40ea8ad0935733244d889ab065a26ba664ccc9135a0ce44d34cc986660d144d24cbb818a32ea06fc0e301be00b2663c9ff011e28ca1c1c15707a21ba41c14cc5998a28720f6c21b056207b2662ca2f011e27f2661cb07011e2972660c7890efd32fe1fe8cbd974a07b265dc69305a532e6527808f14f92626023848900f917762ee8988996f1164223861499071a8434f862c93cb00ec06445e78076033406582a5190517762f385eb0bba266a4c5c8e300cd26264c485df0bd227924c4c98b0bb6262265ac18716cd32ce0b2856e8f5301cc3d44555808e10422a7c54f088e1552658c495095d32be023840e918700e421387f88a87230c05b83390a85039e28c80e6973310cc5cc4cad87a20742655c43300d132a61fd87e90a7d2046081803507862042653c17316cd2fe65fc8128994b118c1fd4ca38be608b2269c3d909a5204e02688128c3f0c440fd46178c2e112430f46b98a5a04aa106c02d1052083417a46b78d6e1ae422f408784d205f4043431f8d660c7a650c67d0a7a1b4a612c0591849327e38d8393076d32762368b7e99370dec41043918d1a2082180c72d06021a541c883b6993317ec30d4c978d6a1c3243bc51710ed3256290849d08bd2e2e3808b8a8e230eb43884c058af23012635cc6b1109324e0a585270a9917f622c854c8997132c26a85fc97fb12745fe4c91828e05dc4424c8f84860a6a646c3d903a11d3e0ea874e99170f6414d409981321d4a644c6e50a95321e0ea81e6975b00cc3c88bac974300cc2d08ba1174a0ff2642c52d032d2eb62348bac989f313c22f4c8381360bd2640cc0d023930be617856498ff07546364c7d82122322636c03318d931ee5d281e698f322d40c5c18b010531de00d80ce98eb17cc3b64c7389ea10523d4c5f30f5131c62fd87010c591a9602983f108561a92637c467098e306c3f48c5298db308c5d28ba090df025c4374c6b874a04b260dc031183531a612c8bf68a5f14c42978c678b4a16a43394c65884a100a006c7810019318e5c9886e98c30bd408388c898a300e41f7847516fe100c2d28c0918a2136262fc11102020bd243fc52108ee15342a884d509961b742fe887e98bb122c3b648b5810622d45db4c5b898219ca133c26704d20bd262cc11105a1315e0268892916b0ea445a4c55806e1fe2629c57d18093146298845e989f04b43608324988307cc016486f82d2147c08c410b821621ba35fc5f70451061623a8c40830706140c143a7874e1afc1924c4d807a11d426d8402989700741004c4991362e8a5a7c3f1169d2f4601a8bd09003053c4004c4780ba0bd2622c09d0fbb00d426b87dc89d713ac2604c438bf62e8e03b8ba2988316b4613431b86360c741024b4f8bf62d3a61fc01d186905fe0bf849f10a130f625080850aea214261dc4d70199204e25088129873183c14d45fd8bfe17f43394c378192032c34982ce986b07ec0ff85ab05a12f1e2fb81d5178d30ce00e80609863166c1fe4c2f8f521fb2616c3ef08ea117a615c48717d913b627684c0983f11d460f4a4b804e07fa069ca4b05a103360698013019930a62978672984f17ec12186189837119c60d4c2589362eda611c41f1839300601c8c00912b121c44a40638862018a0dfc1bf00c130863728614983f16b45bf4c1d8b420ff260dc4c707f5301e1218c069833151c29085250e221d1a60bc74b0e921ad43884c15874e1afc3884c138886114430c4c118106015417a4c0f8bf61862606c7810881302e01b804d0e4d30262ff85fd09b3133426c8672980f00dc14a88e70536097c5ca8810980b145c29f4b95821a2e525f6c5a1083e2fb2601c7c90f792fb61fe85bb0f7a1f2420844058072136c5f6403f88ea00fc2d6843108092fce5f980e69803109c029806297ff1d643e34bfd8e0215b2073c09702760462072c0e501ce00b25fdc09702312fe60ba812d0fae15425fbc07d0f2608a25fac68f09bd2fce3bd840097e307541144bef8f7a14643b64ba3893a2e8a5f6c43108052fae029802c97cf140420a4be58be607543ac876097bb043c0344bdb8a2e2f565ea822897b31f8c29f4bd791c601825eac79b0ec12f4e1ec81ce978f09641144bbf8a2e1d825ddc1d900592ee628c811a976b0f4c0e84b9f87b20a625cdc43100d12e160a388008fdf14b43f74401898e10025a4c6850b1e16c2462c03900a6109c03248c38a32226604b811c912b16ec2084893806e0182442c09d0251217e1e18b489093040c462481384ca2eda408cb4900c1203624c84149017128442848078942021a400c09d01951ffe24d805901051fe602680648fe7128446147ef893a21223f5c4a1113115ce24e85728f4301c43d046a5892e2efa113c073044d08b6039822c87f70f9c1fd422f80e608ba115c07304550ffe1f383fe88030f9c20043fd87ce0ff234ac6950d4913a634d84e88df71a5c37d46f98d2e1be208bc071022d0476038811c823701c408d440d87d21032208c3e908210466038811880fb01bc03e440f87d2103a3edc38d1709) (ReplayFast.packedGroup 6 0x1b4c36885350a76181c41f887506e209341ec815e81ab01b41d988910d62010c3898333071a231c06b882705fe06ec1db83010f761ee406a88d481af231c03683b311220e34199807700ea035c46a8301033606b415b884e81af231c362845b0896004400c84530a1a141c28784091166152c20a88a9095a14dc2538b6f083e2dc206ac59d0fa22e3445984ff1182036407c40a9833606ec0d688271162213a036c0a9113e035443d80d706560ccc03640d78152227c06b80f185fa218a06bc0f1118e035443d80a9113e237406b8c9f04e6066c0d6877881e3010c05486c50e8a231c46e889f07261edc07a87a7116633f427f855b1181035e02180a90d8a1d1446388dd113e0e4c357871301ae22cc07a83b5170e03c207ac8dd0152227c1c986af00861c4c3db87b90f4e1f4467e8b8d0abe03c61958333109e0c8c44840d7918e237444f839300861c4c22d845309fe1434460856d034e156c1dd87bf0df50356054889f11ba1a5c021871308b6114c431827904120bf406a86550cee19f446a88b309fe1434460856d104e069c1c740d58152227c43182fd04f223741c980430e26004400c80d7107e03540cd83bb118e1edc3d38cfd0abe06fc42740d581ae20fc054889f04f20bf446e83930d8a010c389807700ea035419583b50f6e1e9c67e85570322231c2af884e81af02a444f827905fa23741c986af00861c4c1a583b50f721f44369853b118d035622d844b00ee20140af40a981aa02a443d40d58d8a0e74021845d0896185406a829107b206f206ac45d08a601d43d1826c81532374362845d08960e6430a86250e2e20743ce804310c609f410486a904b60f3c1ec82811122088406a887480870684021406d99ca2242021c07514d6010c579808f05f5010e3d288750086090458187a510ea010c120827300ee2024431806d11220d9c67485b3064e0c8c46c889f05ba0e2c32d884f06960bf4168883f014a030441380d7034a0fe2036cae1062e01b2021c7a510ea010c054889f05f2220c45f886281531e9443a804315c201dc0548891062e2a7a021c7a510ea010c44f8863160609141e680f081530d6c140404380860e341c9870880871e9443a8043110602a441f8377160502a6036804311062b843d2887501521eec3dc859d0fa22c0c1bc836111b2224418e8115109e3284459869303620c0446a830b0a1a13fc16988271182029417f80f48363066c0d887df0ee902a613981b5077101b603b8a9e808701dc54f827305ee0ed43dc87d10f760dd43bb829d15c21e9443a881f00da01d45818a6b148e2b341228043166a02a441f836506fa224446c831d0cfe1b4c15d846b0a32025c0178be509060bee38c8b22815304c433d82bb05f602b405488d511661434413467b855a0044010867b0d020ad446a88b3150e143406440f581b203d245fc5e906222352404c023002208023d2cae10f4a112c22e82310c311e963d28acd046233fa3d2c23916691de63bc884e85f30cb417c430390ea340418147759976209a3aec78b0ea91c2644883b311b90e5667d844b08a6231c25984ab10122db21a2c3070d1a0b3a181c0230022080c55042f9868a22441b388d88497008c0088875040633e45e741af8182056a06ac86300ee008c008807501e2077c100836b19d20934448827305220a7c43d8209072a06bc427875d073e063c46080d501c21a6c41383030e1232220d7cce9112201ec681807700ea2cf459f8317167503c603b80750496093c148836b06b60ef41b8887b1106224441f8209072a03c4427807b033a045459d40f185f20a7403b80750eba063c46080d501c21a6c45f88270eea06bc05480f0837b01dc011801100ea07fc5e681bd1a0a1e944274d0580ee01d46828aa114aa059c5454d0590ea3404681c1ab118d06f643a8cf90022008c0ff8bcf179a227c14981bd1162213c0d48d01954608e455948b180ee01d445841bd8022008c0ff889f154206f44634cff804600440ff4ce580ee339267ec71b0d5e1bea1d1c3a3065133ee146886299f30a0c431436780ee0d9c2db422b97662e4c1158227087e001c08e4be997d203ca401c7d110050c0633b830099ef01dc03a819108b6114c3ae873d0ad933d6374855099e70bc41384cf188b6112c03b815b02be031c2a542d98d661bea022c6b30abe1bea021c043008a0b625c4c39f07bd0fe61fc83ba834f066c5c481a699df0c2c1684ced86161a241674ceb8d26031c0f04ce986b20a02673c6e70c3533961d185b299bf01dc0ad8cdf02c1338e377861a99c307545d34cdf8182116c225830902ae0b441c886930a951eae3e087aa972305bc3d08b911311337601b82bf03f5336e27a85c305e90ec6339889b07ea32521aac3b106a9336624d80590ffe10540b284e10ac90b3618482cc99af011c44a4cd588ae00b2669c10900d122be00788ae99a3014c20b4ccb8b1e1712425c0ed039d12de02684b686ab1b341aa443d879a212a21dc43b001210f46658317199f1e0c666c7570459332e18b813d0239332616381fa996707640fd4caf8b56169c3394c898606087a3b9c0710be608ec18b84410ee61e043ab811d000e328a63bc519026e046232bc1430afa145c2358656988f138465942d78dce185a07dc477191103ce07d82d701e50bee17d869480b7016c623430d861a))) (q (q (ReplayFast.packedGroup 6 0x75c1c547bf862e08aa38bc04d0e2e30f23ddc1590a9d1bee04d86fa8397135c2a740cd820a05542a781cb068a03322bac14b0a4e15d23dcc09b09f51c6608284d70e31042e01d810a890b121425847b783aa2e822fac3f503b600b228ec5f50a3a1db215fc2bf06251eb618382f48f5716840d343478a320d1a3d3c48b096115ce29085728eeb013404046218eea1882067c4dd0596033a3a2c5f10e891e9660d87e90f471464263813b0a7d1e7616180cc8ef712c43de47798b4208cc283477780e631d23bac6510c922bba3a2c7ab0f311c660aa80ca8d1b01b4168868d0a9d1c5e01b810d00c11c2635186590cce1a7426f85128df311a41fe87f70c151b8e01389e4899f133c37c46d984a204521d8c6d90dc60ec2253c135062e129a37dc09d03251be604f837286330c541134229844e08a418c85f90fa51b4e26185210d8a152a313c2f105d6076431346b3975a1aca083c1070da51b6e15282a904011b56285854a89cb1c043a440ef8066307206ec03501fa026c0654095812a012407784e501b91b4e16189e48da306e456d46bf98be0182359c5f304722fc2358c519027a1dca33fc0370cfd016624d80588d5f04cc5fd46978122283a134c2c707010636134818d1099100624f804d08011a060da85170afa05042638bd88cff0b0c0fd467b80e2195628f8c0d037118d60a086348c9702740a689e48c6b131c629462f8a2e15f461744b180e212c2315c091154118a624d86248c4f064c08f802c8c4b108c20f8b128c432c7c3258ae88c0f01d40268037105116de22784430aa116760fc8c408b1b004c52543c982c60f240af418b80aa062a2c0c44708b2186a20cc0571169016635086a300b210622bac173025515ae2158bdc82fb09840be80808acb306c3bd80e68aaf091437786168aab15ac289450d8af216145b2450783aa069a27fc245069513ae0ea86be897b11dc30a84590a950d7e221835e8963147c3b644ad98ae044424f804d18f1129e28f8169023511c615582a7025911be2408a84887716042c58b828813162c5814401830e020a1fcc1570dde11dc293855087db14c461443eb857e07f21e4c09d025d0ee622184510c390ede34882ce876b196c33585b4876715d4608438984ca0a52090c38102420e221d2c30d05350e6634585b4872f0f2414d439581fa23220d3c033034d07b601781ec872300cc5f6434780622fca078c6d501e10cde1a38336871f00cc615400b801610ea160c03505810e360198c2287170fb42c6437d87d612f21bdc031080106561cf819486f300dc659437589121552043c4a1010d0dce29484ea86d305dc3f7436786da33aa1a2c36f06890d8e1848cba86c31a3464d435f88a2186a1adc5f704590d2e23b8ce286670f3414d40d381a607f2198c41f11290c8e0a78c44863f145c2b24175828e05d407a839b03950c7634885ae857b0af4316430b806e07fa181c7bd07f90c062158bd085fb00ec66442fb88ea101217cc14f10b10b662138b7e857710bc64e42b788de32c214ec4770dde0a740c985210a950a7629381510aa50a2e0a08c6e850b05241908175024d09f623884b084f300dc032406798be019a13ac04d17bd09b6227808284b71e243ca424b88e212ca0dfc0bb005906f6314880f0da506ee1f9887c837304cc43741b587d2145c242876c836314b464841ad807231920d3cc7b07f9069628b8c5c833f10bc2368b96832b070c18641158c6a114431740f980e20c5c2fb8c8081eb027409340f387e201745dd40f18e1e20941d0838481af189c315845e81ab1ac436940c580ee02a645e88cc80db1a4c0628c58808b030466f404380da23640218045113e1d04078404580da2364022832b00ee16dc448832d11060cc441f8391104e231c0dd82ff10c61a341d780f911ba0e5c021871305161d2435583bb05a21eec052859d01e5011603688d90086011407a88dc808b010c03688d901aa1b9c36d8045113e01dc054889106ce0d8c1b48329107e0e94427819f039a0c0a054c045113e0e4c02180d50e2601dc03a80a90d661edc3d382d90df2155c31080d710f6045442783a919e6066208ac55f118d035e35980430e26011444f839301aa02a43db87a70c4a1be206ac06d11b201dc2db8891072a011444f807700da23642db8891071a010c389807504e603543db87a7118e03e446e86b305b21be42ab855f0ab6213c46080e903320ea406b40f980da236402180f58e7603c646a85e910c5011603688d9008601d439e88c711ba03c4448839701ea03e41ec804519ee065440d884f0f5a157c18f8b4302ce2d6207cc0f500da23640788395112103d6021806d11b20f3c1b986e706de092a078c07706be16da06bc62510f502a61c688c700da2364021871301ae02a41db82f711060de41428874815301b446c81b9015220fc43d837d04ea21d206bc06d11b2010c389838d0fb60ee444188c706f606e441f40d580ee01b446c85b71122010c389838d01e20ed2022c06d11b2010c389873d19ee231c46e884f072e0112036c0430e2601b406a889f0e7e235433b80f501ae20541ba8695060a218a07ac45d0d8a112c036804301aa227c30a83b311220cac19e8339067e21d4441883f049a0f6467840d780da010c06a889f0e7e235433b845d0d8a112c30a88c707662244358871300ee) (ReplayFast.packedGroup 6 0xe9624a849b0c4a127c23d804b07ce204c1c88b21163a13ac56b80ef046e17dc3de8af9096213f446c43918096204c31f8adf046e2c0440f835a853b012c118829484db125424d8625093e204c565807f0749061e62f8a1b1456284c5038a37147601cc2fb8680809731f4025841b030e125413e41878096106c0268813030e228412e82610c4a15b43348416830f18a4025415195861074560404b917e204c0258187006e090c40e826d02a212b2136c3a50c7e13aa0c3c04b04ae01341368aa114e22b0c56282050b0e127c3d28083030e2a2a136c04b009a204c14e88a1010609440b2826d030e0e44542843516510e4612b83e7072210d45398a6d00e607542fb851917aa11bc53e4435983615943e2875711910e464048ad884db095c1f383a509d61204136429d8096127c21a84ea84db0e4414e880904d913ae5568a7d163a0a2c58d44359026012c24f863f074b2ad45428b2905162cba1c8ca7314fe2a0403981d50bee2f6a14ecadb164a17dc5f88791183509b6551828b15b1095e2318467163508165508a71158a0a2c563404b809a204c0258c57006e090c40e8101022201fc45a8151946618fc521407f98aa315c285824308ee113c36a80fb0dde23341d2404b809a012c0a88435086e118c53e8ad71586075403f8083030e2c742d0820480ff05442318ac315ae07545178a3314fa10dc21a804b07ee013424f8b1d0b420814040825d04c201fc62f801300c10816018881316422ab4293816509fa2be415881eb0f16095c3e28583040a0ffa12bc7870f161f3c3e2856707fe1bdc102c4c3031703ec591415190260544565863f158505a6409863f15950546025881302d2228412885b703aa202454284fd02a105a6409847b0936127c001849b102605a2001c00307ce28b453e8ad7164228c45898b1d00e617dc1c880ef0b4220142dd821900921f143de8ba7043a075c3ab851d0eda0ad4275851b04ae08120b4c1690c7e2a120b4c00308a213fc31f815196020ac440c40958c7e2ad203fc07f04c211dc5bc88b102a20c941da85568007000c0ea8adf071e2b52025c3e7102601d402588a104ba098404a8aa115162b2c5388ac3142e285455c84810bee118c62f867b03162b1a04ac04d010605944508251012a10dc21c8463152e2ab453e8ad70d5e23445f840959142098412e804d010601d404a81691436286462f818b90fe01a4136815a82d3204c4508251009a020c04a8521031600cc130847700ea05a4122829d09860fec13687c510e61d5c22f85ef17e105a62d088c6812b059413082511026064c07081690ada1f5404a85b795be18fc56b456d885601a204ac1d507ce025407787c50f7a1d5c5c98bf109d610fc3578a8486b7193459b41699176232204ac071156a15b4558404b87ce204c23d849f00962a845458acb14e22b0c5638ab900e217dc23186548097127c24d83e7102600cc46c80710b6e10e42318a2d155a29f456b8b2114622c4c58e85a1012e07542dd816903721e0c3bf878b0eae075c3e080950ea2321c0f5835b07fe012c10e82b5098a0c6a2dbc8cd1026127c46c84510b6e094427f80ef0b421ef44638b9315461b4453945b7893e1144026808103260b8427f815b0b6e1b945c4829891b32a7431f8a9691ab0b3403448c780660ff43c888c6919b01341308081073e0a62464ca8d09d62a72463c1d509d62e9c54282b11601230607785a1197922fe24a824a856f10cc15b48058f56000c0ea839116d51f761ec864a8e17043c5e9464b83a2305c0b08c190a1203ea2a3c5470c3915b62fb880482b305643ee4395872a318227ec4770c9509b6026849f0106062c40f881300ea11dc290826d053a018427e80170ada117c2ff870a84db1bbc23b804d0202142c36a829d04d922ee3c880ee903f091440f48b38dca1d1a458c44f00fe04ba454c245052d227e097812902920c92334c6a10cd1202640480ee8c971bbc32546698cd2317a1aec12f02520d741b2829a8877161c21d45898b122dea337c6630cdd1346268809f0195225e0a986ef0395225608b811b000e10fc116489180f62ee2180c0530601220e642812c909724044a585d7129902c660d87c30ee2131c2b2809702ca212c058487d97662fc23f7c2b1125d0836106821105e909c616f827085bb05943f7427185ba09c243dc1470259047608e80070459153629081550a9921de0a983cd03a11b3636688768aaf155c19287d70bfe185243ac24505ad15163668544907f320c41f486f813a218e0a380c890b3059c63b40fd81fa2f5a427c6ef08ee1872426c81d052a0a6c1ce8bc106191b662dc86d8907f0bd436d829910570e84319482784ba098462f46db84be1b6a0a6c14d1109207e1e7829a903b0a9415481fa9037317c0344815886609e236dc26305e9015601d86db003a015444b47ad854a1eb23a9c3150ea5203e1208294852f0f3c14b48098f2213aa402c51f17a91fde1e6882a892f05dc24b47ef84a226223efcbef18351f6e0aa81ca8dc70b1c371406b806a01aa371c6e305f901ae0aa806a89e30f3427847d38d3a1a7c3a4443d821e10f23e8c4990e961d1c355870300b6105466d841689e3090414d449789e2125c2b7468784c61c0c08a44b3889a111425944d589aa1a1a364c6c91175192e29381510aa10e2e163864a83af)) (q (ReplayFast.packedGroup 6 0x11c41c38a0914420c5c24a8103006a146a24aca1514060ac450a86710cc20a9c15285b50b422722240c15306fd080e51e84b10c46080c1e684950c9a2912101c4b10c4600e410182e705ca0b6c17482a51442189c1cc807708e212f42408a35147228a42bc84210c72280c1588431139d18e615282ab0206218a313c6230072080c51082e505b60ba4173816908ea0c5c3138405140518a65c988910455189e0898a21054e0a9405282b1027224ac23981608c4711ec2528cc48bdf0a941558ba88b6f00d45d4437f854e0a941e6824506fd0e1e1228386897b14b415382ab097915d617382e505b60ba415385170a3e28d42ba83988b631f241ba45ad893a22222abc21b0ef111c60a584708a3b17ec23b8c948a37055406444eb80061882101c2031429125615382a5048a125225ec177025d0e1e15382a50dde055c1c341bd854e0aac0de447b80ea11ea25bc2e705ca0b6c1748169046a2882258c697096227f40468a0e8963000c50e44ad8f12079224dc1d502a300bc0a842038486080a24ac6e70701122e07d8a448723090c1c8420385520a942d68202890b11dc5a7448185520aac1f88bea88f7013418144718a4e11c2134c24104d111be5be857d170111460a08b08886b1ef461843a586121a3215dc6e508ee12f4265861484fb08dc55142618dca185a117c007045d05f660680e6800705f462a8431000505f60be82611026290a13ac039086209d2130c63f000609840be86650cb2125421782bb04fa16c20c3c43116fd000e0be8003144d05f60c3881300062c3c001804d00ea05f4512830387de00e441441bd82e6020c227812e82fb000c0be8303092a06f41258b0c872f1e143f84261800601341308b068607061c1814067807210c403343038c7e000c58342b78bbe0792130c43103af00e403241bd807210bc3fc417d82fa061e01c8183809a10c4032417d800605f431d8b0682fb12dc12e82610866206a0a8c2b103d5012e1228396800731f40c1804d102a000c0a8804b10262c8400181510096204c0be41838006054402588131595054620d8c55142e28540a884b704ba098420f82b71581054620d8c55142a285c0a88c25104e01a2025c1831816060c0bf800300960f9c5648a71158e11a42f88031030e2b0c6538a8b0f4e167c1814187809618ec56441838306013440a8003009618dc56441838c6e012c4d28003163e2b2451e8a83147e315c413803718ae3154240804b156628fc51e83e7009a01d45db8081089a127c5968add0516142c08885f7164e2d2c33d862703062a6a001c81300062904521804b1666061c25b825104ba098456f86b318be11420c3c81300062c84409800302fb012c3248b328007012c001846908ce0e944d24003800610d400181bd0ad61892001c1bd02fe012c1f38003096e329c128818702fa122c038851f0e8a122c1f38add01de17dc3bd4003837a05fc40981d70ad61f5431d8ad70472000a0ebc04b0c7e2c7a0dec1bd086a075a228c41b00d110d625b825d04c218dc0258a3d147e107c58a82b798be15b20ebc1bd16ce059425b8251092a012c0eb8187196a05f421a86b314e6159415b8ad8886b2d9c0b28a830aca0e9615b8b2683af18dc5418ab305161ab459341bd837a106c0348111020201340eb8a33145e18a445a41d7884606f602581bd093e2284128863f163e1acc56b41bd809618fc5168aad14622c7453e8b1f05162b5c3cc87c50eae1ef42f885a3091600cc1f3807303aa1acc11c851d0eda328c3118ba70c721be428d833903ae0ad40de4187965a1acc56d417d95361acc546404b80962d3402583f7009a043c62b806102fa004c0b98451010505f60c3804b02fe22fc0878c571586204c026817d17ba10d4102c64d1599061e45f804b169a0134025817d02fe204c0c3885102e615ac0878bdd086a081459b864d164108161d284630409061e0ef804d009605f40bf83f71026043c5ee8727002611440c38b210c9a2cdc21ac81f0fb9061e1fb804b03be126c0268727002600542288bdd021e05f40bf8813086a0b7c12e8217030e1714665870f0cba0b4c1d2846304ae29f458e8b23087a168437b8af90562274221ac3f70096077c24d804d0e4e004c2288bdd021e05f40bf88130b9610d4231825715ae2c4c58e8a97087a16ec2d987dd15f21c3c59183170dee2762228c451089e110c026817d02e604bc44f83b50d76185221ac49b009605fc1d2c63f0c4a0f9c56b8b13163a2a5c2fb84850f7a03ba1ccca0b14120bd20c3c3d91152192a0b4ca1b14320bd203fc3f5088a115c30d83990c31012e03f824b02d2012c11883a5086a05a403f88a104c209744098acb1486061a21ac07f114209840b4804b04620e9412e863f158628cc0c343a5942a0e4601b881c853b1a943124169872201fc409816904962c820b4c07f02d20e4412582058c7a2c8a0b4c391009a01fc04188a104ba012c118881f053605a41028bc101c201a42198ad7046e2be2136c63f06b5081650c8237144105a650d8237144501fe63e8495074a05a4231825700fe2b0a0b4c3a5053a098412e849502d228cc5178ac3030f317c62b4169874a09b41d2829d04c2097424a849b0c4a127c025823102d2081462b8037103a061a0b4c3a500fe05a21d2c49508a2012c1d2846304ae2b5c11b84ff15f1) (q (ReplayFast.packedGroup 6 0x26120adc5e90b9e21a443383b6808b011419d82170d2220840ad433b873a1a8410987ac82b70c6c022839d0522030c18482a50d220b4405d815b073608443d6833b1386174c4bd433b8676174c4b085db13ad0cee4848987132a0cec0db868087370e6c2e9886b10da16721cdc8df11c216720adc6a10db62dd208fc2cf031d011618480c3002a011408f815b0d220cfe08482d083b3251448485d912c1056e4ea89c513820884346411f802a0c6c0f781f70486010c46b895d0bba0e6c00a80c313aa139c4fd833f15fe19243384045802a0c6c06182a5038a0d8441080c1008a196434889d511ae27144fd803703b207bc0ad85630bba222c29386d50a0a017c22189ef13da00b4255811f12ea15bc0d58be283b300dc45781ff138220540ec8221067a2f0457c8b57081227ba346c95d06762b422edc33b144513b632c810505a1116624c863308b213b444d40158b3601b441180148ac703040b1439b80be06fa140c59b0bb60a0200ac39b002a158c00184330636090c337c66b0b3e2aa4583808d14b919ae559865b963e164e0468a66802b0c6c2c9801500761a5a2c9c31b0b3607fc0ec839b0b260c34177884c8b2f2a8c0468a568b27166c1528bc10d42085a2b1c59b0bb9157e45782788a631b1c536813d14fd0f0e0ec830a81470b4432f80a287370c6c2cd821707861a843d68213052a07d410a87268637042416642cf9106049a092c20f02490a0643685df11ad030e184839b01861bdc16742178a6226742cb89f8824b08540df40c387360c2415283250cc6238c06140f38d9e164a061c55f05020c241cd83250cde158c18d85b3024a196c16880c301e61b0433583a70d1a06fc10b844d0c6617122afc30907360c94337865b05a2157c1ed86c10cd61f5c34682810522084406981bf07de1114387c61b0b5d158e37b882086370c241cd83250b66196c18d82d08abf0414387431b910a113c22a84470635156e2ad855f12a2158c4ad455f8abe15744a9455b91e623c42ad88f684bb015c12e80808e1f0c241cd82d10def196c19246d195d6023c53146bb99862b92359c917123a14dc48a469786120b44348830a8d1b07645e243b78b3a0eda0dfc0c3037d1a060828aa68cf7043c5cd439789c20e5a0f3c1e70ea919c62198af88cd3180c22f466588ee324a2a6c4d70a99164e3248af8895b2a9c0468a5a86a7164c016432d83aa0c5c196835304f612b43d8466180ea12845d544bd827612f22fec4490bf919564c48793044d182e2fb8c68845b17cc0ea860b0fea08b22cbc5d3133514c62f485cf0bb626620eec20f0b2e077218dc5b3064a0274298831a8c7305bc12986388ca705cc42844978a5a125a1cbc0e7072e0c7a325c239178d18ee034806500a2317a31ccbb911a2089a31ac34f067a271a314c98112ce15744bf4341868226dc4b68563137d0d061a0896b0ab625ba1a0c55d0abe26e2197c32f06920d044e5448b8e42122a1c3c477070d01fe1f7807e819f00ec067458788ce1e92066c4d7019914362c3850c868f119c1a34627813a31aa248c4910d5915ce0c0857286f7119c1bd431b80ee313a14fc29f0635136e0398bd4807b00f408284db170911b61eb8b52868711b41a1462387b21d1a2f7c1ad084e12645f38c008aeb086c23387788a3701440278bc080c700e403144bd806202c225bc10302a6071a0b0c17702c112be22384431312311c48744a98026006c0324495873a0ea40e7448b8e2a1c7c4ef4481821e32aa0f3c78b03cd11c62cf85a1159110be2338634870f1b942a841cb9796055408c834503950e0e03b8c5086ff014c0324343885e12ba19bc6e719310cb618b822b0f5e0d4a172c20f0b2e172216dc343066e0b6c495832f12590b6e1a083351269038e07182db13ba1c944fa42db8e461ce44f140e38e6e1cd438e89e081c30384071808285532be40478ae2854f2bec53b813b1521080e101897704ee2602101c27b0506267a0e0c73b0c5906f65db83a9010505a623b86e5193104763c2879b023904660aa8105187503261bf89fd00ea12c415482a7054a0aac026817f147204645018103006a0324016815302aa11345108a3510a215e40e08881111e0cb444e411989620dfc4fe817f147215d423f804d037a28241018a25012e0e0c510813902d2106c254841d14521ffc66c81650fda1df408c416989620dfc4fe804d037a28241c18a2102720e1c51a809704062894018817f147215d423f8003143a28f423183e705ce0b9416d82e902d212dc18b80f9113229043c1877f09421d5c3e08bb7194a0944261822703aa2854303864d08aa122a1c1c387146a0dfc4fe84b1000628741c1865314890e1e1018a25006212c41bf89fd02fe28e42ba847f009a06f450484630af204ec26387a319521f8c20d841d0f9e3364514437f947a080c51284b1094a01e46628391142a00cc1c38a3508e228841e6837f090204c40a48a03084602c450444718962080c5128a3d094a01e46628387146a0e4450a803305ca0b6c17482e702d2118c2388317073212f451c85790a2e125450184c7028a108c6544495806a18e2238c2e505b60ba41738a3d094a01e466281690722285411b84b1040628941c38a3508c6125401a85ef0c7204c45048b510c4a03bc31487bc870f0b9416d82e905ce05a41c882a50556) (ReplayFast.packedGroup 6 0x2bb2095c1f90b3603b415680650836142c21884330a9e06bc09581c5012602d20d5c309038600541b6831b008a0b1c03681f90b360d641b780ed055a0a9408f82cf0036024c25488150836142c218854f025602d612b879f00620ff43e18771016a131c051411f81ea153c28580650c76014416940458612005418d806d03f20dac1b68359054a06ac280850b03860194254811f00a201142b8855b04060ef451d863a84070f8c1ce8aed040623e413b88fa840709ec141890c83c70fcc1f784450aa2137a0ecc83d107616720e2c1f903e61a44152859d03b2071418241ab802a02041b682cd0612070c00a831b03be020444581aa8387000c16883e283570dac1b6835906de04940e182cb040606ac1cf83e304e6078c10888f9041224720f1c36d06de249c47d820703c50846110893d041223f2101c9171272088449041ab83860b2c2a7833b0356088410888f9123a080c10441ab924e247c0d588ec867724f449b88ef03571cac29b81ab16c5082610481e38e56078a18dc06d061204245f041c38386246a0cac957032a2562182c6c303750b4e1cc8a130266281a0d7c1af0a910b3619d81f6840f0dbc1b68927040e082c022892312521a8438a82d30f590b2e0ad8677129d097648d85e911f108fe5628aeb04662b62040c1090101087e1d0870c836f252c29b8962810301b42878015061202045f0412b9552114453c40f585962a6453f8133155d02060fc869d054a18ec1e0831080db00541b5806d06c6142c2af406d821204ac12e882300da2c242cf8081002a0db4087812b00da2abc07a81ab036e23d207ac955033a25ca040c2cd002a0dac095806d043e020407a8aeb0abe08fa166c10f025600541b6836b00da2abc411825d059a24640db89ba859b167c584406d802a0db41b5836f00da084207ac01506da0d6418482cd0006004c08f406d843e03d400a806d04b90b4e1de8af285970b2c3af8a6e8597050409b8a6c80db0db41b7806c84bb04ac040801506d60db41b7825d0596084459342cb879a0db41b78b2715de0a0c126425d843e04ac040801506da208c07a8ab3164e2c3454184c702822524165894080db0974036824d0c12178c4f9853913d5035640180d485a30e7c1ce8774859b0dac15283bd0abe0b4c32c863a859717844a640f586121a2408480f505a50976036824d0bc60c6c4a6853712c9087e00a836f06da0974036821f079a208c2198003010219ba12ec015043e0f3409584330006028a10fc08108661882036c21f00d90846359825d042226f212ec53d0a7626ca126c25d049a14ec29b890084bb26444cb85391215080e1018b2b05961cac12e42cb92f609ec4d0425d92fa09ec4d1423f964e08fc562424d8596240a108c5391369076622e8cd4838b116c22a802c838724ec1108924835f112c22d8552825700541b6836f0a9e142c1b180f5802a0dac2af40c19426287c0488a3281472abc58d808d14c5020600a836f06d6185a036c95f129214dc4aa40158612005403682eb021e0f6a036c309038a030409580a30102070c177821100da03d434881d881eb0204060812b0bba07dc18483b701ea011400a8743035d076602282a503ee13242c784590b8d0716344833e835f04141f0415b8cf219f44b2412b838a06ba07dc305069903d608484e68187056c0ec40c183860e7c00a80c300da03d4223812b025e071441080c107c21a44166816301f609342c640f581ea07141b0806d0ac6149c2a540f58186070c1cf812b061203d4168869109ce32dc12e431b92b225542f1890284bb030c0e1839f002a0c2407a82d10d22093412e421f843e14e429d89e8843f279c29e89f08103042400a810f03860e7c10880c306120b4403686890cbe04c41d2821f024e1ae400d8081073613ec288843308120c6c65c8141028a2a9a204c6d116350e6e21584a886372b8c0a28a74861b2b8c09e8a8e8597263429e899683870c2400a81c284230054184839d03870f6c27687ac81770e7410887ac81470c2405d80a2823f070c08f421f82620e9410f42a794d2023455a425d81ea049c2c682cc843f14c415341258b2e2b5a062c8ad15f102a634e869f0e850056061806d06120a9400a869d0d120c4428782d110420f141ec8bc10e82153c05d80c5024a02a409682cf089e1062092c21f11fe20dc2e981251285087e2f585d1105e049448340c5818a20d42f5882c83ef07dc2f485cf120d07de48485d312c1047e1cf811e832b175c481415b82b617542f6890682b723fc2eb8942808b1a7c1d087ac802b056c02280150636077c1398309052a07bc0fb81f50086177410b839b040e0bac10a82cb037e0b4427386750cba065412e821f038a0c34445871303c6260c4b4899300f612ac0d58b40832b06540e1842b00061d0c2e28701032d087e00a80450636056c14a81f70612085c0f781f5008617741cd8215059606fc10f82d0859717a4432421f86360b2c33a8015008a056c14a81f7081207bc0fa80430bba085c1cd82eb040e077c139810f00da0c343898433074a078c4c7896913260674255853916b5078e182821f03c61a52204c5e912090e6e18d830900be0e6c1dbc2d10cba10ac2e4439b817617d40df83f10b91056e02280c306120a441ce833b042e1a4416888210176056c10887ad0bd2173c48389790bb6))))) (q (q (q (ReplayFast.packedGroup 6 0xc1406880f4851b0a34438428f86e20b22056c34f08ae0fd41f883bd01e6172422685c505060214350828f060a00ac07d801707e600a42f4831d10e2215c09d86fd0ce61a3c068885d015a2ce21a7c45707ea0fc41de80f30b9211342e28283010a1a841478305002e03ec1f9801f00522394443813b0dfa19cc34780d1117212cc05687270f3d0c7622b83f507e203cc2e4844d0b8a0a0c042821305d60bc400b801f0bd221c442a807b0276211c3808727032d0c16256882e851f0a3c16483bd06e21d2c03f42c988ae111430d82c8851f0ef422883bd083203cc1de83f507e21724175802b002e007c39388790e9503ce1d2839a804b115c00b8025003e113401483f1050609bc31640c7851a0a3c42d408b81162ab203fc42d02762292015c02b060a04ec22a8445002e007c001806500c212cc080850f0a16042436a874b10c221741e78015095614dc42b8af916aa0d3c1588853018e2da2015c457088a00ac00b807f01e607fc0fd861b063903ce259807f0006031e1218241060a04ec00b801f018e0f2407983a6818f115422283f507de00ac00b83990aa22f0c10080c706ce037c3a543c9802e007c39380a2874f196c3938ab287331154222854a80ff177c22b844507de01fc1d383e50732186a1d3c5d311a501fe182813b08ae115422283f507de0fcc226802907e21a842e485c505e20b9c1758213010a18cc2d68b9f032e0a6437e83cf0e7e12cc33982810d1e0f942a583a700fe03dc1e488bd095b17a4421430590e20c142ef88da860b12b44728457088a0fd41f78685060a1c3a256c5e910e1017e02f881086e70914673412b87d204aa1a4c3490c69084624c821080bb126402e413b8d8a0dca058c13b0161127e3e987d0890f119c3ef44858066230202bc4671951015602b8054870710c41c1445b88d61b220f6c23d03d90ede1c88c0686e70dcc1db83bd802e007c0328017003e0ef222cc16f151111461db8372885b10b41b9443394f22bd409c8a92885b1cc439c88ce863b0fd41f7831c86df0dbc5d84419802e007c0304417873a20aa144c68b05030a0414442c987ea0fbc015801707ca16bc16481fa88270b7c5de41bb8d3e1ad40dd43bd8a1e01821ddcc5f11250ede1db88cb0e52233a1dbc72f0e6a23921b9c36509660dca1a6c45506990e661fa83ef076e21a42ef85e911a60e6447043b787ea0fbc2e785d30b9a21b41cc8864874b173c2e9886c873723842f4886887331a14182437396460db61968a6b00062bcc0488ab6865b023455b428990ca17a446b427f811e294a0f2c31703aa0cb4144827f03ca08ac3c34365802e007c39341d98272119c01881d886c7127c03a852b0cd107d60f781f500590d86170878e81472c6c55780a30122000c5754359952e29f409d8b1a86a701dc2938484869b00a40948365025d0aae2c28544818f152c063855081430aac0508cae8663011c19842cb8c9a2bca13cc2cb04f2050c09f8a7e86830a0c264862c867f14a4657433b89aa0dca18fc50309810c6e45182eb0b920af2187c3f506a50c262e485cb0b2a1c1c24e863285ff0bfc5f483ba860b16d412185ae85a70bac38185c685a300e4218863a859f0f9c2318760859b023c030804d14a50b2e13c8a6f028a2aba152c67f004e041a143c03700d22e7418481fa84f32a9c13c8afa850718b4109863284f70ed438842798282050c53b427788ea100a137c2e50b920fd4016407f80ee04bc094845f074e0d9403f425d8066321a126c033038908862fd84770942320c0dd85230cc1084621585bf19a1082635186a10825081e4fa89f70e5a2782101c87900c107e6183820083c7118c2ab41d9812e14642638c1b0f7a1f0c5c98771175e150a0e2c5a1190d070e1cf8196836f14b409441af837a064a0d5c43910fa1e1a02ec05d0b86105a0cac05302b710ac13c41338bf613fa096c30f036503de2568af881bf1a2467740d981be0052055c0d9097202ac274826f01ed04ae03985f7090e1d8208fc5f1091e1d8207dc88b01ab28bc32480c881871c0437940b58a121d2a040c081145e10b404084b5145d020633d84b080db15f418f405f854a0aac2db4015821e0052022c05100c90056040806d002a0dac1b6835906de01141e7831b058e017c06180b50896116c3548cf50a9220b4141883081870b1c3898691065600a4222845519ea078c09680f503b220e44218845106620bc0ad80fb0a6e035205ac05f002a0c6c03681f9008a0f3c04080b50186142c03240c38d46144421980c0816b00541b7836d00da01141e7831b058e017c0f981f9005a024c2cd80ed055a030c20d850b086210cc2a7811f016a1aea08fc01506da0dbc18d82c700da030c215804507821eb41b58081079e0214665850b0a9e047c095828d15d62a940a08a748257153c1268aeb050e25ec2e78978823f153c08f824d11f20a1c575411f8a9e047c575828304b9047e0ca81b7049a212c0ca85370bae2592061c06d0636017c0fc806480bf0c2400a831b058e01b40fc8045078202041b6835906de0a9400d805f009a238c16786a1023e030a093c08d14b101160228309002a0c6c163806d06d60db41ac836f038606ac177839f07420e741de812b0036049c07a854f0a0215c40d78341038a2a94547813314e9071613b82830c5106be5328ab10116) (ReplayFast.packedGroup 6 0x1bbc1188615112e166c35d83f907d22ba45308ac315ae29f454b806f008e00cc0ea821b03b507b60e58af9077a2a5c35d840b15d22b0c31281ed14f9142e10d823d056212121f5c24707d5141630982b70ff902c620e80b081ff08cc07f441588ee149c17643a794b229840488182838710742048a4f14a200c405881c307a210521cdc02f03aa0c5c11b839b012e0e9a255c4ab1119140620e84bd03860f442c28af281fb00d407e44f18a4e2fe2276c23715ad022e0458ae8895b2a5c1dec07107d22b0c53e8ad714c200bc04b831703aa08dc1de445984a21efa1ccc4770a990df609e8a96869b040c01d82fd88160bf20d5c033043612840268bb715ae094411981c50356155a0f6c5a1006611dc64984fd09862be41ff8ba503d90cde0b6845885fb055438c83990959088623b82ed0a4a0d9c2d385ab04410af604e8147186d099e1b8834c83df145c02b855d121d079e17282fc83b7025c0f340898fe6128403a86310b5a022437d826e83830cdc61a41bf80ee027401640bf8c620af413540bd89b2228a02ac1db007601d402a85f5040206fc05e80bf06f9005e3f984a1190600ec03a8055038207bc1618017037e02f404f809b017e0df433982670b822f220e0c20109d20b940e044e984020b9410b407f80fe1322273ca7514f229cc2ba8a70867f0bb4182833e89c708cc56b44df94e208cc53944d985d6132415e44d58bfe1352094c0a102511346163815313c901ae26b806a8997090c01b83b70e4e0b8c61f44c18e2e198c38b84a105da05fc33386530a650cee19d8cae8973091c42744b38bf618b216bc24705ad12c612185fb076e19643318c83191613c4378835e86cf11dc1b344ad8fb6046426b86e50dd60b0c0d9851288cb29ac524871688bf118c2328b0888af004c4d84455826e146422d426f80fe09ba228ca5d02fe2c2a226c63f0ca22bc20c3c475030d11162398a5c885b000c534417382e6202a20cc6ff0dae188a20ac58514d51036082887685830b0447143f582aa017c5e543f382d207440ab824887e3026c13343ef8dde32621e4c5fb0a8e0bb21dec0470779030e1b880c2877b0e6c1d3c755087e33321d2c02f0e9d0e6e09c809700e2075418b87510efe22621ccc4d10f7104d60b38317026a2252000c00107f90df63ce85e686e312741b840bb803a013c05d81fa86ef14b45fe43718a56180c15142ef85e60bbc0c7857686d71bd408a43678bf630821b2c4cb0a950d8e30084d8869f1a6434d840c869b12746418b8f05450c762118c1c83ef10c466941839556060c3248ab2830712c40fb8183012a10840c2843108e6284c01c8475189a09dc5bf868f099a1694339831d065b091436f8c98863b29bc5508aa70572058c13c87ee83eb024c3a64017802e07d2182c01706c5039600b80e4841b005c10640d9802e03620dfc017037d0bb600b866085cf005c62142cf802e1472166c0170b390b2600b860681af005c06b42b7802e1ada159c01718910abe00b8ba28547005c22f402d802e00b20c1c1f70072060c10a42a1856224ca0fbc64903ed09fe00a8378841714345b141f783ee2acc105825d8c9a207c55b420b894a1794105827f1541082e5528aa908c6155c55141f79552082c559827f048618fc55a81f702d2193455b41f784fe09740018a53048629bc01b841d02c609e45578c1b0f7a1f241ba85b903ee037c0fd801d173a143c449427f806e284c2588aa5042a013413f8085094206f462f82cc84ff2a943228ab484bb09741218037142612c413f829504c604244498bd7003a19fa13fc00314a6090c50984b1156a190c19681090536146c449425d954a284c2588215009a191455a84a1010a06f41ca420b955209fc105841d08c62acc5538aa114de000c529804704ba1684077838f0f8a2ad43c582a102d219341b642a18462126c551427d846e2f1a12ecaa1154e29bc1588033083a118c13c8aaf098e306c3e18771016e001c2d0827d174d082e554841d08c60a8413f8ab3154e2a841058231154607542d08ba7055a08a626b8109134d082e0018a53008e01bc0198477141a284420e846307d20a8c55a8c0f0b360ff43e287bd0f161d5c3e48375121e2a8c11b81d504ba2e9c3a6820b055e0acc06d84bb052a094411382290ea50a8e0018a53008e118c1c742a1955209fc0018a5315422a9c20e80d115460a3e11b828d83aa0a2607787ab05031ef42e985b084ff2a8c5508aa7046e2aa4552846318fd085613f8aa4841f0adc24d41e597661f245f886d906e9047608e82ce838710742c341bb898e14fa09dc5170af21502005c00b0d6103fe01782b103c902b63b780ac81eb145c2bc805681e708dc24d40d188ca2aba063c52117f902e615082a30e9902ce271837c815b02e400080b280ff005c1078215005900ae029849908561052012c37701bd005e1de80fb002e009414481ba804b0ef407983f507e200942e24029959608dc56f401f998e287a00bc01700fe0ef43a54017896600a400b836b0056111422b861b0c41005e014801700520c1c01583db05da005420c4017802e007c03080ff002900a61de8281077a00ac22b8455088a0fd400b83f3003e113401483f1015a031c146813b06ca018407986a10b92171417882e705d60a0c38086fd010a21e433981c305920a3c2a8868f069a)) (q (ReplayFast.packedGroup 6 0x145c2bc810f003e00dc02b8a75028e02740ba810717ad015e263803100ad00fe01f800c809308d409e83550f7e1eba006c00d01ae01a4024840b0275012603484210092194455d40498ca200340348b4d159e0034250804d176e09440bf817301fe035c03485fb15ca29d45478501009208c41a5823e8093025c019846303aa01cc23e83e90b420c743d58ba70f8a1ef43e18219043a0ad43ab87c90e9a2fc4113834f009210fc2fc829f15da131405940ff801a035c034840b01fe04ee5748b07158604740d540ff80d20034250885102ca021c0b985b301ae2d3412484a1009a2edc128813b084205c407f8abf157a2a2c55c84630aca00c409c8317046a2b14488822b08ee10d41e440ff884203fc57a81e315a103fe210823d0562069c0ea80ff0866118c63641a795a6086c231848481ff08f40ea80ff1526118c5d0417194f229cc53884df08c61eda09dcae315762b3c5728421055229d206bc275001901a60068085010e12842fd826501f6320c1d983d3053100360ed800d0206035c33d8877081601a408ec625160d01a60348af881eb051c08e40698396040c01a80fb14662b0c56b8b070b4208dc0ea825700d1035e006810303b621dc33d800d020600d40ed80fb0842035c52e8a5b13fe295452b84630b4208dc0ea8069974e0ab4473884900d22f5c4d3885f0a120c4a06bc00d039617ec0ed800d0cf61084081803501f6035c267849d1906239c4248bd70032007442f8299053622dc128816513121d9c3e683750b7218b43828569054618442cc8673058a13744d340d788be040c01a80f5161628ec563838d0f7a1d8c06b864d11ce2f5c3ec870b166103d64738849009e05c407a864d165503d6424804f11ce04740a38199026217ec07a84431906217c45b411d9092006c0818035176a30da07ac8e71092013c0b8845f084217ec08e8c0f0c2a08c4362813b0fc61f241ba85d301e904764738849009e05c4028801b081617ec1da84c9023a0b543868325089e326408a829110f6066445b417189a61c2c0a38198823b0ed426c870d068103d62108205027603d43f187c90b9a0dd207ac4210c9a2c442838ae081af040c01a814710de0af418381c705ba0a62006c67b001902de0ea8237056200bc10740a788ea0ae434985a9122500360ed80a7001a29842108a55149e297452d82a914ad00360ed800d014f09141994013952e2c1c58d841f09790036023806f03b60fa400680b701ea108400989af157a29dc57a802f0b42118c18e87bd0e9a19340538b03174e0f64118829a802702dc07a81310226069c0a280d700262b1206bc04700de0fa406b80131611035e01785a108c60c743e2878b01ae03cc56c40d788c60c743e3852701ae0e1c049875903aa0472009c0d70026048e00d872681eb011c03783e915f229f40a28b1b15862b5c58380d7005e0ac411b81d50b42024c3ae81ea816f011c03783e903d202dc4d78abd14ee2bd40178463071a1ef43e1874d175e024c06b8afb0c9a2c0c1b484c7180a2bf206bc47700f502de0f484210226069c05b8abf01ae2b140a58527070e081206bc4630062131c60d87c3175e0aac566836901ea2b1a05bc1e90226069c21080fb016e08c411b8c8b023902de15880b7144e01dc3268b1107b2043c646870b02e2048c5cf8c8b0db61aac3a587490c26035a05bc02f0b42118c1fe8ba70f86001c0ea8771016e130c263866515b1069e210804700de0fa45388a7314f228045028033046e07542d08463034e0e3410c821d0f8a1ef43ab87c90e9a243c25d80db0132095418c41e995862be42768a7d03d22be4158802f008e01bc1f48ad7160e07542d08ba70936118412b878703ea01ea0f4c41f160d01ee0a584f0801b011c03783e9001a10cc0f48463083a01ec4d78abd14ee2a44017833880f701ec5368a8b05022a3203dc13914e20a3c539400d808e01bc1f481e9084201ec00689af157a2bd4548802f08c60ce604b8bff07190036210807b001a2a4c5458a8d0553118c140c5a1056208dc670400d884201ec006823105022afc0ec8ac502d20812140c04700de0fa41cd8ad303b22b640b4811d8c9a2b82006c09708420a0455f8ab90062076418b8ac5001a2b1c16785730b6612aa006c047091201bc1f4851f17221e8408e822500190a06210804700de0fa401782b107362b4c23185a1197e0a041c6407b94da29dc5388a7314f216840198237062e118c1fe87c50f7a1d5c5c987bf00f622520f4c4ad15f1076e33d81db0d7607a408182a902a60ef43268cad14d50aa60ed82a90ca22962154c1db0d7607a40818035083a118c04782a9157600cc18e87bd0f920dd42dc81cb0da20ce424e864d18e22bca19cc463157600cc18e87c3175e1ef45c985a115da19345798339028e11b415e43398a2e118c547830d02de1e8409d811b000e0cf419c8ba683d3076c20e846303d20fe4368850b011e07b653a8501151e05240f643f9883a118c1fc850b94aa29642ab8a5687f3055c1dec08f03db1934579810f195907a620e8463077a023c15481ed15762bac53a82b1028a1684019831d098e1f143de87c30f161f243b88375016e001c2e981e8877b295452c8a4f0a16296a0f6c08f0c9a2bcc124816883b719ec0ed840b0d762ba42048ac30c4a15d456b41db88e611dc2fd81ed0696) (ReplayFast.packedGroup 6 0x1e2c3268b19103e134c0988ac10b422bdc11b80f314f603d45cf8459152901a62648114803f2c4c52f808f15cd003623f8483168d001e00f800d010a1284003803700060b2402680c1037a1afa00fc00d094201340418165037a007c0348075000e030403f809908ee105416782ed0326145417082e901fa2ab45748a9715862b5c5838a7d0d5e086c1198cc1049902662058ae915862b5c0518b07023a15d203fc007001a128402681bd003e030423d808500cd01a600684a1009a06f4041801f000e102c0c180910c0a032403a80c1157601a45728463071a1ef45c9807f082a0b3c5478aed032606e417080fd14e901fe003840b0306007c048806915ca2aec231838d0f7a2e4c210800d009a12840418165014601fc01a84e70516039c5768401151d01fe003801f001a013406084a1037a1814064807b810a1afa034c007003e003404284a1009a06f430280c90182019a025c04d037a0b84020c0e117ad007e001800d800e102c0068041003e090c1c882950536098c12f8a33007f00dc01f4041801a001c01b840b0c0a03240c1808d074e27fc12182950536098c12f803f81760eea006c0070816012c00f804b14c2001c0258ac3001a04940ea85fb09fe03dc11b803f160e2ab403480a5008210dc21c8323018a2a5c0b38317199e046a034c007009600342fd84ff01ee2b0c0928237007e2c1c20f85a1155a00cc24481d508ee1e7c25682b10936149c1578ba70f0e1e2c58e843708721f3c0f287c502da1bd41ff85670986160c0c5404b800e102c0c1808d074e001c2058183011a00342fd84ff024a03dc52a823703aa108401f8a5d08c616845d382ad056208a43cf403f88e6003601f8a61001a102c003803f003e2b0c2fd8069160e095c20f80ef0f7a1d8c3e483750b72049403d8035155a012c22184470c6209444c4816502ce053454b404b800e028c5568b0700660fa420f825701de1ef4023806f03aa1d3404980fb048a17ec1b9861919322c8c37685b500fe06841878051009e026458e849d009620fa04cc76300de05b40da8223131101fe0ea841f04ae0a2203dc007001a00fc5618069160e00cc1f4841f04ae03bc3de804700de102c00f87c906ea16e409281d50e9a024c3e18baf0ec617ec3cf8097155a028c54b842f163a1274296863104a226240b2835c80d3102c003801f01f609142fd8475065a18645198c67009300e421884cd04ed00fe003840b030600fc04683a6807f0034003840b03060234326881f14d5004e3268a6a801b004c0068007007e02945618a61160e001c12b8af9155a0494020c41f01de1ef43e483750b7a243c244834f00de00cc02383e901722e4c3e28757046e075409a87ab0e9a087425d80db0132095418a816b0ca900fe57c879f160e107c0518c1b0f8a1e2c56185a101e6049200fc08b074d004e23a8405000e003457c80a3095a01dc003879f158600bc5308047091201bc556803908ea0fa420585fb024a12b40ea80b7055e1e1c58e87630f9e1d340b6857d0a2e024c03e856704a21bd40c3807f0229003600680070816060c04680f714aa117c2108a5d01de1f143c580130f3e165c01a847d01de1ef43e487c50f1616840198237190e174c208810900820182009c0b70b2d003623a8405000e102c0c180f70146050c210808d14aa1e7c0b180a7056210c44974007801a01a400382c914661c5a003c00d000e04ec662801f08ee17ec00984b90dde055c0ba401380d200340098a7d14c2001c09d8ae9038600dc57c803f152e04e404b8b91034e2c7201fc00d000e11dc01b812300f5004e006800707320d32003c00d0962331401f86bb003e01a45308409000e091c009809b14f9004e006806909622ba40e1840b007e047460d87bd0ec61f244c4837502ca16e4009864f1645004e006824700d200fc16b86e707a216041af80130966052437e8128800f00340348a6109622ba40e18409081600fc08e8cc50d76007c57c81c714fa2b5c0038b2301662a5c4558048800f0034258806915d2331400f8a61007e1aec205811d0812071c53e8ad7046a040c0e180b3152e22ac09e8007020e2c72003cb91000e18e2059c1030165071e0e181d9098e306c0188145152e1ef43b187c9131207bc58e84af05cd070e1298ad680d300342fd8605019201a40d5c4a102e3320c38b413b8bf613fc09d4069801a01a4123817108ee0fba0bac5a70b56148c2a84171801a01a41238605019200fc258801f02e2026e163815302061344152837901360bd41df81d082e31aec36881ed011e070c0a4810f195a193423240698ca20034034813b006e05c453a810305fa0b3c2b9810717961fec1ee417180d204ec0068171151e2b8c52c803f0d76118c23e80370272025c018817515da069e40b82ce82eb011c03783e90a3e1e845c8877f0f021d442208225159d05c6034813b0296149c1c382ca8277003407fc06b099501a6328800d007e181406484b100d21aec368842114b22b8c547830d03b229d40818acf062e03fc57682cb020f12742fd85ad0e0212cc109849504d503fe28c847d02de15e45dc877f0f021df43e6876901af1fb41ba89890ace16e4128836a80d3194403440b3828e02ca034c6bb0da21084571806915da0da41654069821e007c0348131028a29d4059c09d020e00dc0ba8bd680d3))) (q (q (ReplayFast.packedGroup 6 0x136401b80650796238c0308c5f020209fa032c013002a17ec1af8c830c2e034426c8065006e1d2c28786ab17ad019600985fb06be320c30b80d109b200dc032828711c5010600980150bf60d7c641861701a2326404386fd195e1364225803700820a6c1ea803f11c618c413782e5013e30d2020c013002a17ec1af8c83076e00dc30b80d11932021c37e8caf09b2112c2c08169079e0a5c12f80410142020c14b825f079e317c15f88e30db60b34277812101d5020e0418509063d020e62f86ab13150106194838504d2057200ac0150026043420a804d09420344003804100b228ac38b4041809a06f401b82e105e6010200ac015002602dc123810d01560f8400380d1016e2c64009810d0156020c04280b8815712842fd8170810b013425081bd010a004c1238037000e1a7418887f90e2e0e54281850f0a1209e40b18931128e23a44a8893f05ee02aa05bc0b7002600dc068800707860ee4086804d037a28ac35f40b7802a034400980070bf6169c05b8611003e1284176831b068102de0098037021a12840268085037a02dc34f86be816f043402684a1002616ac2d3801501a2001c04384c105da03dc0418111016e03041b083ed00b104461b68b76821b0054083c0d1014503de01b81b30c3e044461940bf899217ec22180be810f17ec2218340802b034400985fb030a090c4d6835f0c2e11dc64185ab09b20d0438688250cda00dc00183b7010e0a6c01f80150c6100fe009824304be00fa00ac5a705ca17240fd82f105be005427d83df0a26079c5fa4087862204b4043838101ed021e188812d010d03d6215849e81c307e41f0857307b9020e04180e101ea16245ae40fd8fc20f8a02dc49900ba082402d4083810611bc5af40f58b0615ec5ad40e18b1614342bf8b6080b7016c63982f481b700dc101409381262be2068c05302b6004a05cc0b913e61cdc4ef40b98e621cbc39489dc816f081c24589f30e362772048c0f5042a024409340b3850609ac319408b81162be204dc3ad075218ca049cb1b028a29f2045c37d1635021e04389ab0692273419a89d2810f0ebc19789aa810710ec105407f8b420262031c5fb0fe6229a025c14500ad00ce0a286cc802700cc0318013010e105403a82cf03360134250842b101a13d402c403380fe095c04380630096004c0268003094201d45618b1b15d200cc10d808b14fa00d40418a97026e1a942158b1d19a22b5c0ee8233038a00b43c3809318c5020e0258ac30026000c57484e3002601340258063010e01fc12b8ac31636022c53e80e103a600d40018ae90436020a045c5a102820dec26387c3175e314c3528b1c810f012c55680630026012c517809a81071eac20d87f880ff004c025806311862c1a031c04b000e2c4a025c04b0026018c03f86050192026c315407f800e012c560406380062aea02cc1af0105012e03186a5010e01fc00980630116118c30280c9084603bc04887bd1726066c02c804d000612845478aed037229d404181bd006a012c0c9408780fe004c031809100062314572407f80c6022c0098003010e01fc0598651154902ce02c86050192000c2508851187a02140bc810d0ca218140648aeb0c9a2bcc1e383f280ff14d403f84a110a205943288003151e16841a38b5114e9021e30280c9010e026c5548473155d026e02c8c3d021a15b2043c087118a2aa2043c04d094201e442888c308a20594549847f0af210ac180880d072e29e2031c0070026018c04d818280c7001c009806308c6000c5738ad50c4a155a031c04d010a021c30280c914562c145ca80628117004c20080b70116004c20a80b30066118c18e87c3175e02440018aeb08460fdc0018aed085e0c0427340b3811602cc00940b78116004c00184a10bf602cc05b809115c902ce003809b8122000c573408b802610540b984a10bf6060c05b8173155201fe0018423155e2a942ba8aa28027026c35280131586004c530807f01b6004c0598133011502ce03f809b0026036c05c80b315f20d4c2d08a97163a04940ea84a7046e1e0c3c5815101a1036e009809b16361a9406d40f58116298206dc013013602cc56180b901b6050406840db8b422c7428b857d013203461808a7c8167004c04d805301662c1a05bc07700a611d418180b7185902662338098817301fc0098aac816f0b6421382090a5d004e06880b7013602e41a9807f14a21a9452a8463084603bc3de8b9314a629940098169012229641228a5b094e295a068c0b7088a02e205bc09b0d4a02dc04d80b906a601fc0c8808d08c60fdc5448aa1156200cc2d0808f066e0c7455287c50f7a04cc3c5875717262a9c3268ab702d20d9c3728231076a2a8c19381d5062e25c40f58351112902de04680b68173026c352807f0136034405c8a5314c62994211828b01b502e606880b914b9034604680d081c300d40df40d181a201fc12e8214817302e404d40d180fe2a8404d807f016e034409280f70b42108c0ea8237174e0ac406dc3010f3d02de04d807f016d02e602980b2816f014c55480b388ea17ba051c007003d026e03f80071626297c046818281330dec3f481ba80ff15ac003801f000e2c4c2fd807f09fe19ec0038b0515822b5457b8463084616840ea8237174e0ac40358a7a80ff001c589867b000e117c5828ac115aa00cc18e87c50f7a) (ReplayFast.packedGroup 6 0xc0414027879a12dc0a981030302018400d82c08007000c2528027000e19ec324866a817f03b45e9406380c609f205ec0030105009e013800301731294041406384b603ca013c8c5004e19ec0c14027894a066c048819b0c7e018a008c1551796135c08281cb00761d6c06581c91002009c1cf8010816f148424e82ef018e1ed438084f909ee063c1d8839f0e8d02a637282610c361604054854b0b22135205ac317045e03e2055c245079e22a405583a3070102ce31f8a68815b18fc59440ab97c209c414940a3982a03c4373838481431b9c311409f815a1e52005c23b0015022636f861a810f1aac27240578af2145c20e8056810b231425140838c42020c003844c8107188457480070c822c8203fc41f1836300c66b407b8ed62622039c14f00e501d60818153195901ce442862701ba065a038c14100fd01a62358b1a808b01142644065807206b420384431692210202dc42b0dd203d41e583c100b501260248c67030d00a60148b0080c72ad4046842c80b311dc377824509fe16041b240558c9a001c31e8b20809b123c0ea85f704b208dc26d404184ae117c583403f82a6040c371402d80e60e92005c46b0015008603880208047135c3dd402187ce121a00fc2eb0611005e11c822c802b01bc08f4013891e182a006c00d16e612345a2401181ca0662003c00701a2007c0088605000e03440168015002e1cf401086e7002617ec25087f319060d0431682e5006e1c5c0fc83da802f00fc0208023002600442fd8605000e034401680150dce1b5c370804d006e085c27482e503fe005c62c8060808300fc302800701a200b400a80110dce004c2fd869d0e7600dc01184a10fe60a0c31682e50b92080402a80de807f17ec06880110c0a001c01680150c1a183c00985a70dae1b8437386e5004601d425087f305da01342608c830fae0fb46578af702be12fc16682da80470344003801f803e008600982430c0a001c068802d002a004437086e70bf6010439e83d50042304c31682e501a50086020800701a228ac0088605000e034401680150e7a17ec1a084530c1a004c01b83d5078a090c36b8caf007e238c08a826f05ca027c0e0401181a21814003802d002a004403d8075059e0194009805901120212008c605000e0344016801500f61bbc23b80590026018c16780110046008461380e080430b3c010849d0c0a001c068802d002a1b7400985fb0b4e320c19d4063800e034403d84770026018c613801e80c7181400380d1005a005403d86dd00b2087c377806900c6104c264826b0229018e302800701a200b400a807b00261bbc07f806280f70164302800701a200b400a801300f601d404480a10106021a050c0130c0a001c068802d002a016403d808900ca021625085fb082e320c38b808480cb1834032408984860e2203dc00701a201ec00f40838bf6169c2d5860d04cd01ee03d849d00b2181400380d1005a005400985fb0486105c6418037096200fc1b7863105ca07ea03dc00701a2007c02c8605000e03440168015002617ec12184b100c6304c0fe841706dd018e009803704860164302800701a200b400a8069192e0dbc0fd82e5022a28ac01f405980b2001c0688063059e068458c406380b2018c302800701a200b400a8013006e01ec03a8083093a085c27482e503fe091c282407b800e034403d801e81070c44399868307d607f43788613060901ee03180d10026090c18581fd05ca0c4410b405980c6181400380d1005a0054041807b00b22c640718c97075a0eac4034059894201d40098605000e0344016801506221ccc34181fd18960b841f58613056e1bc420a80588107181400380d1005a004c2fd81ab00f7010408340638bf6181400380d1005a005430680130b4e16ac03d826700ea018c00f407b81a21814003802d002a018c306801f00cb17ec25082ed017a0d02031c0d10c0a001c0168c39002900b60648a4c802b034400985fb002a1274016807b0e02105c1a08cb705ae019405987eb00c501ee016801501a2004c00385fb00f626b4041861d048e0f840bf801e8107004c03d89ad005a0054041804d02fe0cfc0c682e307c5020e009807b135a041a03dc02d002a004c03d80650106021e026817f031a02161f083eb07c5020e00980d100f60194051407b8896004c01b802d002a034404386110d3e1c1c03d8083010a01340bf80fc810700dc0f9830701b22f5a03dc01501a2021c383869f005a184401f829480cb090c30b402d802a004c016804d031a00dc24e85fb190601ea016c02d012201066478012805b001c0688013002a12742fd8c83076e007a00ac0130bf601041218247005a18542218015082e019402680ab01b5005600a802d01a2028405a801300820194055804d006e091c121874b0bf618542218c83089632dc28186a70d56018c37e808308ae037c1f880888143004c62a8064810717d462d402d802600dc020801501a217ec2d385ab03e2184403280750942013411082ed005a320c041834080d30bac1d0839d00d1020e35e83ed097e14ca032c00701a201040098243003d010600a80d1002617ec30b8c9906be320c26c8041006e020c03280a107b60c1c0fd801d01b5028622580870dfa32bc2d5871707ae021447181e1013e0b32042c379017d020e00980150c2e17ec1af8c8301a2)) (q (ReplayFast.packedGroup 6 0xc35284310096001c669804e800f12241f480070172025400f80b6801b000c00080810052005c224800d00d6001c3238094801b00341bb4017886200e403b82af08060dc41b1400b800211cc02b40038002067c00181f70001000e005802b09ea138424c8001108203541088053084a01741048017000e01e4027808f00a2025402b8141091a05b428b800300da1fb43f2845b18a601ac2618091032a019c03280d88017013c047801700ae050400380950006014400580750afa145c0b6804b07d2001c04a8001086200e43bb87a90fc61d943f68c531312159c26182510dea208c0228114802f11cc00040118902020a006c4f3010d002e03c848900190006000848101060004008805b0362001c01f89a5012a023400580430b46006c054802700ae1b3c00b8074804f00a407d810502aa046426b87db019a33b42fe834502f6155404380e300d5006e000840d00b5002e02d8001002200a40038095007601d41fa80570362023401480fb0d4a009c025800b01510046041803f07ce001c000805b00a2269404a848d0036023428f805f015201e4008808b0ee601d202fc05b0002054c003809509a6026a00fc5f300e9006e014805b0002051c082805f03a10006445803f00361274000824b000d0006000888b0175005e18b80168003006c030801f1116269404a808f00ae0234352859f0a32059c02586250912011c06287650f9601f41ba82510b722e2c03584550fc61f9c5c987c10002216200fc01b0922006c030809500f203ec00f809a80c303ec00d805b0646222c02d809d099e269404a802908f21a9408482b30096189403a80cf0182010a01ac3e708ce2efa00dc0b31116006c02d8051011e015c246816d0afa145c180804b0c4a03143b287cb01ad006e061805b09ae0f9c03c8073134a014404a808d091a147c084803500c2006c0ac80a901561dcc092405b8166016a043c701093a18cc14186db1782021a02dc05b111600fa063c32102c5016e445805a8187124c356405b80b6020a05bc06f0a32059c0be405b816e016c0378095009e012c4d2805700ea00c424485f301860144312859f07fa00843de808d0f92191c487806b09c20dda061c04b036a1ef43128c1a816f0254027805b016e11a4021804b0c4a030403a40b78062012c3128047091211a42cf83fd0f7a1f2420784e107ce01bc03a85f30eda14543b180b700a21274063856f00d6059406189890152094440740b788d2167c1fe87bd0f920dd42dc80470912103c1f3806f0eda1d8c2b085591312094408a82990c8e174c2e7806b0e7e265202dc05b085212d202dc195007e0f9404a804f08d20f9c02d842b17ba00ac27086a500a21234037807500ae023c2f9816d0c5d016e03a859f0856010c11c805b0152235412782b11351016e06a805b0137191c035400b8912002a00fc49d018e1ed4074818f0136007c22e8449016d031604a89a507ce1ea403a40c384761b2c37c400f852a003c14d40c184720a3205dc079012102e629a800301290226122808881672e64003400f801e02ea00ac46b002902c6233838e80e7149c039406982ca059c034409f827e0ac404f827c80d30be40464003800601a2045c0030115024e0018092815b000c1ac40ab80060312054c00315f102660018b20812b000c58f408f80062ab2046c003152d01d60018ad680d7000c591405780062c6a028c0031639013e0018a7c8097000c589404380062b0a01fc003160d00de0018ae88053000c519401994c2000e25280bd0006006425280070165000e047863f00f2129400c800715e20a9c31f84a50032001c001824319160d6a001c08d0005009623b80a88007000c2528019000e0252001c4a50032001c041800308c600dc13683d909a61f4c0988025015a18fc5658b2f15be168428b85790846075404c8a85060201d458b8029051100de00c84a50106000c2318079000e1a94312863f1596290c56f8b170c9a075459b828908321c2c0148177019621d437380aa8007129400c8007000618fc58740258006129404180190c0a032400382bb07b21c2c13d88b2803b16840314019894a034c00c8649094a13ac2c940198172010c0128241006e036c32480c9147e2acc3fb83cd007e2a0c0188195087a2c543938b270162006c00c801d009e2a6c1428cdd0419009632480b9008600dc0648a3f156606540878bdd162a1c9c00d8051009e217c012804b1506015c31f88e71665015e01b82f502160b0c28480c0809719245938aff01b602940a2805701a22cb2012c649019228fc2528037032a1c9c42f8b1501b6108c08784eb14ce2bfc231806b03a2073c5418add0262052c0b280311536025c18b81170efe1f043e683fd07f6243c2cd84c309c2312c45780250a25010e05c804301b61924559843d164e108c3268b350e16134c03a816502922a0c2b28a9a8087192457f80b9094a036c275846300062acc5338ac9021e120c1f28471084603bc02187bd0f9e18fc3268b33166a0f6438580dd02ca2c9c23c80c3165a15e428b88eb13b6012c2b3839305fd03763248ac901b6108c23180ef0f8a1e2c2388aff03962a0c0798adc81b719240018b0c81b32f04169874881a709cc041401f84c6007c34340d1821e03ec001870910be22dc0b081d0819703ec01a802681830c4c5eb4003894a) (q (ReplayFast.packedGroup 5 0x17dc12c8bf71312001c3b280a90016013c04b802c801b000c02b84fd0012012c02380010132123c001805708ee02a403a81d50bee096413e82370f2e2fdc3d9806902da013c028819d034606a415883570da6027a004c009015201d400080990006015c2398301007e007402740098006015c01480d500b10016002888b012a020c06a800300ae090c012801e800b222c0214003911614d4007800300a2001408980110096003402780ad012e00245c8400d8a6a003405c82fb0081003600280110096000c028816f0a2e0034007401180ea0044180804e8023003c2fb800300a200140b7848f00de039c3c2803500210016001802901aa000429a8079011a004c04a8005008202141c14005800a023c0018051001e15f40b6851700360c040ca88c5009e010c038803e8027004c00180510a2e003c00a8005011e000c028800f0be201bc23581a50fc6195c054808d0f36008401f842f009e04241c580750c96010a010c005011e000c028800f08d605b428b803908620dfc00dc00d0095004e1f383e9007e2314025401180a610ac0eb803e800b00140218011001e004c04182431915004600786370129002612c8074800b023403a800300a2145c007800103aa00240548149002200141188233047200dc04a83cd01460284009c63d00d500162fb8259091e136c00281490026059404183cd0399004629a867b0081002600785f700060144247853500de0cac13e879b006a00fc01e804f0126018c2cd8009030e02e2004c2b1005e003c13e8797175e1e543b781df000e075400180510a2e01340198005001201ac00980af02ca02fc041400f80020262001c011000214d403c808f01aa0264014800f014a050400d803f0d4a10c401c804b0122008404a8475183e09dc02481871812332c2dd80890005008600886a500960fa400d803f011e003c05280010132123c01480d50a6a11ac2f880b7011a14b4010400382c6000a010c02108620b44254812f018e06da010c18905a1006e00d87cb0002026435283310095006e0078031098e119c3c6829d07f5003e008804f0036025417d803f0052000404c807901221a94084804b008e02c402188930486003a006c00d00e9007e03580010c7a026200dc001002f18dc04c40118902005c0008099002202340d8804f092e01fc02540118902005c00886a50c4a01d428c811300020264247846707ce14d403782590bee00843b0804f0f36041443b80a9011602d200bc67b090200fa006c25900f604aa005c6ef0045001e11b80428007013c0548043014e0a82000c0010cf6000c0008343017600040018343011e0034046800b0002) (ReplayFast.packedGroup 2 0x111602f400c80030002222c00b40039116001404a80830012001c04780290002026406a800300ae1b9415d805900ea1f6c2cd80a900c6013a004c05500d5001e03a800d011a059c004804b008e0fa40008099091e000c02b81df03aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19671 : (runProg 6 (evenMask 217) (s19671,get4 s19671 0) p19671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h52 h56 h68 h70 h84 h85 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19671 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z933 u84 84),(R (R Z6033 u6 6) u70 70),(R Z933 u84 84),(R Z933 u84 84)⟩,Z1737,(R u101 Z2738 101)⟩,⟨⟨(R Z347 u72 72),(R Z4444 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1212,(R (R Z6912 u6 6) u70 70),Z1212,Z1212⟩,(R u37 Z1961 37),(R u57 Z2956 57)⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R Z5079 u84 84),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u27 Z1401 27),(R (R Z6990 u6 6) u70 70),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u108 Z2253 108),Z3245⟩,⟨⟨Z760,(R (R Z5333 u84 84) u112 112),Z760,Z760⟩,⟨Z1548,Z7811,Z1548,Z1548⟩,Z2444,Z3446⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4054,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R (R Z6058 u6 6) u70 70),Z1044,Z1044⟩,(R u52 Z1824 52),Z2806⟩,⟨⟨(R u65 Z450 65),Z4542,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6932 u6 6) u70 70),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u101 Z2000 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z647,(R Z5108 u112 112),Z647,Z647⟩,⟨Z1476,(R (R Z7014 u6 6) u70 70),Z1476,Z1476⟩,(R u101 Z2304 101),Z3271⟩,⟨⟨Z781,Z5428,Z781,Z781⟩,(R u91 Z1586 91),(R u52 Z2557 52),Z3564⟩⟩,⟨⟨⟨Z88,Z4178,Z88,Z88⟩,⟨Z1132,(R (R Z6094 u6 6) u70 70),Z1132,Z1132⟩,(R u37 Z1888 37),(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z497,Z4626,Z497,Z497⟩,⟨Z1345,(R (R Z6950 u6 6) u70 70),Z1345,Z1345⟩,Z2112,(R u121 Z3149 121)⟩,⟨⟨Z684,Z5148,Z684,Z684⟩,⟨Z1511,Z7074,Z1511,Z1511⟩,Z2353,Z3303⟩,⟨⟨Z806,Z5496,Z806,Z806⟩,Z1636,Z2633,Z3635⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),(R (R Z4288 u84 84) u112 112),(R (R (R u68 Z188 68) u72 72) u84 84),(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨Z1182,(R (R Z6893 u6 6) u70 70),Z1182,Z1182⟩,Z1905,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z544 91),Z4700,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2170,Z3195⟩,⟨⟨(R Z722 u70 70),Z5184,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1531,Z7474,Z1531,Z1531⟩,Z2395,Z3341⟩,⟨⟨Z894,(R Z5737 u112 112),Z894,Z894⟩,Z1656,(R u52 Z2661 52),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z941 27),(R (R Z6038 u6 6) u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,Z1763,Z2771⟩,⟨⟨Z352,Z4462,Z352,Z352⟩,⟨(R u8 Z1218 8),(R (R Z6917 u6 6) u70 70),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u37 Z1971 37),(R u121 Z2976 121)⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R Z5085 u84 84),(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u91 Z1423 91),(R (R Z6995 u6 6) u70 70),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u108 Z2263 108),Z3258⟩,⟨⟨Z766,(R Z5376 u84 84),Z766,Z766⟩,Z1552,Z2451,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4110,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1065,(R (R Z6066 u6 6) u70 70),Z1065,Z1065⟩,(R u68 Z1851 68),Z2850⟩,⟨⟨Z471,Z4566,Z471,Z471⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6936 u6 6) u70 70),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u8 Z2029 8),(R u108 Z3094 108)⟩,⟨⟨Z666,Z5114,Z666,Z666⟩,⟨(R Z1499 u85 85),(R (R Z7025 u6 6) u70 70),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u101 Z2313 101),(R u56 Z3275 56)⟩,⟨⟨(R u8 Z785 8),Z5437,(R u8 Z785 8),(R u8 Z785 8)⟩,(R u91 Z1596 91),Z2584,Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4210,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1142 u70 70) u85 85),(R (R Z6100 u6 6) u70 70),(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,(R u101 Z1892 101),(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨Z506,(R Z4662 u112 112),Z506,Z506⟩,⟨Z1351,(R (R Z6956 u6 6) u70 70),Z1351,Z1351⟩,(R Z2140 u44 44),Z3172⟩,⟨⟨Z700,Z5159,Z700,Z700⟩,⟨Z1515,Z7177,Z1515,Z1515⟩,Z2374,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨(R (R Z825 u72 72) u112 112),Z5592,(R (R Z825 u72 72) u112 112),(R (R Z825 u72 72) u112 112)⟩,Z1643,(R Z2644 u116 116),Z3642⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u84 84),(R Z4296 u84 84),(R (R (R u68 Z192 68) u72 72) u84 84),(R (R (R u68 Z192 68) u72 72) u84 84)⟩,⟨Z1194,(R (R Z6899 u6 6) u70 70),Z1194,Z1194⟩,(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨⟨(R u91 Z557 91),(R Z4914 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),(R (R Z6974 u6 6) u70 70),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2194 u44 44),Z3200⟩,⟨⟨Z728,(R Z5202 u84 84),Z728,Z728⟩,⟨Z1536,Z7540,Z1536,Z1536⟩,Z2424,Z3386⟩,⟨⟨Z907,Z5805,Z907,Z907⟩,(R u37 (R u1 Z1672 1) 37),(R u56 (R u52 Z2665 52) 56),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),(R (R Z6043 u6 6) u70 70),(R u91 Z979 91),(R u91 Z979 91)⟩,Z1788,Z2798⟩,⟨⟨(R u8 Z373 8),Z4490,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1229,(R (R Z6921 u6 6) u70 70),Z1229,Z1229⟩,(R u101 Z1986 101),(R u121 Z2981 121)⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z5090,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z1430 91),(R (R Z7000 u6 6) u70 70),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R u108 Z2270 108) u112 112),Z3263⟩,⟨⟨Z772,(R Z5388 u84 84),Z772,Z772⟩,(R u27 Z1559 27),(R u121 Z2519 121),Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4130,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z6071 u6 6) u70 70),Z1095,Z1095⟩,(R u108 (R u68 Z1859 68) 108),(R Z2855 u120 120)⟩,⟨⟨Z481,(R Z4594 u112 112),Z481,Z481⟩,⟨Z1324,(R (R Z6941 u6 6) u70 70),Z1324,Z1324⟩,(R (R Z2060 u72 72) u120 120),(R u57 Z3112 57)⟩,⟨⟨Z671,(R Z5120 u112 112),Z671,Z671⟩,⟨Z1503,(R (R Z7030 u6 6) u70 70),Z1503,Z1503⟩,(R u101 Z2322 101),(R u56 Z3279 56)⟩,⟨⟨Z789,Z5462,Z789,Z789⟩,Z1621,(R Z2589 u116 116),Z3601⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4242,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1148,(R (R Z6885 u6 6) u70 70),Z1148,Z1148⟩,(R u101 Z1896 101),(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨Z510,(R Z4670 u112 112),Z510,Z510⟩,⟨Z1356,(R (R (R Z6960 u6 6) u70 70) u85 85),Z1356,Z1356⟩,Z2150,Z3180⟩,⟨⟨Z707,(R Z5165 u112 112),Z707,Z707⟩,⟨Z1519,Z7209,Z1519,Z1519⟩,(R Z2379 u112 112),Z3321⟩,⟨⟨(R (R Z829 u72 72) u112 112),Z5642,(R (R Z829 u72 72) u112 112),(R (R Z829 u72 72) u112 112)⟩,Z1648,(R u56 (R u52 Z2653 52) 56),Z3663⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4308 u84 84),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1200 u85 85),(R (R Z6903 u6 6) u70 70),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨(R Z586 u4 4),Z5065,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1390 91),(R (R Z6980 u6 6) u70 70),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u108 Z2201 108),Z3207⟩,⟨⟨Z751,Z5256,Z751,Z751⟩,⟨Z1540,Z7770,Z1540,Z1540⟩,(R Z2431 u112 112),Z3417⟩,⟨⟨Z916,(R Z5841 u112 112),Z916,Z916⟩,(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 Z993 52),(R (R (R Z6050 u6 6) u70 70) u85 85),(R u52 Z993 52),(R u52 Z993 52)⟩,Z1817,(R Z2802 u120 120)⟩,⟨⟨Z429,Z4522,Z429,Z429⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z6926 u6 6) u70 70),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,(R u101 Z1996 101),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z640,Z5096,Z640,Z640⟩,⟨Z1456,(R (R Z7008 u6 6) u70 70),Z1456,Z1456⟩,(R u37 Z2285 37),Z3267⟩,⟨⟨Z776,(R Z5403 u84 84),Z776,Z776⟩,(R u27 Z1571 27),Z2537,Z3524⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4156,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1102,(R (R Z6082 u6 6) u70 70),Z1102,Z1102⟩,(R u37 Z1876 37),(R u56 Z2861 56)⟩,⟨⟨Z485,Z4612,Z485,Z485⟩,⟨Z1329,(R (R (R Z6946 u6 6) u70 70) u85 85),Z1329,Z1329⟩,(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨⟨Z677,(R Z5131 u112 112),Z677,Z677⟩,⟨Z1507,Z7041,Z1507,Z1507⟩,Z2342,(R u56 Z3284 56)⟩,⟨⟨Z793,Z5487,Z793,Z793⟩,Z1630,Z2594,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4270 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1164,(R (R Z6889 u6 6) u70 70),Z1164,Z1164⟩,(R u101 Z1901 101),(R u121 Z2930 121)⟩,⟨⟨(R u27 Z522 27),Z4686,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),(R (R (R Z6965 u6 6) u70 70) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u108 Z2157 108),Z3187⟩,⟨⟨Z716,(R Z5175 u112 112),Z716,Z716⟩,⟨Z1527,Z7439,Z1527,Z1527⟩,Z2383,Z3327⟩,⟨⟨(R u65 Z859 65),Z5701,(R u65 Z859 65),(R u65 Z859 65)⟩,Z1652,(R u52 Z2657 52),Z3670⟩⟩,⟨⟨⟨Z300,Z4386,Z300,Z300⟩,⟨Z1206,(R (R Z6907 u6 6) u70 70),Z1206,Z1206⟩,(R Z1957 u70 70),(R u57 Z2949 57)⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z5073 u84 84),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1396 27),(R (R Z6984 u6 6) u70 70),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2214,Z3233⟩,⟨⟨Z755,(R Z5322 u84 84),Z755,Z755⟩,⟨Z1544,Z7789,Z1544,Z1544⟩,Z2437,Z3434⟩,⟨⟨Z929,Z5854,Z929,Z929⟩,Z1726,(R u37 Z2719 37),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z934,(R (R Z6034 u6 6) u70 70),Z934,Z934⟩,Z1760,(R u101 Z2740 101)⟩,⟨⟨(R Z348 u72 72),Z4446,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u8 Z1213 8),(R (R Z6914 u6 6) u70 70),(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u37 Z1962 37),(R u121 Z2973 121)⟩,⟨⟨(R u68 Z602 68),(R (R Z5081 u84 84) u112 112),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u27 Z1402 27),(R (R Z6991 u6 6) u70 70),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u108 Z2257 108),Z3246⟩,⟨⟨Z761,(R Z5334 u84 84),Z761,Z761⟩,⟨Z1549,Z7836,Z1549,Z1549⟩,Z2445,Z3447⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4078,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R (R Z6060 u6 6) u70 70),Z1046,Z1046⟩,(R u52 Z1830 52),(R u56 Z2813 56)⟩,⟨⟨Z455,Z4546,Z455,Z455⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z6933 u6 6) u70 70) u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2009,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z648,Z5110,Z648,Z648⟩,⟨(R Z1494 u85 85),(R (R Z7015 u6 6) u70 70),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u101 Z2307 101),(R u56 Z3272 56)⟩,⟨⟨(R u8 Z782 8),Z5429,(R u8 Z782 8),(R u8 Z782 8)⟩,(R u91 Z1590 91),Z2560,Z3566⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4180,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1134,(R (R Z6096 u6 6) u70 70),Z1134,Z1134⟩,(R u101 Z1889 101),(R u56 Z2867 56)⟩,⟨⟨Z499,Z4638,Z499,Z499⟩,⟨Z1347,(R (R Z6951 u6 6) u70 70),Z1347,Z1347⟩,Z2117,Z3155⟩,⟨⟨Z687,Z5152,Z687,Z687⟩,⟨Z1512,Z7123,Z1512,Z1512⟩,Z2354,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z809,Z5500,Z809,Z809⟩,Z1640,Z2639,Z3637⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R Z4290 u84 84),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1183,(R (R Z6895 u6 6) u70 70),Z1183,Z1183⟩,(R u37 Z1906 37),(R u121 Z2935 121)⟩,⟨⟨(R u91 Z546 91),Z4722,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1382 91),(R (R Z6971 u6 6) u70 70),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2181,Z3196⟩,⟨⟨(R Z723 u70 70),Z5185,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1533,Z7478,Z1533,Z1533⟩,Z2401,Z3382⟩,⟨⟨Z898,Z5751,Z898,Z898⟩,Z1657,(R u52 Z2662 52),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z945 27),(R (R Z6040 u6 6) u70 70),(R u27 Z945 27),(R u27 Z945 27)⟩,Z1765,Z2778⟩,⟨⟨(R u8 Z361 8),Z4478,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u56 Z1219 56),(R (R Z6918 u6 6) u70 70),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u37 Z1972 37),(R u121 Z2977 121)⟩,⟨⟨(R u108 Z607 108),(R Z5086 u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1424 91),(R (R Z6996 u6 6) u70 70),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u108 Z2264 108),Z3259⟩,⟨⟨Z768,(R Z5379 u84 84),Z768,Z768⟩,Z1553,Z2455,Z3495⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4114,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1066,(R (R Z6068 u6 6) u70 70),Z1066,Z1066⟩,(R u108 (R u68 Z1853 68) 108),Z2852⟩,⟨⟨Z475,Z4578,Z475,Z475⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6937 u6 6) u70 70),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u56 (R u8 Z2031 8) 56),(R u108 Z3097 108)⟩,⟨⟨Z668,Z5115,Z668,Z668⟩,⟨Z1500,(R (R Z7026 u6 6) u70 70),Z1500,Z1500⟩,(R u101 Z2316 101),Z3276⟩,⟨⟨(R u8 Z786 8),Z5441,(R u8 Z786 8),(R u8 Z786 8)⟩,(R u91 Z1597 91),Z2585,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4218,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1144 u70 70) u85 85),Z6191,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,(R u101 Z1893 101),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z507,(R Z4664 u112 112),Z507,Z507⟩,⟨Z1353,(R (R Z6957 u6 6) u70 70),Z1353,Z1353⟩,(R u108 Z2144 108),Z3173⟩,⟨⟨Z701,Z5160,Z701,Z701⟩,⟨Z1516,Z7182,Z1516,Z1516⟩,(R Z2376 u112 112),(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R Z826 u112 112),Z5596,(R Z826 u112 112),(R Z826 u112 112)⟩,Z1645,(R Z2645 u116 116),Z3644⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u84 84),(R Z4302 u84 84),(R (R (R u68 Z193 68) u72 72) u84 84),(R (R (R u68 Z193 68) u72 72) u84 84)⟩,⟨(R Z1195 u85 85),(R (R Z6900 u6 6) u70 70),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨Z560,(R Z5036 u112 112),Z560,Z560⟩,⟨(R u91 Z1387 91),(R (R Z6976 u6 6) u70 70),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2197 108),Z3201⟩,⟨⟨Z732,Z5214,Z732,Z732⟩,⟨Z1537,(R Z7597 u85 85),Z1537,Z1537⟩,Z2427,Z3390⟩,⟨⟨Z908,Z5814,Z908,Z908⟩,(R u37 (R u1 Z1677 1) 37),(R u56 (R u52 Z2666 52) 56),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R (R Z6044 u6 6) u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,Z1812,Z2799⟩,⟨⟨Z406,Z4502,Z406,Z406⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z6922 u6 6) u70 70),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u101 Z1987 101),(R u121 Z2982 121)⟩,⟨⟨Z618,Z5091,Z618,Z618⟩,⟨(R Z1446 u84 84),(R (R Z7001 u6 6) u70 70),(R Z1446 u84 84),(R Z1446 u84 84)⟩,(R (R u108 Z2272 108) u112 112),Z3264⟩,⟨⟨Z773,(R (R Z5397 u84 84) u112 112),Z773,Z773⟩,(R u27 Z1560 27),(R u121 Z2523 121),Z3519⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4144,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R (R Z6072 u6 6) u70 70),Z1096,Z1096⟩,(R u108 (R u68 Z1862 68) 108),(R Z2856 u120 120)⟩,⟨⟨Z482,Z4598,Z482,Z482⟩,⟨Z1325,(R (R Z6943 u6 6) u70 70),Z1325,Z1325⟩,(R (R (R Z2061 u72 72) u112 112) u120 120),(R u57 Z3118 57)⟩,⟨⟨Z672,Z5122,Z672,Z672⟩,⟨Z1504,(R (R Z7034 u6 6) u70 70),Z1504,Z1504⟩,Z2325,Z3280⟩,⟨⟨Z790,(R Z5474 u112 112),Z790,Z790⟩,Z1627,(R Z2590 u116 116),Z3602⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4256 u84 84),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1151,(R (R Z6886 u6 6) u70 70),Z1151,Z1151⟩,(R u101 Z1897 101),(R u56 Z2879 56)⟩,⟨⟨Z511,Z4676,Z511,Z511⟩,⟨Z1357,(R (R (R Z6961 u6 6) u70 70) u85 85),Z1357,Z1357⟩,(R u108 Z2154 108),Z3181⟩,⟨⟨Z709,Z5171,Z709,Z709⟩,⟨Z1521,(R Z7216 u85 85),Z1521,Z1521⟩,Z2380,Z3323⟩,⟨⟨Z830,Z5661,Z830,Z830⟩,Z1649,(R u56 (R u52 Z2654 52) 56),Z3665⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4332,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1201,(R (R (R Z6904 u6 6) u70 70) u85 85),Z1201,Z1201⟩,(R u101 Z1936 101),(R u121 Z2945 121)⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z5066 u112 112),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1392 91),(R (R Z6981 u6 6) u70 70),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u108 Z2203 108),Z3209⟩,⟨⟨Z752,(R Z5292 u112 112),Z752,Z752⟩,⟨Z1541,Z7771,Z1541,Z1541⟩,(R Z2432 u112 112),Z3425⟩,⟨⟨Z918,(R Z5850 u112 112),Z918,Z918⟩,(R u101 (R u65 Z1703 65) 101),(R u37 Z2710 37),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z1002 52),(R (R (R Z6052 u6 6) u70 70) u85 85),(R u52 Z1002 52),(R u52 Z1002 52)⟩,Z1818,(R Z2803 u120 120)⟩,⟨⟨(R u65 Z434 65),(R Z4526 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z6929 u6 6) u70 70),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,(R u101 Z1997 101),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z642,Z5099,Z642,Z642⟩,⟨Z1461,(R (R Z7010 u6 6) u70 70),Z1461,Z1461⟩,(R u37 Z2287 37),Z3268⟩,⟨⟨Z777,(R Z5405 u84 84),Z777,Z777⟩,(R u91 Z1580 91),Z2541,Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4162 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1104,(R (R Z6084 u6 6) u70 70),Z1104,Z1104⟩,(R u37 Z1882 37),(R u56 Z2862 56)⟩,⟨⟨Z488,Z4614,Z488,Z488⟩,⟨Z1330,(R (R Z6947 u6 6) u70 70),Z1330,Z1330⟩,(R u57 Z2080 57),(R u121 Z3138 121)⟩,⟨⟨Z678,Z5135,Z678,Z678⟩,⟨Z1508,Z7053,Z1508,Z1508⟩,Z2345,Z3291⟩,⟨⟨Z796,(R Z5488 u112 112),Z796,Z796⟩,Z1631,(R u52 Z2600 52),Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4272 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1170,(R (R Z6890 u6 6) u70 70),Z1170,Z1170⟩,(R u101 Z1902 101),(R u121 Z2931 121)⟩,⟨⟨(R u27 Z528 27),Z4688,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1378 91),(R (R (R Z6966 u6 6) u70 70) u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u108 Z2158 108),Z3188⟩,⟨⟨(R Z718 u70 70),(R Z5177 u112 112),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1528,Z7462,Z1528,Z1528⟩,Z2388,Z3331⟩,⟨⟨(R u65 Z866 65),(R Z5732 u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,Z1653,(R u56 (R u52 Z2658 52) 56),Z3703⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4398,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1207 8),(R (R Z6908 u6 6) u70 70),(R u8 Z1207 8),(R u8 Z1207 8)⟩,Z1958,(R u57 Z2950 57)⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z5074 u84 84),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1398 27),(R (R Z6986 u6 6) u70 70),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2222,Z3234⟩,⟨⟨Z757,(R Z5324 u84 84),Z757,Z757⟩,⟨Z1545,Z7803,Z1545,Z1545⟩,Z2438,Z3441⟩,⟨⟨(R Z930 u84 84),Z5860,(R Z930 u84 84),(R Z930 u84 84)⟩,Z1734,(R u101 Z2729 101),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z935 u84 84),(R (R Z6035 u6 6) u70 70),(R Z935 u84 84),(R Z935 u84 84)⟩,Z1761,Z2753⟩,⟨⟨(R Z349 u72 72),Z4458,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u56 Z1216 56),(R (R Z6915 u6 6) u70 70),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u37 Z1969 37),(R u121 Z2974 121)⟩,⟨⟨(R u108 Z604 108),(R Z5082 u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1403 27),(R (R Z6992 u6 6) u70 70),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u108 Z2258 108),Z3251⟩,⟨⟨Z764,(R Z5358 u84 84),Z764,Z764⟩,Z1550,Z2449,Z3449⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4094 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1055,(R (R Z6062 u6 6) u70 70),Z1055,Z1055⟩,(R u108 Z1846 108),(R u56 Z2815 56)⟩,⟨⟨Z459,Z4548,Z459,Z459⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6934 u6 6) u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2011,(R Z3075 u44 44)⟩,⟨⟨Z656,Z5112,Z656,Z656⟩,⟨(R Z1495 u85 85),(R (R Z7022 u6 6) u70 70),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u101 Z2310 101),(R u56 Z3273 56)⟩,⟨⟨Z783,Z5431,Z783,Z783⟩,(R u91 Z1591 91),Z2573,Z3569⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4184,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,(R (R Z6098 u6 6) u70 70),Z1136,Z1136⟩,(R u101 Z1890 101),(R u56 Z2869 56)⟩,⟨⟨Z501,Z4642,Z501,Z501⟩,⟨Z1349,(R (R Z6953 u6 6) u70 70),Z1349,Z1349⟩,Z2126,Z3158⟩,⟨⟨Z690,Z5154,Z690,Z690⟩,⟨Z1513,Z7137,Z1513,Z1513⟩,Z2355,(R Z3313 u112 112)⟩,⟨⟨Z815,Z5574,Z815,Z815⟩,Z1641,(R Z2641 u116 116),Z3639⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),(R Z4292 u84 84),(R (R (R u68 Z190 68) u72 72) u84 84),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨Z1184,(R (R Z6896 u6 6) u70 70),Z1184,Z1184⟩,(R u37 Z1907 37),(R u121 Z2936 121)⟩,⟨⟨(R u91 Z550 91),Z4724,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),(R (R Z6972 u6 6) u70 70),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2188,Z3198⟩,⟨⟨Z724,Z5190,Z724,Z724⟩,⟨Z1534,Z7482,Z1534,Z1534⟩,Z2404,Z3384⟩,⟨⟨Z904,Z5776,Z904,Z904⟩,Z1658,(R u52 Z2663 52),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z973 91),(R (R Z6041 u6 6) u70 70),(R u91 Z973 91),(R u91 Z973 91)⟩,Z1786,Z2796⟩,⟨⟨(R u8 Z362 8),(R Z4486 u112 112),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R (R (R Z6919 u6 6) u70 70) u85 85),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,(R u37 Z1973 37),(R u121 Z2979 121)⟩,⟨⟨(R u68 Z608 68),Z5088,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1426 91),(R (R Z6998 u6 6) u70 70),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u108 Z2265 108),Z3260⟩,⟨⟨Z770,(R (R Z5383 u84 84) u112 112),Z770,Z770⟩,(R u27 Z1554 27),Z2511,Z3508⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4126 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,(R (R Z6069 u6 6) u70 70),Z1067,Z1067⟩,(R u108 Z1855 108),(R Z2853 u120 120)⟩,⟨⟨Z478,Z4582,Z478,Z478⟩,⟨Z1307,(R (R Z6938 u6 6) u70 70),Z1307,Z1307⟩,(R (R Z2058 u112 112) u120 120),(R Z3100 u116 116)⟩,⟨⟨Z669,Z5116,Z669,Z669⟩,⟨Z1501,(R (R Z7028 u6 6) u70 70),Z1501,Z1501⟩,(R u101 Z2317 101),Z3277⟩,⟨⟨Z787,Z5443,Z787,Z787⟩,(R u91 Z1598 91),Z2586,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4226 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1145 u70 70) u85 85),Z6570,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u101 Z1894 101),(R u56 (R u52 Z2876 52) 56)⟩,⟨⟨Z508,(R Z4666 u112 112),Z508,Z508⟩,⟨Z1354,(R (R Z6958 u6 6) u70 70),Z1354,Z1354⟩,(R u108 Z2145 108),Z3174⟩,⟨⟨Z703,Z5162,Z703,Z703⟩,⟨Z1517,Z7188,Z1517,Z1517⟩,(R Z2377 u112 112),Z3317⟩,⟨⟨(R (R Z827 u72 72) u112 112),Z5606,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,Z1646,(R u56 (R u52 Z2648 52) 56),Z3645⟩⟩,⟨⟨⟨Z194,(R Z4304 u84 84),Z194,Z194⟩,⟨(R Z1197 u85 85),(R (R Z6901 u6 6) u70 70),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨⟨Z565,Z5059,Z565,Z565⟩,⟨(R u91 Z1388 91),(R (R Z6977 u6 6) u70 70),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 Z2198 108),Z3202⟩,⟨⟨Z733,(R Z5215 u112 112),Z733,Z733⟩,⟨Z1538,Z7635,Z1538,Z1538⟩,(R Z2429 u112 112),Z3403⟩,⟨⟨Z909,Z5825,Z909,Z909⟩,(R u37 (R u1 Z1678 1) 37),(R u52 Z2667 52),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),(R (R Z6046 u6 6) u70 70),(R u91 Z982 91),(R u91 Z982 91)⟩,Z1813,(R Z2800 u120 120)⟩,⟨⟨(R u1 Z408 1),Z4514,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R Z6923 u6 6) u70 70),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,(R u101 Z1988 101),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z621,Z5093,Z621,Z621⟩,⟨Z1449,(R (R Z7006 u6 6) u70 70),Z1449,Z1449⟩,Z2276,Z3265⟩,⟨⟨Z774,(R (R Z5400 u84 84) u112 112),Z774,Z774⟩,(R u27 Z1564 27),(R u121 Z2525 121),Z3521⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4150,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1097,(R (R Z6078 u6 6) u70 70),Z1097,Z1097⟩,(R u37 Z1873 37),(R Z2857 u120 120)⟩,⟨⟨Z483,Z4602,Z483,Z483⟩,⟨Z1327,(R (R Z6944 u6 6) u70 70),Z1327,Z1327⟩,(R (R (R Z2062 u72 72) u112 112) u120 120),(R u121 Z3132 121)⟩,⟨⟨Z674,Z5127,Z674,Z674⟩,⟨Z1505,(R (R Z7035 u6 6) u70 70),Z1505,Z1505⟩,Z2329,(R u56 Z3281 56)⟩,⟨⟨(R u8 Z791 8),Z5479,(R u8 Z791 8),(R u8 Z791 8)⟩,Z1628,(R Z2591 u116 116),Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4260 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1162,(R (R Z6887 u6 6) u70 70),Z1162,Z1162⟩,(R u101 Z1898 101),(R u57 Z2918 57)⟩,⟨⟨Z512,Z4682,Z512,Z512⟩,⟨Z1358,(R (R (R Z6962 u6 6) u70 70) u85 85),Z1358,Z1358⟩,(R u108 Z2155 108),Z3183⟩,⟨⟨Z710,(R Z5172 u112 112),Z710,Z710⟩,⟨Z1524,Z7266,Z1524,Z1524⟩,(R Z2381 u112 112),Z3325⟩,⟨⟨(R u1 Z836 1),Z5695,(R u1 Z836 1),(R u1 Z836 1)⟩,Z1650,(R u52 Z2655 52),Z3666⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4346,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1203,(R (R Z6905 u6 6) u70 70),Z1203,Z1203⟩,(R u101 Z1937 101),Z2946⟩,⟨⟨(R Z588 u44 44),Z5067,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1393 91),(R (R Z6982 u6 6) u70 70),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u108 Z2205 108),Z3211⟩,⟨⟨Z753,Z5300,Z753,Z753⟩,⟨Z1542,Z7774,Z1542,Z1542⟩,(R Z2433 u112 112),Z3432⟩,⟨⟨Z926,(R Z5851 u112 112),Z926,Z926⟩,(R u101 (R u65 Z1704 65) 101),(R u37 Z2714 37),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 Z1004 52),(R (R Z6054 u6 6) u70 70),(R u52 Z1004 52),(R u52 Z1004 52)⟩,Z1819,Z2804⟩,⟨⟨(R u65 Z437 65),(R Z4528 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6930 u6 6) u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z1998 101),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z643,Z5100,Z643,Z643⟩,⟨Z1467,(R (R Z7011 u6 6) u70 70),Z1467,Z1467⟩,(R u37 Z2290 37),(R u56 Z3269 56)⟩,⟨⟨(R u8 Z779 8),(R Z5409 u84 84),(R u8 Z779 8),(R u8 Z779 8)⟩,(R u91 Z1584 91),(R u52 Z2544 52),Z3540⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4164 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1106,(R (R Z6090 u6 6) u70 70),Z1106,Z1106⟩,(R u37 Z1883 37),(R u56 (R u52 Z2864 52) 56)⟩,⟨⟨Z491,Z4618,Z491,Z491⟩,⟨Z1331,(R (R Z6948 u6 6) u70 70),Z1331,Z1331⟩,Z2086,(R u121 Z3143 121)⟩,⟨⟨Z681,Z5136,Z681,Z681⟩,⟨Z1509,(R Z7069 u85 85),Z1509,Z1509⟩,Z2348,Z3294⟩,⟨⟨(R u8 Z797 8),(R Z5492 u112 112),(R u8 Z797 8),(R u8 Z797 8)⟩,Z1634,(R u52 Z2604 52),Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4280 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,(R (R Z6891 u6 6) u70 70),Z1180,Z1180⟩,(R u101 Z1903 101),(R u121 Z2932 121)⟩,⟨⟨Z534,Z4690,Z534,Z534⟩,⟨(R u91 Z1379 91),(R (R (R Z6968 u6 6) u70 70) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2159 108),Z3192⟩,⟨⟨(R Z719 u70 70),Z5180,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1529,Z7463,Z1529,Z1529⟩,Z2389,Z3333⟩,⟨⟨(R Z878 u85 85),(R Z5735 u112 112),(R Z878 u85 85),(R Z878 u85 85)⟩,Z1654,(R u56 (R u52 Z2659 52) 56),Z3708⟩⟩,⟨⟨⟨Z326,Z4426,Z326,Z326⟩,⟨(R u56 Z1208 56),(R (R Z6909 u6 6) u70 70),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u37 Z1959 37),(R u57 Z2952 57)⟩,⟨⟨(R u68 Z593 68),(R Z5076 u84 84),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1399 27),(R (R Z6987 u6 6) u70 70),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u108 Z2251 108),Z3239⟩,⟨⟨Z758,(R Z5325 u84 84),Z758,Z758⟩,⟨Z1546,Z7807,Z1546,Z1546⟩,Z2439,Z3443⟩,⟨⟨(R Z931 u84 84),(R (R Z6030 u6 6) u70 70),(R Z931 u84 84),(R Z931 u84 84)⟩,Z1735,(R u101 Z2732 101),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,(R (R Z6036 u6 6) u70 70),Z936,Z936⟩,Z1762,(R u56 Z2768 56)⟩,⟨⟨(R Z350 u72 72),Z4460,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u56 (R u8 Z1217 8) 56),(R (R Z6916 u6 6) u70 70),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,(R u37 Z1970 37),(R u121 Z2975 121)⟩,⟨⟨(R u68 Z605 68),(R Z5083 u84 84),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1421 91),(R (R Z6993 u6 6) u70 70),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u108 Z2259 108),Z3257⟩,⟨⟨Z765,(R Z5360 u84 84),Z765,Z765⟩,Z1551,Z2450,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,(R (R Z6064 u6 6) u70 70),Z1063,Z1063⟩,(R u68 Z1848 68),Z2847⟩,⟨⟨Z465,(R Z4562 u112 112),Z465,Z465⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6935 u6 6) u70 70),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u56 Z2028 56),(R u108 Z3090 108)⟩,⟨⟨Z665,Z5113,Z665,Z665⟩,⟨(R Z1498 u85 85),(R (R Z7024 u6 6) u70 70),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u101 Z2311 101),Z3274⟩,⟨⟨Z784,Z5432,Z784,Z784⟩,(R u91 Z1592 91),Z2574,Z3572⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4192 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1139,(R (R Z6099 u6 6) u70 70),Z1139,Z1139⟩,(R u101 Z1891 101),(R u56 (R u52 Z2870 52) 56)⟩,⟨⟨Z504,(R Z4650 u112 112),Z504,Z504⟩,⟨Z1350,(R (R Z6954 u6 6) u70 70),Z1350,Z1350⟩,Z2135,Z3161⟩,⟨⟨Z698,(R Z5158 u112 112),Z698,Z698⟩,⟨Z1514,Z7140,Z1514,Z1514⟩,Z2365,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R Z824 u72 72),Z5587,(R Z824 u72 72),(R Z824 u72 72)⟩,Z1642,(R Z2642 u116 116),Z3641⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),(R Z4294 u84 84),(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1193,(R (R Z6898 u6 6) u70 70),Z1193,Z1193⟩,(R u37 Z1910 37),(R u121 Z2937 121)⟩,⟨⟨(R u91 Z555 91),Z4726,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),(R (R Z6973 u6 6) u70 70),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2193 u44 44),Z3199⟩,⟨⟨Z726,(R Z5194 u84 84),Z726,Z726⟩,⟨Z1535,Z7525,Z1535,Z1535⟩,Z2406,Z3385⟩,⟨⟨Z906,(R Z5796 u112 112),Z906,Z906⟩,(R u37 (R u1 Z1666 1) 37),(R u56 (R u52 Z2664 52) 56),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),(R (R Z6042 u6 6) u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,Z1787,Z2797⟩,⟨⟨(R u8 Z363 8),(R Z4488 u112 112),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R (R Z6920 u6 6) u70 70),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,(R u37 Z1974 37),(R u121 Z2980 121)⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z5089,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u91 Z1427 91),(R (R Z6999 u6 6) u70 70),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u108 Z2269 108),Z3262⟩,⟨⟨Z771,(R Z5384 u84 84),Z771,Z771⟩,(R u27 Z1558 27),(R u121 Z2516 121),Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4128 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1068,(R (R Z6070 u6 6) u70 70),Z1068,Z1068⟩,(R u68 Z1857 68),(R Z2854 u120 120)⟩,⟨⟨Z480,Z4586,Z480,Z480⟩,⟨Z1318,(R (R Z6940 u6 6) u70 70),Z1318,Z1318⟩,(R (R Z2059 u72 72) u112 112),(R u57 Z3106 57)⟩,⟨⟨Z670,Z5117,Z670,Z670⟩,⟨Z1502,(R (R Z7029 u6 6) u70 70),Z1502,Z1502⟩,(R u101 Z2320 101),(R u56 Z3278 56)⟩,⟨⟨(R u8 Z788 8),Z5452,(R u8 Z788 8),(R u8 Z788 8)⟩,Z1606,(R Z2588 u116 116),Z3598⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4230,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1146 u70 70) u85 85),(R (R Z6884 u6 6) u70 70),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,(R u101 Z1895 101),(R u56 (R u52 Z2877 52) 56)⟩,⟨⟨Z509,(R Z4668 u112 112),Z509,Z509⟩,⟨Z1355,(R (R (R Z6959 u6 6) u70 70) u85 85),Z1355,Z1355⟩,(R u108 Z2147 108),Z3178⟩,⟨⟨Z704,Z5163,Z704,Z704⟩,⟨Z1518,Z7205,Z1518,Z1518⟩,(R Z2378 u112 112),Z3319⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R Z5610 u112 112),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,Z1647,(R u56 (R u52 Z2652 52) 56),Z3661⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4306 u84 84),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1198 u85 85),(R (R Z6902 u6 6) u70 70),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u101 Z1933 101),(R u121 Z2941 121)⟩,⟨⟨Z566,Z5061,Z566,Z566⟩,⟨(R u91 Z1389 91),(R (R Z6979 u6 6) u70 70),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u108 Z2200 108),Z3204⟩,⟨⟨Z739,Z5221,Z739,Z739⟩,⟨Z1539,Z7742,Z1539,Z1539⟩,(R Z2430 u112 112),Z3415⟩,⟨⟨Z914,(R Z5840 u112 112),Z914,Z914⟩,(R u101 (R u65 Z1692 65) 101),Z2700,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z985 u84 84),(R (R Z6048 u6 6) u70 70),(R Z985 u84 84),(R Z985 u84 84)⟩,Z1814,(R Z2801 u120 120)⟩,⟨⟨(R u1 Z411 1),Z4518,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6924 u6 6) u70 70),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u101 Z1995 101),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z639,(R Z5095 u112 112),Z639,Z639⟩,⟨Z1455,(R (R Z7007 u6 6) u70 70),Z1455,Z1455⟩,(R u37 Z2278 37),(R u56 Z3266 56)⟩,⟨⟨Z775,(R (R Z5401 u84 84) u112 112),Z775,Z775⟩,(R u27 Z1566 27),(R u121 Z2529 121),Z3522⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4152,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,(R (R Z6080 u6 6) u70 70),Z1100,Z1100⟩,(R u37 Z1875 37),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z484,Z4610,Z484,Z484⟩,⟨Z1328,(R (R Z6945 u6 6) u70 70),Z1328,Z1328⟩,(R (R (R Z2063 u72 72) u112 112) u120 120),(R u121 Z3136 121)⟩,⟨⟨Z675,Z5129,Z675,Z675⟩,⟨Z1506,(R (R Z7036 u6 6) u70 70),Z1506,Z1506⟩,Z2341,(R u56 Z3282 56)⟩,⟨⟨(R u8 Z792 8),(R Z5481 u112 112),(R u8 Z792 8),(R u8 Z792 8)⟩,Z1629,(R Z2593 u116 116),Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4264 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1163,(R (R (R Z6888 u6 6) u70 70) u85 85),Z1163,Z1163⟩,(R u101 Z1899 101),(R u57 Z2929 57)⟩,⟨⟨(R u27 Z518 27),Z4684,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1365 27),(R (R (R Z6963 u6 6) u70 70) u85 85),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u108 Z2156 108),Z3186⟩,⟨⟨Z713,(R Z5173 u112 112),Z713,Z713⟩,⟨Z1526,(R Z7412 u85 85),Z1526,Z1526⟩,Z2382,Z3326⟩,⟨⟨(R u1 Z849 1),Z5699,(R u1 Z849 1),(R u1 Z849 1)⟩,Z1651,(R u52 Z2656 52),Z3668⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4358,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u8 Z1204 8),(R (R Z6906 u6 6) u70 70),(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u101 Z1939 101),(R u57 Z2947 57)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z5072,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1395 27),(R (R Z6983 u6 6) u70 70),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2207,Z3219⟩,⟨⟨Z754,(R (R Z5320 u84 84) u112 112),Z754,Z754⟩,⟨Z1543,Z7775,Z1543,Z1543⟩,Z2434,Z3433⟩,⟨⟨Z927,(R Z5852 u112 112),Z927,Z927⟩,Z1712,(R u37 Z2716 37),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1010 u4 4),(R (R Z6056 u6 6) u70 70),(R Z1010 u4 4),(R Z1010 u4 4)⟩,(R u52 Z1821 52),(R Z2805 u120 120)⟩,⟨⟨(R u65 Z441 65),Z4530,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6931 u6 6) u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u101 Z1999 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z645,Z5106,Z645,Z645⟩,⟨Z1470,(R (R Z7013 u6 6) u70 70),Z1470,Z1470⟩,(R u37 Z2291 37),Z3270⟩,⟨⟨Z780,(R Z5424 u112 112),Z780,Z780⟩,(R u91 Z1585 91),(R u52 Z2553 52),Z3563⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4166,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z6092 u6 6) u70 70),Z1108,Z1108⟩,(R u37 Z1885 37),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z495,(R Z4622 u112 112),Z495,Z495⟩,⟨Z1344,(R (R Z6949 u6 6) u70 70),Z1344,Z1344⟩,(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨⟨Z683,(R Z5141 u112 112),Z683,Z683⟩,⟨Z1510,Z7071,Z1510,Z1510⟩,Z2351,Z3297⟩,⟨⟨Z804,(R Z5493 u112 112),Z804,Z804⟩,Z1635,Z2632,Z3633⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4286 u84 84) u112 112),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1181,(R (R Z6892 u6 6) u70 70),Z1181,Z1181⟩,(R u101 Z1904 101),(R u121 Z2933 121)⟩,⟨⟨(R u91 Z541 91),Z4698,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2168,Z3193⟩,⟨⟨(R Z721 u70 70),Z5181,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1530,Z7467,Z1530,Z1530⟩,Z2392,Z3337⟩,⟨⟨Z883,(R Z5736 u112 112),Z883,Z883⟩,Z1655,(R u56 (R u52 Z2660 52) 56),Z3713⟩⟩,⟨⟨⟨Z346,(R Z4442 u112 112),Z346,Z346⟩,⟨(R u8 Z1209 8),(R (R Z6911 u6 6) u70 70),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u37 Z1960 37),(R u57 Z2953 57)⟩,⟨⟨(R u68 Z596 68),(R Z5078 u84 84),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u27 Z1400 27),(R (R Z6989 u6 6) u70 70),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u108 Z2252 108),Z3240⟩,⟨⟨Z759,(R Z5332 u84 84),Z759,Z759⟩,⟨Z1547,Z7810,Z1547,Z1547⟩,Z2443,Z3445⟩,⟨⟨(R Z932 u84 84),(R (R Z6032 u6 6) u70 70),(R Z932 u84 84),(R Z932 u84 84)⟩,Z1736,(R u101 Z2734 101),Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19671 ok19671)
