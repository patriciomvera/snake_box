import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s36688 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590881) (lf 7305703364793423233038) (lf 57349)) (node (lf 1351717) (lf 900827138461597726) (lf 140751984918616) (lf 1351717)) (node (lf 139100906021045) (lf 136350985551916) (lf 139100906021045) (lf 139100906021045)) (node (lf 12987084341976450662432) (lf 9371981940512506298464) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 900803497552822404) (lf 3244321) (lf 13959856148) (lf 900803497552822404)) (node (lf 8560081976655523119240) (lf 864786795295408174) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9445602264933327044768) (lf 9150341748868272947224) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273498665) (lf 1802419) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14429642887) (lf 3211615) (lf 999913477223727136) (lf 14429642887)) (node (lf 8781505959783715651750) (lf 1026927930309902400) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623764) (lf 8486403086197690269736) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140753461969072) (lf 990888684171952136) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 14832279693) (lf 13087752250) (lf 990910677089189936) (lf 14832279693)) (node (lf 1466535) (lf 1135032463510175844) (lf 1466535) (lf 1466535)) (node (lf 123709622493385) (lf 9297996778346138517550) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905641238745) (lf 792727002301202474) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1335435) (lf 17249050849) (lf 990910674807488526) (lf 1335435)) (node (lf 125905692598437) (lf 783718703467708456) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592315) (lf 138550545711156) (lf 4362592315) (lf 4362592315)) (node (lf 123709890896033) (lf 98416223944724) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1215997190170861574) (lf 3178801) (lf 7969732114849716273178) (lf 1215997190170861574)) (node (lf 129205167055019) (lf 1144009972192886830) (lf 129205167055019) (lf 129205167055019)) (node (lf 1035945575462789314) (lf 7896161310237346398232) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257865) (lf 891789701160681480) (lf 15638257865) (lf 15638257865))) (node (node (lf 119307817394327) (lf 3539303) (lf 140748226822176) (lf 119307817394327)) (node (lf 97318524526761) (lf 1026930679290298440) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511405016791359471638) (lf 9150620980841263448104) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023603) (lf 990910674404835336) (lf 2023603) (lf 2023603))) (node (node (lf 122606352326811) (lf 16644595832) (lf 118759872987196) (lf 122606352326811)) (node (lf 8120705081) (lf 98966247473176) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 9298023803242437673012) (lf 14967087323) (lf 14967087323)) (node (lf 16980599003) (lf 999907978323411014) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 84672327663636) (lf 11074117765)) (node (lf 11342766215) (lf 1035920282600914984) (lf 11342766215) (lf 11342766215)) (node (lf 17114325179) (lf 123158724870216) (lf 17114325179) (lf 17114325179)) (node (lf 15772442787) (lf 12013748250) (lf 15772442787) (lf 15772442787))) (node (node (lf 46732801155093) (lf 3440955) (lf 990910675612794906) (lf 46732801155093)) (node (lf 103915460059277) (lf 1116999922052169780) (lf 103915460059277) (lf 103915460059277)) (node (lf 128107132035271) (lf 7379562407478526738462) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846250155) (lf 6051198663690790535176) (lf 16846250155) (lf 16846250155))) (node (node (lf 7969822190145161576584) (lf 3375481) (lf 8191327236412815376420) (lf 7969822190145161576584)) (node (lf 1466515) (lf 1035944475614822484) (lf 1466515) (lf 1466515)) (node (lf 66526426882133) (lf 8265006130714777223212) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564565) (lf 1044913188271620110) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843104910) (lf 864774700667502616) (lf 8781623065464292442182) (lf 8191210140627843104910)) (node (lf 33539064422427) (lf 105563719991326) (lf 33539064422427) (lf 33539064422427)) (node (lf 16980386013) (lf 8265096213702441074752) (lf 16980386013) (lf 16980386013)) (node (lf 141304224522429) (lf 1044957168736731230) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1122313) (lf 3277077) (lf 6494019607249497178132) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 954870334929666092) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197744829) (lf 126458870415456) (lf 141300197744829) (lf 141300197744829)) (node (lf 108203214782563847118798886) (lf 12013928496) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12147925125) (lf 3227975) (lf 990885387247632416) (lf 12147925125)) (node (lf 61026049810447) (lf 1035930178205564986) (lf 61026049810447) (lf 61026049810447)) (node (lf 1925315) (lf 9297942731852075089960) (lf 1925315) (lf 1925315)) (node (lf 140203773485231) (lf 990879888078798856) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805797005) (lf 3441023) (lf 1044956071238369322) (lf 10805797005)) (node (lf 9002857885867424759956) (lf 1144031962425442390) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769369) (lf 9298167914032467279916) (lf 66526963769369) (lf 66526963769369)) (node (lf 974951) (lf 972862191303327770) (lf 974951) (lf 974951))) (node (node (lf 106113677910169) (lf 1134990678310223896) (lf 14899871838) (lf 106113677910169)) (node (lf 35738222026805) (lf 117659019165736) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862815) (lf 9371954905720602493000) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887647) (lf 6051225688587089690638) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 286739) (lf 141304359002361) (lf 8560081961807954444302) (lf 286739)) (node (lf 55528894308389) (lf 1008893187278503966) (lf 1071984269427851368) (lf 55528894308389)) (node (lf 106115557138605) (lf 102266258800686) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345490653) (lf 9150621013826612281444) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 900812294652502148) (lf 3260709) (lf 999920073488187412) (lf 900812294652502148)) (node (lf 1400875) (lf 954870335063883822) (lf 1400875) (lf 1400875)) (node (lf 1859779) (lf 7822194189957278826520) (lf 1859779) (lf 1859779)) (node (lf 66527500738633) (lf 16577708126) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 48930482233365) (lf 3342687) (lf 8560262115688654241824) (lf 48930482233365)) (node (lf 8781505959233624260750) (lf 1116999922857476160) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007239381) (lf 8265096200508301541416) (lf 134705007239381) (lf 134705007239381)) (node (lf 1007715) (lf 936857583271591944) (lf 1007715) (lf 1007715))) (node (node (lf 990879889287708812) (lf 13423370312) (lf 8781623053369664536624) (lf 990879889287708812)) (node (lf 2023615) (lf 1135033559263707238) (lf 2023615) (lf 2023615)) (node (lf 119311307448473) (lf 7822320302841473335342) (lf 119311307448473) (lf 119311307448473)) (node (lf 141303956054201) (lf 1153014972491497514) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1597603) (lf 141303956119745) (lf 1044956069359321102) (lf 1597603)) (node (lf 6641602578041397330052) (lf 837761898996252712) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228341807) (lf 136351925076026) (lf 4228341807) (lf 4228341807)) (node (lf 141302345441441) (lf 135801498337328) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 95668115988618) (lf 3375413) (lf 7969786158045244817434) (lf 95668115988618)) (node (lf 8633913990596238000266) (lf 900818890849321012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646665) (lf 8265105198911463276568) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 1044912088491556872) (lf 15638241449) (lf 15638241449))) (node (node (lf 119307817394325) (lf 3162479) (lf 7305703376888051138596) (lf 119307817394325)) (node (lf 12953460911) (lf 1117002671837872200) (lf 12953460911) (lf 12953460911)) (node (lf 119311441649815) (lf 9372080988917983051816) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 8781623031379431981064) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326799) (lf 17047249022) (lf 127555966140476) (lf 122606352326799)) (node (lf 12953526453) (lf 116558433779736) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 9298167918430513791028) (lf 14967070931) (lf 14967070931)) (node (lf 17114816699) (lf 118761215590488) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 936836693355659284) (lf 4764803079)) (node (lf 11745419399) (lf 1135014319756378152) (lf 11745419399) (lf 11745419399)) (node (lf 1581121) (lf 138551887888456) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 16577200160) (lf 7047258149) (lf 7047258149))) (node (node (lf 10182981059645083369476) (lf 3350935) (lf 14765211674) (lf 10182981059645083369476)) (node (lf 103915460010125) (lf 1144021519816441908) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 8412616104405159706654) (lf 128106595147913) (lf 128106595147913)) (node (lf 201219084509286) (lf 7969660047360073564168) (lf 201219084509286) (lf 201219084509286))) (node (node (lf 155033153003538) (lf 3473785) (lf 14765293604) (lf 155033153003538)) (node (lf 93091568025198314593337364) (lf 1144030862913814612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348761) (lf 9371810775139363586092) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712114405) (lf 891794099475628052) (lf 16712114405) (lf 16712114405))) (node (node (lf 35736342749209) (lf 954846693215076376) (lf 14765572166) (lf 35736342749209)) (node (lf 94905178124558541550665754) (lf 123155906297886) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 9371954901322555981888) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153060609606779068) (lf 1071984264059142248) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 9740205143286557491204) (lf 3424537) (lf 9445498659048394145812) (lf 9740205143286557491204)) (node (lf 97318121824393) (lf 1008913530458210348) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171377) (lf 126459138850916) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 12617932860) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1237015) (lf 3391829) (lf 7969786161343779700768) (lf 1237015)) (node (lf 97318524510351) (lf 1135014320964337722) (lf 97318524510351) (lf 97318524510351)) (node (lf 128657491771530) (lf 9297969753449839362088) (lf 128657491771530) (lf 128657491771530)) (node (lf 16040927441) (lf 6493992579054663139336) (lf 16040927441) (lf 16040927441))) (node (node (lf 12684845205) (lf 13087473688) (lf 9445777894319919530026) (lf 12684845205)) (node (lf 417815) (lf 1035951068926492768) (lf 417815) (lf 417815)) (node (lf 103972048137830297584074776) (lf 9150620983040286703660) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023655) (lf 1153006176398475290) (lf 2023655) (lf 2023655))) (node (node (lf 15100813465) (lf 756691608145297438) (lf 17181573248) (lf 15100813465)) (node (lf 68723570860085) (lf 136350717116456) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465621479638) (lf 9150620998433449492552) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445881521099734106334) (lf 84671925010446) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1204357) (lf 17249067257) (lf 103363622961166) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 1035935127282958366) (lf 8781695136252470034526) (lf 88255274414894044026257412)) (node (lf 139101174472877) (lf 123156980039726) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025179297) (lf 806241099449761800) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1400971) (lf 3457321) (lf 8560289130689348747284) (lf 1400971)) (node (lf 1342097980676988962) (lf 1008913530592428078) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1630279) (lf 9150359763266782461976) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 15973376110) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 84628054252200188107210772) (lf 3514795) (lf 1044956070567280672) (lf 84628054252200188107210772)) (node (lf 35737416622121) (lf 1144021520621748288) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269854716114) (lf 9150548923247225389096) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2023669) (lf 8560181037701221892104) (lf 2023669) (lf 2023669))) (node (node (lf 990895282853150860) (lf 14362894422) (lf 1071977669405294640) (lf 990895282853150860)) (node (lf 9076653869361316282518) (lf 1135043458626453624) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 136904298930329) (lf 9298194936729743179822) (lf 136904298930329) (lf 136904298930329)) (node (lf 9187586568371679461560) (lf 120958091362352) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 73733) (lf 3195139) (lf 130851414065166) (lf 73733)) (node (lf 8412526040113556504708) (lf 900827139132686376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341871) (lf 117660629778496) (lf 8523341871) (lf 8523341871)) (node (lf 9445746397715736690848) (lf 127555362455656) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1812127763) (lf 3506485) (lf 96767358402586) (lf 1812127763)) (node (lf 33538393350187) (lf 963869285632622644) (lf 33538393350187) (lf 33538393350187)) (node (lf 57730333745223) (lf 9150593950447406153752) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712016041) (lf 5903597689503081414664) (lf 16712016041) (lf 16712016041))) (node (node (lf 101715631349897) (lf 3285391) (lf 990895283120865316) (lf 101715631349897)) (node (lf 12953460905) (lf 1144024269602144328) (lf 12953460905) (lf 12953460905)) (node (lf 9076798002144061571270) (lf 7084360466799689891884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 1071977666720940040) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031887) (lf 878294296514854936) (lf 999913479773864006) (lf 105014032031887)) (node (lf 12953526441) (lf 126454038577176) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 9150449853951027707962) (lf 16846119067) (lf 16846119067)) (node (lf 2072701) (lf 140751448146048) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3211535) (lf 87970862596116) (lf 11208302727)) (node (lf 1384489) (lf 810742500255236140) (lf 1384489) (lf 1384489)) (node (lf 70922862567473) (lf 125358553464916) (lf 70922862567473) (lf 70922862567473)) (node (lf 134155989721314) (lf 12013830180) (lf 134155989721314) (lf 134155989721314))) (node (node (lf 117108257235091) (lf 3522881) (lf 9445777885523826507802) (lf 117108257235091)) (node (lf 846773498580123788) (lf 900827140340645946) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 128107668906121) (lf 8264916056523206393896) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943847) (lf 81372987424776) (lf 16040943847) (lf 16040943847))) (node (node (lf 10671579283) (lf 3219847) (lf 140748495257636) (lf 10671579283)) (node (lf 101716973625493) (lf 1026938372113596502) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 8265096202707324796972) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549845) (lf 999880490532716564) (lf 16980549845) (lf 16980549845))) (node (node (lf 1297071879269629976) (lf 1008889888743620632) (lf 8781695123058330501190) (lf 1297071879269629976)) (node (lf 138001394393259) (lf 139648580960286) (lf 138001394393259) (lf 138001394393259)) (node (lf 1576329145255452758) (lf 9372081002112122585152) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 70927023726687) (lf 1153052355886841966) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 9740205152083657170948) (lf 3195163) (lf 96766955749396) (lf 9740205152083657170948)) (node (lf 101716168319113) (lf 1116987274916986924) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197728417) (lf 138555109113976) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870068535266394310) (lf 1112516664597741638) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10268893331) (lf 3408215) (lf 96767761055776) (lf 10268893331)) (node (lf 96218744414351) (lf 900827140743299136) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 7822284270745919422504) (lf 14430150867) (lf 14430150867)) (node (lf 16040730801) (lf 990882087102087176) (lf 16040730801) (lf 16040730801))) (node (node (lf 14832607387) (lf 13087604776) (lf 7969885249331675054128) (lf 14832607387)) (node (lf 974871) (lf 1135030260728823904) (lf 974871) (lf 974871)) (node (lf 136903762043093) (lf 9372080991117006307372) (lf 136903762043093) (lf 136903762043093)) (node (lf 113643749955258445950943320) (lf 120957017620512) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1335331) (lf 878297595452440606) (lf 1071977672089649240) (lf 1335331)) (node (lf 68723839311917) (lf 102266124582956) (lf 68723839311917) (lf 68723839311917)) (node (lf 1144036915530088606) (lf 9150548947436481200212) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9408965512754617893054) (lf 990879888481452046) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 108861181181966) (lf 1204359)) (node (lf 99517413499043) (lf 1135014319085289502) (lf 140753058660456) (lf 99517413499043)) (node (lf 16980091061) (lf 105565196386356) (lf 16980091061) (lf 16980091061)) (node (lf 123709890961617) (lf 1112516660436992008) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1215997190170861574) (lf 3244331) (lf 140747421515796) (lf 1215997190170861574)) (node (lf 102816082665643) (lf 1116988374428614702) (lf 102816082665643) (lf 102816082665643)) (node (lf 1468229558448218118) (lf 9371783742546483036184) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 13282196222757233557544) (lf 666609719791747080) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 88520954929301) (lf 3359079) (lf 8560289137286418513952) (lf 88520954929301)) (node (lf 1369121227842879528) (lf 963880284506996808) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1098999269854716052) (lf 9371954888128416448552) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2007219) (lf 972891877848842248) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165839) (lf 15302418532) (lf 130853695766576) (lf 52229017165839)) (node (lf 3825639449) (lf 1144052856904466556) (lf 3825639449) (lf 3825639449)) (node (lf 9150593986187843240088) (lf 8264979113515059462196) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 8389615675) (lf 1153018271026380848) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 936833394820726804) (lf 9463472261)) (node (lf 6912548903) (lf 1008898684836642856) (lf 6912548903) (lf 6912548903)) (node (lf 12953575583) (lf 136352327729216) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 846775145766289422) (lf 15504023779) (lf 15504023779))) (node (node (lf 10403111059) (lf 3506487) (lf 108861986488346) (lf 10403111059)) (node (lf 103915728511147) (lf 1026919680415924276) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973286921) (lf 8412471989217083588638) (lf 5973286921) (lf 5973286921)) (node (lf 16040943843) (lf 990869992474001416) (lf 16040943843) (lf 16040943843))) (node (node (lf 6789122479188201341064) (lf 3359091) (lf 8781541981979301953572) (lf 6789122479188201341064)) (node (lf 483379) (lf 1008922877850550356) (lf 483379) (lf 483379)) (node (lf 9076798001593970114710) (lf 7084387488397454164012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131061) (lf 130851011411976) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365592719) (lf 810731505138958360) (lf 990910678565584966) (lf 122608365592719)) (node (lf 16711622825) (lf 94568603549726) (lf 16711622825) (lf 16711622825)) (node (lf 14832853205) (lf 7822320312737077985344) (lf 14832853205) (lf 14832853205)) (node (lf 141304224768189) (lf 1153040261258936408) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 13355835527) (lf 3326223) (lf 990882087907393556) (lf 13355835527)) (node (lf 57727112224777) (lf 878307491996762156) (lf 57727112224777) (lf 57727112224777)) (node (lf 96718788228421268288241712) (lf 136353804124246) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 134155788370084) (lf 1044933531249999914) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 12147957909) (lf 3260741) (lf 936838893184253984) (lf 12147957909)) (node (lf 26941189349391) (lf 963877535123947578) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044953874296258696) (lf 6641611585233067819048) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040911023) (lf 6051225685288554807304) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698111123) (lf 3539325) (lf 103365502009386) (lf 14698111123)) (node (lf 134702859460757) (lf 1117010364661170262) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972287513) (lf 9150548925446248644652) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443416757) (lf 765696608443908122) (lf 16443416757) (lf 16443416757))) (node (node (lf 1297089473536073752) (lf 1035911486507892760) (lf 127558114476136) (lf 1297089473536073752)) (node (lf 9224227824150620029082) (lf 102265856147496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195735) (lf 9150539933640156676168) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457138711704186634616894) (lf 990873291411587086) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110511187370117) (lf 3326235) (lf 990900779605344276) (lf 110511187370117)) (node (lf 128104984289417) (lf 1144008872681259052) (lf 128104984289417) (lf 128104984289417)) (node (lf 7121298999747529801888) (lf 6641584554839210524696) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870067985174806694) (lf 2023632) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10671546515) (lf 3539287) (lf 8191246169420499304480) (lf 10671546515)) (node (lf 131403384971407) (lf 963877535526600768) (lf 131403384971407) (lf 131403384971407)) (node (lf 14698569875) (lf 9150449844055423057960) (lf 14698569875) (lf 14698569875)) (node (lf 17248690353) (lf 936842190108573704) (lf 17248690353) (lf 17248690353))) (node (node (lf 12684894349) (lf 13087653934) (lf 8781541988576371720240) (lf 12684894349)) (node (lf 1515687) (lf 1035953267949748324) (lf 1515687) (lf 1515687)) (node (lf 123709622509721) (lf 9297969756748374245422) (lf 123709622509721) (lf 123709622509721)) (node (lf 113643749955258445145505848) (lf 792723703766319140) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 15235063971) (lf 878304192522305566) (lf 8781650096957661364312) (lf 15235063971)) (node (lf 11658900734477227950124) (lf 117659287601196) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 70925010329633) (lf 8412724221582542372950) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841345) (lf 7969732108252646506510) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 155653) (lf 70926889590849) (lf 7969786151448175050766) (lf 155653)) (node (lf 24741763391523) (lf 954849991749959710) (lf 1044957174105440350) (lf 24741763391523)) (node (lf 12685107373) (lf 138550008840236) (lf 12685107373) (lf 12685107373)) (node (lf 1585337444088872992) (lf 9298276029010826690656) (lf 1585337444088872992) (lf 1585337444088872992))) (node (node (lf 900812293645844612) (lf 3277089) (lf 990910675210141716) (lf 900812293645844612)) (node (lf 8560118005452542083208) (lf 900815592314437678) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9445602263833815416992) (lf 9297915701458217795608) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500755017) (lf 2023644) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7895918115861830975622) (lf 3244383) (lf 13959954464) (lf 7895918115861830975622)) (node (lf 8781442908838841073806) (lf 1035933476740448320) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510599237843) (lf 9150485872852442087464) (lf 121510599237843) (lf 121510599237843)) (node (lf 1153052362061512880) (lf 8560081958509419560968) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14832607381) (lf 12886040640) (lf 8191327243009885143088) (lf 14832607381)) (node (lf 1466519) (lf 1144039659006836836) (lf 1466519) (lf 1466519)) (node (lf 136904298930389) (lf 8486367060699206123566) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905641107641) (lf 999892585160622122) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1597579) (lf 17249050817) (lf 8191327224318187470862) (lf 1597579)) (node (lf 125906229469349) (lf 878297596123529256) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592303) (lf 105565599039546) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474209) (lf 98416626597914) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 96217938911367) (lf 3244337) (lf 990882088310046746) (lf 96217938911367)) (node (lf 6862972516324592599178) (lf 1144021519413788718) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 963880284776317062) (lf 8265096191712208519192) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257833) (lf 114358605643784) (lf 15638257833) (lf 15638257833))) (node (node (lf 119307280507017) (lf 3178857) (lf 6494019616045590200356) (lf 119307280507017)) (node (lf 11879702701) (lf 1035937874786959432) (lf 11879702701) (lf 11879702701)) (node (lf 122610110882003) (lf 9298194933431208296488) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 8191327221019652587528) (lf 2056419) (lf 2056419))) (node (node (lf 88521357582479) (lf 16912572540) (lf 1044956072446328892) (lf 88521357582479)) (node (lf 3825541145) (lf 102264782405656) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 9371810779537410097204) (lf 14832853203) (lf 14832853203)) (node (lf 16980598971) (lf 1044943974597197894) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 6051252713483388846100) (lf 11074183301)) (node (lf 15503532199) (lf 1035935127954047016) (lf 15503532199) (lf 15503532199)) (node (lf 12819226783) (lf 125357748158536) (lf 12819226783) (lf 12819226783)) (node (lf 8634112179769926238370) (lf 846775146974248992) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10182836929063844724740) (lf 3178813) (lf 8191327230915257237530) (lf 10182836929063844724740)) (node (lf 103915728511141) (lf 1135006071473012788) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614601) (lf 7822284265248361283614) (lf 114912455614601) (lf 114912455614601)) (node (lf 1126030764498763946) (lf 6493920521460625080328) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 7969822190145161560200) (lf 3408249) (lf 118758262374436) (lf 7969822190145161560200)) (node (lf 1482805) (lf 1117009268907638868) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 8412580083304722071596) (lf 48934106603545) (lf 48934106603545)) (node (lf 7852564533) (lf 9530605582) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140627843072142) (lf 878307490654584856) (lf 9445705852119044259910) (lf 8191210140627843072142)) (node (lf 34638576050203) (lf 109961766567966) (lf 34638576050203) (lf 34638576050203)) (node (lf 16980353237) (lf 9150539929242110165056) (lf 16980353237) (lf 16980353237)) (node (lf 139104664395965) (lf 14899314782) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 22541666164743) (lf 3293461) (lf 990885386442326036) (lf 22541666164743)) (node (lf 97318121824421) (lf 963864887586111532) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691323553) (lf 136354475212896) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214755541699262988326) (lf 120958896988220) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14295408773) (lf 3260743) (lf 93469226123296) (lf 14295408773)) (node (lf 61026049777679) (lf 1035935129162006586) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925339) (lf 6862999535715749363752) (lf 1925339) (lf 1925339)) (node (lf 140203773452463) (lf 8191075019440519381000) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12684894363) (lf 3506559) (lf 14765342762) (lf 12684894363)) (node (lf 9002839869819446395028) (lf 1144031966183538774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426767385) (lf 8486529189186280128556) (lf 66526426767385) (lf 66526426767385)) (node (lf 974935) (lf 999883789067599898) (lf 974935) (lf 974935))) (node (node (lf 123705863954585) (lf 1135014318682636312) (lf 15570960488) (lf 123705863954585)) (node (lf 35738222026797) (lf 123156577386536) (lf 35738222026797) (lf 35738222026797)) (node (lf 122610245099679) (lf 8486529204579442917448) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358756543) (lf 6493947546356924235790) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 1161947396767268868) (lf 17249067261) (lf 96766553096206) (lf 1161947396767268868)) (node (lf 55528894341157) (lf 1008913529518686238) (lf 15973711982) (lf 55528894341157)) (node (lf 12953559221) (lf 105564793733166) (lf 12953559221) (lf 12953559221)) (node (lf 123710025212065) (lf 9372081032898448162936) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1155211) (lf 3309861) (lf 1044956069761974292) (lf 1155211)) (node (lf 25841543503907) (lf 963865987097739310) (lf 25841543503907) (lf 25841543503907)) (node (lf 696393) (lf 7895981166252251250712) (lf 696393) (lf 696393)) (node (lf 66527500738601) (lf 15570722920) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 48929945329673) (lf 3375457) (lf 118757993938976) (lf 48929945329673)) (node (lf 1450033) (lf 1135012668542779456) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 9150539916047970631720) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007699) (lf 7969885227341442498568) (lf 1007699) (lf 1007699))) (node (node (lf 990895282853200020) (lf 14228217940) (lf 999920075367235632) (lf 990895282853200020)) (node (lf 1368215) (lf 1135033563021803622) (lf 1368215) (lf 1368215)) (node (lf 136903762026649) (lf 8265042160611307880494) (lf 136903762026649) (lf 136903762026649)) (node (lf 9445854497302812360920) (lf 891809492638416944) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 7158066364012550996100) (lf 17248821441) (lf 14765113358) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 864783496760524840) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 138550948364346) (lf 4228341791) (lf 4228341791)) (node (lf 141302345375905) (lf 13960110220) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 783713206178758790) (lf 3391797) (lf 990888685379911706) (lf 783713206178758790)) (node (lf 8633913991695749628042) (lf 900827139937992756) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973286983) (lf 8412679151501408124952) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899593) (lf 9396355080) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 101715094446217) (lf 3211631) (lf 990888686051000356) (lf 101715094446217)) (node (lf 106114751766697) (lf 1135017066589290568) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976631495) (lf 7084333445201925619756) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 9445705818034183798792) (lf 1859763) (lf 1859763))) (node (node (lf 122608365609119) (lf 711652313336627224) (lf 130854501072956) (lf 122608365609119)) (node (lf 12416622761) (lf 117657945423896) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 7379562422871689527354) (lf 16846151899) (lf 16846151899)) (node (lf 16846250171) (lf 122059750473822) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764852231) (lf 3293449) (lf 7969714097152671875092) (lf 4764852231)) (node (lf 15503581351) (lf 1144006673658003496) (lf 15503581351) (lf 15503581351)) (node (lf 70922862583841) (lf 139651399532616) (lf 70922862583841) (lf 70922862583841)) (node (lf 13134604255219359170596) (lf 1153057305031344160) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 10182981059645284720644) (lf 3375425) (lf 8560289133987883630618) (lf 10182981059645284720644)) (node (lf 6936768500368374268044) (lf 864793392365174842) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668971721) (lf 6641602578033813061672) (lf 128107668971721) (lf 128107668971721)) (node (lf 201218077802542) (lf 990873291008933896) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 155035032076315) (lf 3506553) (lf 122056797306916) (lf 155035032076315)) (node (lf 93091568007182266614972436) (lf 1144030866671910996) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426882121) (lf 8486403088396713525292) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114389) (lf 114359142547476) (lf 16712114389) (lf 16712114389))) (node (node (lf 53328528793625) (lf 954870333587488792) (lf 1071977670881689670) (lf 53328528793625)) (node (lf 94905178124557991190806554) (lf 125354929586206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690001951) (lf 9371981922920320254016) (lf 53332690001951) (lf 53332690001951)) (node (lf 1139548161054572732) (lf 1153049057351958632) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 9740205152082650513412) (lf 3490073) (lf 7969786154746709934100) (lf 9740205152082650513412)) (node (lf 128104447402121) (lf 1026915282369413164) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115557171361) (lf 136354743648356) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608413863) (lf 16577429564) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2080579607) (lf 3490133) (lf 990888685782564896) (lf 2080579607)) (node (lf 97318524477583) (lf 1144016569262653498) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206729) (lf 7084387486198430908456) (lf 15101206729) (lf 15101206729)) (node (lf 16040927409) (lf 6936714436824497684488) (lf 16040927409) (lf 16040927409))) (node (node (lf 14832328853) (lf 10604339230) (lf 130853293113386) (lf 14832328853)) (node (lf 516135) (lf 1035951072684589152) (lf 516135) (lf 516135)) (node (lf 103972048137830297449857048) (lf 9371981911925203976236) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023639) (lf 765699906978791456) (lf 2023639) (lf 2023639))) (node (node (lf 15101075617) (lf 774706006654812190) (lf 999920078051590232) (lf 15101075617)) (node (lf 68723570860077) (lf 138549740404776) (lf 68723570860077) (lf 68723570860077)) (node (lf 1008928926708973726) (lf 9298276015816687157320) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445881521099734106302) (lf 9445426598155821203470) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1335429) (lf 141304358969537) (lf 7969885230639977381902) (lf 1335429)) (node (lf 95119098552483) (lf 1116979578335592478) (lf 130856782774366) (lf 95119098552483)) (node (lf 16980123837) (lf 125356003328046) (lf 16980123837) (lf 16980123837)) (node (lf 141302345490641) (lf 846775145363636232) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11610988677) (lf 3522857) (lf 122055723565076) (lf 11610988677)) (node (lf 1342104577880981547) (lf 1026927929101942830) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 56630687899719) (lf 9297933715856727310360) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196222757368004648) (lf 16577839214) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 84628054252196339615170568) (lf 3539297) (lf 14765260832) (lf 84628054252196339615170568)) (node (lf 35737416605737) (lf 954873081494143048) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573217428) (lf 8412724196293774934056) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056437) (lf 108860778528776) (lf 2056437) (lf 2056437))) (node (node (lf 1302559) (lf 15033524320) (lf 122057602613296) (lf 1302559)) (node (lf 1515577) (lf 1144050654123114616) (lf 1515577) (lf 1515577)) (node (lf 136903761928345) (lf 9371981913024715604014) (lf 136903761928345) (lf 136903761928345)) (node (lf 9445854497302006923448) (lf 999895883695505456) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 2483200005) (lf 3227907) (lf 140747018862606) (lf 2483200005)) (node (lf 8412526040113757855876) (lf 954855489308098600) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341855) (lf 123158187999296) (lf 8523341855) (lf 8523341855)) (node (lf 9445746396616225063072) (lf 1466508) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 10134659219) (lf 3522869) (lf 8781442897289941483546) (lf 10134659219)) (node (lf 33538124898341) (lf 963877534721294388) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933166964745) (lf 9371954879332323426328) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638012073) (lf 6051171642093026263048) (lf 15638012073) (lf 15638012073))) (node (node (lf 119307817394313) (lf 3309935) (lf 103365099356196) (lf 119307817394313)) (node (lf 864788446912544936) (lf 963886877818667092) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9076798002144061571222) (lf 8264952087519248678956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389599349) (lf 8560289124092278980616) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218076303) (lf 878296495538143256) (lf 1044949476047650886) (lf 122606218076303)) (node (lf 12953526425) (lf 136349643374616) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 9298023806540972556346) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619388) (lf 120960775716952) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 13355786375) (lf 3244303) (lf 6493992585651732906004) (lf 13355786375)) (node (lf 57727112241161) (lf 878300894926897196) (lf 57727112241161) (lf 57727112241161)) (node (lf 70922862567457) (lf 136353669906516) (lf 70922862567457) (lf 70922862567457)) (node (lf 1099005867797004452) (lf 16577232932) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 12147925139) (lf 3547567) (lf 130852219371546) (lf 12147925139)) (node (lf 846771849111306380) (lf 954865384912748602) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044953874766045382) (lf 8412490009113151242280) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 17114718443) (lf 8781316786604770230280) (lf 17114718443) (lf 17114718443))) (node (node (lf 12550660251) (lf 3375485) (lf 7969786166841337839658) (lf 12550660251)) (node (lf 134702591025317) (lf 1026938375871692886) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769429) (lf 8412670155297269645356) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549813) (lf 1044916486806503444) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297089471455674392) (lf 1008913529116033048) (lf 130855172161606) (lf 1297089471455674392)) (node (lf 105015911211163) (lf 94569274638376) (lf 105015911211163) (lf 105015911211163)) (node (lf 1576312652513853470) (lf 7896161336625625464904) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70927023595583) (lf 6051198666989325418510) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 92919001325703) (lf 3244315) (lf 7305757411287486660628) (lf 92919001325703)) (node (lf 128105521160357) (lf 1116999921515298860) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115288670369) (lf 139654620758136) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870068535266394278) (lf 13289021510) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10671562903) (lf 3424599) (lf 103364830920736) (lf 10671562903)) (node (lf 131403384971431) (lf 954868683447631936) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 7896071247040891846696) (lf 14295916691) (lf 14295916691)) (node (lf 17248886993) (lf 8560027915313891016712) (lf 17248886993) (lf 17248886993))) (node (node (lf 10805747853) (lf 11543863340) (lf 990900781484392496) (lf 10805747853)) (node (lf 93696104730989123072213014) (lf 1135030264486920288) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 119311441764505) (lf 6862999539014284247086) (lf 119311441764505) (lf 119311441764505)) (node (lf 113643749955258445950943288) (lf 999887087602483232) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2885984291) (lf 810734803673841694) (lf 1153042465382465624) (lf 2885984291)) (node (lf 68723570810925) (lf 105564659515436) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 8412724220483030745172) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 8560009904213916385294) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335431) (lf 17249050873) (lf 972891878251495438) (lf 1335431)) (node (lf 125905692565667) (lf 1144001176099864606) (lf 140753461313646) (lf 125905692565667)) (node (lf 16980091053) (lf 109963242962996) (lf 16980091053) (lf 16980091053)) (node (lf 141302345474265) (lf 12013600776) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 148436083138566) (lf 3260715) (lf 7305631313796454940698) (lf 148436083138566)) (node (lf 129204361732267) (lf 1116999921649516590) (lf 129204361732267) (lf 129204361732267)) (node (lf 1468229559387742214) (lf 9371810764144247308312) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15638257893) (lf 720652915320291336) (lf 15638257893) (lf 15638257893))) (node (node (lf 84122774184073) (lf 3408231) (lf 122056528871456) (lf 84122774184073)) (node (lf 1369129474381430828) (lf 1008916277022687304) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761367) (lf 8486529186987256873000) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 1044949471886901256) (lf 2056439) (lf 2056439))) (node (node (lf 52228882915343) (lf 15436177510) (lf 140749300564016) (lf 52228882915343)) (node (lf 8120639541) (lf 86871619387416) (lf 8120639541) (lf 8120639541)) (node (lf 9150562459341049888920) (lf 9297996781644673400884) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 8523833403) (lf 12617613372) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 7969687075554907602964) (lf 10000343173)) (node (lf 6912598055) (lf 1008913530189774888) (lf 6912598055) (lf 6912598055)) (node (lf 17114341567) (lf 138551351017536) (lf 17114341567) (lf 17114341567)) (node (lf 15772459235) (lf 114361222938638) (lf 15772459235) (lf 15772459235))) (node (node (lf 14161240211) (lf 3522871) (lf 972891879056801818) (lf 14161240211)) (node (lf 97318390292621) (lf 1026927929504596020) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028745) (lf 7084324430306089467934) (lf 7047028745) (lf 7047028745)) (node (lf 16846282987) (lf 8559928836122088685576) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969714099905612644488) (lf 3391859) (lf 1044949473765949476) (lf 7969714099905612644488)) (node (lf 1482931) (lf 1026937272601968724) (lf 1482931) (lf 1482931)) (node (lf 1777753) (lf 8412553061706957799468) (lf 1777753) (lf 1777753)) (node (lf 8389566565) (lf 140746616209416) (lf 8389566565) (lf 8389566565))) (node (node (lf 7010483411371519295630) (lf 878300893584719896) (lf 8191327255104513048646) (lf 7010483411371519295630)) (node (lf 16711622809) (lf 95668115193886) (lf 16711622809) (lf 16711622809)) (node (lf 16980353243) (lf 8265042170506912530496) (lf 16980353243) (lf 16980353243)) (node (lf 139105067049149) (lf 127558113919080) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 8191093040436098662420) (lf 13355901063)) (node (lf 57727649128457) (lf 900814492802809900) (lf 57727649128457) (lf 57727649128457)) (node (lf 96718788228421268288241696) (lf 138552827412566) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134155989721252) (lf 12013879338) (lf 134155989721252) (lf 134155989721252))) (node (node (lf 14295441557) (lf 3293509) (lf 990882088712699936) (lf 14295441557)) (node (lf 61026184060971) (lf 1008908580441292858) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769480) (lf 7084333443002902364200) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114718383) (lf 8559982879317617229832) (lf 17114718383) (lf 17114718383))) (node (node (lf 120409073901723) (lf 3359103) (lf 108863060230186) (lf 120409073901723)) (node (lf 134702322458773) (lf 1117010368419266646) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426865689) (lf 8412724198492798189612) (lf 66526426865689) (lf 66526426865689)) (node (lf 9298276040562678857908) (lf 792718206208180250) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10805829785) (lf 1035935126880305176) (lf 1802448) (lf 10805829785)) (node (lf 9224218816401005428890) (lf 105564391079976) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195679) (lf 8486466154184659615816) (lf 123710025195679) (lf 123710025195679)) (node (lf 115457138711701987074490430) (lf 8559955861018387841038) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 110512261111941) (lf 3359007) (lf 8560181044298291658772) (lf 110512261111941)) (node (lf 128105521160329) (lf 1144021519279570988) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602264933595545776) (lf 7822176175558769311768) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1908841) (lf 14496981080) (lf 1908841) (lf 1908841))) (node (node (lf 14429642899) (lf 3178841) (lf 8560181050895361425440) (lf 14429642899)) (node (lf 131403384938639) (lf 1008911878976176192) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 9298023796645367906344) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753462165712) (lf 93467615510536) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14832377997) (lf 12080734260) (lf 120960239140912) (lf 14832377997)) (node (lf 1515671) (lf 1035953271707844708) (lf 1515671) (lf 1515671)) (node (lf 136903762043081) (lf 7084387489496965791790) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956283625) (lf 891802895568650276) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11476983971) (lf 864777999202385950) (lf 127557845188696) (lf 11476983971)) (node (lf 106115557187765) (lf 123156845821996) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010280481) (lf 8486511197877514797142) (lf 70925010280481) (lf 70925010280481)) (node (lf 70927023808609) (lf 90169483231246) (lf 70927023808609) (lf 70927023808609)))))) (node (node (node (node (node (lf 155655) (lf 70926889394241) (lf 990888684574605326) (lf 155655)) (node (lf 29140078370853) (lf 963857191004717086) (lf 14899970142) (lf 29140078370853)) (node (lf 139100906021037) (lf 139649520484396) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025212121) (lf 9372063005305799114848) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 7379454317793297612932) (lf 3195173) (lf 8560262109091584475156) (lf 7379454317793297612932)) (node (lf 8560118009301034123400) (lf 900827139535339566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1630403) (lf 6641602569237720039448) (lf 1630403) (lf 1630403)) (node (lf 66527500754985) (lf 1112516666208354398) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1253401) (lf 3277151) (lf 990910676015448096) (lf 1253401)) (node (lf 8781505959783715651726) (lf 1035935129564659776) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530389) (lf 9371846801737359360040) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753059315888) (lf 96766150443016) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 14832607373) (lf 13087801408) (lf 8560262124484747264048) (lf 14832607373)) (node (lf 1564839) (lf 1144039662764933220) (lf 1564839) (lf 1564839)) (node (lf 123709622493337) (lf 9150449847353957941294) (lf 123709622493337) (lf 123709622493337)) (node (lf 141303956185305) (lf 1044928581434409002) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1335443) (lf 17249018081) (lf 8560262105793049591822) (lf 1335443)) (node (lf 125905424130181) (lf 810740301231980584) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592287) (lf 123157785346106) (lf 4362592287) (lf 4362592287)) (node (lf 141302345441489) (lf 135800424595488) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 86871016292486) (lf 3309873) (lf 90170288537626) (lf 86871016292486)) (node (lf 8633859947400709554314) (lf 837768496066019380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035937878814244998) (lf 8412670144302153367576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712016101) (lf 972854494453497864) (lf 16712016101) (lf 16712016101))) (node (node (lf 88520954912905) (lf 3211625) (lf 6936741473815424745508) (lf 88520954912905)) (node (lf 106114751783081) (lf 1035937878545055816) (lf 106114751783081) (lf 106114751783081)) (node (lf 122610110881991) (lf 9371981909726180720680) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056403) (lf 8560262102494514708488) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326807) (lf 16913031292) (lf 14765490236) (lf 122606352326807)) (node (lf 8120639529) (lf 105563317338136) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 7822320306140008218676) (lf 16846135515) (lf 16846135515)) (node (lf 17114816747) (lf 13288702022) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1105927) (lf 3211529) (lf 6493974571253223391252) (lf 1105927)) (node (lf 11745419427) (lf 1116999921246863400) (lf 11745419427) (lf 11745419427)) (node (lf 17114325167) (lf 126457259802696) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 1112507865954451488) (lf 1876069) (lf 1876069))) (node (node (lf 10182981044251920580612) (lf 3195197) (lf 118757591285786) (lf 10182981044251920580612)) (node (lf 97318390243469) (lf 1135014320561684532) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906183) (lf 8412580075608140677150) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 7305577260705321746440) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 3424633) (lf 999920074561929252) (lf 1269787)) (node (lf 33538661720085) (lf 1135023663659057236) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348809) (lf 9150449846254446313516) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852433461) (lf 720657313635237908) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140077751713934) (lf 900803497686532120) (lf 999920076843630662) (lf 8191210140077751713934)) (node (lf 67623924883483) (lf 116558836432926) (lf 67623924883483) (lf 67623924883483)) (node (lf 1135030266232520916) (lf 9150593972437638709312) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153060609606975708) (lf 1153043559793819742) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 40134926082057) (lf 3375385) (lf 8560054943508725055508) (lf 40134926082057)) (node (lf 92919941079177) (lf 963877534184423468) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744817) (lf 138553498501216) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214782563847118569510) (lf 135804451520572) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 14295670933) (lf 3293511) (lf 8781415878990712094752) (lf 14295670933)) (node (lf 97318524510375) (lf 1116999922454822970) (lf 97318524510375) (lf 97318524510375)) (node (lf 1794187) (lf 7084360464600666636328) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983726) (lf 8560009900915381501960) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14832378011) (lf 3539327) (lf 122057199960106) (lf 14832378011)) (node (lf 9002857884217955877012) (lf 1026943869671735392) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297584173128) (lf 9150611975841031946284) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2040055) (lf 1044919785341386778) (lf 2040055) (lf 2040055))) (node (node (lf 123708011454623) (lf 1143997877564981272) (lf 1071984268622545000) (lf 123708011454623)) (node (lf 68723839311931) (lf 125355600674856) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612319) (lf 9150611991234194735176) (lf 140202699612319) (lf 140202699612319)) (node (lf 140204578824415) (lf 7969687072256372719630) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1106053) (lf 141304359002337) (lf 7305757407988951777294) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 1026907585788018718) (lf 17181671552) (lf 88253503491431971867082756)) (node (lf 139101174472885) (lf 109962840309806) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025179345) (lf 666607519627640840) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1171595) (lf 3375401) (lf 14765162516) (lf 1171595)) (node (lf 32438747504683) (lf 963877534318641198) (lf 32438747504683) (lf 32438747504683)) (node (lf 6778691657) (lf 8264916047727113371672) (lf 6778691657) (lf 6778691657)) (node (lf 57731139051561) (lf 16577790056) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 48930482233353) (lf 3440993) (lf 8781623044573571514400) (lf 48930482233353)) (node (lf 26941189365801) (lf 1135014321366990912) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704738771093) (lf 8265105207707556298792) (lf 134704738771093) (lf 134704738771093)) (node (lf 811091) (lf 990900778800037896) (lf 811091) (lf 811091))) (node (node (lf 990895282853200012) (lf 14228676692) (lf 1044956071641022512) (lf 990895282853200012)) (node (lf 2023591) (lf 1144040758518464614) (lf 2023591) (lf 2023591)) (node (lf 136904298930377) (lf 8412616113201252728878) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854497302812360888) (lf 114361021595696) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1409359877) (lf 9482770506747171569856) (lf 122055320911886) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 878307491728326696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341883) (lf 109964048269376) (lf 8523341883) (lf 8523341883)) (node (lf 9445746397716005191840) (lf 135804182691928) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1204243) (lf 3424565) (lf 8191147086930162090010) (lf 1204243)) (node (lf 1417261) (lf 954862086377865268) (lf 1417261) (lf 1417261)) (node (lf 7047028807) (lf 9150548914451132366872) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899561) (lf 1152998479548645384) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 119307280490633) (lf 3244399) (lf 96768029491236) (lf 119307280490633)) (node (lf 11879686313) (lf 1135017070347386952) (lf 11879686313) (lf 11879686313)) (node (lf 122609976631447) (lf 7379481350381815316524) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 1044956068956667912) (lf 1728691) (lf 1728691))) (node (node (lf 87421577519247) (lf 878288798956634136) (lf 140750105870396) (lf 87421577519247)) (node (lf 12416622745) (lf 123155503644696) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 7822284280641524072506) (lf 14967070875) (lf 14967070875)) (node (lf 16846119099) (lf 127557308612712) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9597689991) (lf 3326217) (lf 990879888884105236) (lf 9597689991)) (node (lf 15503515783) (lf 1144021519011135528) (lf 15503515783) (lf 15503515783)) (node (lf 35738222010417) (lf 117661971955796) (lf 35738222010417) (lf 35738222010417)) (node (lf 128108474425509) (lf 846775147242684452) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 10268876947) (lf 3408193) (lf 122056126218266) (lf 10268876947)) (node (lf 846773498580123812) (lf 878307492936286266) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119311039013001) (lf 6862963506918730334248) (lf 119311039013001) (lf 119311039013001)) (node (lf 201219084509230) (lf 8191020976244990836744) (lf 201219084509230) (lf 201219084509230))) (node (node (lf 155035032051730) (lf 3539321) (lf 127554355527716) (lf 155035032051730)) (node (lf 93091568025196665124454420) (lf 1008923973604081750) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106505241) (lf 9371846803936382615596) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712114357) (lf 972858892768444436) (lf 16712114357) (lf 16712114357))) (node (node (lf 53330676293663) (lf 963853892469833752) (lf 122059079008326) (lf 53330676293663)) (node (lf 105016045559979) (lf 136350046027806) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701855) (lf 9298276011418640646208) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153060609204125884) (lf 15973056622) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 79791760605869319544422404) (lf 3522841) (lf 990888684977258516) (lf 79791760605869319544422404)) (node (lf 101716705222821) (lf 1026927928967725100) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728441) (lf 138553766936676) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407143526599) (lf 1071960077420576828) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5838675991) (lf 3539285) (lf 8191147090228696973344) (lf 5838675991)) (node (lf 105015240155279) (lf 1144021520219095098) (lf 105015240155279) (lf 105015240155279)) (node (lf 15034097864) (lf 9297996775047603634216) (lf 15034097864) (lf 15034097864)) (node (lf 17248936145) (lf 7305649318299359805448) (lf 17248936145) (lf 17248936145))) (node (node (lf 12684845197) (lf 13087522846) (lf 140748897910826) (lf 12684845197)) (node (lf 516119) (lf 1117015862219309152) (lf 516119) (lf 516119)) (node (lf 123709622509781) (lf 9298276000423524368428) (lf 123709622509781) (lf 123709622509781)) (node (lf 2039929) (lf 792721504743063584) (lf 2039929) (lf 2039929))) (node (node (lf 123708011454617) (lf 878296495940796446) (lf 1044956074325377112) (lf 123708011454617)) (node (lf 35738221977645) (lf 139649252048936) (lf 35738221977645) (lf 35738221977645)) (node (lf 1144037465621479582) (lf 8265105231896812109908) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9445881521099733975230) (lf 7305631307199385174030) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597573) (lf 17249067233) (lf 990900779202691086) (lf 1597573)) (node (lf 99517145063587) (lf 1116999920575774750) (lf 140752387571806) (lf 99517145063587)) (node (lf 12685058221) (lf 126455514972206) (lf 12685058221) (lf 12685058221)) (node (lf 123710025113761) (lf 891787497708085256) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 94567463469188) (lf 3162411) (lf 127553281785876) (lf 94567463469188)) (node (lf 1342104577746755618) (lf 1035923581135798318) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1468229559387750471) (lf 9371756720948718764056) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 13282128667113555558440) (lf 17181335680) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84628054252200188107210760) (lf 3391845) (lf 1071977668331552800) (lf 84628054252200188107210760)) (node (lf 11215908654132681343016) (lf 954873085252239432) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098997070630109332) (lf 9150593959243499175976) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007267) (lf 8781541966586139164680) (lf 2007267) (lf 2007267))) (node (node (lf 18144022454287) (lf 15033983072) (lf 127555160834096) (lf 18144022454287)) (node (lf 4362543157) (lf 1144050657881211000) (lf 4362543157) (lf 4362543157)) (node (lf 9150593986187843240136) (lf 9298276001523035996206) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2056315) (lf 1044931879969292336) (lf 2056315) (lf 2056315)))) (node (node (node (lf 172037) (lf 3260675) (lf 6493947549655459119124) (lf 172037)) (node (lf 1368103) (lf 954870334661230632) (lf 1368103) (lf 1368103)) (node (lf 12953575611) (lf 125357211287616) (lf 12953575611) (lf 12953575611)) (node (lf 1859683) (lf 2023564) (lf 1859683) (lf 1859683))) (node (node (lf 10403094675) (lf 3359031) (lf 103364428267546) (lf 10403094675)) (node (lf 33538393350181) (lf 1008905281906409524) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259986953) (lf 9150611964845915668504) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835670185) (lf 7305550239107557474312) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 119309428072601) (lf 3342703) (lf 936857585150640164) (lf 119309428072601)) (node (lf 1466419) (lf 963886881576763476) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 9150395803058917769260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131109) (lf 122054918258696) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365592731) (lf 783709907374686232) (lf 13960265798) (lf 122608365592731)) (node (lf 16711688377) (lf 138548666662936) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 9371810782835944980538) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619388) (lf 1044953870201847896) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 10134610055) (lf 3260687) (lf 6936714443421567451156) (lf 10134610055)) (node (lf 26940786647049) (lf 878304193461829676) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862469153) (lf 123159664394326) (lf 70922862469153) (lf 70922862469153)) (node (lf 127558718603428) (lf 1153019921904435236) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 14295408787) (lf 3178821) (lf 140747824168986) (lf 14295408787)) (node (lf 846773498580074636) (lf 954870335869190202) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 972891882211819656) (lf 8486276985408123666472) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040943791) (lf 9445399573259522048008) (lf 16040943791) (lf 16040943791))) (node (node (lf 14698143899) (lf 3391869) (lf 8560081977201117233194) (lf 14698143899)) (node (lf 134702591025301) (lf 1035945571368353878) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332377) (lf 9150539918246993887276) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443547861) (lf 9933258772) (lf 16443547861) (lf 16443547861))) (node (node (lf 1297089473536073758) (lf 1026904287253135384) (lf 14497218648) (lf 1297089473536073758)) (node (lf 7010609527555859234970) (lf 95668786282536) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1576329145255452702) (lf 8265096218100487585864) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 115457138711704186634747998) (lf 6493920524759159963662) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 110511187370119) (lf 3277083) (lf 7969840197942238478356) (lf 110511187370119)) (node (lf 128104447385737) (lf 1135001673426501676) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197695665) (lf 139654889193596) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076843046387410583718) (lf 16577511494) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10268893319) (lf 3473751) (lf 7969885240535582031904) (lf 10268893319)) (node (lf 105015105904783) (lf 954870336271843392) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698602707) (lf 8265006128515753967656) (lf 14698602707) (lf 14698602707)) (node (lf 17248886961) (lf 90169080578056) (lf 17248886961) (lf 17248886961))) (node (node (lf 12684894357) (lf 13087637548) (lf 8560181059691454447664) (lf 12684894357)) (node (lf 1515699) (lf 1144037459983581280) (lf 1515699) (lf 1515699)) (node (lf 123709622509769) (lf 7084360467899201519662) (lf 123709622509769) (lf 123709622509769)) (node (lf 113643749955258445950812216) (lf 10738565152) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 11208532131) (lf 878300893987373086) (lf 8560289168072744091736) (lf 11208532131)) (node (lf 11658630518499585720364) (lf 109962706092076) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 70925010329689) (lf 9150593983432754987092) (lf 70925010329689) (lf 70925010329689)) (node (lf 70927023841401) (lf 87970459942926) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 1597575) (lf 141304224751841) (lf 1044949472289554446) (lf 1597575)) (node (lf 99517413531813) (lf 1144021518340046878) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 117659824472116) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123709890961569) (lf 1153019920025387016) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 148437156880390) (lf 3309867) (lf 7969714100451206758426) (lf 148437156880390)) (node (lf 102816082649251) (lf 1135002772938129454) (lf 102816082649251) (lf 102816082649251)) (node (lf 127008023060679) (lf 7822320290746845429784) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659625) (lf 738667313829806088) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 119307280507029) (lf 3424615) (lf 127554087092256) (lf 119307280507029)) (node (lf 1369129474381430824) (lf 1008916280780783688) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 52232775721031) (lf 9150611973642008690728) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 13959757832) (lf 2023651) (lf 2023651))) (node (node (lf 86441664369572614550765582) (lf 15436636262) (lf 108864268189756) (lf 86441664369572614550765582)) (node (lf 4362543145) (lf 92369177608216) (lf 4362543145) (lf 4362543145)) (node (lf 9150593986187843141784) (lf 8265006135112823734324) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114833147) (lf 114362497990726) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 990876590349172756) (lf 11074084997)) (node (lf 11342766243) (lf 1026913083346157608) (lf 11342766243) (lf 11342766243)) (node (lf 12819325103) (lf 139650862661696) (lf 12819325103) (lf 12819325103)) (node (lf 15772475619) (lf 12013649934) (lf 15772475619) (lf 15772475619))) (node (node (lf 7748434236364146507923) (lf 3359035) (lf 999913476821073946) (lf 7748434236364146507923)) (node (lf 103915460059301) (lf 1035926879670681652) (lf 103915460059301) (lf 103915460059301)) (node (lf 57730333745161) (lf 8264916051025648255006) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 78074452492296) (lf 16040943787) (lf 16040943787))) (node (node (lf 7969822190145161576596) (lf 3539315) (lf 13959987236) (lf 7969822190145161576596)) (node (lf 1532083) (lf 1026937276360065108) (lf 1532083) (lf 1532083)) (node (lf 53332287348821) (lf 9297996777246626889772) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566549) (lf 792711609138413582) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191075032088930599054) (lf 837753102903230488) (lf 8560262136579375169606) (lf 8191075032088930599054)) (node (lf 9150449853405299277976) (lf 98966650126366) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 9150485886046581620800) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 1802380) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13356032135) (lf 3195157) (lf 8560027921910960783380) (lf 13356032135)) (node (lf 89464347826477860678582308) (lf 900827139401121836) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 96718788228421268019740704) (lf 139652339056726) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 16577282090) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 3162439) (lf 90170691190816) (lf 99516071190661)) (node (lf 61026184060943) (lf 1008913531397734458) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874766045320) (lf 8412499016312405999656) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 140203773485287) (lf 84671522357256) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 8043618172539877081226) (lf 3383707) (lf 13960036394) (lf 8043618172539877081226)) (node (lf 6936804533563976614036) (lf 1135024763170685014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526963769417) (lf 8486511174787770613804) (lf 66526963769417) (lf 66526963769417)) (node (lf 991351) (lf 891797398010511386) (lf 991351) (lf 991351))) (node (node (lf 12953329823) (lf 1116976279800709144) (lf 140752254009472) (lf 12953329823)) (node (lf 9224227823600260169882) (lf 109962437656616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862871) (lf 9371909869724328706120) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457101795695841518534718) (lf 81373390077966) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 110512261243017) (lf 3178785) (lf 108861583835156) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 810743599766863918) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595545760) (lf 8264898033328603856920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500755045) (lf 16577658968) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10671546503) (lf 3211609) (lf 108862389141536) (lf 10671546503)) (node (lf 131404458745999) (lf 1008913531800387648) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 9371810772940340330536) (lf 1744981) (lf 1744981)) (node (lf 140753462165680) (lf 7305703361494888349704) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 14832607393) (lf 13087703092) (lf 1044949474571255856) (lf 14832607393)) (node (lf 2023609) (lf 1117018065000661092) (lf 2023609) (lf 2023609)) (node (lf 119311441666201) (lf 7822257252446690033710) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303956283609) (lf 999889286625738788) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15235113123) (lf 878307491057238046) (lf 8781695132953935151192) (lf 15235113123)) (node (lf 12953559227) (lf 125355869110316) (lf 12953559227) (lf 12953559227)) (node (lf 1585337444088922200) (lf 9150593984532266614870) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 70927023808577) (lf 990885386039672846) (lf 70927023808577) (lf 70927023808577)))))) (node (node (node (node (node (lf 286727) (lf 70926620958785) (lf 8191147080333092323342) (lf 286727)) (node (lf 55528357437477) (lf 963877533244899358) (lf 15571058792) (lf 55528357437477)) (node (lf 16980091067) (lf 98967723868206) (lf 16980091067) (lf 16980091067)) (node (lf 123710025212113) (lf 9372081019704308629600) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 900812294652502150) (lf 3227941) (lf 118757188632596) (lf 900812294652502150)) (node (lf 8560118009301034107016) (lf 954858787842981934) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1728707) (lf 6862963498122637312024) (lf 1728707) (lf 1728707)) (node (lf 57731273269289) (lf 14899634270) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 18143619751945) (lf 3318163) (lf 8191327234213792120864) (lf 18143619751945)) (node (lf 8781505959783715618958) (lf 1116998270033264704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785941) (lf 7896161319033439420456) (lf 121510330785941) (lf 121510330785941)) (node (lf 958547) (lf 103363220307976) (lf 958547) (lf 958547))) (node (node (lf 846764701211852940) (lf 13422911560) (lf 118759067680816) (lf 846764701211852940)) (node (lf 1564823) (lf 1117019164512288870) (lf 1564823) (lf 1564823)) (node (lf 136903762026697) (lf 9298023799943902789678) (lf 136903762026697) (lf 136903762026697)) (node (lf 141303956185273) (lf 11409653802) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597587) (lf 17249018049) (lf 118756785979406) (lf 1597587)) (node (lf 125906229502117) (lf 878300894658461736) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 125356808634426) (lf 8523358271) (lf 8523358271)) (node (lf 123709622460577) (lf 98418102992944) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 95667109314694) (lf 3326257) (lf 93468823470106) (lf 95667109314694)) (node (lf 8633913991695816810634) (lf 864790093830291508) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1035945575395639430) (lf 9150539907251877609496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241481) (lf 999876092217769992) (lf 15638241481) (lf 15638241481))) (node (node (lf 101715631349909) (lf 3309929) (lf 93469494558756) (lf 101715631349909)) (node (lf 11879702697) (lf 1117002668079775816) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881943) (lf 9298275998224501112872) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 118756383326216) (lf 2056371) (lf 2056371))) (node (node (lf 105014166282383) (lf 17046790270) (lf 122058407919676) (lf 105014166282383)) (node (lf 8120639513) (lf 109961363914776) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 8412670159695316156468) (lf 14832853147) (lf 14832853147)) (node (lf 17114816731) (lf 1153030365654286406) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 1006706695) (lf 3227913) (lf 7305631310497920057364) (lf 1006706695)) (node (lf 15503515811) (lf 1134999474403246120) (lf 15503515811) (lf 15503515811)) (node (lf 17114325151) (lf 136352864600136) (lf 17114325151) (lf 17114325151)) (node (lf 7047258211) (lf 12013797408) (lf 7047258211) (lf 7047258211))) (node (node (lf 10182981059645284720658) (lf 3309885) (lf 1044956070164627482) (lf 10182981059645284720658)) (node (lf 103915728511117) (lf 1144013270727770164) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502125705) (lf 8265042151815214858270) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438291503) (lf 936830095480487944) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1270046982769172498) (lf 3449251) (lf 1044956070835716132) (lf 1270046982769172498)) (node (lf 93091568025198314593337380) (lf 1135023667417153620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769431) (lf 9298023798844391161900) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980582645) (lf 792714907673296916) (lf 16980582645) (lf 16980582645))) (node (node (lf 1318945) (lf 900827138058944536) (lf 1044956073117417542) (lf 1318945)) (node (lf 94905178124558541550665770) (lf 117658348077086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 9298167925027583557696) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975676) (lf 15570403432) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 9740061028098481635332) (lf 3408153) (lf 93468420816916) (lf 9740061028098481635332)) (node (lf 128104447402149) (lf 1008900883859898412) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744801) (lf 139653010145376) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108608643271) (lf 1044938479656304700) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7822230218758660702340) (lf 3342663) (lf 7305703374689027883040) (lf 7822230218758660702340)) (node (lf 105015240155307) (lf 1135009370007896122) (lf 105015240155307) (lf 105015240155307)) (node (lf 1925259) (lf 8412526037910170271784) (lf 1925259) (lf 1925259)) (node (lf 17248936169) (lf 87970057289736) (lf 17248936169) (lf 17248936169))) (node (node (lf 10403094669) (lf 10201686040) (lf 127554758180906) (lf 10403094669)) (node (lf 466967) (lf 1026943873429831776) (lf 466967) (lf 466967)) (node (lf 103971162662587912732344344) (lf 9371972904725949218860) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089207) (lf 10335911962) (lf 2089207) (lf 2089207))) (node (node (lf 12953329817) (lf 1144021517937393688) (lf 15973613678) (lf 12953329817)) (node (lf 33539064504365) (lf 126455112319016) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699579551) (lf 9371972920119112007752) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 8559982882616152113166) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1138821) (lf 141304359002305) (lf 990895281644470286) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 1035914785042776094) (lf 127558247841886) (lf 88255274378863047984037892)) (node (lf 12953559213) (lf 116559910174766) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490649) (lf 806234502379896840) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1269899) (lf 3424553) (lf 1153042460819062804) (lf 1269899)) (node (lf 10994520702001000833058) (lf 1008901983371526190) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1459221260487163908) (lf 8412490000317058220056) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 66527500509225) (lf 1153049059969204328) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 84628054144109948558278664) (lf 3490145) (lf 999920074293493792) (lf 84628054144109948558278664)) (node (lf 35737416622125) (lf 1144019867797536832) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206549) (lf 8412679160297501147176) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395718072385586) (lf 8191246156226359771144) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990895282450497676) (lf 14362435670) (lf 14765391920) (lf 990895282450497676)) (node (lf 2023575) (lf 1144040762276560998) (lf 2023575) (lf 2023575)) (node (lf 123709622395033) (lf 9150620984139798331438) (lf 123709622395033) (lf 123709622395033)) (node (lf 9445854497302812229816) (lf 972874285931233328) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 127552879132686) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 900812293779554344) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 116561118134336) (lf 4228243487) (lf 4228243487)) (node (lf 9445746397716005126304) (lf 122057804316766) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1812111379) (lf 3473717) (lf 8560081968405024210970) (lf 1812111379)) (node (lf 26941055131685) (lf 954870335466537012) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528713) (lf 8412724187497681911832) (lf 4899528713) (lf 4899528713)) (node (lf 16712016073) (lf 5460875831733246869512) (lf 16712016073) (lf 16712016073))) (node (node (lf 119309428007061) (lf 3260783) (lf 7969840206738331500580) (lf 119309428007061)) (node (lf 12953460909) (lf 1144024265844047944) (lf 12953460909) (lf 12953460909)) (node (lf 122609976533143) (lf 6862999537914772619308) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 14765064200) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122606218076311) (lf 756688309610414104) (lf 972891882009591878) (lf 122606218076311)) (node (lf 16711622837) (lf 125354526933016) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 8265006138411358617658) (lf 14698569883) (lf 14698569883)) (node (lf 9372081034554964132026) (lf 1704076) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 10134560903) (lf 3162383) (lf 8560009907512451268628) (lf 10134560903)) (node (lf 8486285992611741450374) (lf 878297596391964716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738221944865) (lf 123159530176596) (lf 35738221944865) (lf 35738221944865)) (node (lf 134705812644005) (lf 120958292885540) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 99516071190675) (lf 3440961) (lf 127553684439066) (lf 99516071190675)) (node (lf 792728653582860428) (lf 900822189384204346) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128107132035209) (lf 7379472340983537303592) (lf 128107132035209) (lf 128107132035209)) (node (lf 1648386740300070958) (lf 8559955857719852957704) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1270046982769172498) (lf 3187075) (lf 130852890460196) (lf 1270046982769172498)) (node (lf 103916265447589) (lf 1008923977362178134) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882073) (lf 7896161321232462676012) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980549861) (lf 120956212314132) (lf 16980549861) (lf 16980549861))) (node (node (lf 53330676293657) (lf 963877532842246168) (lf 127556637229126) (lf 53330676293657)) (node (lf 103916399583387) (lf 138549069316126) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364418591) (lf 9372062987713613070400) (lf 69825364418591) (lf 69825364418591)) (node (lf 2089087) (lf 17181016192) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205152083657170950) (lf 3162395) (lf 8560081965106489327636) (lf 9740205152083657170950)) (node (lf 97318121808009) (lf 1035935128222482476) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557105825) (lf 136354877866086) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143297191) (lf 114362498310214) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5838725143) (lf 3359063) (lf 8560081971703559094304) (lf 5838725143)) (node (lf 131403519221903) (lf 900825487919087680) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 7379562412976084877352) (lf 5839167571) (lf 5839167571)) (node (lf 17248936113) (lf 7969732104954111623176) (lf 17248936113) (lf 17248936113))) (node (node (lf 14832328845) (lf 11275427880) (lf 103365904662576) (lf 14832328845)) (node (lf 319511) (lf 1117015865977405536) (lf 319511) (lf 319511)) (node (lf 119311441764553) (lf 9372062976718496792620) (lf 119311441764553) (lf 119311441764553)) (node (lf 70926621024345) (lf 114359947853856) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1008911880453079192) (lf 783713205909569566) (lf 14765719640) (lf 1008911880453079192)) (node (lf 68723839311925) (lf 98967589650476) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144037465621446814) (lf 8412679184486756958292) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9445881518900173848766) (lf 7969714093854136991758) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1138823) (lf 17249067201) (lf 8560181040999756775438) (lf 1138823)) (node (lf 125905424130211) (lf 1134993976845107230) (lf 130857453863016) (lf 125905424130211)) (node (lf 139100905971885) (lf 102266661453876) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490593) (lf 1044933528968298504) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1171471) (lf 3195179) (lf 130851816718356) (lf 1171471)) (node (lf 96218878664867) (lf 1035935128356700206) (lf 96218878664867) (lf 96218878664867)) (node (lf 1468220762355195910) (lf 7896044216647034552344) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 13282196222757367775272) (lf 17181892736) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 84628054252200188107194376) (lf 3457381) (lf 1153042461624369184) (lf 84628054252200188107194376)) (node (lf 11215908654132681343016) (lf 963880280748900424) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098999269653364884) (lf 9298167911833444024360) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007251) (lf 9445624753240890982408) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165851) (lf 15301959780) (lf 8781695110963702595632) (lf 52229017165851)) (node (lf 3825639465) (lf 1144052853146370172) (lf 3825639465) (lf 3825639465)) (node (lf 8265118743802991411352) (lf 7084387492795500675124) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 8523849851) (lf 11812306992) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 303109) (lf 3318163) (lf 7305604288900155785236) (lf 303109)) (node (lf 3154452519) (lf 963862688562855976) (lf 3154452519) (lf 3154452519)) (node (lf 12953575599) (lf 126456722931776) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 806241099852414990) (lf 6913040483) (lf 6913040483))) (node (node (lf 14161191059) (lf 3408183) (lf 8560181047596826542106) (lf 14161191059)) (node (lf 97318390292645) (lf 1008913530995081268) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047159881) (lf 9372080980121890029592) (lf 7047159881) (lf 7047159881)) (node (lf 9150634525732254580904) (lf 936826796945555464) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 119309428007049) (lf 3482023) (lf 108862657576996) (lf 119309428007049)) (node (lf 434227) (lf 1008922874092453972) (lf 434227) (lf 434227)) (node (lf 9076798002144061472918) (lf 9297969755648862617644) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131093) (lf 127552476479496) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218043535) (lf 878297595049787416) (lf 1071971073811923014) (lf 122606218043535)) (node (lf 12416524441) (lf 139648178307096) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 9298167921729048674362) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224768221) (lf 14496661592) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 11208351879) (lf 3293455) (lf 7969732111551181389844) (lf 11208351879)) (node (lf 57727649128485) (lf 864785695783780396) (lf 57727649128485) (lf 57727649128485)) (node (lf 96716463925156082222497824) (lf 125358687682646) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1099005867797004452) (lf 806241101731463210) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10268876933) (lf 3195205) (lf 6493992592248802672672) (lf 10268876933)) (node (lf 1433647) (lf 963872584167505978) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747592) (lf 9150359772062875484200) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17114718439) (lf 5903651732698609958920) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550627475) (lf 3416479) (lf 96768432144426) (lf 12550627475)) (node (lf 103915996881045) (lf 1035945575126450262) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865737) (lf 8412679162496524402732) (lf 66526426865737) (lf 66526426865737)) (node (lf 16443547829) (lf 738675010679635994) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625756967207516225560) (lf 1026927927625547800) (lf 122060556337246) (lf 10625756967207516225560)) (node (lf 9224227824150620029098) (lf 98967321215016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913288357932668993566) (lf 8412670170690432434248) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 115457138711704186634747966) (lf 7305577264003856629774) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 92919001325701) (lf 3293467) (lf 103364025614356) (lf 92919001325701)) (node (lf 101716705222793) (lf 1135014320024813612) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197695649) (lf 8412426949922274918424) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266164902) (lf 1704115) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14429659287) (lf 3490135) (lf 990900780410650656) (lf 14429659287)) (node (lf 131404458746027) (lf 963875882702389312) (lf 131404458746027) (lf 131404458746027)) (node (lf 14430134419) (lf 8486367057400671240232) (lf 14430134419) (lf 14430134419)) (node (lf 15638077617) (lf 7305676339897124077576) (lf 15638077617) (lf 15638077617))) (node (node (lf 14832378005) (lf 11678081070) (lf 108863462883376) (lf 14832378005)) (node (lf 1564857) (lf 1144037463741677664) (lf 1564857) (lf 1564857)) (node (lf 136904298930391) (lf 9150395804158429397038) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643491687329514818043960) (lf 1153009474933358624) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11476967587) (lf 837756401438113822) (lf 122060286967896) (lf 11476967587)) (node (lf 11658900736126696767532) (lf 116559775957036) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 53332690018337) (lf 9150611997831264501844) (lf 53332690018337) (lf 53332690018337)) (node (lf 70927023841377) (lf 936838891976294414) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1204363) (lf 141304224751809) (lf 13959806990) (lf 1204363)) (node (lf 95119098552453) (lf 878296496611885096) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 125356405981236) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 98415821291534) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 148437157003279) (lf 3326251) (lf 87971265249306) (lf 148437157003279)) (node (lf 129204361715875) (lf 1135014320159031342) (lf 129204361715875) (lf 129204361715875)) (node (lf 127008023044231) (lf 8412616101106624823320) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712016103) (lf 792710509358350344) (lf 16712016103) (lf 16712016103))) (node (node (lf 88520954929289) (lf 3457383) (lf 130852622024736) (lf 88520954929289)) (node (lf 1369129474381414440) (lf 1026930675532202056) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 103367511432038939215151126) (lf 9371972902526925963304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 1071971069651173384) (lf 2023635) (lf 2023635))) (node (node (lf 88521357615247) (lf 16644137080) (lf 13960183868) (lf 88521357615247)) (node (lf 4362543129) (lf 94568200896536) (lf 4362543129) (lf 4362543129)) (node (lf 9150593986187708924056) (lf 9150449850652492824628) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980599019) (lf 972886380559138886) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 8559982885914686996500) (lf 10000375941)) (node (lf 11745435815) (lf 1026927928699289640) (lf 11745435815) (lf 11745435815)) (node (lf 12819325087) (lf 117661166649416) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 12013699092) (lf 15504007331) (lf 15504007331))) (node (node (lf 1220629) (lf 3391803) (lf 13959905306) (lf 1220629)) (node (lf 95119232770189) (lf 1035935128759353396) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311039013063) (lf 8264925058224903012382) (lf 119311039013063) (lf 119311039013063)) (node (lf 15772442795) (lf 5682263782215928414216) (lf 15772442795) (lf 15772442795))) (node (node (lf 7969822186296669536392) (lf 3252619) (lf 990910676283883556) (lf 7969822186296669536392)) (node (lf 1466531) (lf 1035944471856726100) (lf 1466531) (lf 1466531)) (node (lf 48934106603593) (lf 7379562415175108132908) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389566517) (lf 114358739894286) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104918) (lf 878304192119652376) (lf 118760544075846) (lf 8191210140627843104918)) (node (lf 1531963) (lf 102265185058846) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 9298059838636526469184) (lf 15101305045) (lf 15101305045)) (node (lf 141304224719037) (lf 140752253452416) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 7305658333200028598407) (lf 3227925) (lf 90169885884436) (lf 7305658333200028598407)) (node (lf 89464347826474012186542088) (lf 954857688331354156) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691421857) (lf 125359358771296) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029942616135) (lf 891811144321777712) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117110136316053) (lf 3211591) (lf 936842191719186464) (lf 117110136316053)) (node (lf 25841409253391) (lf 1026927929907249210) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794243) (lf 9150368779262130241576) (lf 1794243) (lf 1794243)) (node (lf 131407411994799) (lf 7969714090555602108424) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10805797013) (lf 3408255) (lf 118758665027626) (lf 10805797013)) (node (lf 9002857885867424759972) (lf 1135024766928781398) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287234073) (lf 9150593961442522431532) (lf 53332287234073) (lf 53332287234073)) (node (lf 1040503) (lf 114359545200666) (lf 1040503) (lf 1040503))) (node (node (lf 15100813471) (lf 1116999920173121560) (lf 1044957173300133982) (lf 15100813471)) (node (lf 1548349) (lf 116559507521576) (lf 1548349) (lf 1548349)) (node (lf 123710025162911) (lf 8412724213885960978504) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358985951) (lf 9445399576558056931342) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 756688309476966532) (lf 3211553) (lf 972891878654148628) (lf 756688309476966532)) (node (lf 8560118009301034123428) (lf 878300895061114926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445602264933595480224) (lf 8412471985918548705304) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731273498697) (lf 135804586000478) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14429708439) (lf 3277145) (lf 120960239009824) (lf 14429708439)) (node (lf 7010555477762724118670) (lf 1026926277485690944) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385237) (lf 8412616109902717845544) (lf 5973385237) (lf 5973385237)) (node (lf 130857454665904) (lf 7969786148149640167432) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 12684796045) (lf 12483387450) (lf 13960085552) (lf 12684796045)) (node (lf 1564851) (lf 1135032459752079460) (lf 1564851) (lf 1564851)) (node (lf 136903762043033) (lf 9150422825756193669166) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956283577) (lf 11007000612) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 8338730055520019054755) (lf 900806796221415454) (lf 130856380121176) (lf 8338730055520019054755)) (node (lf 139101174472891) (lf 126455380754476) (lf 139101174472891) (lf 139101174472891)) (node (lf 12987084341976450662432) (lf 9371954913417183887446) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 70927023611969) (lf 93468018163726) (lf 70927023611969) (lf 70927023611969)))))))
set_option maxRecDepth 524288 in
private def p36688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b3c3468aff25bf18e432852d7801e005c1dd857b010a15dc182896f25b24b5497380c10e8a007c1d780e707260dec1bc83770eca023c04680230a764b5c39186750ce64a2c0e292df0dae4b8296fcb1b25be2822970c8050ffe21ac3d18b96a5b34b5400f800f075e0eec073837b06ee023c04692d9038a4b8296bc37706ea024404783dd0aee0c144b792d525ce03043a2839306f2023429d92d710d62b6c32d8237151e0c2636c830890d70cdc3ff81cf15d604441f0886b069220f445852d786ee1d9496b52e787760ed41bb8765138227644e6857725cb274495b87ff13ca1e7496bc6d70fd54b5600f800f075e0eec07383b506ee0dd4048808f04724b5432d92d725c70ddc1ba8091011e2b5c1ee87a90f462d843fc8b5ca5c3005c00789d916aa283c060857b010a2c8c96fc06525794b6600f800f075e0eec073801725b227645aa80c10af614940428b2325bb019476792db895a3b1296cc01f001e0ebc1dd80e7076a0ddc1ba8091011e08e496a865b25b24b5e2bb92d7137a4adc3d183dca5af030496b52d986f60ddc1ba84e50122023c0468ad707ba1ea42f485f10c2206ea96bc3bb06ee0dd4048808f002e003c2bd8577010a4b4c58d8acf0ffe0f743d48b2ea5ab0eec1da8017001e2bdc4e0857b0182021457792d380ca1a1c767465b8e8a0cdc1dd8783072610841f08373116a21044548349068e030410082090cb62752968c24b0db219da967c869128e233a966c7470f194b2e95f87eca593104c0c652c78e4e0e42962d21f107e2482960c01f002e149c0d28102a57f1394047808d0046008400b800f0bd6329c0f081ba9daf023c045801f001e102c07381889d633ac40cd8ed6a57b023c0468eaf1d9a066c75f52b98afe17aa957c10307213ad61278390860b3ad437b8eb5255e25dc37583049e3f20f44354305860a267a77cc5e7038929ae19e87670f521cba182c96f060a003c00b86af2572021477c4a5194a2081c1028ab894a329ac1048a5086bf0cec1af436386760d8a77cc091011a3c7c75b82e11df13ad69578eb4a56f27444f0880513814ab603289669dfb1e641e3c339078d3ad695b8eb49def13440414eb5a58a4b0400b800f00fe25dc4cf899b0d4a1abc4cb9283130e3ad424992ad131d3ad6048808d1d6a3bdc16c8efca5731a9435792bc860b1a943578997130e01944b3858b06094abe95786c525721b6495f92c592de4b044cf89670d5e4b0e0328986a5834b044cf86a525794b06357899ea57f267c33d86a50d5e4af44b7899713361d8411c921f1232210444692bf0746259a95fc08b0122097c1008207059e25ca95ec58b130e0c144cb52bb9232257443252b98dd64aba958c20704b94abe95892af256f1a7c4cf52b1933e1abc4c352af8122023418192b1255d4ad64ae88eea5671e743f552b18d4a267a957c4a9061619ec35b83230652266c4b782390ec2265c4c18973073a081c12e888d255a18dc420898f1232124c33152ad8ae20c16246898a86070c0c1c28304a55702440fb82a4a5534a8c06252a79922154c64452a581ee04fa951c8d910c324c443052a189e214521aec33b06b91f363e687130f914a7e19e87a307b54a763b2874919594a6e19e83d4a4931d443e54d0d884611741b98655a492232a31fc7651a19091e3b482470c7e19ca241c6550e2a196a0a1c4ff1fb104ee0a1837b027511fe241837708fd4a6667e8cf50ff633e294bc3b702820e2c141529586ee0e1414152939aae151c6ad52918eaa1942947c81908761fb2946c3b7050911d6020809488cb11d42328390a5171494251492791b61a5441bc837124d4a261d88285250f0e1423d5285876a1e4a47ec56b11ae254447e5283890a1292940c76517270ee43c9451997262db43ff8b068a27144c38b851899631c4c3928510850f090c33b428185020de41434cad87721e42653c0f301e217ac272802a9947328c6538cad0a7a32c293fc0df0a2934461dd87929a1b0eec3c84d079a0e344468a853d1a15341e6838d0d0a823422683c5470aa6341a651d27d19521504651527d8a8e154c650527b811a029a93cc24b0c7219ca93bc7490f1549d65178685164549ce04680a5014e020c04080ff08860edc91a5259896a4962938c08b090a0164251802b09da029c05280f902a2110c2ef81df037d02560458094a4df253c44a526d875211f2162c2c5012949ae0ca92698096026a933c74f0e5d4996017825900d5498e41b889c9117241c4455261a4760a4244bc951112d497e025925d85ba027291dd23b112d496e2d684e8a4b30124035525785b60a4292ac7470f1d494e01b82570c92083a928c2790105493e0418081076e09fa926c3b3090123764a788dca4970dcc454924992ba22d28e1c4af2385491e1378082a48b012c04e480d888e1e744065243929e213a920c11f072148fe4a7886ea47b21c491dc95110a1221e49f8886a4731cf43da490f9222243a91bc4ef0a3d20363b385e1101a1fb206bc0cd01ae00aa91ac76904860e42919c4410f520f6210bc217044a00aa918c3b303ce04f2917c425039a1172371c7670dc648b61258678a457090c33952298afa488a913c5310a7203dc2cf5225872a0cdc10583ed068d488e07b8532a4430e541f08458a43f18dc330521d89ce138410fc213043e00aa3b8c75d0ee1) (ReplayFast.packedGroup 6 0x23c07692d9166e2a1c54592eb0ffe04545a488650f3a21041ee88b515a64b8e2108372a5b72bcc4e092d989de1d1406080ed0226219c96bc8391de723a4280465b8caa161c2c683bb0f060ed41bd837906ee0dd44b7839706860cdc1848765060a02440478021001e14ec96f822f0cb6131c33a872307ba3bcc57989c115fe1d1406080ed0412044c1a592bd9c1a219a779c01f001e0d0c07383970a361394047808d25ca03b496b85e9038a3bcc3ff905b96921d14060886a9de7139428d85e9166e2d945ba8a09018208242e7905a8cb7146c00f800f0686039c1bd8377004208bc32d92e51de64ab636b837906ee1fac39186729de71394047808d0bd2071495687ff166e3bcc50452ad9692286c779c0c12579196e00f800f0686039c57989c115fe03041048ec08cab0eec1da837906ee0dd41a183090ec6146c3b2896f060a008c0108017001e14ec04284a30cb6160c95680ed0caa01945678ef316063ccc11792d915fd3bce03280170046128c1bd837906ee1394047808d25b617a40e28ef31e662da43ff8b8c9e6718e433a4ef386860084007822f1de61a345c187ff16c93bce047808d1d763b6c7998ef30336082450652d984124b6296dc37906ee0dd41cb83370122023c96b8b69039e201408a8b8910ca1e7442083dd0fd622d457086db08422a5411b8372a5af1b5c33b4acf8d0e124c7884655872e0cdc048808f15de2c6c40287ff039e2cac597879d07ba1fac56786d70db610841f08b23150608e418883730caa115a956c51b002e008c25189c1256e27444e287ff13ca1e743f586d713b21a1c24992ad1e21196e184851b002e003c1dd8085076a25bc1a18765060a007c07385970cb6259a969c8cd1c1b255c455465b8046146c00b84a306ee0e5c19b87630a7603b432d8b1315e601945438a8b022a219442088b506e6109c210842516922b4c50185e116bb1ea43f64a8b86f60ddc047808d038e07240dd8a02950f08e411b8b3f25a22a1a32dc51b002e008c25180c125ba261a129c397066e0964129924b06950dc642088b506e50c263b2896f060a008c00f8017001e196c3c683bb075e0c242c185770b1a039c5998ab1139a128c58b808506df030496e4309860a1d9432d878d06120db41b483af07760ed41c9837712de0dbc2c3857b16662ac457b89cd169a1d1406092e3100a1ffc0e783e116ba2d841a4879d11561fac41c86db119a38321b7c3050eca196c3c6830906de0db41d783bb076a0e4c1bb896f002e003c04283710ae22ac457b89cd169a2c5c97188050ffe073c03283e116ba2d843ce87eb0db61b5c5458b5506221a1c22b8261111f233c4a3888e86e31d943c683af07760dec1bb808f011a007c00780e70b2e0dc455a8b3713a22c6c06080eb00ca3b3c9698a0886e31d943c683bb0b2e0ebc1da837b06ee023c04692d706e22a9c4dc87ff01d62b1c77c89f286e3003c00f87650f1a0ebc1dd80e7076a0dec1bb808f011a0dc457989c115de0304075806525da27ea969d2db03890dc6007801f0eca1e341d783bb01ce0dc41b7836d06f60ddc047808d0ffe4b9c07592d314063be45a452e78ffe0eec1c9837706ea1d94048808f25ce27144f286870f3a0f743f587ed137a1b1436d85230bce26d439789ab07c20c4431a81cd08ae198446592ef92ba2462969c08f011a03ac06092d3165e286c03292ed838a3b3c96dc52525b54b4e3ce87eb0fda179c4ff92d30dae283a96bc01f001e039c272808f011a4adc2e280eb25aa4bac06092d71616285c3ff81c50bce2e5a96bc80525ae2bba975cb45100a2bca96acac3100a2a9a32dc96f060a139400b800f0e921d1c3a5874d0cb62ac455c857b0aee15fc0428aa90b8a26e4032868d1e59196e010874d001e1d24117874b0e8e25bc18284e5003e005c32d857b0aee15fc04285c501ce4b54974c9c916762c4c104806525b31a3477952d5a5aa08244ea8b1f01824b5e0328ecaa5ab4b0c4ea89c50d1a451a961c0c120b13ad64f287f713c12d4601080170fd61fb436d86d70a4e3ad232dc0210e9a003c3a4822f0e961d1c389876512de0c142728b5116ba082432d8b4d0b8a20143fb8af716c2451c21d86810fd61b5c5aa465b8e922d44104874b166600843a6800f045e007c00b85910b1a039c4e68085162e03040328ec086131d944b7853b06ee0e4c1da83bb0cb60c242c385710b062c5c57b89cd25c62d34032842107c220143ff81cf16ba2d8408a879d10d21fac41d86db119e38367068a8a861325bc32d83bb076a0e4c1bb83750eca0244047853b061227245998af30af615dc5898b3700ca20143ff81cf168a2d2408a879d10d20f743f5883b15a61b6c467842107c22a1c706c31108ad196e1d783bb076a0e4c1bb83750eca0244047853b13722a9c558857b0aee2aa455a8065100a1ffc0e78ac3158e04543ce886507ba1fac4208aa50db61b5c45a8339084229f455e82370ec20dca184c01f001e0ebc1dd80e7076a25bc00b853b0e8a0c243b092e70182196c2bd80852586383232dc33707260dec1bb808f011a2bdc97183e1069222ac41c88670222071c0e481bb14090c261da837906ee25bc1828091011a4b6496a8af725c6196c11b830915154b56182896f25b24b5497380c1003e003c1d783bb01ce1e0c1da80170af6021496b8aef00ca)) (q (ReplayFast.packedGroup 6 0x13942e2808f01160084007853b055a26e40c3863507be104c1148ac313ca201c5538af314562704587820501820c148218a75839627ea4f2c2ad0042003c114853b14e926e64dc87fb132526e627285c502fa26e44c949d59e3e252a4dcc08f01224a7c1568021001e201c4dc87130f3a292c4f28b0f15d62dfc114903f158e0f9c4ea436586760d924ead055131603044bd49b9811e024494f87c70ea61d3c59589af137226f456989d496570ab4010800f04522b6c5148a25146628f41f380c10416415256dc99712f625fc569c68b07ce2a1a184c2530a76142c2848b2b02fa0c22561c7fb0ffa2bea53acad31471291e36d8302861329d477c8b7f06122b6c40087fb1586291c59b8a4a9587170c56188d086130244047833d06112b0e048808f15862e5c1f3843b25362b9a81fc205166e2b1a56dca3915b62ad41f385c311a13be649c8b3b96762bec3fe8b3716e929d653a89929d6b09843bb8b45912224dc4a44a759002247c5a28a7496ff0cec1d48360923f2cec48f4a758b86024404582d114e92d162e1832f14e92cae047808b1656061a59dc7fb100e2c3c59bc79d0f8d2cae2e18ace94cf295c4038a6695a72ad4543867b0d16120c5b24acf87be24e420788f51572102c4684ab99472200452348d1951623445434a8b956a20045614a87874a1d7419b8739040a29463bb8347138b38344a14939923e2dc44018afa923f20044038b0a91eb299c4008a7491a319ec342868b11a220045b292df16d123465bf92df171121ae0798869888e06ea433c0f3038310e40dd41bd837a0e1c0e0465b8e9e194439187c4860b111c1824655907e234231ac4e5011e022c0c48187083217121e2c457259e04521e1c94710d10c2621a83d4860b023c04680ff1df1094e4cf896f060a008c00b800f0eca0c2428d825306de0f0c2c3858b0e96160c2518aa9137202143c68ab500ca0de41da8acf154e2af43ff86770dae2b1a1e1c30506de094c184851b0eca25bc272808f011a0f0c55a83c50e921e341bb837b076a2a9c96a87ff25b22b1a1e2c36f156a2ab428d8023003e139427d876509ce008429d8ab9078a164c4dc80ed0c6a1e341ba8377076a2a9c96a87ff158e1e7439787eb0dae190a31ac7630eca1c4c3a392d515861fdc563843b0fd61fb436286d70b8e2af491b82390d02487c47a844b926e247a1e2c36f15722ab42468aa887870dbc556851b0046005c00785910b1a021425189b9155201945678abd0786123455c43c38eca1d2479983790f190dbe3b2874d075e1e32129c3090a361d944b783050046008400f8017001e0d0c1e1878d0e921d2c11782530b221634073808509464ba41e289d506de2c7a1e2c209091a2714060905e84a700841a1800f060a1d941e1878d0e9208bc3a587470e621c64389896f072e0cdc18487630122023c12983c508962d1459d87f704122d2421d83dd0fd62b4c36286d707d22cfc1a382390d024b14459444b860a25bc184876507861e3439887490e8e1d2c0108343001e08bc1e2825309ca171438c87130a36007c00b844b16fe1fdc5c1843b0fd61fb436b86db257e093c07389d507224b0c9608a51065e1202225c4e50b8a146c3b2848d0896164c59587f7165e10ec965444b84120d0c00f800f01ce4b0c75a843b0fd6451c34086d713b10f1627285c5001e0d0c00f8b3716ca08242468b1b0b26039c96189d084a7003c1cb8343066e1d8c00f853b078a18d459b8b6516e208241f78347115620e4433848d1636164c07392b701da030482e81110226112c1294635878a0e5c29d880525d62dfc1048635256e164c2468b2a8c6b0cdc07680c1039e0d2c95e8110878b13942e2800f0686007c5798aff04121234577859301ce4b0c95b43c392de0e5c1a183090ec6146c3b2830509ca023c046801f001e14ec1ba837706f60ed43c183bb0caa16342c380e70cb60f145798afb13821d1406080ed0c6a2b2c4358b0f07861e743f685c70bd648dc0dd88ef038e2104432811087872bcc3a284e50122023c2e2908b207a418c1e1825290d71d8c28d84e50f9e172421685e904a6424231ac091011e0f743d187a916161fdc58743c58a36008c00f84e509f6003c1a180e706f60ddc1ba8763150e03b44358b3709de1d1406083c50e4618d456d87a314d62dc43fc8b748c6b1d141cb83370ec6023c046842107c2094c1a48fdb207e22a442088ef246e171c0cd81c514110f161cb83370122023c1ee872f15b618d421083e104a60d24832903f11520f1442089390e1d21ae076837b06f20ddc1ba83970ec6146c048808f039e1ffc54592db07ba21ac9568b4890d7073c07687630e8a0304088886b10ca1fb442085c711de48da96dc0ed0ec61c8c96d867509de030424881110a42416e95a886495171ffc011801f09ca13ec1cb8a8b0e464b6c3a280c120b629ac97052dba5d61e745a4505b900a073c1cb83370e8a0304088886b10ca1e744208b8915ce22d411c92e295171ffc27283970122023c1ee8a8b0bd61fb482d4a8b900a023c04681bb1516268a543c4e5011e0234972465b8612146c01184e50caa161c2c683bb0f060ed41bd837712de0e5c3b28305011e023400b853b0cb6129c96d8a8725cb4adc4e887ff13ca4b663ce87ed0bd606ec545c7c502fa1f1a543c37706ea0e5c19b87630122) (q (ReplayFast.packedGroup 6 0x161429d80bf01b20b4c39b873915590b4e48c875d05a628cc5178a3713d213bc0778ef3107223c44a18521095a1dda169c91912f6005c01184a30eba0cdc3e482d307be0d2445488ab108220e445a89430eee19ec347868b24ea2c5c4ff8b1f0ed23ccc07792d1046a0dcc2178a8285a70cdc3ae82d3069622ac4588839107a250c47587770a021a3c2778b1685a71d74048808b0402081445984ef0a0223a441c89430eee1a3c1698a5a9167024404582d314c51f2619b875d0122022c589868f0eee250c41c88ab06920d2c1ef8201040a0b4c52f436983d215e42c785850eba023c045853b0c0a06340c483df017e036408e891906d228cc5898aad0d1e0cdc39c8777138a0d221b4c9190eba1cdc45988f90f921a3c3bb8941108223bc1b4870d156123e6459873712321d7445488ab108220e4477894306d21ddc3478b1691671cdc48c8a37144a0da419b88f9069220fe41f88b292330e941cd8a248f9328bc55483a50e1b0cdc1a443698b8e1d74047808d246e0d9c1b480ef0f9227fc2f081bb165e10e438647c98e6e1d74047808d12d606ec21c87c90d1e1ddc4a1883911560d244bd48cf8ece1e743f448b78f3a1f1243dcb490ffa2bca3e4c9e9145617843fe8a4a8e1b1ff457747078a02250c330c95711d10b8e047808b03d6102c0c3419d833a0b8c4d3463593aa044a184ca8714f10b8e12982e30fea268a171c30905c610a62e081eb0851115e19d840d07521d4c1b04429811e022c96443358cb62e0a171c983033a094c16fc7fd134d007e047808b003e003c0738419031906761848253116e1e743b38021003e003c29d819d038e1874308928f0fda1fa420f8441088e111436b863505c61f1416f87530e9e27a44fd8a0f13ee280c4f980e7141a08bc34283e101822b9c10489eb08364152171c75d135e27044da89c913b20e9418887370d0a1ddc4a2883b119e115c1ef87cc85bf187431a86c5038e1d7429d83a701d61f143a9874f05be28845198a41147a2894060823b0c6e19f408892bb0cc10b7e3a9874f0f92106c56d8972833b1e740ce87310b821f120cec5c1066a2cdc3ce87670eda1d74048853b0852107c2208445148e1fa42e3860d0bba1c1c4d78a2b145228844f483a714720ce40e4819d108225043868776833b21ec45a819d06e60b7c17190e48e0f1e743b3876d0852291c3f485dd0c1a1114220841f166e1d7429d83a50e0e1c343bb8941108222d448c89ab136a273411b80ef06e524663ce87670fd2177459b8a391231291e1c3879d0ece005c3f386d70c5e13ac94187c50e2e1d4429c859a92330e94222841f0f3a1d9c3ae853b0fd2183438687771282210445a8373046e25da386c67b0df51c1e19b833914ce2a92214c335166e1e743b3875d0a762c6c3f587ed0d8a1b5c36d85c70bba1c1c1d38a390e1a10a419b8a6714f91c36047808b145628a451089e914820ce421081c904760dcc45a884110ca044405f8188866b2cdc3ce8767251e18144de896f0ece4a3c2ee853b148e10ec58d85c70fd61b5c3838a39074e1b142148335066e2b4c1d48a7c88531d7429d870d152a2b845aa823708520dcc45a88b9108220f44a088f70eee48dc3478b3f0b0249d2386c75d0d0a08e43bb8941108222d4477891906e61984386851f15ae10ac5024a7d8eba29f455e8aa5046e10a4342833906e61ddc45a8b6592ba25024dec7310f891c1e3ae89af135626d44ec89bd139a0e9411b84290d0a0ce40778373116a22e4420883d128223dc3bb87070a3d22de45b8b6496d30e943ae8eb496cb094c55ac9a31006260a448c937112122de55a8973116e291c4bb4b3b89020de417f48b784a6259c184843b16360e9c3ae853b12de268c4bf82370e660ce41f58799051a10a41e388bd117e210441c8941116e1ddc1b9868f01da261c2ba898e966f023c04685e103792b4e3b3801f002e1fac3f68b5115a617849574b1b8122023c19e87a907b92ad620789e4947303b40758a0486130c244c949b988221f32184c25310020c244d146358ea21f12184c6350612094c4dc87cc8c6b094c31a8ac314722a2e587880716e928e6129863512720c2429d879d151628e457d8ab50cf61a2c32d8b64956b2b9c5338ab49607233c57fc94712892b9e1f68a869517094c49c879d0122023c29d880714562a2c5538a9d150e0f7c1f3929f15952a763b3867b0d0a1a2c5818aff0dae18e433983850fd52a2e3ce8a678ea61f1231ac30904a614ec31a8a67163620042058b2b148e2a7421d876715720e9431a83df15160cdc39c8205150e0d1c34283fd11522e2457388410dae0a3421488bd0fd61e541e34b1b84a6299c5958ab90a760c2431a83df0eda102c5458a870d162c6c5b285990eaa234258dc7670cf61a3c342868b16362da45b286d70c7212743384b2b96562dd43fa8b70965720043fd8b96948f02440468329148d2b4e01080170dae1b6c1274a6784a60c242098635932620043e689a28613094c272801f001e0c242e28635030605dc073875316760ea423e843b13261fec4d3491f8ff60cbc53c463584a61db4184859909ca1714047808b0c6a26e40c3891f12e62796048808b065e0b4248fcac3123e2dd418281ee923f02440458021001e201c48f8a570ea61d3c11782d29373104c20d8a668c6b094c3b683090b32) (ReplayFast.packedGroup 6 0x257604690049173206445b83b1033a0ea41da83b30726071c4148953140627fc4ae8633133e25bc4bb896712f61d743fa8237085e03ac19b89a706e6177445c85bf131e24444c5854f11ee48da4aec6071441254e515896a905302440468437167520664fb8983105220643f98a2b038e023c045896b134e267c4ff8a030ebe10cc3cb87330c121f644ad895d12a606341ef87b487930ce41e44a2b93ee28ac41589829457071c4fb89c9130528a6047808d144b0dec1bb81ba9393023c04689c893ef27dc510c08b1f21232e047808d01e606ec20f81bd0b8e269c4ea875f0f2e1f644658a0f92ba256a4fbc0230042003c00b89f7141e181430488b703921fe440189a7133e1d9c2ee83bb1a22263c3c786b10d4a1a7c357874d12de08bc4cb84a51336261c4bd8209092644a2507c9f7141b25ac501c08f011a27fc8568195200d27fe047808d032e06647f149f7838e023c0468b37037a182445b87f9134d24e649c8b0693e71d941dc878c93d7003c00b874b0f161e3c26783b9010927a60cd814893cb05f40c186051306259c1d9923113c30e1c24049d986921e3c3c686b103392276483889d05252756047808d01e603640dd897b087e10e44bf92211305235e4a888d6939310e4240837b037526f635a8b92935f110c17f838b0375233e470893f10a522f604d8005029122de0458f98915b071c04780230042003c00b808d115606f42f384470376329c4c981cf12cd22ae4b581cd132507264b581c912cd21ee16c90689073251c456470781821c3232dc95d117918760e689aa878b07240e78a0886d32dc40e789e0866b0cd44c3819d06d20cd400f865b0c2218740e382530a76163c2ba86b30e0e0b7c196830b0042003c3b3879d101a22dc3f68a670e9e107c3e6823107be4a54030896713060e7c51c83c48e0f0da40ce86b3003e189c382465b8c4e0cc44c386b30e09007e19a8369003e13ac4c3401f833a007c2738706803f067419a89d504a60da401180170a7620e42e3860510f6007c5778b2716264a2c32d87fd07422c7c59785dd13ca2c5c59180ef0cfa22d200fc605011e022c00f487b8c0a023c045887b003f163c00f487b95de2c9c4ff87fd101a2cba41cc3690b8218ba19ac3690b820cd2383c3b10662120421d84370e0a1c0435186e4866b0674129899f06d20cd41d089c88cb71aa432d433586d210a41b483350af22754047808b0e0e007e00f81888e0f0da419a819d0e0e20e241dc6a3128920e612982de8e0f18443b584a9002e1e743f688cf070e1b5c94185390e2e1f1219ac19d06d2275412984a90b3622ac0e380170046128c047808d011614ec214818d03120f7c20c841b080e02fc08e8335137a20340dd887b083e110c39b883916c213bc38348398ffa26bc5538acb15021c343cd828d115a0f1c41d88c08e0f1cdc045808f031202fc3834335838e022c0478189017e12a400b80230946263c41c87fd066a262c4a1873709de4b5a41cc0ef0116023c0c480bf0eba2bcc39b84ef1de620e44788943246e173c19a48ab8952005c01184a313aa0674129859b06d2023c045853b085207a40c6818907be106405f812d13b226f44558af716662ac43fe87370e1a271419a49bd8952005c01184a3137a28124ecc80d05bd26f6045808f031202fc4fd8a030ffa1cdc27787078e0e0cd2455c4a9002e008c25184e5032603bc4f489bd0be21f3c4f2833513b2250c45a8839155a22ac39c870c93d3023c04689e9095e426c0cd8fec93d3023c0468eb0937b43e42578ee2866b1d7419a879d13ca27644de877693b319ec32d89d8866b1d745a487370eee19ec344833493cb1d9c35186d7050d2766341868916f127561b485bd0ea2067445b8253133e269c3fe89c98852260a16fc98305be267a4d7ca570ffa29c24a2c2430ce923be21b88ee923f0e1c09c491981de13bc29048f9938a1c3247ac7670bba1fb41c3853891df08fc19282fe91d71d94356878c91d31d9496648d1899a13b2458c5250bd521062668284907b140c39745198eba0e6c528436986d2104c0ce82530a311f26358836e86d306741b482538eca0ee43a3825286d30da40ce84570a33267c3e4899288af0ec421d833108f50da6184819d06920cc423f81e70b3e1acc94484cd0e090d261b485188613170c3e642d38eca0ee4129c6b10f190676129819d0f9220f20cec2d304a620f41a482e3033a14ec458830901b2115a184c7fb1496210456383df08220c2245ac75d0e6e48dc3bb88a996ca23ba169c253107a201c3fd834905c60b4c0ce867b115222c452586850d162e345c1863911671d3c32848b1876610ec209847c90830244047929f108122a61b48a2b0f3a2a72420c7fb0122008400783b308fe11f421d843714962b1c575891f154227941f38205051a08a48924349869220f616989928693094c1a487c9900e260a1b4cac315150d260f3819c85c70b8c12982d312722cac21d819d07662ae4047808d011614ec0f3818d03120f7c205840f023a23d40dd88d10ece139438987190fda2d442f542e384a60b4c49c8b2b087606741d984e50a76171428481e7159e11f2169c19d04a6023c045858f03d20b4c0c485c106920b8c55a43498a7625ec045808f030e0f7c4b78987156a1a3c2078a8712e50b4e04781e9011a0da40de85790b1e)))) (q (q (ReplayFast.packedGroup 6 0x1e4e1dc82848c670cec06c83ad06c10f5619e83d48ae71e5c3d944e7813601a4214c84f129e210a1eac43f07a9107e21d847a86d31d942c689bc866b164c16f42e3927e211a16fc765076a1abc3c940238eca1e4a00fc0231346007c0e3841308fe0b7c00f81c7101e07244b742df803e008c21489a2839313942f689530bd1007e01189a3003e071c047808d09ca06f417182df0bd203fc0dd843f083e0e143b581c90b8e28a42738335116e0da429d8525130618cc2b986c50dca206c7998997134e25fc4cf87350ebe1e6c3ee83a10c3a1dd2319c98306d214ec17181c7003e28a416f8335116e023c04684e5037a17a407f81bb087e107c2e3867b0f0a269c4bf899f0ebe1e6c1d087d90ef218765b2895a8ae7260c04781c7011a007c0de84e505c60b7c2f483690a4a03fc0dd83850ed6072433b861d0ae625da30ec08f038e023400f81bd09ca0b8c16f85e906d214940e4861d134e25dc4cd89670d8e15f48bc84ad130d18760e789928ae7024404689aa86d30b8c0e3801f14520b7c19a81c7011e023427281bd0bd203fc0dd843f083e171c51489931306269c4bf81cf0ebe1e6c4b387d9027a259432a89d4866b1fcc1a4833507890b7e01189a3003e023c0e3808d037a28a4171836905be208445b42df8fe60b7c1e2c76524a90da63078335116d07260478091011a26ba00fc2e306d20f144c188b70046139400f8a030be2269c3fe876b0392267c4d185790381007e0e38a1b142e1ff400f8a130eca07040e443c586d222dc17184e50bda280c50489fb0ffe286a1b4c2e309ca25cc4c181c90fe6008c0e3808f011625bc4b589a30c1210940c4818d080e207405f80db01b20f7c4bf899f131625ec1d0873724420c16969870c85c7008c0e3808f011a0b8c405881516162dc40e6836910d6285a171c30505c6071c59b81c913050c1645b802313460cd40e38305166e1d9c011896b1346280c41485dd038215cc1e2899e8ae7071c252c5c10c650f16275898f0a96261a182c8b70f9e008c0e383050bf622b458584a5066a20a44fd4305915a2bea0e0c3bb24a9008e40c83050c3a2bec45683051032187457d81c70ae607043d884e5011e008c00b808d16ea22e43fc81bd145203cc0dd88b70bd20e241c283c48c3b071c0e0808f011a187440b886711730c1440c84e5141217b4501461d83820ecc0e388b8860b07040e383050c3a0ecc45cc481087622e230ec1c703820c1445b88050fee12942fd88190f6213944fd893914064ae441444a5811e023407989c90376111c5874305838215cc40c87b1038e13940478023002e023418281bd145203cc0dd8389070a1f8c21c85e9078b20b42bf86ed0de605043c887170e2a14d433984c309490c164b5881909ca073450185ed102e260a0e0c8190c3a257418283c5102e270430e881912ba0c141e2843b0382071c45b8481100217ec1da88291425270640c8992936b081489149aba2aa4024170919692bb18740e0857310321ec40e3808f012202344d5844703760e2c17f89b513a22d3454789c115f627944e4881312ba153c5b649c1903222b430e49b58c3a26ac0e381c10ae620643d889d9139a22b4048808d088e023c0dd838b05fe26d44e089e51392204c4ae854713b927664d5861d038215cc40c87b1038e073c4ec89e512ba17ec2b08549116e2d644098af692bb0244046895c93cb28a4047808d037a1d9c3f088b7139224e4374879293b302440468447011e06ec1c582ff12ed26ae40c84e50bd625ba30ec1c11032071c272808f011a18742f481bd1406281450489ab143615242e491828c3b187440c81c709ca254c4b9c5ed12dd25768a9900305c246224a9c08f011a10e4465c0ff037518760e0857310321ec40e384e5011e02341e281bd145217a43b580ff0c3a20b437989530f2118763b58023002e22dc1a489d90f261c5c29a84c10d3e12920e0c8190f62071c272808f011a07041e281bd145218742f4876b119622dc4ec834912a71d2c2e28a2091971ec4272861d103207041e281c7011e02340de85e90ae620b42bd84ec8c3b20640e082e2878b187457d83c513a11876465861d1381232e0e78a7485c722b44c141c1838e20643d8896f0382205c45588b707620b8a0e0c4e5011e02342f685e90a4e070245cc819038e139445b89c90bda280c50487f7143522ae21d8817090115ce40c81c709ca023c0468993115625bc2b98967039625744b58439139206ec29388170bd115ce4b788ab10321ec427288cb12a615cc45c495389ca4afc21d85e8919725bc4558819038e254c465496f838e023c04681bd1419257604681c7011e02440e5896b145210e423c81bb081e0ff41c580ff12e625fc17f898f12ee1524146915292a70ecc4a980db0279254e0118021001e005c07b8ca6919720643d884e5117317148bd48ab903202340e389930f6213940478983100a22b445581cf116e20b40de8a2912ce17a4079857f119604f240cc81913ee260a414c08f011a400c0ca90a89033254c5018819116e28ac4fb81c709ca11fc45c8481071210ec21a85f112ba20a44b7860d134e1fd476b899f0e961e3a4b7c47f0c6615b476b4829905211fc04889e512ee25fc207840b030616fc4b9897b13160a34060906092bb254c5018819038e041423f89f7011e27944ae81952155) (ReplayFast.packedGroup 6 0x128281fc04724b9401e17082909fc722fc466449b8dca17bc32e851b09353e660fa802a9f2302bc0a64f338cbe126277cc4991de71b2c49988e49dc700f4137807e9daf0bbc93d4127808e026a08cc119024e0e4275ac2ef0151259e02c80aa854f1af44c18967054d3ac613a80849ccb182c4d14e638cd24a0a134c26904ee0e4255ec0590149290657982aa9407490c04e49eb8122014c2428b4c92af013493949558e362af24a8c76513d5253e3b592268a331ce428c48b58a8222d248cc7631231219e3b08866927f0abc7cb493d8eb249fa162c08b058924ee2b0927c926f1d8490f46638ec2198a332c7610cc90f2e19c83ca8a3f1d8c28f49318ec648da3bac75d0ee91de63ae87788ee71d743b947778eba1dda290c7630a411f663af87d88fb71d7c3ed47d58ebe1f523ebc75f0fad0d3619b834c868f0cdc1a3434b866e0d2a488c4212441234e19e8a0291930244520489391a6224a436c8d310d9227e464889e90f3232443c485991922162418c951106122164a8888491ef244447b4917926e245a494c957127524564ab8954920f255c48a48bf92ae22fa463c907118d23fe49888fe906724fc41948e1927e2382417c94f105d20d64a789288e1f24f4387400b906a002a418c831001520ce419800a905f20bc0054d27811e02340de4335904e0cd20e0c7650381344631388d085bf209c16f49bd8eca26f24a2c769128920ee3b4883a903313dc40c4cad8ece4aca475c3b911d5329e3b492d0972f1da47994457902e115a5c9c767251d2e363b28d1097131d9493b4b838eca4a125bcc76519592dd63b49278850f1da4143415d811e0572154c09105510a8e04882a2894f121425344a1890a1282055c08d01551fa63b387e887bb0cf41ee43db867a0f6a3f8c7670fe11fae3b387ea87af0cf41eb42a781220a9a155c09105550a9604882a489f7121c27d47918eca1e423c6c7650f191e2e3b2878a8fdf1d9c3f740bd868202f23c7c7650f1d0d8619d83608ceb1da433a4b718ed248b233cc7690cf119c63b4867096cb1d0c9124b618ed248aa339c7690ce519de3b486768947121425146438912190a0ffc33f03fd02a604680a8814b02340524b5d8ed648a250bc76b244514c63b585308a731dac29c45338ed614ca29bc76b0a6d25ce0488a168e431c844b942539036094a0cec7f303391ab6356929c96b30244174819f01512d5636685d5125f24bc482c93112092d4615b92aa964f16945934b4d807a07dc0154b3f856e2cfa5a4c2eb072124ce4838932967f023417481f705464aac36083d901512cee3e886cc966f010c1164b33809e01441c849838122260a348c65f0d212136016810b00d10226464884c810f021c006808895ef012457b423384e60e42115c233002608aa053c08d00ae0bec0534b2f8e9e1f2a595c1ad07212c9e2d1872e964713440404b1f8752039a13dc27b072122ee931887686e70dcc46988ba95171e142cf487192a221c2441ca8b11052c6e15f898e962f00940734a178d7e285a587c233148e0b42585c25b00dd2c1e7318e6507212bee110828095ef0434259806895e70cf49194aef95fa2c443fd8b0895d71e9c3ee4ae79a4e345c3fd8d2895c30bd41c84adb81ce063a56bc3b314be0502569c04d007601fa502c08d14092b3e1d98a5f02712b2e12d8bda87b30cf421f83d8958f04340344ac3943e29641888a4e957b1c8c35d86750dc92ae661e8c330ff630e229ac76b09e215bc29a4ab581521b6c2f64a05814a02a400e8a0495630cf41ec4aad8782438a465c5e90886232a554c76b0a692a9e3b584870a692a964d581d090df21bc062894f10b52a8612d831e928f113c18d491d928e2472453c8c9114d2a7612d9258927724ec3874a95803608b2545c93110911f963f2872e950303cc4564a7d8bf230ca53cc4eb185929d612d810d00dd29c600e84e894c7031442ec845108f254442e4071927e211c037c071000201ba52fc38708f1296e18f88a3908e24fc4514a1b808e286a528c5e90ed603fc29a485f927e217a479c94711e5292e046897f0bd60294278856f00aa14d2523c1f7045d290624486bf09d128f636086bf0e5d28e60e8886f129e21f251bc04d24f528ce0268039010528be35d86b90e5d28ae22781d4945302bc0614a218c4213b250dc25b00d5285e0fe82aa94271f9c2f64a0d807a04c4138808894131c5439187ca940b1b542744a038f460f5a4ffc4890e5d27de35e89f693f71af427449f7857e4aaa4f2c5f7021a07624eec1f704510fde1e083f6918b254446249d999da0f8467449d5876611e24e8c35101cd2736092808093930afc23a49c1808226be0fb82bf045126ae4988882912b22544a788a0934f24744a38960934716842f6499b8b421f844cd499f8b42266e30485ec931f0be435e92aa930f022c4c3498b811a261e02680a493071af4155497f8ed61d9c2f8497b8ed61d9c2f449778c92453a4b9c3810e5619ca46dc83711b525be28487830b3125ae23981ee90eb24c443a496783ee0b523dcc7b90f7e1cba4b2c1f70459257623384770721256e1a0833f005524e636c927a91731b6c41648b78f121662452c907114922b60418081076e04f2435c1a3034e0e42433c239243d213e27185ea90531b4c274481981f614ca3f6c76708822d723eec7670fd9)) (q (ReplayFast.packedGroup 6 0x3cf27afcf3f09be138c2d385a502fa05dc0bd8b970b7616843a48f3d8dde3d2c15382d71e793d2e57993771059369e7bf8fc71f6e13fc3248da69e7f137c27185a70b4a05f40bb817b172e4f4c651817702f61bb416b8f3f0b42169c7d58f5f276a3d2a9ecc04700963a829ebcf431eaa3f0c9da8f66a7ab03ec0154e219c46388471793b51c3d4f460fb803d045d328e9e88ca2a7a7169c2d2817d26bb378c9bb81ee972f0be493d935d001a006c02c804d00ae0a944c18af315621b941bb86e7172e0b5433a8285045e1c541b053d189c61da43b386e4a79f3e6c9e6c2b51efd4f2e5fd8bf90a8e30029e4c0f900554f1e221843f13054f1641f870ea787172449853c1941e242a9dfc6ed09a54ef602580a0a77712ec2568f08a76f096c12b8ef4a62b1ce498a4959907e256279ecf5b1e7a3d1c05793b69f3b12b47ce53b9808e01aa9dbd3b11f254ed605793b0a7670c6c99d9244a76349049d7d23d13d1328e4c18973067e2c9a49dcca312764ebc2a485431be94ebe6f885551bf924ee2ad893b0a9e37b29d6cb3301094eae0d9898aa753064c2f553a780b24a2a9d2c039010127ee04889faa5f70b7497d53a389c6056c15540fd81fa03cc04053a18102020c540823f25bd4e7e3e885d4913b227443b539d8a3a4e6e0258496a73316b40d085eaa72f130c2765395835607ba9c9c19f014916062c084d2a723012424b538f90b6490c978538d84721a0412f4b79845208b4352836e8d6b1ad42c38b78a7171cd43b85389895e3c629c3c6d9049619ca9c2c0650d1e158c5b44b938f3a17745c94913822a18044368912911f17745c98725142d1e86015895b048a0e4222ec88f08b91e7e3cf87a109d14e0e21887d6a70319f449b537f801a006c11842fd85fa069c054537d85b60a4a9bdc4c900a6398a5e5cbc5178612345e553798e721dda9bbc43515614dd60f5840b08f94dce02c927aa6e31e5c3eb47078e7a0e7c1f78706a6df014c251857901014db640584450db632b29b5c42708b54da641487eaa6cf106431953658aa61dd26f4c0c10221378e0a983d89a03378c6818d010cfa33fa6f1cde90d161a146f14de99bd21a046f25363884a2c0e40183a10eea2c0c22d53618f3a1f729afc5a109d14d6e32f935aa6bb0ba404886bd1dae3ad4274801b033e42b44c1535b8d2a2d6641b88e4967f2d6459f535982ca2bcc37253578f460aa29aac2b703ee138c2d385a525560aa41738ab0a6a7111c3f842c580820b129a8c84f0bd2111c3f548af912222ba9a7c1a903dd4d362d085ea8fc318243f0527d805a49f29a5c13502420e42834d06910854bce24b92f30a9203129a4c1a901494d1e39486c2a68b0b5c054534382160312107c1f3041d4d060d48eb4a67f06a42f6533d8632027c99dd24311414ce60cc809ea66f19ac1c8533580320212999c6bd0c854c8e3ab9322a45b1af49165331a5c60c840798ad2964704b4591532f8f462ac2996c1b701494cae00d82a4a65316ac36084e8a62f21c444b931702914c9e2688086a64b216494e5323844e0d7a990c987088628da98fc1b9130d4c7616e809ea637014c941895709454c660298485098e4a2a98bc00905214c561cd8772a6270b8492253118b42149498884e90c7a129a987c0af006a4c3a988c525261219cc253530fa52a4c3642d923f02914c2e2d085250c0a129c36e85e8a6131214262928aa60f02bc96453058f5211043f553038366261a980c8ff11c541861709060a5ff0aec04a52fd809200b425a8f33224649f297dc19525f3027c36592f79266215a97ac02d008e49f44219243255d2a065408080a5e7154429e8496a5e3065409352eda572027a975c8e110e54ba6033834304a208a2971c04d169209a497152e78c0a1712972c39125c704ac56952e181fe14da13dc26b04f54b7e09b812307214b6e268804d0102020c09b812304d62b841c881b101552d260528b4924f54b661d68360a5af0bec17e83909dc701347714ae185e22b8296ac1b703720e425a4c44316914b4601e804d248d4b3e27b8aa8a59b16842e252cb86ee06fa964c19702914b1630d85c493a304bc4e852c380aa015c1c84b2b83622caa960c4410f520f5a95fc01b045d22361b8888d04c10476097811d07214af691d809e958f12e456352bb833217dc94e81d3257326ac42a52b79086490c94e529589fe4a52959c05d07214abe0ca809aa55b02bc062529d8332026a94ac10901894a3e29184faa4b707dc15b822c8c87023c92d41fd83fa190a942c10d24ff011c034527d820e01a293cc23f060149de15282a9047e10f4183527585b20272939c85f10e549863a683af0f1d125628e84949bb7197c6ed5255876209fa920c19b013d48de0d4898a892b197c24a52338a3a125a803c1f3200d48b617c82aaa45740fc2148066a45300941164b37966e0d82913c5af0e5d48960cd809aa447498c4315221800e126290fc3ab0eb20d828cbc4410f521fc28bdc2d9248945e602c915585d249ea8a9c0a500aa0e421a9c3530779451e098924091ab237446a512983ee0aa2892c43d1561448e46e884289e713cc05e50e580a602023f0c7e10bd12a2e3148a8aa15b1eb41ec509b8722424607c80fd005541a6921809aa0c702bc0a45061a4c2028282ec1f3052119a633484a0a0ab014c01550438a4a) (q (ReplayFast.packedGroup 6 0x2f92a5bc0cf005516d62da84e88cd314942628668a96b011c94e54b380b24c22a58c8c90e5d27fe24389fea56f011c95b8ac6a4e3025425f805926e649c455e9283048a110c19182970db20c02a57c4850b42181429284e9109e17a42e2930b037232b2a56c561175d52ae3a5878aa95309545e954a78bc21f72856c15b2159528ea51806aa94b12bc9cd54a39086490c93a41e383c60202a50c04d1dad41860f99060a77b0b749de52bf815e4ef2469c1e1257d10162028299087a234aa4fd485138a4c527ccc48500ba3e62a4ec5270bd5526e37084e88f671e643d954998b96045a06fc75901be4b62a4bc3f10f65525639a868b29270e943b9549187e6082c1a34bcb874e2f2aa36c42d28d9523e39987749dfb196c77e548d80ca098235ac74b0d69522e11b825ca9131cfc38654878d624a02a42c739068d520e3a9835ea9031dbc7e3547f81b2061a9ebc73927ad51f6137822ca8f71d1c3c543c98f320f22a3cc4450fdd51de3fc94758f2e1f62007c021001e4984940822ea4df1d2431f4293a4de0a4aa39c7b5122a250a95ed2bd200d2c0e3998b02a8e31e6c3ec50c38332430aa37c759254151b63cd85cd0fb1398e2608e62a8cf1d34a33546b887211f222ec39d08ba0972a34c3af06c1519e1d78790a7430ebc3a6835e96ff1d640728b7ea0474e847f7819720454e860cd8195220d264e2428487235d204e4ca89930055107e1da8813083d03f62218081010603f49d0812b047e0e42a32c2dd2859518e2858596a5f3066497c41ab8fc606ac2f65461a4be012c4678f32a8bf13349fe545d971a4a04043545b90b224229dec19b13d248f49de5459881e11faa2bc09f26760c6a4a3c2b5128d515604086b300fd514e0f99256a8a31f0c397544d8b425132058c0b101d60522a27c059005509ce1a782730451513630385eca89707cc14a5449a07e0b74a23d33b0631511602082c90129510e27086e4a74f12149d35441815e21c40a6543f8c2a13b2a1ec3ad06b950b6a16809ca87714949f3543980a6020aa1bc3c1052950d60258f32a8671a9c241540185765002a18c591171950be3e88c4a952b003454a542d90ae24cc366542b8036091c94153f7896a197c9fb86c991ca24cc3644ef39de64fdaa14c5fb18c5509e3478be6a84b00f492d489f913e24d2a11c4c32843014c941541f988e50762758c62a83718e4338541980da217642e80c2a82f00e404a5415809212d492c91231e65504e43b926305294bb60ca92ed03a950461d5835ca81f0d5c11452ab857a4aaaa06c26503ea08a25aac0a524f6064c16b8b54a817077c55e540987360d2a215c33908560dcaa03c2390cc718dc331540583321deaa01c03925fd500617493ff812a003493d4a81809a2a044c55325a73a012c99288e6a7fb1834276536f899a00e49b79396a75300e41608094a68b48fc937814b051e064c9a2409b91ba490c025939b0136146c9d453fb8c324fe625f84eca7ef012424c53f58c0e13b29f9c4550bf60762593cb270b894fc60fb82a2a7df02940f7805500ae25729f6d24b0e0d2dd634d8b74915b020425180f7115913ee39487150a2d02ee05d84faa7d706a455e4de9821a2e7a1b3c3991bd1045e0778930821f045c1b3810ea7af0e6c3ba52b380b64aca9e9d3d727a54fa63e886c89b8725343bb4dc19b82155c2a88dc49b7336f46dc85531b7537066e0855d1b854f9e2d085e8a7cb1334096859ea7c701242578068962f010c58b8230a7c309749efcb450eed4f760fb8230a7b717ec2fa911aa7af114c9eb450189de14029ebc45121e14f4e879845522dd4f468ea84b91e394d7624284e8a6b3016425152bf876611f28d7c0f7155141a61c3837702813eae0249232920f241c4a14f5f801a4afa7a5c29b09d1247e1d9891f08f93cfe4e2834a9e7b06540a34e218086039c6d3c025045d34f695f807e9a6f13fc0848ba89a631acc1404d2f87c63062686c51b2735328e05789e8987f066c0934c138c3213b25e5c55b0e6e1dd20e0c59103812e5e2f084470fdd2d367fd8649205d25ce9418aa889b701f435984da8f0b14ec299893a8ef7011c834806a89cb41dc27f91a085e70bcc6a38d3707c234f2179c2f31a720fa469842f387ca0fbc6974121895e46ba08fc5bb02f6047a078c0f501e200aa08fc17d023e2d342d285a70dde3d2c0f388b9054d047e5a683bb023e048409484e482431d9408f8b4d07761dec3c281210b2615fc2c58b97164e05f41b082f3169a04cc0be85a70b4a25cc558838509c61bbc94686ed038e1fcc0bd81db03ce4d64336863918262f2c7ce8c3f17852f2e5e58c3f22fa328c5f28311186930fe5ee8c2d183630fc1ce823706220cdc3b180ef1a19328e8be848d17be0c446174c13981a304c2468c0e85e70bcc17b8390972f047c19e8ca305f20b5c2d385a102f638823bdc11f169a0eec272c6e70f21047e5a683bb0b4616942d385a109c6137c3a5877b0e9a1d243be817d02ee05ec5cb86ef1e7a047c05e8da709ca01cc9e84f3d827e0e1c55882a705ae4f5a5a6c6ed1e7a0c2c26f84e30b4e16940be817702f62e5c2d093d705ae4d7415344e589be13945a64f3d9e7e05f40bb817b0b723d7c79e877b0e9a1df47c693551b4f3dfc7aa8f9b068a369a79ec4df09c6169c2d2817d02ee05ec5cb85bb0b42) (ReplayFast.packedGroup 6 0x3c748818929029a476ca7f803123aa043489e825500de2114423885d2a012bde2788aa890bb13fc956414d9e3a24a4046895723aa440c519810d006213fc057929523b6216c4308185247e2364424919f029a123c57b884d078219148da804522ba121442e49299e3a00c48ed91030c0a060484081071252479c58d913d04aa01bc4228843108e237491a90bf03664d3428d8525272246d291ad1030302420408380af2882031402484fd246a46d258dc16f030a467c85f89c929fa4572494c18121020234494927d108a2c6c89e8255288253fe0b790bea883041c0579419068a53fa58dc18121022c6c0c2915d233e05bca2090be9253011402489292369544e415847ea62310ec3f745058a0a4c42a88c5230e5d52be3d583daa62302dc5bf52358b420164242808d0a4a1814a57931127ce4d342e2838b06f2202409c923490bb010415f81f712ca08c40158251068602b442e806e92531214494530b889e4c2aa7ec2db271153e63de85c4a8830f04a20496580820afc4b254e78c121712985c2db05620c6a494d30b26bd112e2258948923724a448d88669cf325043bb434f83ee0af41a7823084f739e413d917ea60710541174eb1807a1344758427b9f5e440c13d91d5260647848ed818102de420485f9321832e4c3a981d303130e42fc0c9930f146754b48404957a9fa42fa13dc0391cee013499094e70dfe1344519808104f6255aa73ca3705f254548ed5321a2064c848f394f923c2476c01c818502de02548cf90bf057e539c8ae54f9aa4200e473b804d011a4c7ca898a3729f201fca88858f0afa1624122951923b54c86a9080391cee440c026808d146e261c05382f926424574a8882712a162cac07c90bf23b6061404a919f08f24a6c10f844f07822b32a96c18123b554ae1a0833b0e5a1c6428880e6aa530e1c1c58300aa4f10e4a92c40f08f1548e3948650aa43134413a8a32aa3f10841f08b02aa3b0fbca48489d913a051a13dd31f265a09eaa8dc33b067e08baa8cc0390b4217142f49367195a1e7411787bd0ca227fc31d84e8aa2f08741d5841506b9545601c8095030a0b32a89d31f265a542aa88c07f25be543e19d833f0e321cac328822eaa1b0e140df550b84e209941c8550985f249eaa83c0f30721538e0fb94e2aa0b00ac0598ae0aa07046c0598102a9c70af4a07498f857a263aa6cc2f926e54f7621e8300a7130ac4a6c53098bce20b296dc2bd27b946ce22284371059122e73c848a9e1306cca71815c92af255c04a448b9cee122c8d98b22824304849c48f08964746d42578f1c92af04140268b2312ae440c8f0913d210242fc01b80af260e21cc42f80c3068a53fc8ed426788aa17e40ea423384ce08ca05cc0b902b9255e01c816d25b60b32245c95723663ebc245805926124f42245d4fd23b642fc78e91e1220600c4245886f2a030604840486f820e4c1c057886ea9ff06148cf54e785620f049be88bb29cd53f60b791daa9f7065c2e954d9889e0f0418d8293114152fe2d694d8a7772af4a5f93729f3b0b6c365495792ae3e728d9c4a929f23eba7d6c43908f13e762548f9d29f23c6e9dd91b3095e3c6a7cecf9d1f5953e60268039130e03f451b49578952016425192831f5e255ca7c91e2863f115418f54f989763c72a7bc45303a953d6026805909b148a60089228a9e72dc42608672a9e30644a6c818ca65b015499654ef836602ac00c815ca9db121426b8988a9d7015c5a4531b85da02a2971c7690ed6016425341a785da069c055407b80f6021a91ac5e10bce166213bc07b26e60bb41758abd090a0134046803b293e2b4c4ad812b25c65354134c769094d01ee9b982ed157a5284026827904ee09a403d928309461c8407f923484d309dc13c937305da0bac55e848529420134046895b263653542538769048e09a2a74c049299d539e0cb814aa9cb06cc05254e380320292a70c60d0bd9489e2d89226a9bf0aa489282a4a7bb010c1ab93dc8ad71dbc2b554dd835202a2a6dc05724f53bce32f8ef2a9b302d40ae54d78eae0d7a8a9c86b22a553563b580ff072151ae0a9841ca7930ea4a354269809a0234134807b2791527e08d8ad2a93303cc09e49578072255a55ac08d1569292e55e8a4aa92f1ceca4b52bd85c24af29b1c73326c54a5601a9294958f00c45635251899e4942a48c39b293d4f0e39d9490801f2e2400741ab8c2e06aa090c4b902414e2625593888c4714f49e1411f8c46047a9bac3a926e94d9639b93648a330cdc28c48d38872234aa42c53d293151de1cd9484a81b00f4a065471884e51daa04c42d28e1501e3409406a6f31ce4a04488f8af2223a947c39b26f12dfe2d4928e90cf1a04433481d88162dfa0e0c81d038107f635f81fca6cf1d4c9b348198ed62062475c74911d5534e6398c3d100631d259bcb37045553462d3935ca99f12b479954cd80a6130c92354cb886e0c1aa64c275010d2c8e01d8b22a98f1d5c328528b890a4a2aa3ec03d28f94ca62618a208d3b024499446398c721a745b0540f8086503a005c8610015531608380c2a5cf216c91f814c879b168497342b985720f3417382a2a987001443f88470189273601d89cca48f00f492354c1931628dca5fc443060152f696f808483a704240e954bb85ba4ec2456c03900a6130c9b788ac910f221c44c54b98c92))))) (q (q (q (ReplayFast.packedGroup 6 0x388e0838b9c9c3f0cfc19e8e5b13063a4203bce1f032a388a039c07700e600aa99dd33b0629539e0239274a97f00e43958719067e0cec1648231045209d432854a1889e2612a4fc38106fe0cfc19e82a305521af41835437867a0cec60ccc1918460fa461d4e2f811638ba82ac33d06823904a1b8e86842307cc01982109c5f00e482a4e2383260cf41a08e1f1c4606640ae85ad1c5d415619f8341090a4152784c5ad1e1150de2d6815c8f671cfc3d953ab8a664cc63929346a5cb03fc299463d8c7a19ca364c65f29d21f4436440c383e6030a005d2d11f5e002c89e52d1858a3eba919c6050a464d42910c5a129cd17560cb85d5260d2dfe1e68b7f0f75451e28e8fab0fa2174647189050ba1002e8ed800b2205030e05783c110662264a25400b830a467c0c080c30092500401b908122ba041c0f9800b015e53fa89dc2b3286d030e03d8f1c8017002c0615135836652fa729c02f04b25052634c3a504b92d2637b84d8925b1d4c1b24333856e0cca148c6cb125624b444b88e124420a42569c87120c51a5e41b86969207240c98349099c0a2e346594903a9f621e643c8908920301fc1bc9498892b12c424a48fd94a6082453643218e4a1f1a061c033068a030a175c0f70a6d09de1e081f30566504c7c84211868a084203dc07b04ee09bc01d8321058a543c71a82ea864309dc162827725a2133c7d741a78bee069a13bc07b11fa09dca50818124150bae03d804d15a6527c0958b4884ef23f403d803b009a240451b898b24a2505c17582ed09060c8413b8e531ca24b9213bc07b04ee5284175867705da060401d804d011a240c741933092073a2c739895b0c92197c5bd490180f654b447ed4a11f9a01ec13b94a1009a00ec7d79251146e0bac33b84831efe3e946348fc6834f14740cb94fb1202240c43888e12466052203dc07b058a069c47e407ba94201ec0d3914e9dc744ec2569134834f4eacad6804d2756069cad88ee3146e0bac7198e35228d4eae51b93ab0646505a9d5d5af146e0bac37b898b009a5284ad892d11dc65334abc80f30cee262c0c98f551eea3e947db8fc70cbe4c3c7b393ab1f8614dc6fdc5f70a3a13ac6fd55b180f63dfaad7c07b1f5e0b1489e48bb9176051aad6c039009a505c51b898b0642076c03f407b80f6505c1918a36ab57192490355a98316181c0df4c698cbe192463448fda9423f3203dd4a11f9a01347d78f551f7a1be4ad18fcf1f6e01ec91b8fc30fa217d45aa407b89fe28dc17682eb006e3dd437b81090bf63f1c03d86490ede23f424755a7ab4e3e8c25b8f9eab4f12b42558fb480f738cc71a8fc7096e12b47db8fa525be01ea2eac87112021752444c861111101ee263807aab4b50f40434d639ac6334c3428d64ab47133460955a19d223a4c1c8559f8fa2319a972d49f25c939267238e490721567607981bea8a3177c29947bb8f76514228cc2090a314b1e38d92c6ab371f1caccc7150d85565e0ae818eab07011c93e41b5897e16b4ac1928b036a4acaacac41501cd564e27f908cab234a4c6b2558f89fe47baac6c5a11161098e13682630721562e19493e0ab13014c26184a2ab0f0e2c1bc813ca467001491955858f4209241c84063841a001403180c2939b014c26189cca6af4d5ca6f4d5f8ab615546af55638c0e558aa1bc1f3286d37fe28e85f50fa237faac1c60d116107ee0fd82aaab031c7c288539f83364e7aabfc3bb0b2204f2abed2610f1e55ee3a4822eaaf313349235577871e0df409e557586760cfc1145439898650e2a9ec33b2a7955ce044927eaae31fd4a48555781e604e29f0c7cf15721ff43ff8c62a69f16cc274445d884e11728ded4dd05da18440d4952f2692015c8de51c3874a4f828ded34b22a611cc9a74f15897212ac78a4f25aaae12e425791ba9e433c8425c84af23710cce59f846f05d20cca78bcf251e5612ac78b4f258972470a788cf11096e12b48dc4f11a3da12ac8e34f0ba37a3c4425b84ad1e153c468de8f2509563c428dec4bb097212bc8de556f9dde12ac776556d8cb21ada96cc75725b1509639287c49c3309bca124e179c32385c1c8556ba56614bc253556984c60b9419955678ab61dda273c04709cd4bde97b8b3aaacb0adc15455638b42026a6dec7f90fea36f2ab0c71d0ca1557e3a5858b0c7d557642988e12739556e26494388a1b193c326872e825f04bc286859eaab3171441ec5091079555e79184ab1e1d3c8679084ab1e1903f60268a3701fa262a966c607259955561e08292a9df16b4a775553a3f619248a15551887a0a64180554f8032003407349d1808627428f2c25b282946de8db91e4aa9b12240fc802a83af17e422a81d6a36f12b48db554b857a11e2aa4c24b0ced551e29c8594aa8b169c0ae554389e214e2aa0c7d9278217faa9fc6c1054954f61d48390aa7701649419539a6e6092c9dd553787824df20a6c14d2a6b3ebca99c17b23b554c6286835b01cd54be3b587670bdd548605382fd06760ea48a9551983ee0aaaa8ac2ab054a100c16a5501901e32b2a20c819094d48d611f827e946710dc23d448b8eca166213dc71f01790536245827b1f5e05348bf4a29820e0d14514414da2063c740a68a3323c12c6e438930729fd28ce519810723b606148cf844f29fe28e60cb8a39260d24a6086810720fd23164628844829b) (ReplayFast.packedGroup 6 0x504ea09814aaad305fc2725565890a1362a98cda907c2371aa93c5df25c1540e39487230b652ab62728aad213d53cea79911ca69f17ec2fc91ea8c8300a40ff87290e4619049a754fb8e521c542884a7194e249ea865c199032a432aa79c64921b945a61f084e4893f2064015849f020214da868d1ad21a20f048b454d18d1a520e104914ca8f31be437b8022a8a70e141bb827ca0bb0b6493a82af20b94b3e30a81a9265a02a495892cf1551235646a848ea83312ac9ce52cf8e4a16a46ec85eca56317ac2f785ab1bb14a263aa85170e524a4293fc68b0412547292cc237061a4ac28d5c3ab290546a611f95e6a34b1a7c9c3519d8aee20943394d9b86760eac1c84305872a0c149b54d9787e60fac6cb48f98e7223e498a43e387c60fc41f68d9aa2df211403546978d2e2392899c25504b64532879c7fd2bc91ece1f487b28f070adcab4412f8f0604ba85ac0432a6141de0ee9526a023023ca684f9b849653ca3a2c2af28a50d2e3a2834a8f3710b43cd429d848a0a72783c1f72ac939ae02795029cd303ec9674a7d805a5062272d19f2022139453e916f00f63c1c89994fa94fb467c73484e52bb629f2734c499235613948cf84cb099a12fc8d48f07233a00c48f24aa18f4a13a253ec49923560c2c8cf901109ca13b49fe8625234e46b423f87d127a630f45cb947901511266272919f09323c1cad191a48933467c24c86e92351126624c84bb14f91266018901109ca467c24c919d097e24e691d8059127129f618584e5233e189c31291ad08fe4f4c53c449984b6496442188dd108a235c43884b5009201841858aa1234e12649c8851b1cd2467c37690f3235a11fc9e98a7c9cd340442728e6b1cd20bf40539153269641dc23b8f9aa0ef40440f78193033e42d40a480af20ee05dc8d24f9b8cf613941da92890b322fa427e867d091d2a8642588a504b640442728e6b1cd22a8487981a929ba0bf405382d7269607bc224831c9543212c4528f9b233e13b40e3825b00c20c2c8cf86ed235a11fc9e98aa117b60ab423a8d30a02313948cf901129f612a426584cd097e46a4783919d006249fc879960922de096ca0292590ef6469c42181950c1a57c2b04c4e5233e53ec2668f0722673e6c25f919d099646a416291331ca61bc48d554638c32518aaffc2e1257d57c604d85ad216953ee8cf84ed09ca467c30c91a49f5712cc7d551a1a9f6514a8acc4b128c113968d0919f09ca12e425584b71e0e46748d48f9b10df508c01c86a3287113967cd91a524fe43cc8d0886f09ca3c1a437c16f2c12060485a901120ee57c44c544e590de06042724b49832a139a437d1a124fe43cc086803100c22d24808816f030242d483b813b10de4c3c5d38ba9234e064c2df85b914952d26018927f21e62d248b791a1233e011c9428843248657fc94e925d233a469c8d5848524ea16844fd9158ac17130427655ff91ba558c9ce91a6a4ff49fc8d24b49a34a2d24879927f82f63e6a5a4d1a52342582c78384b90062467c0868b49202249fc7cd8845058a060437b88d722661394aff848e96932d248d091a5157a064c7cd818102de41dc98790b4ac17467c5a494cd2266130ca1191a10de21bdc37c86732352120caff91ad096e1dbc6f24b49a3422d24783807b20223e6c8d2960982f606040b790f320ee42d4b00c195261d2d268ce919f00c258048d391a516924fd2b00d6012349376e2588ddaac0f041caec5605833e2af2b01c5cb234d58068d095d720ee06047cd55ff8c9246a2afec0a705fa454aafdc62727f157e625f93a6abef11548d650ad811a542435e82f90036007427480a9215a260aafac25b0ef557ce2658c1295a72b4c4284aa5954a2152af8c193261d57be25d8b0a96eb1b645ba5129857a44a2af6c33b075621aa0f1c98b009a078a981c8cf273537f694887550e5214426fad013095a40926f8d303045915462a8853f0aae37f26ecc6db1bab11143f54dd3872e570a2a2cdd50a8a374c2ae8df08a8b15142a38dd89bdb004400c80828027006c00980829bab37b46ea854b1be93d3e27f8f4eabd71ca450b55e988860c1aaf3c44329a957963fa87fb1b8d578e1c1872d0a65578619283b11465577e7e395dd8c923dfaaedc62709d9511ea23809ca46b0c9c91a41d38bee074aaecc19909cd575e25980491f565756891884caba7017431e55d18dbe092c31e55cf8b5a023c9ae55cd8b5a026aae5c8a506354f76a7281b31e12015c9ee80a8ab930a6405455c78e961e42ae2c1b30bd9541655e84ed0bbe4d62553c6070b424cb40468a372b461b6c36a85e9154e4d7a461c04d01550a4e1e0829307eb230c1fa4dc3811a07dca82442b81d6158c2158dc2853b0a740ff551d90065472ae1c347115e097a1a5c39901820d2a339c69f0f16008c38a83790ce5246e3b08637123556063889580ab83010c1ab823081eb03cc07a80a4ab7f1fd461d55bda7c2319aaddc38b06f204fa279c0f902a2035427955b9895a5182adbd27b088602923cdc79b078d13de27b80fb017956d63a5878eab6710ec21a87aeab630cfc19e82b7054548ee02c92829f3b19747ce505da4764172ad7c2552947011ca515253800e494aa27c08d067e0d04242944eab5b01ec0a6557985ae387e16c82dd1c3d018e003806299970d146655257a4ae53ee16d88950631)) (q (ReplayFast.packedGroup 6 0x33e639995470fea338e449894d2925337619e833b19ca33ac67c8cfb07d255c24c3c05f007a55d41648e3280bf126473b825100be0dd41c0828519ba508c730898706830e041bf83750706568202fc49907020dfc1ba83832b42398424c8cdd0d66017c941804504a2260c71e405f84a239dc1c0837f09320c1c3598cdd19c609d44c383810706017c70983411c6e397c7088e571c4e12bc170808b150a087c6964e13867e0cf41a0949f243a0aaa671c38106ea09f4a11837f04a20e0c73095a1130f38f44c38e7299bb1a8c3904c2b9cde38bc71549d9807a546a4d7ce4d04aa384a44ac895062d261e025898385ba511a49cc33d067633941f48cea8ceb0cf419d89d9067a0cec1f283ef19c512664c38e3318561cac38c838106ea0cfc19e8e771c363a2c37886ed1cc20a143c68e950cea096c73984990ca624e44c186d917cd24e672887190e56194c7458e6104b639dc4d7893917d22f9425f876f2aa526be72d802f1cc2096c1c0837f05fe38f4abc95af19ba1a2466f44999d2a39841c0837f06ea0cfc19d8041135e08a4a278e5b05920bfc71e82d908f612642288cda9c3b114422a8e428ceb1cac1c084910cea0dd438c878d050a3874b1a8e0f17cd387638c872b0ca12f5670e96331c25261e4c38e770de239824c3ce77130e025c185872b18560e047198e2f0cea1c641bf83750dda505c3c686511cce09fc71d82c1030a0bfc7478bd517ce0b6472c4e8f9d16095c7274e3b86160dd41c0827f0e321e34393837f08f61f1c71d8be704ae58dcb198e4c9ccf1c64185872706fe0dd4a5f847b0f8e1394b198e949c770c2c1ba837f08f63a3cb198e66930f38cc6158e3b1c7a0dd438c86ed0f1a505c18580390116261c51b804d20ee1b6c74a895b130a58ee4d496398ffa268271dd5ad1c7558de74782571ca94156abc845528ae064c0ca819920a92f9e5f48be70cfa2f9270bc68316f9383e899838106fe0dd41c18e1704ae383ab1ac0412a3530ae3748e76984330841f08c2aac671144a1b56318bce111c07f87dd0e4a14e2217c42f01d60dc2b17c4890cb158b64698fc29ef355144558f78ac571ebc4ff5627899e120ab0fc7f517d9551621b8329090155061d285570d1e1ddaa75c7570cb151fe21d87dca8fb490c42d470590561c12461c439086e230a03ac40b00e94e262d385a301793de637286fc9d3f0e34a75495d9d3e3e5412c8f788c671a347dd424183da20ac240407584820eb403a83852a89119615582d084331e5c2e684332a81033e2e6843328e901d62328075019d037e2a987fb271103765079408819f079ca3f407588ca033c12080df011625740f393670c660364a3e847f0e2e1d34a1e9231007a186c1e692c509be01d406e821901292d165a29547874a08dc12f5259874a49628efc30d238501d602980752a8d37b61d2936492bb09044ae81e708fd2576232833b2c560e244ae80d9031513462728f9705623e1a232d62b08721194b0f80df075a079c9b3863301b251f409e87170e2a1d343ab943d007a58bc9ef96272c5a13449ef803d1bda014c26380829bdb544c266857d0bde234c8eb4c6d98da31c43458bea89a337b426684d10afa17bc46991de9bdb00f46f6562f84822f42b16c21d012937b62ca8ded0106057402985ad129d544e33d86750d194e263b88c5d8c3a50225e8c1ed2a252f1e16c938891a7234c62e8bd10b922f1a62ec5cb0b9a3172b15c3ad048255160f3847881bb0eb406e802b287a00f409c553d83c2382621c81be849310dc124953c819f0eb40678e08a8fb0eb4b1553df8b4e1712914c1f50459470e11b91c298d308dc63483a50e6e4f7a08bc5cf022d234e6338c550b9e2f22120c2410eae18ca120c0d9048111963b3843b2a790906197962324520eb41b087110676234c0f0846503ea0902914c3ad2452079c09c5229875a0d84388832f2c460cc4914961f007a51f40fa953d08c65512b15c1e72c53036409c562781b20642aa2c095032255140c356258fee46b2680cc470d162f72346c68d1a0138261b0871701791a36704867f0d1a1a246904e099c121a0c3438d1c9c13346c3478e08ac3f587cb11c0d92879587e21a83ad03ce587c23c562198d21ccc5a28770ac3f0eb431980d90e261d5c09c8e1907ad587602b80a4916b0e9445a54b796ba4a0c29c4241875a0d8409c875728f9037606e94b6847b090411e561b8136210a993c133264d4e960998053098e4e92b0cc6db0601585e27185f1109e1b8422286130fd5530e35d84e8a577184c37e41d383324aeca6181d2ac2b12ac9925613895e558a9b6c6070b4206a4a6e944d14964db4966561183324c72b07c21d2355583603e83b70d660c9c142560989d6134a11ec23d005557c635395e7a5221ca428a54738f4a1fa22b2c51d0bea1592458c23f060d21a630285a10a4a4a2c45893e700b621a2a25c7e3088617b2861cabd014a015429b509da04642748618fe4a62b1ce4a39931480cf00bc03354138f5a537a97fc63b0ca21c4c361489b8302059c864803f25fe0604ab48173012a444c8b195e72be20ab40f9889b20560f0403d8f2f0de2482ca25889911c253a437b920691370f040ca941290eb226c43a814aabe3458c15695f1032606548e48abd205557c6af381f30782504aaf3c2c52291579686681991fd1) (q (ReplayFast.packedGroup 6 0x261e1d7874d166e4e824b1c5872955162e3a583bb0b161e3a2b8c74b0ae21e3a49cc03b0101045607681149257102c9e448f78b9e10cc08b947511ee258a407c80f081a11ea396c3bb13b11cae3a694688e4f054c1ea46fb8e9a0ebc1b1468d8e6a158c3bb410182024f52290c32b28b1044e07684ef0182148482d81128cf3101c997467585624df213cc03904f2556a329d23f13d118ae073835703190cfe2fa833e8bab12fc941449981b604e219fc4b3228d0c6e3e885d486330ba4ad8428387020dd4142950e80bf0a0c02f8e6083cb0794052405f86320c6c141805f055a1c9c38c837f06ea0cf419d8e771d16394471986f3056a13940c281790f8a120420e431989320c6402f82ad067e0cec32986a90c5608c2329c05f055a0cfc19d82290c57010471943198506017c156838106ea0a1418c449980be0ab401e957504ea0c6c02f82ad282e38c218dc67b06360a0c02f82ad07020dd47288e330632505c142431b8506017c7308e33056a13940c28e8085070a0c71943198e561c6419d865104550a0e73b86f70e321cac162865300be0ab41c08375282e0a0c37c878d06fe1c9c37887eb0e42386c3158e8b1d2a096434686491a3a13ac68f82c38ff6344a02fce770632017c24c872b0e4e1c641bf837506761bdc37c87211d163a543f5878d058639cc02c937325060c9c1918651095219e411586fb0cfa358a161c05f0dee0dd438c86f90f1a0dfc39384990fd619d42728e951d161c8418c807b1c360c6c39584b50cbe19e4197832d0586194c728868d04b213ac94c8d250ffa348233ccd4b1ad635a427587fb1ab919d602f8675058a38ca33ac3df00be0c6403d8e1b06361264395838106ea24ac33c8e731cee1bdc3968e8b0506394412c865f0cea3354691832f127124ae1ef831900be0cf419d937306520c8c1798e770e5b1c9c38c86f90f8d182e30581a913451bee6b28cd71a6a35a41a0c68129050c6618c8341282e38ca1a0ce770632126402f86f70e42508c1ba87190df21e341bf87270fd60c6c191832f1c7a3a547458e730cbe0d041708e5b057638ca1a0cd831b261ff46c743199c66017c18c86f71ced0c6639587190e5a080432c838106ea1cb410082830e320d043c6837f0e4e12643f5872100be1bec74586490d1a358c275832f058e386c74a87c704b20c62396c05f0c570b14728434180be1be473b431b89320d0218cd29915ce1fe440188051c09017e02f8e328127133c276405f80be39dc1bf84990702024c180927b001a02a41ba809520ee1c9c39586c3011a29c40aa81932776398418c87190706386c7488e411cb639cc16d931711be24aca7486cd1d161bcc74a8b3b1d0e06a42d085db1c921f1427690f308aa1abc6c24093893239dc02f8e6106320e041ba89c904fa024c16081851c9e52a470d40938702126473b805f1cc20c641ba89c904fa024c04a803f0676386c72884e51c7e09546654093893239dc02f8e6106320dd44e4808d0e4e0dfc3968093289e0c6c00e8045130e02a416b829b09d2262c224847908f60584315817b0de6205c2d984ed0bde383c254851b062e228446e84971ce5262e4c58381093239dc02f8e6106320dd413e8a03286e26bc5ed4a0393160e0424c8e7700be398418c837504fa139422886751c1e1bcc5ea82551ca9262e39387190b761f2a4c3c4991cee017c73089c906360e043958093289e19e418c837504fa1c9c38c837f0706028c83b89870de61fac3e3898b140619d48d68e1d02f62c1a501c33d06760c4460389ae9317262ca1b89ae93170cf419d8cdb19d633dc6728cfd19f61b1c1f48e6c930f386c7458e911ce6394c728431b81260e0418c837504fa0234052895b20ee0c6c3798e0f12e10c6e7288e1b09ca3a54228825514590c66046872b0e320e041bf8375131628dc0269417007241dc180895b057e0b0432c89991ca20c643248e8a86331c9c38c837f0de6133ca2a87eb0f8e13b40ed8c091d2a38745848b0d0fea2c4202fce6107020dfc24c83750706568424c805f063238f44c3838106fe0c1c5018e7700be0c6ca118e729407197c60a498787020dfc1838e1e863738f402f831907020dfc24c83750706386c12d80471306568202fce3d1cee12641c0872b0cf21c8437986a100be0dfc1ba83830636014c2518e9520aa3924993943f2bc50c6e70d84991cee1c84379805f06360d0218cce7706321bcc745431b808e0b744c18a0319b20c6a18cce3d06fe12641c0837507060c6416e95a08633261c70d805f14060c6c18c8cd984aa394474a8e3308a2010427282c92ae9280e0238a031141261e02f8e77130e3a2c2678087099e13b437984cf0e561c64ab68c098e320dd44ecc5910f1d261e73b806100be126401e89d9130e3364a874c07980e0f846044cd984020e041bf83070e4e1c641ba833d06761bcc352847b0f8e337466c8cdb1aea35ec6c18d87072e1cfc6964cd9867a0cec66c839d19be35e46c08d951b220f8439c8cf899bf0e7419e833b19be363c6bf8d7704720f9439f95c299bf0cf419d88032a3a46b41f28d7299b3336466f951d19c1337666e83110cea39b416e8e3899bb0dfc39387eb067a0cec66e8dcf1b4637446da8dcb19fa0e943998d2d87d233e611c95c299bb337461d8237067a0cec67c8d9f1b620e5c39f83e92b85) (ReplayFast.packedGroup 6 0x51463b3879d00be27fa200c7530f4610043e3544f89121d243528650a88f511c5bb87fd16dd511e40387ff172950de3548482a81b1214357858d2c114f5622286db11614f2601480150d4a1ac46f85287a50e0caa2eec487090a17729dec01d014a49ec36d8b968a4300a400a874f0a414df600a8e73012a4da6197847e8fdb17843f6528389121214941532f923e2672993ca49165a2e04a688ac483cb00740f25317886e0c0298ac489090a1b645b848fd91fa08141038abaa5cb08e45b44e959d2a2cb2961d2c317321ffc5b952c3900a1fe45bb52b38ea21442953c541169d1a361d3868ca5332e543fc8b90995b111c656528790062682941c6d70ce149761189234a4b30de49434945891212145bd8945147d17762bb85dd0a6149463b3879d13fd262e1ca898aa47f578422b9442a43b19f44d0505589c2387c1d895450dc9385e82a8e171641415633f9054a3e72c5433f8b3ca3431fd44d0514796522cb43fa8b30923f247c4b8509b89a6135c2c7807ea0b7164c03f50558cfa2ca27e2ca7314de1a1450f4fad89c2137c1da95b308f93c6e26f802703b6565a74ac06513c50cae1958fce9d231864aac4e6f8a76121c24289a10ac2151c4b491af1321397e9928fc49c9f00a400a801d004e204a48fc685134117c626f85ed0be215e44c945218ea608ba195d1e91c9e148472f801522423cec73791511d22226c37b80952132261490c82c7020e0cac48f825913613a4672f8e4f002a0254a2c89849cdf397c72782c51cde11fc4c24e8f85c62b1a727ce5f1c9e0b147474e4f9cbe393c37b8e8f9cde46b48cd844f224139be0c2920c94ef1d641b24521a82e29dc8d682c90a42393e24192191cde2662290ca77235a2f340bf9417059206149d48015003a133c04185211c9d29de72f91211cbe505c53b94592942466a745c5bf01b616142894a77a82e005400e889b058a49442418e8b2a2e486453b90989d17007400a925107be01fcb1192192132120c53bd151068a192455d4a5594ee29541f98ae894ef0f9c1f48a769d0f588c4be4e73802a103c04a4e6f8c924542736c4851e3653b2733c25b14e1398632f899c9a2b15542ad8d149cbf3f3c0bd920c9cb305cc0bd85129caf2ce45a18e55890e12142b08547139646bc59a4e4f8a2626348f984ff211d393604685ab298539265708d7e8c6b03b41d3854f0c6a1dd24f0c37b13c115b62f885ed0ada2aa22b3d3010acd0c8638b83209c8712a45104e4181ca171271fc37906c2503271dc5332b9e2aa271cc04b299d207e40f89d88b2b1d942ca4e37839e3102718c0e72b2a4e82717cfab096655cc4734d7190361f32404c3b71ae1188e3ce874710121f1a1b6c5c9141e4ad4a3a836d0c4538ae39985729c4f10e40ee84789af703046bd4e1f87620cc44554e1d8fea1e5c91c49178d164962206c40d10460ea41948a328e13081c39d868b292a25244a18917122a192c38494969c371e8c3e54e13a54e15542b08d549c231d54af34e0f901632b2703c271007a021c00983ad0451372e2d695c49b93461c813807b1e4d370e21c84370151109639b956686e303ac21283709b0b1ccc4008774864b10dc1928480915f1cfc1028347115e36126dac82705a50d9e2a180ed06cd36c607f9450827f170409f4da38e2e548a6cfc6d526e504fe41087cc81e3170c9244073876e03c4039813e8cf3054c21f86789b2b0dbc3149466882f105cb07472788061c9a6c9c21d282136460f389d49b1f0ec419584789b0f0ea420484788e4f0a643934d85861a522a6c1d2b3094d360655093689aff4b0c0554d7b873252223a1c7430412570a217c761047610ba6bcc76904960e426bbc4eb0d4e134a5e7ca251f592f361639416977f1a74a58488d884608dc1ce888c9143167c2cb87812a212256079953c81bb0374485420f806e083a290cd7504a23444266867b0d6209ac37486f329822254a0b82cd0a42100c20d841527fa0f7c0b68185037a40ac8c788a1222606545e08bcf177a2efc5e684550f324c52450d0a721a6468485248959aea34447bf8f871eea3e5c7e68fcf0e8a0b6c22a8894862f228418b4d75855a505c49fcf87127e3dfa696c0af277934966968d249ae717b429c4869a74e21a26b8c23f135d35be3f8882c849b19dc653824d24f512863b58769094135b6aea94e89ad71f0437e4d699c0a381c4018dc89a970dec1bb81c2894b07a42524d498a8214026a3c3ad2c51351640087b29a6b0edc1dc859c9a5b34b46a387f51a8934b63fe87f91ad934966b88d49100635ba691c3a9076208ba690c015012923e61cd88f899f31d4c1b04cf784aa00bc5384ceb885240fa672c38506ee0a12670c5f9273d083e324820e99bf178c9724cdd84761b1c49b4cdb81ee52da0e5c555039533662118b0299af05bc43444c980a613240424cd5a75e30fa665c2ad1eea305427282b508ea4372630cc3f03362b4a573cae7277130567ba81852225302632f8c60829721c40a54c078b5213a25ead5b706012cde12d9448960f56dc0df466f80ba19bc941429185b60a42573c429013929c602393b908524972516c0f10279280e02984c7248d22a612c90dc8433010c6e141cb83961fdc10c41e183c2526208bc7370a82045c454877493b30ed43c644438886426a4d7c4432a0d262e39f83ef068d)))) (q (q (ReplayFast.packedGroup 6 0x3ac1da81032a8a513c04283670b161d8c59e8a89087622ac70f836908fa0cbc51a8b4107be29841cb8681115d0d9e07583b50206551402f8765010a0d9c4ec8db513fe0e6433d8fad13ce26dc4d883df11560e5c457832f13650d9e1a184a9289e017c1da8765091200a400a84850e261d2c3b18b3d087622ac70f947f06ce1fac19786f1045e28d445088fd1dc50e661cc80eb076a040caa2944f00be1d9404289d91b6a27fc33d869f1f5a0f7c4b8845f170a2a4c45588af065e29b222fc39900ca1d0c219c23704722a5a0f5c19b213d040e07581eb02050dfe04289a8820710cc04284df090e1214081838706fe10ec21c84350672117c5bb8aed143a17b43a6853915922d8c1f496028207040c21983b508f605f42078d211f79040e02f846f08c610cc1da8765010a138426f8029002a0074013944f065e0ca41988d21054a261c0f381dd09de0da4960824f02ba0e44081857101ce17140c744ef94f62b241f984e481d703ac4c2443381d626144d0832b100207ac727442f8442120a1fdc5df037d0e8e5398ac1005200545228229061a26d2042c085134a46841954373875210d41fd847c8673138426f8389086a58aa169c4872531044e00a801d090a044a12ec48509d61602089c0831e1502162ee87cf09be00540138113010a0cd416f940d0d5e0d044f1857b16e60dbc5a385c516be17a456280e70b9203048444085a89e044c5c085dd076a1f3c26f8015003a1214596848d05a62d1c219869f0d62162c2b88b73171629240428e9516be17a42e484931e1d044ea27805f0bba0ed43e7832b09c212143fb825d16ce10bca06870f167a2c8408981ed0b2250c4aa289930d3e2a4c3728b5316f61b1c29f84932381044ea278abb281a2c842178b3d002a0074013848513ae039c2ac80c102261a7c3588b7b010a28fc0328ec91d8a15dc2498b52822710bc59e89d701820e645908559090a2e0c2bb8b53067225142498113097641ea19cc015003a1214128808525b909763cb832b0fee17743af84df002a009c39d825d066a0b7ca0686af0682274c2bd836f167217145a78ab701ce13bc06086472115097619587f70bba0ed43e7875f09be005400e848504ba0ce42198b390b161d2c2b889d313b236d45a785e90d3e28ec04280ed16d601941d184930472501c70a8f0f12421f4c1b9443380be17741da87cf00520054242842f0e1e2abc21981ed0b2250c4aa29487132655f434f9443151228d459a8b410d8e08242499138886710bc5578015003a10cc100820b0412298451a832f0d6202041404433885e0ed455783670aee2cd400a944f091200a42428433146a0cc4358883b168219fc8a6823103d65162219c9cb155e00a400a801d090a0944032822f010a3bb4a6884930d3e2d021b3c9cb0052005400e8485290e55f451a808504120194ab74339963a10bc58a425d86561fdc02f85dd076a1f3c3af8487090a123458e87070cf61a7c3588b25146208e43878aab066e0e5c104825d163215dc55489932a4e03a44e38a01069610cc925425d84120e5c11c832b0fee123458e873b0f2e13bc19c883f11260d9c1a3825d138e0f7c1858bd08e1f1d9427084df0e9a27fc3d7843526e90ce631b875f12421c3c66e833706722a145558ad106520fec5194707891a1cec5c1943106de14ec2bb89c715562c64060836711da14021b3c399091a20fc43693c31af60d9c52e83df038e4da2323c3370c92191c9e2834a8bbb1f3c075832b161a10bc57a944f281a2c042468af081d70cac22480eb0f9e1fe45868803281a10bca278b2d168e12345c0439d8d364a0a075c0eb13490b4e1b78b8100520054254848d168e1d2c169822f264d0da634f928286831abc4b140eb865612242428805250e03aca5092c30dc63764a278b6b0e261ea45b382d315ba28ec1a083e5073a08e434086af163a511c2c589d300ca1d0c55b83af01ca0d849e4836281d74a1c0758707085e0da42ee940d289e1d8a2eec5dd0fda2e5ca3487130f2a1cb4a06944f0d8a1d845188b1516422c6456886d70e7a13bc19c891b16491d8636b888d091a2a4c51f8b7b13ae2d4c56f83110ec21a1c3e4488d951228d45a089cb23e62cd456a83110ec21f2603280ed11190da647583690ec651a438982d28ec72cc45c2848d16951c1e1958805091212149618a912c62108c5a787630e0e23ac3e486b1290e27cc41d8b67156e1d2c5b58337072a2ce411d848d163a164c4e980ed27d91c1e19592c314760d041ce8237062219ec34f86a50d5e2dac5b38b1d288e124c2c5866313a62484449948c81d74a1c195880529424b0c5488a0b0e0e28ec07583418682513c5b340eb86220cac9618489090e19ec34f86af16d62c743b094470b161d2c4e98a6b01d6019456e888d867222321a0c645147600a400a836f250608bc55b834116d51c1e211832b100a122424288eb0f921ac4a4389f310762d9c55b874b16d60cdc1ca8b390ec208ec2468b1d0b26274c38380eb24955286943949fa81a2624217898d091a525ea278998885f121c2df874b0b0614421b8c39f091212141b8842f046e267441d8970a91712242428b25107628c2a44c4032581520e0528302a8d3111ca53544796721a942468b66961b4b0c5888b0d0fee2bf2577d44715dd4a662c2893c90074a6440187fd1731) (q (ReplayFast.packedGroup 6 0x26041d0877308420f9477e89408477261433f80eb0dce1fcc35486b10d6619ec244848510760dac0148015003a009c13589a5133a26244d089990b0a0e843b9894125de196c34389790476108c66e89370cc626a416e8493102a264440985791cde25b40e68b031fea0f7c1f78e8703dd1a1e11f8063060e0c0c21e89a905121a1c4c0460f847e57a2135c6b313120dac30789850912121441d899d06d603ac33f86e70fe61aa4358867b092626944d08999132216141d0826b0af21dcca29896d1282253445892ef0caa25e466e922f135220544ca460f890a45da2bcc0eb090e121407f8aa90a72183c984426b8ed603ac3588489090a20ec02f8015090e0074a2a826b1326336c96f85790fc620b2343c3e50f3519fe10086a90d6219ec24484851076192e07587f3134a26744d08999130a1ccc1d086378c6e1dcc483864a8c8f164c03e956486d70dac4d280ab0b17005437a86f9065a39b404a826f286e577c4cc436b802a007424289a50156162c37a8646846f02ac3f98489090a0dac11b82390bba25e44ce89a916e21b149b84121890a135409089888c8f1be473684d30105162e4d280ab0b16191c4d085e10df239b22f0c015003a1782323c9a50b1614ec05587330c631db44b8830b0912121437786f90ce239b44ce932f00c24b922f0d05b010508161008205040e25f4a6b89988bbb12242428237047225e4371899c8b17269437a80aa8a0314ec2c4857d131a2644a42850112da02fcaab458589121cc439d87330cb22df22c0c015003a3bda2b8c3e911f115b64fc83e913e9116621083e508b10c362d1830c85bf138c9a841e387060b7a07ec1e301f915660f18a808a7f1114b0c45198a76395a277c5531ca9136e01893e286db1fdc1b6447d856254da23dc7371a9111a62438c0688c70e9cab3445f8876203a215c2f129b5078e0f184ec884b0fc46cb424182120902067c7f7019d04fe20d813e87470e9c212439d83ba24aa0f0c3b303c10e5e39b954086ff08fcb0643678c0a56321b1c747103d0d1e27a8cde867310eca8040ab8f6202aa031c32727a90006000806281870acc061432583be56a2186c72524650b7e1bd956a851b00b4a62424f805e28a2120c03510b9044e2c5895082072694055c32b05be02ac0148015003a009c4d08801102502ae0758103015613ac08983b30b1e18c4127832f1156090421c85f0849f03ac081811307665514055848509d6163c26d801d0052134c350824f09aa4df43188d77090e46bc02f8085002a08b44d48767087622ac2f083910dd639ac3f5871306c60e5a089c085135202ac16f80eb0206044ca2c810301d60b7c055811308c622ac1d4847f1c3e138401482a507fa0c9429d830d15ca29cc54d828d07450c962758015003a121426a945509a50c36075810305be02ac089846311560ea470f839309d61c1439980eb020611fc1ef80ab09d619ec35086a70eee0d9c4a089430e024bbc70686c5061a290c511823b27010c3647e8867068e2afa089ce1f09d6005400e848506160cbc194807f09aa135c4d0897112f225d429d867b0d4e1ccc8e18207133102ae16f80eb0206021419584e109be1224243801d004e121402f811307620cc470f883b064a27842408b95228e2e3c5518439086a0ce43ae87330d0608ec50e80ab02ba2bb418687630eb215b4564853907362d8c215854b13ce161484e430d86620ec43548f7882270b7c075810308be0dfc4b88989073a10ec3b3805f0052005400e830d0766223caa288ab049e0c2c1c8808301e6268439981130a761614219868f08d24ad41d28e7888d32da4257899112da24644c64113890a044c37b8120861b0e744d0873308d208dc23d847f12d24e14186840f12e911ee185938512d111a6399846906160ca44db8a9704724e12234c68f115611fc1d483df08c629fc4db8563150e103c527446391560de436d93bd2995117e02f82df01d6040c042832b08be2e543b18b85228e293439984632a8a2a8c11b846915921d64169833913ce1204185938488d308242348e8b13cd11a6344868d00ca2d12231cb85172a1a245268029002a0ecc1d48d2313ce2b24346806529a208244a486b711224c54aa38aa288bf0b7c07581030912121422f83792a26118c075810305be11fc1ef845f0766122424283792a260ea44d08971133226244be89690ac61462231c0eb07520e4c2708029065e0ca423482a5258225c44ba897912fa2954457445f802a0074242954511560cbc041833508be39b44d08971133225d44bc89890cf61ccc10381210a76477a22fc43b0de24c443f5860d27ea32c216fd49f05bd0e66a27940d06690e5e7bf836991fa28fc513820b143d0d9e5498a3f14da2aec1cb88ae866b26644c4848d13190b7e0758103010a0cac26f8015004e0d9c1b4834307322ddc625833505be0d044f3857b0b8a2d2c07380c10bd241342fc908887330ed44558e1f131210ec00a801d090a0cd4357807f13b2135c38986f10fd50da607583b506d2021456483990d5e0dba1b3c0eb076a12a41b383690733513c02f876501d6040c04284e109be1d8c564874b06e658aa1b4c0eb020610ec23e840b12f90d9e25480eb076a040caa2944f010a0d9c27e848d0ec62a4c21d88ab1c3e0da423e832f147e2dec1ef8a6d072e1a1c45743678952) (ReplayFast.packedGroup 6 0x2ac3f9811501d22e1c5ca8b6f153618049e0823a878f137c2e28599127647aa187c0ab09be018c40b851b0bd21224242883b038e209c18281611f850c1616589e70b92274a165c2cb01561fcc0fd80eb1282252c507890f060a2dac5bb8a910f2e08ea182c0ab0fe6180a165cb950b922dba08ac9db13ce274c1e489de81db14ec4d080e913b6279c1e489d281d303b407480eb874e1dd2074c9411296283c95a890f0a3e18043858b6b16ee08ec5484063838e02ac08786ed0912017c1b584e10052121c00e81ef01d220b42bc8767088e264403185c726921f7c0d088b10e5e1cc40758de307ba100c15240eb81561fcc07581fb059626843ba894b121e18044ca406386d6043c05586ed038e03a441681ef0af2264427680850912465c9a987130f2a194403180eb05960454399873b16f90b2e1d3839f161104560e380eb03f600a427082ab01561fcc08a825d8eea268208ac1fb01da07bc2bc81c701561fcc1b58487090a250c4a589151e3e243c08a811100c202fc26c85990a2e05ec0be86030f6a0b4457e83f114d103ae4e189d313be26fc4db854707ca3362031c0ab09121bb40f793530e2619448cb8767038e121441d805f047e018c29f886b2bda0e4c0e280eb1386274c4ef89bb137e151ca8f41c58e7e1ccc56040eb838e07ec14480ab0fe603ac0e2860315f907ee2a7854916dd071614481c701561fcc1e3811500c20a0410080eb0c062dac5b78b67156e19f4a8e40eb81561fcc486890b15fe196c3ba80ea81d3071c08784ed01561fcc042805f06d6138426f8489090e12143b283b90d6a2044a2785c504ba1ebc39787310efa1d34074838703562aa4182898d0052005400e8027092626a4211881281d313b4ab281ef00be1384074827f246a07140fd816102c635d4165897481d301840f781c701561fcc132950b29aa03a4187430596c6273c57c8b35156603041f783048927150c29e89d2884717248f5430f8052005400e8027130a26a44b48813131a26441cf85550b92244a0e2c4df090e0074242827f246a0e2c93d8aa90bd2071212ec3b90eca07bc02f84e1091200a400a8487087e054c12e872f1bc60f743a6840324ba0a9212ec3b909da137c3898791099a15ec14285e9071617fa087c0ab0fe602142428029002a0074013810f0f9e108c24984d30a7609740e38629105a1ad42bd8813131a26442e4830e8bff007496381c50be308fc93d430f86da242c2ff425d810a124c187848509a6108c08787cf0156137c0148015003a009c12e882d1026161435a857b0b8a26442f485c9221d09760878423130a109c0428493061e25a405587f306d6209412e89a1131a2f2c4a08a0f26e2173e36286fe8927043c0428489090a20ec02f87cf09c2005400e8485133a262473680810cae124c40486e512f21b1c8db4493933a1f3c243801d090a25b42f88cdb1322124c2e791b08caf12143b587651322268424986831ce1108e08787970f9e02ac3f980850912121441d805f09be00a400a801d004e0ec4413882b084639b4040899d1312268440987330d0639bc3b88941141e033c11d896d12f246a440489910bd217247424423815620ac41383b1021e1e5c3f980850912121441d805f06d600a400a801d004e135c269830f00c214ec4ce89a1102625a41d38d851282252c5078f1f019e08ec4b68979087246a44c885c9022a50240e3898107fa11e21e4c73301561fcc24483c912c22bfc3b893d70cfa26ec4eb82230eae195a1e4c79701561fcc06789ad047626dc30791a90d8a273c2e487d484771b1c9c1410f815608ec33f80ab010a1224242883b06d6043c4d48811102a018c2c2830f130a071c05587f30052005400e8027133a26244d0881312f20e843998683039a108c8be877312da113c4a0844701e6196c0dd814502a60f244c0430f890a0c3a2c2c029002a00740138584861f01f426b410f8cfe26a40558085090a204440a8063061e135c03e84d300c214ec0148015003a009c4d08985102625e44b483a119b236141ef83f107de252c4ba897d1e3e08741d5835d017e043a187c0630156205440880850912121441d836b0052005400e80270d0e02044ce89891342261440989790d0639bc8be8cd9061e0f7c1f7897512fa0874b114687810a39b233fc36b010a007493d89a90db61bfa2c2c9851026073c4b443c781561fcc432886d0cb62534a4780eb96120f1c572408581d6269404280ab0477205c4d4408581d6269405586e70fe608ec21a86a90cf61224242883b06d61e5c04288b1133a26644bc8cdd0d8e269c9c1408581d61acc1d8808506d6053211dc6b301d60ec435486b10cf61224242883b00be040c3f9882b102e26a411d8b8b165a2e445c08ae916e615749c5894125de283c66e940928da2a7c2e48a1923522d7a11dc67b0d661ac435480eb0762040c415881713521fcc3cb8489090a20ec02f8029002a0074013899d131226844cc898110261574216938b12824bbc5078cdd0fb2033c4bc85c912da46a44c8408586d61bcc37480ab010a2e64455843b287e1fba075c36b002a03ac37986e70cfe08ec04a858512e9198e5ea83028b0b1384014893f029a49da11dc67f01d61b9c3f986b106d600744c2823b24f656dc11f92792aa20a244d2867b0b0a09aa1e3c79908420f941e3426b9342))) (q (ReplayFast.packedGroup 6 0x204c067896d061e50244c0872712ea10bc1ef83f31c4e0ea44be442f8e660e943b98943122a38aa1e3c7f30052005400e80270622261440b882b104e26a440989a1086239bc1d287330eea250450780cf28ea0e9e187896c86ff1224242867b084639b44ce86ed0ce10c1632491948157018c1b58489090a25c44d280ab060a1bcc3768671133a08e41bf83a70402108c8ba8f03095e262427583c72ac9108e03189710d02525c48f43c78a76261405587f32c42268440885931352161422e43a789062664340919486ff018c4d280ab06d6209c9979194861f171c2e483c913210c161b5917e835f089c0d742d380c625c2165c1ed249909ae39c80e884cb1d2400a801d010601fc2f086ab0c7d09764b8897d0412266211dc5cd12d907ee529949114e5072e00e8662835f1224a75410f85324b02076c0ab0fe609ac4c2408589ca4f347cb406380c6269203ed4450315018e0428489090a20ec12884870156043c03184eb104a189430f86130a6201f44d0899d13121a0c8f6407d8156209403e80ed134202ac41588250fe612240e5948b15e22c642a08b1505a64a442898aab1c2e06ba0e5c0ab0fe6152c2ab8af916ae2cd434182d30a262acc0d7c0bf07de23e2076c015003a12140408f0b138d01f603e8b290a9a2d6a03ec54f0ac62c62031c0ab021e13b403e80630a7606bc07688111cde26520e1c5190386156c2aa8b6e838714ec4e984ef13bd06be08a86b5035e273c24989ca835f06bc2498549167106be5a785551669045608a81fb169e15845ad411593a6277c2a389ce81db137c24384850a6203ae55480ff0bd9018e03e808506d603b40e180ab00fa072c2c28817104e0ec4031810f09da1bb40428489090a20ec1b584df003a009c26680eb047606bc08a8479087256dc21a85ed02ba42744b641af876213840149235054a35d44ba411580fa072c2c280ab08c20dac042810f0dda018c27684cd0912121441d8827102e03ac11d8061061e0ec43f9805f09be00a400a801d004e099412e927b022a102c1fe82310ca24a4438885c501ce542c0c4815d29aa06bc16589a908462642165cb6f169e2ce455b80c10c690976055846106d6138418083fd225108ee1d8823b047e10dc180954b246908ee1d8952509c200a421a846108c903ae1d884ed09be005400e80951ce641dc23c80a50bda0e1421b84350bfe09fc0758221043a42742bc856d141628742e491a68397018c08784ed0396133488541cb81da01f4042836b038702ac3f98489090a20ec4ce898512d20ec44138817050a0c3c4d089a9047e0e9c3ba8797047625e2076c07d00c6043c27680ab0dda0214244848510760dac26f8029002a007401384490b0a09742668ce501da1ad4408857b0f2617a41c5823f24f6070c4d48969102626340e5896c84bb1214884910d1cc243d2076c449010a0c3c244848510760dac140820101da26744be89a10446266433e864a81db02ac3f98395131638344a1825c80fb018c08784ed010a0dac24283b70c8e01f4187828109b24a34100853b071604e405f80ed0b1202ac3f98029002a00740138813131a0b2c4d083a126c90b2e4a08943256a198428040ed81561fcc4d080e912fa01d44c240e987363cfc9eb4063821e13b405586ed010a12141b58063076e191c1bf807d061e339414084d9040214ec2be85890252079c41680e907be26144d081c726c633640ed89f081d3071c0ed84df0bd6465c3f8871306c20b2c0748af916b603b455942cb93fa27c450a856d19b103a605587f301de0b2c2e5860101d224345a18af515fe0e843ba42cb95fa2dbc55b80ed87de4d8a074c0ab0fe624c447888f31c1a24343008afd13162ada031c1c7021e13b405586ed010a1224242883b06d6137c00e80630762209c40b846708e20c3c28f80a50bda22c42ff80e9234e0c145b18b4f0b9a281a074c36b010a043c27680630762137c05588170a3e17b42ff86ed08ce007405288b101d2209c18781c70912121441d805f059603b42bc842f14c903b601484e105560c3c05584710762071c3f98305078e207430e82d101da396230eca5514a50b2e00a82ad07d602547e189bf05962b622ffc487090a17fa28fc36b00c60ec405584711c4d0f26243848501fe14e2075c4df004e389c0ae40e9810a02ac0878063104e0c3c2388467102e0ec427686ed0fe61224242883b00be0dac270802901d20f2428f8ab107ae05840d082a52a2a088410e862916ae2d8c4e78b4f16b62a343cb856101d608ee30e823a8c53122424384850ed614c4397856f0eb5147e04284890e26194428f41a189be06842f6451f8156018c238881707620dac26f851f1c4e17b228fc0ab00c6119c238836b021e1bb41d883c901d2205c41384ed010a1224242883b090e147c2bc85ff8a7214c41c588408af32d5c5b18b4f16b62a345a98a070d8e19f42e692108a3f0ec41b58e2687931384014801d047e22c4aa88301014a4e4c9a483c881d30214055810f00c6209c187847108ce205c1d886ed06d6138426f8029003a146c2f480e9047e22c4aa88301014a4e4c1e4c1a30bfe537a187c4890e621ccc39d865116f903a600e927b09be02ac03188170a3617a423888270762071c0428489090a20ec02f836b090e0c141e3830f26ee1c4c3ca80e90a7632c40bb851481d3) (q (ReplayFast.packedGroup 6 0x2d9a099c0e904120cac0e6825f12ea06440c6814501d2082419581cd00be018c928813309be386c3e582d129e21e54144825d117e260421083ca84bb0e844af894326ca097457684270fb2171c2e483c915b10976466895f0842116c1f0825d0156502212ecac901ca2d2a099c06324a20cac03a84df162209740c6814504be296470d87cb05a253c45668795051210b41e588bf12be50242e383c90265097e6658f6c84bb018c11dc489090e38943dc42098eda08220e6c06300ea16140769367132a26143f9806309c200a41d081cd131a25f49b2896d0e6e250c33c8e0d13020f843869477017e08040c8841b12ea0aa449f42398a7614644c9823a81d3018c3a380e9134226541958075100e2612074c0630ea61d1c3a88015004e1efc0c880e7047203a429d8519132608ec5b7853d16b508ee2a992a68473018c105c75312f903a603187bf03221d1c4d080bf00c61efc3f9874f0e6201d49eb80e90736250c1008e0d05aa1c341058a6d07da2c02105c20b12e908de03a8984846b1cd433e8772841301d4031945115dd07b603a898500c61ffc0f2d4511351072e40389a0838b1bcc3e6413395f217245884123890e4aca087c37d071211e2076c0db01d903be411936881db1d44067407580c6104c03a882306122632067c4870b86145a03ac07500c600a400a801d004e03b419c80cf01de204a081c747134103be36280630f3a1d9c1288489090e017c36b872f133a1d3c3a38753123e26644d08e6f12fa219c225928e819f018c076843b019e4d842e3833900ea094427e880d172625b44c880ef07321b5c4d0932f116903b64d484fd019e03b44ca807500c612241cc89a1074a040c3a786510cb219ec353869b040226244ce8397047225044a492ef1122097c25780650cca25a436383b303da55144bc410389fa033c07689950732268403a8251002a00742428999066a1a2c275810312f2043c66e899d0d42426a087c10312f213f41cc89a100ea2664345806312424bbc4498941122e0e8c4ba8969065e10445e8410389fa033c1cc89a100ea2664345873704a2018c1948437081a0b2c4be825d12d20d2c4e2846281db0cac03187fb1342513c1b186af0669033e411806281570c3c11d407589fa25c403a8063067226a4198882304a602ac19589a1066a1fec359899509d61c0a03ac97100c613842448029090a20ec411825320aa48fc19589a107fe104415480751352510c3fd88ef03ca2652055c6a90df901d6031841308ad018e031897100c602ac0678581002a007403f80830b1e164c0818075105a4a0c2c484df258a133499791d880eb018c00a801d015601fc04180cf0afa048c09b81330b26163c29d89a502061fcc1b5881700ea071408780ed09be17a41d287751282250c48a820903962acc1b68ac884132d3c5bb88f7141610e423c83df1c39072e6a281cb15b210d41fe8d9083974ad4a42836d143a2bb40a98894821f018c00a801d015601fc04180cf0b122632076c063002a0074055807f0106033c2c989a0819f26940818063002a0074055807f010601844c980ed021e033c412882704ca1abca33863f0e6208d40e5853d1321072e51d8b67156e2bf411c86810412072a11ac063002a0074055807f0106033c357955f1319072e1f78dd2819f033c4d0410f819e018c00a801d0156020c08786af1341043e8fd842301db018c00a801d0156020c08182351339033e0318015003a02ac0418103046a01fc4c989a50fe601841b58733019e03b416981cb021e461a11ac489090a1a849df867083970e9411c868519c60982087cb6b0a8e2d5a076c06312e20e9407680cf0eda040c224882d0bba018c1888979262a4cbc05580610052009c00a801d1026269403f89931322151c6c289491122097c100808309be121ca19825d127a17148f740ed8eda2614076867b134a040c21883c712f103b60318015003a02ac081876d0106122424284d30dda19c4997810301560e944d287330fe60184a4989411292283c44880ed046e097a076c063002a00740558083090a134c067807f0402589c8fd89951326121c2a384ef16a624f41048ab2819f018c00a801d0156040c0418485105613ac6bb84d30cf61b9c35080cf05a6261408187f3134a1ccca49894911220e940318015003a02ac03f8061062626644ce897524fe4e344be8201082a588a067c06312e2269439981030fe602ac030836b074a524c4a4894d112219541308235047210cc0e58b0516f611643848ae3053229ba055c1030156018c1b58029002a007401387f312e226941e38979262a267407688251022209ca278813135226144cc83130e7625d40678961123a219c362842f019e257c48a8572819f033c1d3947081db018c4b880ab06fe26941e389790862261418989750fe6268439983a50ee62504507836b003a03b44ca881513521e5c21387d70d8a043c217c3e513021c9c14c9482821f265440a89a90fe610ba076c06312e202ac1bf89a5078e25e42188985062625d43f989a10e660e943b98943122a0dac2f988b9105a043c0768299291103b673785f3130a2684399898101da1e64210828924722c0c0e59529131a071c2c283790931043e1ef83e5021e2602218c7f313422694399806312e20e943b98941141e0dac0148015003a009c40b882b1352) (ReplayFast.packedGroup 6 0xe0658003018d045e15b822a822b00542229584820700545758aa10fb903b625f9358819f105439540c19aba356c3408cd081570234048830280eb1dac2ca4063ab1e564c843402986f6297a013d10b020e421a00eca2529310056013801d0732007400a80ec803b00a4013807500c50056031802709d602ac014848509a6005400e84d5094a5152014c027293e00a44c6805f00c61d449288237015658ec1954029846e02ac19580290182513c06740c1804e13ac27e8334805313f40148063004e03040e080ed81da0cd2060c029004e03042bb810301da13f411b80ab065626643b1848d0ffa2ca2081c0ab004e018c24384850f3a23d2076c23701560cac067d63900c61d3c0f240c1805213f401383990b3500a629d8237004e16342ba858f00520e7c1d089de8053018c01480c10e9e2662060c23701560cac24480c10ffa2df435386508183017c031925101821a9c5c240c180be018c92880cf170900a62448015003a1214014867b09ae01fc41d921d133900a63a08237004e018c07680290182277c09f87771366250c7068b64805303b405f8645004e018c014801502062b043a9813f083233e41b283ab0459040e055832b046e1ff4055802700c626a44be879d0b82299a076c05f00c603b44d0810304164942081c0ab065608dc3fe89a881db26843a08237004e018c3bb89431c1a19845b2847b027e2992067c4890ca102ae013882100c501d62de8122804f01d44c28029002a007401388130156018c0f68807020502ae05580630b862634244848706561ef43db80cf12fa0e5407683e113020cf433c8a6b0e5e25b44d4876b0eca264408b89a081db018c05587c109c903a63b5848a819f018c05587b70f7a1f0403a8489090e0cec397837d19f24d9c2c285c30eca1dac08a859902ee3912055c063002a033c04a841b00ea137c0148487003a009c2428985102635c409989a11cde1fcc405875d01d225f4055833727ae1e8c33c8405128203c44b685ed12f24ad44c6948506e226444b48b5d129d03a60678063002a0254099880b135201d44c2841b1ae226843f98029004e0074409875326ce097c3e58969131a1e5412e8bca819f018c06780e90e8e073440d832a81d300a40138015003a204c03a89850616018c24489a11cde201c19580e912fa1d4c37a86511332162c39a863081d301d44c289a10742201c737806327ae253432a922f122225b433c8980819f072c19580e900c61224242881b101608dc067883b024201d403184df090e0074055867903de17b40768cdb134226a44b6898d04122642055c029002a00740138813134239bc4d48981015625f462e93d6824301d4031875308324d9c8d5825f03de088c33c8029002a00740138813134226a44c080ab131a26644ce80df8e6a19f406f40cf835e08dc0e5832b00c603a403a84e1091200a400a801d019e1d4c20c936704be07bc03f86790552048411686510de61a9c11a412180c61d4c195880b1036017c244848706be58bc1be872f127e1e545398a1f14f629a4536825d2929033e0d78063091200a400a8229019e0da43a78658819f03a40e58237035e033c0908029002a08a419580631016206c02f807509c2121c00e81c3031e057c0d087130e9e04a46f181ef03f60a9498a8cdb010a29cc53d8a6113da2994104c3a1022d07ee1eb893f087a29cc50f8a6d14c22b0c52782390d1631a20e1c029002a08a419584e10912121c1ef84070f720aa449f87691f8a07ea0afc0e9039606bc067812100520054114832b00c6202c40d818f0342386c094c18f01d2137c0138f1b02ba070c1e48599227d04860d781cb065603a403184e100520054013848502ea057c0739357253e04a40928121040b13b437984d8819f0cac031881b00ea1d4406780ed024602fc0ba83bd0a7626844ba897d12e2081413541af846e072c19580631016206c07481c70912005400e841b05aa0b44100828904121d3c32881af0442386c33d86f30d4e08ec04183a1024209840678123017e14ec3bc89431c1a4de44be41219e3604a4090426183960cac074823595160482104c06308360b54168823703960cac405881b09c200a400a82090a4208bc70d87cb05561e5498a825f13420e844ca8261046a09744d44261970a28fc59e825d1bd9097e07280ce846b525411a8a4284bb109c4a08a0f01561f62104c06308360b54100823703960cac405881b0912121441d841704122dbc5bb8b67156e2dac1d0867d046a52444a083e125de2b7466e84051521082603184170912121441d841b05a20a2416a8201046e072c195880b103603a403a82090f46378c70d8405249207bc39889a1003a121c26f85ed19b60e8411c87751282283c4c889a90742109c2e4825d0fb62d043638a8884bb172408b87db14221b1c4f84209838e08ec1d0820915762b7c5c283e126d64b4ca3b423b95822e54572839507c24dac7f1879a8413082455f916915c5082639a83a10cfa18da0e5c075041226140e589948413018c3a381cc8267106c3e640e981d204cc0e6c1ed132904ce195813300c6206c4d0413381d201d403184e10052082419581cd00be494411d818d0322097c0998145017e29a457e8b770742109c70d87cb05aa0b4456e879504020a2415583cb262a23045b5883915fe4de411a8ab7035e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x437482f92f521491b8e371909e898b041c08690568743093c911913a86cf022c29285a107420d9c35d84c5046a28942238d8303760e2c31e46eb805e00b482f46e584b21a72371c4e520a2009c347869d21b91b1e0ca95e48d771814a1d46b7a4b6531c4ee456782163eac28e85668d6b0e2ca8646ab85e61392354c1eb024d1a76057834514f9195e21e83d68cab43c408691868c6f195c32a810b208918a63d58628804f009c28cc10d0c6d0f5e1eb87ab0a311a3e454911c8343068444c468da29e45ac00090968d130164294852509d118a63d68234872b01341ca862900fd1a1e0a588de8d0b4e7497589e887a727ac1e984f68d07066c057939f10f2052233fc4f10b8919d61b293a106ba0ea43898d6e8ce305ec7d741ff80561ca40ff4665a9023eda331cb8d24c24a045c48d3c8cc34dec7e34575894650ac2ba465b815e52ea32cc031256d137e02984de8caf043432ad0e91dfe041c8354585aa161612264c2750991192e2fb864789c228aa321ca09116519060238255074e260a31fced11e4e042477346378216414231ac059277654e4a208f988c634b84861462b820e28e2314c8c31b2110a6214884c823f047c1484001805e0002061d4730fd21e9c11a4001868a0acc06183c11f2221dc00088728bff0b74023942c8143066c9cf945b0141162e709858a8bdb56ec94645198a324a6c0478234846702341198055043d0f6e14783da898b13142ff458f9712163a0f2c4e303c90e061c085ec854b1af415240ef882203ba22fc3a908bd088e04582370dda1b6c11180a88c3b010c3154021804219022ffd3a719ad17b61c58e9e8bc34fac96745dd8eaa57c22e6c1e9010d16f610e84248b6b00f40418e071665166e1d4822a8a9b15346244101820214e22cac5c51c8251ba2c7c36f250208aa2c5cc8d1abe35421f8c3f123b916160298269098e19bca5e4581806200d474c457995724f84ade880718e50fc68eb85f921fd0fae1f583f118450bfe21b82fe8aef031c21291ac89f3309461983e518c90f9e1f384f88aeb13dc0154573985231c41f28c38818f534c06395bf187115b65f5961f17d1158e223810287e714c41f945579a02310a2a6cc470fea312a298cd6921e6380c3fc8dc484d31dac13443f387e646b21f6d3e129a50f9e1f683e71a5d0fb660b83ed1845148629095311b6d148629083ef07d236ba290cd9907ca3672212cc1918420f941f78c1685e70f8c17984251b420f9c6d943f38a420fcc6d483ed1b8d0fce1f983f11b3914866998d6107de35021f1c44907c60bca28fc04715cd07b615881ec8a331eb41eb40019116217c00044ef89de33d2280c451084513e65f78bf107c22fca277cd170ff23462274cb070149138643f887d10e2490c45e44df898e128a26bc19520c5135601d848489a711fc65d44a586f211e224fc2d90332515a11ec23d04fd126e2298a38893317e4a7b41a78956069a249c429187d12361338fb083d706640f5448b8096122a1e7c3cf0321122eaae9224891312c4992448783ca08d2242c08f016a00aa211c42324e911eea2c8c2288e31bc48ed446f84b244b2233c4f9017911967a78fb2869f44cc4ae43338de23eba15cc34f15c24aaa136c46f03ee0ae4199878304da454a231c2d31afd118629187e488bb2f5493d445b832a05ac7b344599d323eac7a84311981a0c446164457811e169c11a444b8136110e4218a9c88734c4c322925b1f0d00460088da6886b11243e7876d1059048e4cd81230326146c98192688867169c14840c9815e0322218c5a5046910be1a284e483f702bc0fd442da2464e4219cc04b2486237404e833924d10d860fb82bf007209d411689c10c9e0d8471f8377060e54fc55893f0884f1034272442390ae0b64ae5442186ee0d8220bc18509c90fde22782b107ed103632f8210880f49ac0ca8ad2880b197c11043ffa11a4bf490543fd857e4522019c0330096030a1edc2910d7a07921e5c37706b90f26814807b1e5907ee02581fa878f0f049a243a7856a13921d2c47f073630b21d1c5ab0d7608d21d0c38f071206ec4bf439f832a41021cdc33b2336114c27243998072022c98f8181009a28dc180927906f20914165807e872f022c12f43959186363a1bfc03301850dc616d8745113e2cea1b5d0712806419a1b4c04b20b90d8e361823486bf17b4a6a85e88697004499a433b889e57da152c2f90549088602582208673064c16b849a802b00547264337802a2efa19ac0151b0101ce00a8072865f00542da432b802a4242187c01508850b4e00a95848203005408042cb802a28b211ec01504790aae00a849e8433005410c4295802a526a148c01513f50a3e00a933284cb00544ad4261802a1e7a12fc01526bd097600a87a08477005434e4239802a190a11bc0151051085e00a8216846b005427440d7802a035a10fc015043d00ae00a802a8447111c2f2810284430b8477c421185620a42105c2b3200d0826a0895a483f74ebc91241ed85b200220a7c675223d00261e0819b248221444388897029e002414741e5a8260aa20e5c3c10395073645d8294839702bc44e41c38f5a0f6a0d7c015282e022c2d08f4b146d068642f800282bf0b04856413f85660842094d2d51afd048e2d087e082433304662848d1985032e8c084ff20d9031e3fc87fd18e1) (ReplayFast.packedGroup 6 0x1bdc881458186fe4122062c17b00a203147d7858107fa17b62f68ea5095e3e7a2f6c4b909563a822c7ce9d09663dea2c0c755265215d62558fa4818b05ec0288faf02ee031222cc7770bd50e66aae925e828750b442987cf11c234342f440c582861bdc7a180c51d560ff47db83991e923d1c22c848b919e40fa1ccc4291f2d0316755804707fa059437981a50f9e16047b38399018a51947c74399808e51947a340c5821613fc057839901890ff62608a208733216c173d243207e3e5a064c0c924e627a2172c51d1bb9050e33884cf144101463cd8051028644447b89105096e44447f882e51dc20b9c87b839911361e648754399a2223fc4826870f0ca643aa173d4611ca643ac16290da85cb022c88886c500720b9487b8053098622b4040942b01ad0b96a1a946111ce43ac42c9403262643820a1c05102860b9417391ed09723cb2173c05102860b9425d8f2e85cb050c028879b0d8a0b940b985751e210b967dd84b71f65050e028879b05ce3ef4903817305ca144c3298f2f07323f6480290210216096c0a18ba90bda2f7a1cccf2f231e2cdc3878cf7055a11d482c42e582e60e641728f0d20f24054387917285cb0ff4a308fd920420b9475c43fda0da46041728f00873305cc2c742e780a21e6c36282e702e605842ba817907fa40a48e3908b23da431c02580af0916480c30a851309fe00d46278399231a497c4288853108e2384979439980c20b14a01839887fb1e6c173941702f21b140b9857500a21dac8e480510cbe1dc4a308fd92042050c80780350eea08441fe8ffc8ee301448c7476b8d8a05cc2ba91c928060b140bc816102e640ac8a4908d09ca4324019916285cf3ef4028c79b00a23dd4173876b0ee2442425c8ee48ee312ec25b8ede8ed712a40b7818127ea427c456876b21f63fcc82781fb22311dae0c088ad02de427c25493f50ee21dac3d18fed09623fba3d1c2dd0f4612c482593b5220d1e8e82393b521f11dae87484b121cd0b9e7ba876b0f4606047f98ee5008e442482782e7109a33ac87747a38ed63dd40c082e71fea43c43cc8ee68ed744747ba8181115a1dc43b590fd28c23fd23b5c181115a1dac8734771830222b4185876b0ee11e8646486b680a305ec028479d9e6e33dc817405182ee01423a1c4b709763a922abc76f1f9d014602885570e861e7475284bb1f691e763a1879d0f3f12e4754479d896e1d0e3a18f411f2a3d4c7da8ea90853011c214903e8e873d0c7cb879d0e863a623cecf970e1e3aaa3a1c5811ccd155e7e3879b26520144ad38f432652155c7c794611f3d155e99484399f4a01b68ac8f9680a31e6c0288fc71c8601b47a142e5809235b2036c05f08720b9403644398c421b1426c93f50df2310421c8c450cbe3e7c7d085f51f4d10e6a0d82870ce6155a028cf431f8e1d0c137879b26521884362843909524fd437c924728ba1e7402886770f3e3e7c32f942718dd1e7e258876f1f4217d463144398eaa1e6c3a1803d04de4ca47d28f5500963ccc01a84ff11be239c46b88590872123a3a1cfc70f364ca4ad387428f3b3e9c2588fb88e871e6c3aa93292bba3e943a187691ea91e6e8ed867122051e6612d803114e11e5e0b98fbc8f2b06047ba47839c0a2db4061473f83023eba340c2570c921a6446d848e8aeb022c01c8053098605842ba465386a6163e37c9207058a144c241908d23de0b1427f8f2f0216452490686490ede32945c68df686a700e4a0b832d28710b9e16294f3223a414488584b7006a13fc24788d910c23b9c085816f255a427a036c5811eaa3edc755810b09fe011c03692ad02ca3d9a036c86310c224cc46c88490e7e123c340806c85cb059499485810df2288425486c51eaa3edc27f817d1ece02bc9948eab008e3edc0858e3509ca1b947bf80c5056e163c172885b0ca63f0a172c09126aa08d436082b70c420b7c297852b066e1e0c9f88dd906520c9c17382e51cca0e440ed83528f074c141ec8e648eef32b42f447758c92095c493848e8ee71364276477182f643f23b5c76b02f644723b5c76b02f643c23b5c4ad058a05eca79910b1fea43748288769a86a00dc27f88d4834b181c2d0944d0bd2069457b8aa902fa0c849664767878236aa3b1cd4b20ed1d860de8cbe8ebf55141bc94ca8ebb192409f41eda13e07b487147578302417a308c61127291d568858fb70ea305ec8f74743a1ba05ec7bf449f8562127a243c18501160afc0fb86bd02de121a381d5df090611943814361830a05bc1b043db8a1253e21e4c1f7057e0f6a1ccc3c9229a012c3a141af835e0e623a7c04d014a06e493d927912020c023a6c195267904fe1058887027d1d0e8d19161218e0dfc84547419fca1dbc7f5473584ae1cd231cd5c10c72503a39fcf871e860b8436542f583720bd44b3473b89ee3e62037c02d14c601ba393c041011607dc393802a8e7316b411a4737aba208d239ac1f3055e495a399d52909d11c3e12d870e8e630b7416c916a841b22241064727830205bc27b470f805a29c22ffc7d10bfd1c360c286bd052207dc15f901103c91c2e0d98abc839b06540a58851255e001c00281cc8947129c35084a28e134bd485c41158ece0452383d16307824322382c27721191c0e2898dd68e03061485646ff811a1684a6e82950c150d9e0b7836684db09b459f46f59ff6)) (q (ReplayFast.packedGroup 6 0xad499d41178e9a42e2036c06d204e045c0938483169a082c0b7889b04863aec7f38fdb021a12e43874243822e049c2418b4d0416071c44d813b02de3af40868259097a31fc64f86f9137a32d43b787410e1e3f7a105c1c7203a3adc80d84dd04b212f40868cff252e327a093c1171fee45347fc8eb31136043425e8fd3169a05bc3878fe0822f0c2c030816f030237245a6902f1fd23f7425b81090e1d01b6036811702de049c8fd889b0287421c8628f2709764bd2093c11702de071c44d813b024e120c44d81431e6e425486781a189724bd20a1c13f021a19245d7413f9dba58047684127913605bc8a681c7024e12f437a41279db258047604117a3aa032e0b78181013b4204b0090be80db500c0c2818100da13948af9553013a453409f9084813b421c3ae914280db00e404a82ad030205bc0c29403061601b41a9809d219e580484a409d813a139406590070eba226483e88e103cd032e82f9601214902761b59601214d01b68cf915d23c644f43ae9080803f3ef40098faf00da007c7a140778bf615aa00fc01f00ee3aac7db804705ce032a03bcfb700ee007c0d080470196490ca5a8fc280ef1bdc0d0810d097201dc018845b09cd01de00f81430342011c30385a10d8a032c9218127013a064c03b82d705c2268c2f5852f0a563e1c30385a112f60adc9f88337260a11043de8263259a165470881168343007c75541439f6e007c0a181a11d4219647d041a18bda4c947e14143803e17b49ec80cb2ac63e92065c843158e3aaa055c2f32359007e7a18fb70342050ca118667007a1324ac48275099e032c0e386c504160b7400f8819142e27ac39285a306061b0c11a808f1a4e090a00fc2dd01ee199c32e86f30942071c36286070a561a6c34f826f0156007c54c855d151d09be02f85a105ba1b1412f86cb126a216498e819313460cd43d283770d861cbc09e835b148d050e7db81a1099e032c105857502860e647d2414385ba071c36285a10c0e1bcc0a18fa708aa17ec6dd875f1b15050e02581432489082e0658f9683433d0c065803d038e1b140d08e2d1f1e082c7da8f9f2b4e5182105d5892846014c261865d04164bec0478f60848727bc110c1990c1d068606586c508520682105c24704160aaa00fc6c5003e02ac16e8a82841716841238721046a18f41bc838504864eb406b95868343032c21c8fc681973d0c37b8fb7299a569c01e86f90cc6032ca6681a11f463e847d385f70ede507a0d0c6c5299a032c37c803d0cc6082c0d093251f81082e02f826f007a071c70c82b70d6e277438e87230c761fa47838b51080210f41b985b5018e12a472f8fa681975334137803d0b42181c10586f901963e8c7c28fcb0cc6012c17085fb285a562c608420b807a09bc2d080cb27ea12a4a668fa50343197c1108f8681970adc3d0406d9f5e004c03685451e863edc755820b019613049fa855681973aac08681a1005e032c2f6855081974fd425480ca8343163c06581a084171b147bf820b095233dc7cb460f832a3d8a2a2c5451e85173675585578cb23f0a2a8d5d91f8506862c781a11ef5151637b8fb71d5612e47bf802f021a4a14273884511ae116caef8545091d032e7bf8fa51d5600bcab18843250901b67d7801301963d0c7cb855100da3eda2a8d4230cba3dfc16e86cb25f624d47b388a702e213564a384e480db3e5c03684cf27ea3e942ba839987323f0a036cf431f6e01b43628fa52846014c261942b0cba15447e384d509061b147cb82dd0aae095c25b95df19fe363422d860f1991155e97d8f568aa33f1c7cb8f7f096e00dc3ba854589fe3d52214c4c3041713b430f86fc80db01b47e340cb9e863ebc06586f70852082c7db44298d8a3e9401d95892846014c261943912724fd4af58b6086235624a1184c328564fd415542eb85664182105c48309221be4105945d0aea3f3caef86651bc9082e37c84a91f8e3f3caef81e70cca239441b869083434c947be40cb9f5e1bdc7d780cb03423eda065c0cb1f6d079e25894348343120caef8fc70d8a12dc7d295892846130c37c84ed233a155c6f240cb8956577c7e38f550ed23dfa062c047207e3a3c42940a1832a0904a3e809e80e30d140d0820a80a301c44294013818a444c02880c50ca6476c338902b0d8a02844e48303002647bc0b9918f08524232009c04102e61bcc43784cf04ea2834a64943f002617340f382eb2afa47bc2898d070a8a032c2a88310814347bc050865b02e61dc483687551d951dc6050918f085310a425c8f2e8eab12e467b442988523cba050c17310de133c0b0943f0ee2133ca1f816110de1bcc0b9875520f241b4844903d0142423a3aac4cf02e605e4104943f02c221bc379865b0a261d548c791c921924834050c2dd009602823aad1a7238a13fc1a284ab1b49196e0b9912b20b244fc32d87551de1196e0b984cf02c250fc32d4771a302420c8dc91eb1a5a4302050c5f50141196e8959059228a196c851467180a2031437b91da8ca73ef4062c051018a3dd433881811fea440c437865321e23b9c885875520a11dae66594488eab12e421446719eea194c7fa91030ce24fd40c0816f213e1d5487490f5209634b488347558d0a12ac87e470f806a13fc05792a9091d1a1682880af22361a1487e4671899e12a4885818120a23b9c21490f08ca7) (q (ReplayFast.packedGroup 6 0x240c7b342db85b60b9e9bd8fc32c2a3e9216dc2db05ce3d44b0a907c85cf0b6c7d7808f0b4e08d414880cb0616130ca1186ed0dbe05c421482d1067611fc6958d3f05b212dc83242db9f8613fc01a80c481970b6c238818108e2032c17382da88e33e5c065c2db019611c42a8889b02de125a2a8c01f23cd125e00f849689cf007c0c0816f092f425cb0090d288e3032c22dc01f1f99032e16d83330de2032a183c10d1735013e28e804e85b7463c00f84712415074e2ba84b70cc104fe00f920a8143097c04ec6d1284501c60238ac680db1bb4316404f892e238c47f8568803f14ec04b801f002500ce227813e803f01c4362853b012e074c16e82db013a000c0198041030a13942278181003e0d8413a830300da133c0418c0b2992013c918406da1020284a7f401f88b6007c0e982db013a14ec0c284e5030210dc036826382de3b7204ec1d305ba01c422d86c50a76025c1318513013a4232131c2db03a60b7400f8f2f282e059c0bf82ad219213940ca844f28ad027629d810909fe02720e9c07103a6098c0c082e782de0b9a131c071231d074e0388f96813b303c04e8ba8818b04240e9409dab0e0c1c1c38377027901460ca8050803f0274038853b012e03142a8801f231e139c0b7826289cf00c425c810d09ce0654062807102de40d22a8c53b0aa2059c03880c5006212e408684e7032a06048554551812e007a2a2d20729d24722264d22726b912c629d911b004e38bc87e409d812e14ec009407180e2018422d853b05b60274162889b0276009c04b853b0066129628995931751027616d807100c2116c29d910327a202748ed448f974e13ac5d6407185b60b1424786f7091e0b6c44d845b012e14ec00980330a2601c409d8ecb1e5a3bc408484ff0c92120c65240719136500c5e6908d021213fc8a4807122c5123e04b853b0066476a16dc09705b5027e91e809e80e301c4272445b812e14ec0e38012872b103c1ca4441806e1a0221cc02d268510de013863e885f00f433143db80c218da18cc61b07b509b618c826c88530c2c268438186f20e020f1c38703c502ee2d780ba87e720b41f944278a761d0c3cf440198d652b462f439984c21f121b9c53b127639a4073436b845a487c118435ba57613b218ac65f0d2d0c4625b870285b714ec00f427983d64402104d3292a69049e009801f006605bc09341a7889e0ad418a4127834e000c0c0820904f2061437b82db1d9241d4093906a85b70b6c793810703cd0b6e77f90a909ca4e3c1274279a142415c777819525e2041c057885110aa211c43889ab051a051c0e883e1030a44ba104c20902de42ea104cf19032a4bc4428818110e2418c83f41a78006071c8ea886f099e05bc37b93f50302061484e81bd0412069c98e8bbd10a221c413c842f210d09e68a090a1260e415a0d3c18120d6460c8b881fb215100ce009801f02de00ca0d0c437094900ce00180330302061406586f7034e09e408681a103cf00bc0238255245506860d090350972079a0d0c1a1216109e6272827902123c140368edc84f33b0c13c8ebe834f069c16d80c504c6414a16dceeb1dd201b476c427980da04340848ed0834f04340848ec08067000c019886f099e05bc37b93f5030a071c0de81a709ca09e4af290b909562f0a13cc44f05ba065403692ed0abe2f0a0d3d1772162069c8c940338066000a09fc3df038e06545dd8bcf181500ce019818122fe05bc84082dd014242fa019c279280606140c0816f233e44f48ae9081236a00cc85f4051833242f2001c00300a2409c028902f00a20b1480f813f201606144e484e51ffe3af422782db04b60434af788a3063904fe0c2804101161b144e48311201640647ff84b7084d014602882c5027e47ec0b7835b05ba031476d80a103023b3a1adcf03215e12e4018810d169101b6227819500d904fe028813f02de06040a142f38062082e25d8e66827f05bc09f41e7838e0654b008ec3006218dc273413f83020b140e384b7027e098c7619035006218dc5a4413f818a04fa04ec16f0302079c04e8f1925ea42ea0f3cec7207224a40188b4880a3010404586c5058a01440b7818106220bcc10581e723f5082e105918485e70bcc1ad836b095a46fa1b5d461237d0d6e16e91592172028483e42f3a30e0b9e8388263ac0242c2036caa52639014616285ce800701b4028800304c645348048ebb204a12e43ce4263a04e000c1408ffb2016095c0c081c702762e7408681091d5d000e817803901161b1480f941703020c440c282ad0006400c7fc90130c9237d417340039ff6000c1798fd704c64032179c4b10c920b9e32f8257022f1a544928923110a23749298f32800740047ea84e509621924001405180da045c028914d23f646543aa8f3680a301448a191871e4e12ec67b42638c9212dc00140518502120c028826304df095ca5c426380a2120c1408649038e060409d8f050caa096463f4243830241c2028d12d1dea0434899903f097a0142105d06f2c0242ba001c03702120d1427f848f2546000a08bc03900da022c36285cf282e05bc1888181030a0ab41668289022e461c16e84e5237e113c9d94117822e46540f3c2dd212a028486741178416079c16e825722b2045a0f3c24311be079c8bb4243908e42c4120836a841744b48ac9136824f0b7412a903f089e) (ReplayFast.packedGroup 6 0x17a2036c45b003b01b4104801d01921ba4a1f84a90de20aac376817302f648348a49593231e0c4490340c9855601b400e817305fe05e427281e9211a452490290c92b2600d4057834501910c463b7844085ff01b40b0801c85570824036801d0dda05cc04582c5139251140b0817b038614ec28984e5012e458c906918f0e0e0b6422895931afa36b492c82fe8413476c0f4c06d03cb05ec00e4077807201dc0f49396838752bc0e1823483a70b64aaa41a58e2e5092091c28117c501b60368faf0dd200c425c80471f8e1bc47cb825b00d6210c9218fbd023e3f0c2d0829124ea3e1a08fcc3f29ce3d9c2198f8680db01b47558faf0dd200747d781230aea3dfc1998f971f8e577c2418257132e3ef47e38fa5003a14ec3768fcf023e19947e1869916b25062091c53b139a4ca49bd84c306223f1a08fc5a1046e0692036c1231d563ebc0fb803d0a760074048806d0aea3ef429d801d012201b47d286bd02ee1ba408f825f1eaa3f3c7e184ff0cca0792036c4c3287e01b2091ceab03a6007409181771f79048e00e8faf1f0e14ec7aa84ff0de23e5c16c81230dd213fc7de8fc71f4a007429d86ed1f9e10bc3b781e51f8606942d086db153208da0f2d41926021592091c2090986508c28986d91b11032ea0e8dea803f05fc0f2401d803e0074889401f8196007400f911e8197032c0c0812283c70dfc8cf412382461ba41558349097a0aac09186f1003a43c412d905101960aac00e816f213e042c05784ff00dd06ee2d0897b27ce17ac3f386dd03c606ea155c0cb05560074091853b1dce125e303808b0b4222b4249c18509131bb411b80710bd20c8427892cc8557048c15586e90693007488e42ab8196060415542db84b600c49dc849322350aae155801d006212c400e853b01960aac25e8349092e018409d867b05b61c34140848329e6122412d84d3886e31fa244c097037a018409d90ed07b607ac63b42db806212f400e848905b5125e219803121e2122612d94a321c50d2609182ab008e032c00e816f058a226c0c2853b097a19ec37142ab896e032c091818102de007484f82ab0d090b6e00e90f085573b9c147c181115907260e483488247007488140cb803a3dd2036d5890556508a00ec06d003a04fa036c06d003a139a03bc4c321c901b622d801d81960c2c0918489051e032c00e812309120b6c03686ed00ee059c0c0808b07461f3419d810d00c214ec5d280d920d22ac4173c42509c90b6e16d84970912048c00e80cb06160604376833b08fe0b9c61985fb24190b9e091806d084e1224065830b0dda11fc19d801d0dd2059c29d84eb074a51741738c39032a152c5e085df1861109e0459397284656242ec86d126b90b6e244812301960c2c03b828f8dda11fa03bc07700da122409180cb0dda0cec0c6830b051e0b6a03bc06d0912048c00e80cb0616025c2d0816b052210a416884270dda0cec03b442788fe2f3c4cd40778b420a44303809714ae350412f85fb00ee34ac16c86ed1f110c1e25e8b0a80db032c2448427234e113c0368061003a0c1c0b58556860f032c04b81bd0d8e0184185853b17822b5c18344278cb201b6213806d092f00740c08f2e884f109c065830b09120b549e78fc30912048c00e80cb012e3ef40b581bd061617dc0cc8cbd0c3e0cec26944278912139400e80cb0aba01b479a81670bee0664323849680db048c24484e5003a032c29d86e90302059c03684c3084e15a4902455d9d563ef42ae855f01961224272812308661ba421385691f85157e2ae848901960c2c21482d11f7a032c24484e5089e048c00e830b012e05ac0de855f0de611fc3638cba8abf025c0de855f084d1576244812301960c2c29d958926f6130c40c89eb08520b442ae8fbc83cb0afc0fb829102ce07922b4c1950c9515762448123003a032c0b5855c8abf06545dc455d812e06f418586ed067611fc65d8d3f096e432a2abcf2f0cb248122a8c25719711226244817f003901b603684ec89bb1ba426c93f4892f433432c8edc89133ef40c1801c884f433485c8489219d0e7e2758bc885cf12dc25590b68247048c8ed42db85a210a45f941239f5e060400e40c58bf6123a04cc5fb14f230ca03bc6070b421b84465944c80e3181c2d08a512899007600e908d00ee031400e80cb1da2011c32c80712126210c2d092430522419c16c816f073e0262062c01d211a01dc00e808b01964204a0b816f115a0614062909306161684303825f0dda0a44a2c833b0daa30cc60585fb10f503162fb81992c2a40dc3239072803b14ec00e813b018a144c69b401d8a76031428984ff021201dc065809723b6505c5d48123028a065400e8bc482470c2c3769459185e115419d816d21a90316065807701160c2cb0080c50b42097c148812302de061437690a708fe0cec36a82d91815048e03b960129fd044e12b864918fd031627f803502de031486640779f7a14ec03b813b1eaa0274084853b084e2e9c26e86ed091e17ec7e740779eaa01dc04ec6e91f5d01de16d8faf1f8e181c27f853b096e580403b84c328465624297852b013a1bb471d86d704be3da4a268b130226254c1a44077896e13fc0848fa50246558c7e788fb00ed0b6e2e680971f5e0b6c0de82e7092e3d440cc8f5309123d242618f53096e2f0a24bc03509fe0314b008f6288e3)))) (q (q (ReplayFast.packedGroup 6 0x3aac7ba8f671f8e4c64266812d032a3e9493484ad10a623849cd851b28c63ef2090c00f02420cca097c5ad0c1a141425f8525036a410c2f4812f0cda1f92028c13f00a2003c0c0911283c7065425d877a813752d442982e30062011c03084bb24ca50149db912c80a304fc04d805103c6003c0c09205296a214c17181238062481c091918e83e354b400741e3801e048644d952c80a31ba400780970242059c02841218dce06040b381bd024104fe7ba8fc301360ccc01894b510a60b8c0f1813f1f2d078e04d94b510aa26ac0cc83330dd23e34373848c8287003c0b58fbc827f3f1c091c4bb1435026e04d8123027e3cbc007889b282e1ba49b782aa827f026c7de41238136476a090c62f07e22f2204dc00f0302025c007809b02d606f430c86e902461bb40908ea71d363ab427681eb0bf20e7a090c097037a186428584cd007604b49f2836f0306039c23f834b11d63dd4110839b0241048e378809b8e7e003a048c4b50895016eb0d9582801f003c17f80910622048c84a84bb023e016c00e9087006204fc846405b8062011c03588432486414400e90870c1a018404b805b20fa4bc404d85ad2081048e188809105fe003c00e812302863edc007801d06220bfc04881230ea2050e0a18031027e0b6cafd86150de200c40239207231e472454e88451086490c0f1809b22f649140a280af09c6458c16b8831067205e40f88a4085b700c40a18fbd027f04fc378817b1f8e3e947cb95630885050e254943e82470c4404882ff001e018400e81231f6e442c8fd82f70285048e0188061012e1834091805b06d20b6c1b491c92226560c97a81e310850b6e378816f05b60dfc1e4c70921f90dfeab188432b062a7488e42dba1e24bd485841239f8e3dd425d958310863ef4ab1813f1f49024617f800f062202448498f55003a421c01890950976047ca0290510c4e0184afd907d0de241c49dc851f0ef6210c16b82d911ba419ca5289f70b96048a08fc25b04b241c482f82c51ea9024618882ff001e047c04882db069305ec90242db8062007416d91fb09761bc48c3825b0ef6066c86282f782de47ba16dc0312bf60da40bd86f1231e481c12d877b03360584864411f80623f1c7e184bb0de23e5c12d93b91086490c08f8fbc81230d2437880912236483c25d92f5219a05bc902409185b600c48898091240d0b6e16d84bb0dda44748ca82f724310b6e0189607223a43c40b782db213d0da625d84af239d0d260188fc71f8602447ba43118dd20bfe007908105fe0d248f18faf09760c421a4d0811f5e00748ea866900c22c8c188c31125ea255a188d53322050bfe7d791db001e42048f0816f18c242fa02dc4bf2516016c00b90430cda1284292860d0746017c36b86d10bde573c2348a250e5e04e42cb874b0b3906ee3028525072e05bc0dd42f7820e0664a5a92b903ad024625d9606801f02447558091001e3c4c7688f2f02de3b74203827982f63b9a0f4d417038e007404b816f03d1078e90390c9095a5732048c1e3001e09e437494170de20244155c01d239247bc8c79207099a344437684ad28b2444c9068455185909e60488fbc84cf1e242cf41c9803a47ba048c01d0de202440e4826702f6568c82542679e9a34447a241c98122007404b81c704ce505c0b795a3030a40ec24b9023037a0722133cf5501230074048826702f6568c8854267803a3edc6888f748123007404b81c70122505c0b795a303d3061424b81bd213a07260e386ed28b207a2048c26701221af4219825f04f208847c58f5d1f421bb40e48fa684f3025c0e381bd04420074934885110e2418c7b08f63099a186437686e91ed23d942fc84ad198d099e7cb8fa51f0e1bb416c917b1f9e214422a8871276610a40b884d71ecd078e00781e304ce476a134c0af1e79099e7d7953522fe46d4881804b04ce44f413485a105220da48ae4269aa6a440c84091e1253a2c6c4284267a2fe06148cf8267079205bc8ae8bc7217d099e8bf8185233e113c8f08487093e45720f4c39b1781078e8ed800f1f5e42048da9403058a05bc0c2804b22ba44f40f190be83cb18142d085eb08c2268a0e9c1990bf2174a029c33b1a85003e007805303a63bd437486f109060a0479b8f05276e52e20e9c0772b12146ca11801d1eaa3edc98c8d111f863dd47de86ed1f9e1b442fc901108e101de03b88ac80a7003c78e805326f6074c263866f03ca3ebc01c924e80a3014413c41e589be146c98c8faf210247849d291030dde47a42fc890312ad04fe25f928b002e1aec2d08236801f04fc0f2800f03d23aacafd8ee71e0a3cbc0c2870d02de08262728efb178e3b720f4c13f03ca003c00e8f26801f00740079423012e08249b78d111f2e3ef47e18f750c321bb40f481990da21b647e782d9202217e43b04209a3de08247db41e9ab1214a4688936f00a609a4a11803d0dda017c3688585202207a47ac8f6b1f063e047c4819503931384133400fa8464dec98c84271f664ca437685a10c0e3ee436b86d126ba003c0e4420980ee0a3a0f2c13f1e3a014c1348491185600f40e984df0a5216140f281e98d7a0bdc1e9951883cb420498c8faf22ba476c8bf91e105b24ed4a7f41d3803a475209fc01d0de204fc1628ea2827f0b145018fa880db0ac40e98842803b01b400e813e80db079403640c99016) (q (ReplayFast.packedGroup 6 0x3c04b885110a6211c43882e311c2328c8f08367236a012c1468f1d058a0d8417f402d8012004c8818faf23b606148cf800f23ce4574170818102de420485f83c1032a027c1344013aa6a002600484268007000c0094009833a0b14045801d012e00b402d8009230e39ec73e8f2723de46fc0bd818522161394227800f23fe000c16e903f10ae1bcc452920125ee4c2c18e91f722be094412f823b0b42181c16f852b12ca193c19b400980b600b40ce82c5012e003c004805f231e3c148bb817b06ce05bc8c990b118c2090a036c23106d633e42e24009833a01b427289c9001101b6a22819c8013003c02d80091e5e458c90580470562140459b8033a41a1bcc90340098012016c0ce817b0066113c0368edd214e011c217406d82de0672019c16f213d00260a2802d001247248b187072bf60ac40e691128013003c398802d033a0b140bd8097001e0c0c019800f012e391c87e8ccb21c60d9c004911a8067051404b803280b700b40ce82c5003a2724a2284e500b605ec0b78181051e42e48df917720fa456c057945f05b24ec48e6402d833a0b1400e8097005a2724a2284e500b605ec0b7818100da461c8af910b218a0b640f4834e80db016c0c0816f282e0ab4007945f00da46648ab90b120e257fc8c9406d80da113c0f6911a80db012c9d9842305ba45aa02dd417003a025c8f7918f22c6003ca2f8d1105b20c0c90291130332113c5dd8763181500b6248819d058a00b433d800f00b6482c797918f0916151202dc02d0cf60674162817b00da04bc02d406d801e01b48cc90f10062505497e8181023d01b625a803104b6399c54e806d223e210c0cc96132425016e10781f0805b0674162801d005a3cbc79b8f051e4e132c0c08ed127fa07c492f885110e23cbc79a8ca304c500b6105805b041606741629207232a06040bd9095005a12bc1bf405b833a007404b86e90de612bc15191ff23de004c2d086070302016c84342a3833a0b14203420b80960674162820b240a003c0bd82ab2236214c25782e324fa0604849420b8416003c37984af061a0a8c26582b6861b0674162920b231e17fc90642b7833a0b140bd8185074a43c488f8ccb22420b749e993b284170674162920702f6003c88e9217006210a40c0820a854706740bd801d221610a40c09086833b06747cb82a30dee3f1a151c01d1f6e3ef430c82a311a23aaa151c00f1f9a00747db8fbd033a3e5c9fd8fa51c72239c42c84ad1c6638d41868fc30b4210147c381f7056e08ec464883d079a491416b82a30cf251344059304861b003c7e6801d1f6e3ef40ce8f9727f63e9436486f91f9d067600e8fb7001e3f3416e819d1f9e0c347e1831b1f4a1bcc7e382f31d563444a118f750cba4be218dc19d1f9e11043798fc6861b3ef40078fcd003a3edc3798fc7002e0a0eadc8fa4833b003c185801d1f6e1fcc37e84cb033a3aac14193fd1f850a0e00785ff1f99075642b893305ba2cea0cec00f1f9a0b7400e8fb71a223dd40ce8fa526323f0c97b9338833b00747db8d111eea11543f9830b001e3ef437e8275033a00f47e682dd0c3238cc71a84910096497c9d9885710aa0ab449989ab25ee3f0c2d08235061a1b3418d87cf0a4e35cc0c981d503a21fdc3fd81051d62006c54a822916f2193c326839d1b9a28f41414441801e56e47e6442f8562108a00bc4bf002d109e7bf8427227a007404b91431ca24524007860d28be06042d08ef520be05ec86e8367226e12bc02d4427a27a3dfc8a4842702f64372213c4272296003c8a7912d2c22214443891490eae4524983816f2149109e44d800f229e417c8a4914b084e43740b786f9214a45442fc8682885300d42579606884f05ec8a44407a7fa132c37e43f187320984acc43ef85be0ce42f443d3a75213921cfd3a903150d3e1818032869709540d340eb8e4a16ac19c80eb0bd10ce62d587a504690cce39486c308d1038620e80e101a600aa02ec05d0cd6175218dc60d0bd217ac3e78447285a1fac19a82e1047606747c4427784ee42fa188ca0905050a36016810725d20a3217fc00f23ce46d471c91e285ef4254838907d1ca60b1482f42db826a25aa105d095041641c2107d4611e09005e9458017041d0aae8c9903f24250a0e13086c2811f023c264426f8bf20c6a110c00f23ce40fc16e8f1d003a475499c924523c24c648da420fa0864a2cae9825e8413482426591f083e3003c79c41e398f20fbc641400b801646d20e4d15d217e44f41e08875227506d62018f09031104fe046846280a3095434e400f827e014400781c8827f003c00e8fb6825f12bc2568f3682433444a9a40dd86d23c4a00fc0dd0c01003e007801f02ee1e5a036c4b50ef501460c0800e803f01440078121025e060409f81f10dd2059c00f806d226600c4889920703c64322091d2072292083c8b1406d8302463a00fc1f1001e059c09f86e90302007c0bf84e5231e4324091806d22c504fe00781f128be1ba409f848305023c1477a826f1e6d04fea2f8167003e05fc78282091dcd04be0908051027e3ebc37481b5025e3dd437482211f4a12bc0188f671f2e3f1c0ca95f4844318349fc41b580c2577c241828117ca050e030834e825f01447d7860d0b5a25ec090813f00c21ba4018800f00860a0c0978fa51f2e02447e3413f80a2003c0a18faf0dd2) (ReplayFast.packedGroup 6 0x17120d0c1a1262d07960c981e4824f049c78e420b811a097a0ddc1bb06cd080e283850f147907fe02c8b548013002471e41fb80123af20f8c009203107b6004900a83d700247fa41e980123f720f3c0091fd10756004902883a700247a141cd801240b20dec009202d069e0049030833b0024813419b801240ca0ccc0091ffd0656004902e824f56b4044411f823e322c6ac855b1a9d047e08f8c890a9e355208fc5430a82324207ece6903fe2aa2056c7c102e248840df409b985e30e42a08c30812f025c629854f1751025e2a185411765024635e83968113002480f4067826a07bc235818e80b706ccae49134809700644e8401d803a463c797800900f640aa023c1a90bc21854a1f94dd2c3a4ac418093170afa1842016c4eb1bb90076797830b003a00b401b9207146e011c8a484830e6a095c324916317fa2f94178829904fe49541d58c27186a307c1f083d31f79011e01b91db146e3a0c9038e810d8a00f407e84a909864724aa4865f17fe011c8b189c91f79011e32f821109ca0b247de4037801240aa016c0092056476c79784cf1d023a0c07e80391f79007679782ad282e3ef2009c3ef0469003e49785d68013016c004804b001e00b48c7920b05ba004c79781e7207e215c452801d0122444a00ec107069655a48464013809600b48c7801d001e482c16e805b00260024a0b945f1a220ab490291130332584495e885722c622944a383d2805b0074025805b002600241008097011257ec9b784bf02de21a40de809b006e07c47738f35005a066479d86f30502120c79b86490aa100de04d8089003a016c00995fb097e05bc434800f0012011c01b921303ce1904083817f212500de01b80478136002412a801d00260224afd800f0ed6447a01bc0470012004c00e80890136095402d95fb02de1aa442982e300ce041442a8905006e07ac3bd84bb097e003c08380ad242e425c37994632436146c0e940ad8012026c02d81850c81026e044801d00b6004cafd84bf02de21a49b7800f0096002410091991e0a43c48589193013602b2044c01d0026012c02d8089023e45dc782945f02de06048c990b103f641c208fc08900b6047c0bd801d001e016c009812703e2517c0b781812426434c0fd9096824f007402d801305ba049c773945f02de060488d909f257e4142093d25f10ae229416e805b0012061426a411f81120074007805b0026474c78982dd28be05bc0c091cd21724ed483e408980b6003c0258009011245dc8e9825505ba079c81f8857114a024487e8107034e55a483e409180b600240bc864081130224025801d0026003c8cc861901220022056d4b5232a2154379890519c2466a048c4ed0996394c8ca4089801200bc00e80130c32003c044811f015a024490b411f80120da467b40ad80120954017805b001e484c257877b033605bc8694089803a57cc009401d8012080400e8097011102462d0809080970024100801d012e012c044d1ef001e049c8ff404b8026016c44d8009001e0224a2f860d27fa1bdc9fc84a9013e05ec0b7804b223e07c484b92f521a5012e02d8009001e004c044945f0dee18349fc809f02de05ec9fe84a9113602b47738ed11e263cdc76e804b1e66065405792eb029102b602d8009001e004c044945f0dee18349fc809f02de05ec9fe84a911360c2c17b83c91ca6447497a90ce813f482c79791c91ca6481a044c00f0026016c44d80891a2257ec37b809f241642349028f2f0a8a237c43881611946432204fc05b02f60226007801300b6226c004809f240a484c88d9093030a4fec37b84e5239a483c3ae8e39095a459447394030112560c79a409f801e004c02d889b013e444c905908d033202b479794b510a2215437c8871135648349838499219205b427240ad8026016c004835328062f348e4916309ca012c175409f8026016c44d93fb0dee027c25484cd015a047c0f88ee71da23cdc71c819911be21c48318262823f004c02d889b27f6027c25484cd015a1bdc0078009023e447c729911c823f00240179607280a047c84a40ad801243f483e8f13006e581a04fcc130025016e009805b0dee00747db80131f7a186404f800f1f9a3e5c00482dd003a3edc009819d1d5634447ba924510a2225c3a28f8710ae22944298fbd006e012c02d8e331c6a251c27286f31f9e115401693b3063a3f0c10185a1047620cc46480ad107a2dfa0cec00f1f9a00242578cf680b7003c7e68fc700b63e5c14180091f8e016c7cb8257001e3f3416e801d1f6e004c7de8619040212fc00b86fd1f86067468894211eea577432e93390332215c99e88a5126620dc042831d0d9e1a4c6b58434833b003c7e68fc700b63e5c1798eaa80b700747db80131f7a186402d809fa7f23e9202dcfc7001e3f347de801d1f6e004c004820100b6394c755405b9f8e1864a2f84cd1a221be47e18f75090657747e784ad0bf2377a016c1d52c21004e7d7801322ba476c0048185030205bc8cf82772101004e00791e70012004c15d82c122fe467c16e95352206088442b88a5128d004e8ed94ff23b606048408095001a00e4009817b2205004e78e80af003a475497a8cd509522c8c94591e08013109c0048faf0026440c0168221058a45fa016c009084e476c7d7802d057e0604840804102de42fc05781f70026440c00e91d51cee))) (q (ReplayFast.packedGroup 6 0x52720d4c1b90fc65382064c23b0c1a168418c88c9066e3a4429180c8832f082c30381b31e12372cb0e80a9054214fa029c0531d5505d631483dc82bf1be430386f100e504fe1e58674822f192432f84ad022d04bea2c8c32823309849334113811a08d2084c7d105e503761eb81b1087a02a2029c0531e3a3c14162889b03f650047978ef51da23bec0c286f902de05ec0f984e51e763b7477383450566114c08c408b865e0984acd405380a6010404a82bf1df6014c7978041012a0afc0b7808b288a05ec7738127038603749fd8edd06163c4c272844f02120f0423d41098dda1bcc79c812f081a3cda06ec0dd02f63cba06ecf2f1dce049c1858181027603743768053288a11d4a2c8f2706763b440848ba480a7014c77a40dd80a63bd41858f271dce049c0fd81810276022c4e49445008205bc76e80c501ba1bcc0cb86f309d61a9c35986af00e618c414c893b00ae3d7c13b87590841037626c8262818b4eec39d824280a73cbc13c830b1e5e3c7406e84a90302071c029813f1e4e04ec21b81130de6031479d411384020c2c79b82810906044a09fcf3906163cbc78e80dd03f608049fd95f31a6250cc789824d1e6e197c12b86491a35014e0e38f2f1e3a07ec10087011df60abc3748f370c92061402940dd94423b9c0b780dc826b0be4a8486bd02be4caa029c30b215a1ba437682cd090611fc029411987820f1c1fa4047808e00dc023817b03a503de2d0821112c615ec22c85c480e7168400980eb06662aa403883870fd5019e190867e808f06a4172807300be03dc30a82ab26920bfc99694dd2a5e006400681190356011c570813500ce07bc124813e808f06ac0ba80f700e60b9402341ab81ee01cc2f0413f81ce03dca6e932d0c2a4fac03981a909da14d4958411981ee4d2400694dd00e60b9404a85e10646101a07bc07305ca023407b8339050503de30591da80e7017c03981a90c2e54bc08c813f04da476c8ea85a102f606ac154827305720b54042834b274203dc2c5817714ed03de07b83ad1c910d2e1a58073023206a48ed817b055209cc16a919f0c2e268c1f3816515e50d2e08c81a923b60ae42d081ab0c2e54bc23b932d1c910ae608c82a923b616840d582e50352587418094dc8553185c0d482e5023209b48ed89a30fbe168409f808d27d65374174932d15521ca41b14273823205f48ed426d82ea04640a6413f823206a430b934d23b504660d486172a5e4fac99694dd27de04fca258445023217ba09fc617035254bcb0e93ef269604fa102cced19d20f8467d418fa26611ba09fc61727d648dc10240738352185ca97813f04da4fac996805f27de04640d586f900e504662d484ed0afa2aa2039d3490036003400c94dd265a06a4b0e82ab05ca02349a5830105a6046403989c9075a08a4aa882bd1e12063a136c13f0352185ca9782e52692016402a827323b62aa43928729029a09b4361820a84e705340bac05f237904fe0d486172a5e48dc9a685ef0fc605d402f93490032003402c805700aa04fc139820523b509ce9a588b682eb09cc0ba934884e7185c0d4934d0df2476a0bac617035217ac2f787e3069616ac427934d273254bc17294dd00aa015c00d800d06020d3c15494df067a454c15c817504e64a221a7c2bd00be4fbc06d818e8697015c00682e5058a0254a6e82bf06010b969a0814d05ca16b437f9349001a00649a0923703521bb430a85e109da5374a97805f25621ba42be856f05ae0be4afe81ef069e11242358095055a463c79784e5062f481c8b190c904b6555418b42e5811a0d2c30a82e529b90d3e0f7952108d62b6a1a5d34102990cfe3a387c485cb0a5499f420d8b920db448585fc800f001c106426f8c921c3a134c9c900820b1404692710c69088611088050ffe34a2131c1270696098c0cbc12703f613b404593f50186071c0c0813b028a0c6c31881971e463c9476684ff021216fc64e4197832e09a4137930f1daa3b4c76287d105c909be78b84ab1e2a09bc7624269824e171c0a281c709da09a431686f901b909a60a2812709da187c0c08f2b1d9209bc79486f101bb3b7409380dd0dd21bcc79d8eab1e72049c13493f503023cd41378ed081bb0cfc0fd81c7025e3cdc06e84b726b21a24793434b869613b219fceab024e13b41a5833f1e090d2e093861f0dda09a219fc08b1dba071c79d8455067e51144e484e508fe3bec0e18766867f3cdc1408483276e3bd43248cfe8637016455e93592b6e03fc1fd42df8fa20b7a186d32d011a097c30385a127ea1ae436985e90daa4dcc93d84dd0a6a00645bf43038fa20aea17fcf09260a372a179c65f1c010bc60dc931a85d73234645854719210b860b883d685bf14742e8849485bb02340d98f0902da1ce405482a10cad0b660bf803f11360b3404a42c985f25424054801b00aa4f1c9d181be85071fac0dc82828577319c2758c4a856f12fc91d42aba6da2882151cfc31d563f3c7e68fa5067e3eda01ac0af006a4b9c95641d5820e0752051d529014613a422e8151048a00aa081c44502050a66399927a851b4d4c3f88283888a02a2121c059048509de22e8055037e0c040544269803a3cc2121d539094d08c6045808d03a5088667e87f719f50756257842d09b501ae0e9800303a900be0178049089e296c0354211a8f652ac966420f8826) (q (ReplayFast.packedGroup 6 0x14cc070934f03a507b600181eb0dee017c0d881990fde06f41c0807b242a07b4b0292e3157a4dcc8bc839106520c8c0ad853301c217dc88b415b80064b8c02f808f8e2e1c9439486c3011d038600182310c5a016425393591f36574412386730e521c54a7d811307321e140ad813b075a03841f941ed800606640f586f700f607b40e381f18c5a1dca0f6d11702c23f3a0f5c0030dee06640de838102de115c31e81eb03da082c0f88fd08417000c02c91792756129a0f8c003033248540b781650dee18c47d38fcb1eee147432f8dfb1bb500b63e884b30a3a00b46ff404f8092013a0f6c00303d61bdc1c084570c7a05bc0b281b103321fbc03d805327b612e40f6876f1f863f343e882df1f4a45e491d81fb09d61e2c3c141eda42e0c0c90741eb80061bdc0b281b103321fbc03d8053240247ec8fb910b23fe1f442fc84bb057507a63e88dff1966043487e41d38bea443a0dec00300aa06b405241b180060bb40d880a882bf05847d9413d8c0e08c400186f900be04f499682f10702066402385a10416057c108897b002607ec9b9839125420ca41938187259a06ee20c83bc827b08c4001932d05e20e040cc82c50df2007410885a10c0e082c0c2815f12f6026c0fd805f26e60e441b283290779025ead59148803b025c09e81bb00a60074a2f86e923e106ee0dd8097008e01840de93fd220a420c09d81071e422e9a0dec4cb23dd06ee00184c12a0904f60018097027a57e48f7413d812e481c09e805328be47ba09ed1c9008e04f437883ff222504f600180490062011c889918f211a432412d8a9d23ca02bc4258843241620bc45286ed026a48348b18455063e0a2c18e40fd800601ec04fc09f2291026e0018327065a4ffa03ec003008e0b7403e40978462000c0e6804d037a011c45680390a764cb40dd818b288a0e7c03d874f014e03f43769417082a106c1ca80030a761564b138513009a026c03f81d3137a025c626855b18b1026e29d8513027a0eec1db809b03d2316c5f08c5918ae49fc60e41e98a76144c0f3c4eb03ce507429e8c5283cf15042a38c4e83a7000c026853b00fe2eac4de8096839b14ec02380530276146429d84a4839732042a98c7c837b011c0c481bb8a7606ac0d7c2dd000506ae0cc81a70006011c78483cf27b9069e00181a70b5a1b5408941a9a65a2aa20d3c003036602a20cec231000616b40d98607289a10cc509829505c253ba0ccc15723b6000c0ca81b301520bbc1748003046206cc2d6801902ba015402c81130c520224554961682af000c7848157000605c40d985ad02ba02a417480dc832b5394001414f8e16000a00ac009002a024c048414b8006181ca7a84ec828f22cc94892cc8143011c0c340938006024c023909f030206bc9fa8053095202844e48185286634c406494f3028e43bc82290e907b609bc86b414780a604ec89984d28193000c118932d27ea181c2d084c10de6004c0338aa88143011c87140938b42181c4bd804700be03248714015802a105c048c0471ee9022611887250665005611880030512011c84f800907be0f040e180890122005405f809300e22af49b9819305ae072a049c003015e0f0430385a1008e4fd404992cd1496064c0a3887724c6053c87840938006168420381a927ea12a430381ab00be02bc0238089078225ec3d88e0f1036208ca2685e9032615f40e5814705ae21dc93d88c7008a015c1fc80a107220d0c12883bc80e308c4001820b0c0e03ac03986c30666066c03892cd0fc6383a048c003008e014cad181af05a22fc2044cccb21e10056023879520a100260048089000608c4023909f0122181c378809300a616844bd825f0d720a4400a86ed27ea029c02f8ab5046e367c36a84a925aa0c340c985e909ba49ec23f857d0af6148c7488045145e1d4c1de825109ca438c050c0310782052c8b740918006011c7b7814d058a024476b81850302436486f80450b02467a049c0030462028455340899f8605ec88d40098012481201bc2c7031500260239112800700dc004800280d7130c02940098302074a001c0370006074c0bd81ea800707a40048003033a074c0b781cd2642079a004c08900124fec029800303a607340f88049095e49f44228871260e0aca004d5a30111000e02381eb0112181c11881d300121244035809328be000c0c281a700ef181c2d0848880d7022403586e90b420224118823500d61ae41d18053001212440e98607032a124c04485a10522181c378803112f6017c0b78e910f6206140f6819903ce139454e88c507ed00260e980890c0e002403b81bb00d501de0448077012606f20ddc0890dd20654004c1e903a60224023800903e20a3c0dd805300d610dc0ce86f103da0c1c422884704820ace0b781e6855704349f942a98bea159a153c51d194109e63a3879083371ca438a851480d70224035867b008e069c02981d303d600dc0018017030207c497e81e880d7022413c81a700d600dc0e98053033a12e4379804703d6014c0ce810d033617ec2478181027509e60ca84cb27ea00da0eac51b03a9023604680a524f62cac17d80a284e756dc12e927a84db542400d82a5080648b2131c2f9054e536405380a9033e2bcc1ec86e912a909261bd95431a69056e21f815b037d07ee3899598836f1304a9d40c9abe6032437e41ab836e) (ReplayFast.packedGroup 6 0x1945ed41ef84b607ba00fc5c9003d07be9ad94e88353000c0d4863083cf079c62a8c4d0aa631620e5cd15039507b6156946b010907ae126800283d3096c5f34157800600040ab41df862a53a20c7c0012266063c8ca41d399e633c41068cfc810b000404241c9877626ba0ddc0031b8646cc4168447015106c6001823104e506660018001045e3d7c0fa845c82af48a454a845c8293000c000838b00aa1172081c00300ae17c207fcbfd17a630049e5868b23f503f60008379070a120207bc2310006158c08180a8815747ec5d98baf0cfa2ec204fcd250155026e00186b90331022e0018ca724f501ee03d88010ff6201c6e8407b80f61ffc4028e0a80f737343fb8dce806f014c25784bb21f5003e001823126b248ec9b98abd068e1cda005c7bb030d000600086f10006000407b800f1136022c005817909ca500416290c922921c148b1400b8006022c000809b0a7603dc005889b001e01ec09d80370a26003405284e902c603fc04f86f90c59027e29d94791275022e0018001013614ec07b800b28020b1444d800f00f6014c37c818502f61394013809f0116434c84b911f0936486a045c00301ee00040bd889b058a500404d853b00160614272809f00f604ec02980270df2003c045909921aa44848a883a122d9022e11880030386139406193db0fa232cc64c808b155a32dc22983e9193632546e1926c8017000ca00889b001e01ec023801d0dee002a07bc09b0a7600047de86f91f9e07a433280fd008e181c9fa80f728523dd207ec00300021be47e78fcd013614ec03d8fc305461f442fa81fe813703f404d8fb71f863ef400182311c6a00041c08e3305e2183437b932d0722011c37c8c130b4203dc7e7833503760cc42bc40fd813603f4023834881fb000444d809b001e03f40c2801d240903f6001800128020b1444d809b001e139404f801d0462000c000940111361be40d8860727ea0e5c2d092cd03f6004c2b792a0813f000c007807b00a6424c8b290cd22960e8488d409b8006074ca008001058a226c03d805301361be437b81570326077c07e800d008a025416384e50d1a05240bd809e8293000c000889b00f6014c16286eb28020c2c17b80af029221cc42f88e1106607248a694e9226d07260f9824f21c503f611880030002055c37b9401058a226c007927b2b6e0c8c194817501fa06140bd81b103921aaa0efc003001e01ec02990d3214a42e472990ce8137000404d8003157a003c27581df0635026e001823103a6000437b82c50906171c03d805301361be49fc80c3240247ec8a191ff2aa61f4412c8d1e83a7000400781d31f6e3e94afd80ec83a73f340e981e98dee00020e9cfc700021be47e7800300f61b2402940cb81961ff46df40ed80061a240764113800608c408985c50b3209849a38538837708c400186070b42004c9fa800f0afa15bc96682610376061c0d887c722aa0d54aa741bb841e06ea0e4c35d14ee4b340b141b18462000c13085bb0f8e07ec0894199aa06044a01bc89b001e00dc04a413d84b22f92005c13b027900069688faf0002476c0c2800b233d00067d792d1000205e48cf400180065004007807b00a642fc8ae913d000205cc840400b80065004007800b157a064c0e4416386f64b2a0afc2310fe21e942184119846204620aecabd0005003e0ae816f001e3eba05cc003035a02e20aec00f23b5002e005800282af000c05280a9001a0c8c04a404f876e0ee42cc400f8df2000c007804f00be06f40d883810dee1bc490c8e8d242e05743f78391241e1f440ab911d0bf2481c30c8c6682af000c027819f0c4e0b6a007c6f10006013c03d8053001e05bc37c815727f6058a007c00f0df24832007c00300f6014c02781b1001e12ec90587f302be05743f79113240a17e43e886c91bc212fc8e4400f800601ec02985f30c1a18643129205241a1bc490586c90fa2472415b80ed157a197428d8193001e4fa20b1cfcf1f4a3f349fb87d11f85057e001804f00be06c41c0807b00a6011c0cf96050c4e3ad416d91531d2e39d474486c91d250576001860d05fd056e001828d232e1e9c0ae40e18006100c06e404f8df21bc40f5804f02be0382084c4b51de5038600186f7033206f40708059157a4dcc8bc815b0a66129cae8815502250386027920100061bdc1c08677033207ac316804f01c2441c8fc91f523764d3c60440e1833207ac316804f0dee06c43f780e1221247f49a7959e81c3000c37b83810cee06640f5862d009e06c43f7910b23fe46fc9a78108809f07ac0d881990fde07b407081630e221c6c3e281d31cfe000c31886f700f6014c02781e883a7000c0cf80a906521d94063416382c6000c0cc80e103d61bdc03d82e90152067c0f84163800606f41c0805f03620e440cc80e10c6207b40f586f70fde01ec02981d30bea013c0f4819f08e602a419181ef02c61f3406e80c71b2a1aaa0f7c003033e058c0f787cd171a14c20f4c5f50c5a44543e8802d03d243ec3b7890883d304142fa81e8809f000c2fa807b00a6071c086862d041612f43b7804f12121f448e5420b800601ec029810d038e17d4105959f23a1082e00185f50c6201ec28e8dff19523f2444d813a83a706640f5920481c3000c0f681eb0dee017c0d881990fde06f41c0807b2c0a4b8c55e937322f20e44194832302b6))))) (q (q (q (ReplayFast.packedGroup 6 0x191448683c3223a096c34c8205124a074c438844d03c60f947c880b1022107e63768223064e44840adc3ed019e0b9a0acc22109dd044e30c8c1300be08d42e285090a06161c08086ed044628bc19383ed1c95040617d82990376015c13b40e1800605bc030804f0197171c00a404f84c2511407885bb0c3205bc020832d139211d402780cf26ce33e41bd8163061a044a027c5bb046a01f4130944501e218640b789c9009e1b0c053830d0daa058c105824d1ebd013e020832d0e5207e4080822f0206013c126407d8c7622ca001c9c9288a010423a807d02b2032c1138643031606f41968da30a724a240308333006e03840ad87650e92194431d823502aa02a418083ab06ee11143c68625000613b21d5c30101520eac3b28da30a72018401b805f07220aec3c486db222e0f84275842511a6469a1f0cc49223a0bcc1f0825b1a090f8688e82f30ff2096c677430187ae0ed4142415b80c2109c202815b0501032e020832d00c2056401b9445031606f403e8475060210bc1f08d8f02060c0c21480f7222e0fb403d84eb189636f4065442f80c201f4a22818b037a0c04020832d02b200dc4e4847507ba109c06781991ebe0294105842d82aa10ae36a8234884f10a407b911707da01ec2758c4b0196447417987f504b6340a1eec9c9288a010423a83d705020f74376819882b311d44e49445031603840de807d00c20564180842d084e033c6c9842b07ae0f72215c42901ee07cc275839b07da0e8c1188ba504b6041c845442780c206f4180847513920384a22842707c2363c08183030855109e23a9445139201040cc86ed084d10b60c581bd00c204e46a38405077610aa180c041065a2724a22826124921f343e586250dda1df438b87530a7206642cc81030601056623a89c9288a062c07081bd00fa010419680610436089c9448da30202056409c84050776190c215c4150853189437684291059105607b857682b3018419980e102b219444598749084e056e312859882b3038438e863b141208d4213815502b2189437683ab0152056c27684150007109400191a688530a343d285b10469000e312805f105a1e242bd800311a6015c1a4442781ee0c9c1cd81f309d604bc61e84252c4a30ea118c1c707360a045ed409387ae0e945d140018002134200ac00100290236000809280ef08c403b4003800600040464277800209dc001431b8636000a051c001000608c4051429980020a64001428d851a000a164c2c90005090e0008243000505d6118817481bb0374001442380024f740014197800600040cb42838506000a136c26d000506de00081b70005068600081a0825f000409744218002117400142b7856e000a062c23100060004062441f80022c3a131c0030002098a134c269000501ce118807281d708c407540138462004a19cc23106710fc611883f0862308c418844198c62000a02dc05b00050d6e000835a828700040a141b5836a000a0e1c23103850bd617a800284bf08c412f441580024c5a11ec231000208f21edc00107b510360009254818708c40614407800254e400142238446000a202c001159d04061188100846708cc001440389d2000a1cdc00107350ffe4c78002854b0a94001411584620452094c129000504d609a8002860b00041824029800200a21fdc0010a7d043e000810e87f3000471343f7800249e21fac00113c10fce000893e87df00046b543e18002339219ac23106690f760008d8687af370c001432f84620cba1e9c23108d10cae118832a861f08c418742d384620b4a1e7c00108bd0b2e11882ca87974e4c00143c98856000a1e3c23126b90eaeb0e8002874b00044ea43a38002466a1d0d0ad00050e7eafe800281eb03d4001439da476000a1ccd50500050e5eadb8002843308640014395a65a000a1c2d2d500050e06118954c86ff4d64001436da5ae000a1b5c0012a76000a0a6c003000205321b3d2e300050d8e000907686c352cc001435daa12000a1aacf0900050d4e0009528869f00049dd80028697454c00143499656000a19dd4f500050a5611882948667000457d433184623e62196d27100050ca69b98002864f0004a2c4323800234c218fc001083d0c76a05800286332d54001426584620992130c23104c10976118825c85fb0bf4001431595c2000a053c0a700050c3650280028617292c001430380021e4a180c00125190bfe0009198842f08c410b42fb80021bf202bc0570005015602a800285f300047cb42f7800241c2179c001231d0bc6000917685df00048ca42ed8002455a174c00121e10b96000918685c300048c942df800243ba16ec00123150b6e00090ec85ab000487442d180024602167c001215d0b360008e28858f00048c842c5800243aa11ac2310469035e11880d6857f00048c442bb80020c0215cc00121610ace00090b285470004854428f80023d6a145c2f900050a1600084788503000423f427f8002120210fc231043d09f600082d084e70004166426f80020b52128c001059d093e000827e849b00041424247800209f2026c04d000508de000828084230004896420f8002435a015c231005502a60548002814b0294001420ba4f6000a0d9c1b3000506e60dc8002833f067c00141a38346000a0d6c1ad000507fe0008f9280b3016400141f380020e6c0f8cba5185a) (ReplayFast.packedGroup 6 0x1c9c0208331069d023e0478003029a02b41ce84c1090604ba09ec29f005504be0cb8003015a0e740a684c1060a053400180ad073a13041778003015a0e74030808f064604f40cb40ad811e0844097814f0006101c3608329029a57443798dd9074613041cc829b0d462dd4056815b036612e417241b383660b843e88d4d040e34120d9cde70fa20b820adc14f05fd04be0a780ad011e000c19482d702ba01840a681450cba2dd40ad812f0cf612ec11b81970c92096467f8d1d0d2a127427589231a1e344c41a85470d960afa0cbc08f042104be001815d015a0164177812f0945056e0ad869f05dd056e001832916ea023c030867b046e08440c7830517c9051602c8144829f02b400183290daa053a047c003029a023c260839d0d3e023c056815b032e000c0ae814d09820dfc2ef80591cc636c439293530de6000c18d837f02ba36c42ef83a30c5a05c419081998502031a0adc08f0006582c0a6408f80060534194808f02b61b6415b415b811e000c19486d502b5065e18e800282b7000c047814f8652057402c86d9028b129c097c347078d044e19480c58daa097a056c14d00064fec179408f811e272417c40ab80b213dc9c484a72ba20f1a047c003029a0d9c02f836b0486052425f80ab029e023c29940ab800603141a781f506f205341b584bf02ba090c1a38059072e0ca41fb8149080e01841e381fb0f22044408992a525424cc4299804707b60bec05581cd015a0282089c04302ae08bc1ab827c818b0d3c1bc814d06d612fc0ae8243068e01641cb832907ee05241b3804104d201ec1e3825d018a07ec0698011022318ec32840b3803202cc201410186720a0a001c00305e501ee03d82388007000c0c082f88007000c17b40b18fa20c62001c003016202fc0a682dd003a3ef2058c003020202c40a2801505b605ec0ff4015802a0532058c00305e202c4080814d009212bc0e3810705ca57cc17c82ef006e0844372841682030b840a68197057102c600180610a7602c4170814d27ea065c26e84d9051e061406440b1816202bc27f843881630bc408588611092136a001c2f100060be204dc4af09fe0aa2001c049095e575c058809b24fa2114438930702020bcc001816f0545000e257804924fa21144389307029a02fc30c8003022205bc16792fd056504460308237029a1bb41d185f9031e2f8a080c14d0b8e040416884cb0de61ba41d180f7285e0b1a084c4cb2bb504060a695f305c9038618a820a816305ec179409b829a02fc03082c505aa57cc05882df041e08dc347864909062f9200ec1af003901ee0d9842306aa0a84054404b852e00aa01bc06108ea0104a2289c9000606040b381c3009601ec37683270446026c27283a3019616f401b40cb87da0dbc212409b80f6088c23a86ed064e029c0308041288a272400181810096059c0e180cb01360384890815904b64442070c0e1073613e461e8c23046230ec3fb825b21a1026e030809a819701ec11184750dda0c9c0538061008251144e480030302012c0b381c3006e026e10e83030aed00de0018167030201ec306809b09d6088c23a86ed064e029c0308041288a272402581c3065a032c01b8591082900de03081f3006e0f8489040cb864e0dbc11380d92a2607cc88e407b85f6018423a8041288a272400181810096059c0e180bf065a080429d862509da032c199821b044e0404084807b00920bc2084c7f30212096c5f58bd917be2f5c39e87b307d225641a64109a222431c104916129fa468a080c6450c4a13b425480bf0a76161c06a802b008a01ec08090f7222a07bc88841018fe6040412d8bd704d62fa2080d0cf242e1394a7e916681971894276804100c211d4a2289c90006060402581670386017c07780cb01ca161c0cc81bb1b1e0b9a077c149041610841cb83f7071a0de40cc80d305a5032e31284ed095227240a480610082511400181810096059c0e1832d00be14ec00c804500ae274412683dd03320364074839103761db4408857b00f6032c87b91152222096c0ef40cb8fe6139422784f9187630f4617820d186101ee27282ef00f60b5c0548193022101ee178810905fd013e1c285ee8097098492487cd165e1f2c37687530332040c126804b0841000e020832d08ea2724a228061000605bc30c81c3016201ec13085bb01e203bc0278235072a01f406582fb01121b0c40d880b017a0e04a7080450326040427282ef02230bc415c82ed05fe533c1e08686820307ac2e380cf01bf113c27240cf987a30cc6118c2f186a30dc06f8c38819708d403e826103861bb411186d10f8e0e6c3a38579184630d461b8c390cfa434203dc0b1288a2724001816f0386186423a80cb0dda088c19380e100f6056c1d1407b8736109427c8c23019e364c03d8acb21a103861cd91ad187a30ec3fb812e8197000c6099445139205bc0e180410c3211d402f853b05f605243f980cb0202171c12f85a1079a25ec044830b0ade02f42f487a5102e1b0c31d838100ae0e141c984e5084a364c27c85730bfa243457f87791b0a31b2065c003288a27240b781c308ea033c18082e68163000c60984a9288a27240b781c300820cb4030861908ea14ec84f80e10196044c2d285a30b7207e417d814905d20a64080828d0fe6139429c801b00ae1db406783030602164c290822f0c06)) (q (ReplayFast.packedGroup 6 0x11c0e182ad1f5e0fcc08785a10c0e000404e811f1f6e005c0c186f31f4a3d540ea8012823f043c30382f90a7612e408984c10de60e747e786a30d3611542fd822b081636ea089c25f0c0e03ac03986c30f82060c0cd92cc821f097c026821d040a00f41cb86d503f604440ab40fb86f603e4079832b00fe084c11e40e1846a1b5417d40db85ae077405440c98652057436c86d5056e051205fc377074a2c7a04fc015013e3edc05f80db0b4e08d410e84ed03f21b5403e80c881b7169c11a821d01b6038427681f90daa0bec40d80c881c3036c395804d014a067c180821d0b4e08d407d85c10d55036e00a809f1f6e038405fc04d014a067c30f8281043a169c11a80fb09d61b5406d80be81c308742d3823501f613b40fc86d501c103ee14d827c81c3169c11a804d014a0e5c10e80e1007a055c14f80e382a200aa070c0852bbe564206dc2610b4e08d402680a5035a067c10e828106121f1c38887190ea61d1c0fd831505360a7c06d81510b8200ac03c84ec81b70ef408f82070109032600a809f0b4e08d402680a5033e0e5c10e8fb7019204bc15d8221000209f40fd93df2b0e047c30f878e8193005404f85a7046a0134052821d1f6e0a6c14f80c90c3e1bcc27685c509e61774015803d00f20214aef8c8f1ab615246ab40c9843a169c11a829b009a02940cf8281017e07e417d40bf85f60814355943d2822021a04fc5a7046a013405281ad033e0e5c10e85370a66003c03587170e4a1ca410286f3036e1ba41ce87f1010a09bc1b282810f8e4694150809e802b00540d3807a80530134052821d224a08ec1ea40159f7a00a47db85a1017e0534303825f12f6028400a810d0192036c287850701c2017c101800104fa321a064c029017e3edc0a68015021a4b3413080e301922e8a071c3d915e6513200ac5c70029038619e8a3d295d00a60a68fbd0b42011c303825f12f600a4070805506f60e0c1c3838b0a5e14b407d812906be03ac14a8dd506a6043c19b802b0f7a061c07192cc80533ef42d0860712f6097c01480470226072c966818701ca052c1df827d0d55072e2d086070c4617a2089cfbd039602fc7db86071276097c2d0897b008e061c089814b80be080a089c5c7000209f400a810d05d503867de85a10c0e25ec023811301c2052c11192cd15ee061c02c80e301aa06c2111cfb71f7a072c2e18607000209f42c5414b8286052c96686f30789052e37995b4828709e4ae392cc81c33ef42d081130c0e25ec0a186f3029638cc070414384be1af42d0860712f6019c554805905ea0bec260897300be4cda089c1cb1f7a1684303897b04be02fc01480471f6e0dd411186bd0476061c10192cd0286019c08987c715521d1c6e082fb098236e20a1c25f0b42181c4bd837504064b347db81430f7a0cdc2958227010a09bc2c5422780860d441b941438b4223241ba860712f60ebc1dc877f0f0e0cdc0a385070a563884042826f0285088e0e58fbd017e171c7db800104fa37a400a41cb9f7a032405f41439f6e01840a184b9199d044e1cd8090821f0a7c15d40c9808e04ec12f839502820de403b805902260ca406b829f084101de9fa80770192018205fc5a11f6e0134093821d0c0e0e541cb897b014200ec05f812b01ae009412e40bf843a097c36a93f500d6017c2d0860712f601341cb80a5072a00ec03f81031b360fdc1c2829f077200ac27983728053011c01483d701420e94142803b044d00a60a680471f7a061c02f810f017e00a41d8828507f210eca2640bf808e0a0430485a11c820ea41e780be821f011c14083b5063e02fe1fc899e8053011c7de80290446061c12f82810c12043c7db80bf032e072c1178c7b1a121584685422f8cf6038c283850f147a0444000827d083e577466940bf808e3ef40148223030e097c1408fb7017e010c20f863b0de6051a05fc047030e02fc14086090fe6171c042826f0b16170c00a810d192232142b88c92844f0ec403f422387660502110c37906ee0aea102c03d040a07e4041421d809a082a0abc3f702ad012e026803b0096082a10dc04d00760294105821181062024029400f80d6003a0d5c16902e206aa107c2bd03ee18e2030c06109b104e60308138828301840a0413b80c204ea106c0610499082603082468103018411b40538102014a041c08300a501fe03f8052810f021c02941318262014a08dc11b00a504ae0958052840f09c4029420584ea014a0ffc4cd00a504b60968052826f04dc029407980f2014a0fcc4cf00a5049609280528243048402940398072014a01dc03b00a500f601e8052809b013402941ef862e0bca0f3c1c7031906d627581e6805f095401740738c0e01ca064d5f3019104fe0da8190822f24b409f40b584ae045a00bc361002d02ce05a80b28203040406141c98eca07220f4ca75011d070e60a800081171a8404540dd81ba070a0f1c53d0419077e16c814c83a70c1c04741cdabde023a0ddc197282906de37481b68367332c1744081809a0202041c04d010501fe026807e832f096c047415b80b2129a0a7c3b104fd04be0fd93310a2902b63e08171259a13dc279934c815719ec0a5806106b6136412f820b2ba2129c0d78181072a02ac0568483046e14ac02f85a112f604bc19b83150efe07a2097c67b0906018411b81fb069e0de43c881e8815b) (q (ReplayFast.packedGroup 6 0x5e427280730062023c25c908d219245240858255056a0d1495680070d3901ce0b08173009a087401c80a5012a068c14b829b00e600aa044c4830102063c5f24077838e3edc016812080e32724010402d811e02447ba8071005a01dc0188fa503763f1a03bd5fb1f7a3edc0ae819300b20f2c0bb80311ece3d5427f810b015e4c3495640719f9a3ef401680711c6a059417e817500021bb402f839f02fa09f47b38f871f8e3f3c27281970782114466683b11a7101c61368262805b00b47d283fd1f7900b63748fcd1f7a3f0c37980f709223f3caf98419005a3eda037c1030419018e027827d008e0cec105839708420fdc0fa806300c200f403f81570452049496c40638416108412580a50292090c9d58144808300f402040578db6057a027c02102990106098809a806b07c45f687f90ffa2fac5f48261067d00ce0478bdb174a07c412a84cb098900860109163030a008406e80330082438c01a915f097204348b1818102de419c09d90a709fe018c0579167032e01ba01ac021006a139401082ed0082438c22780330002419c083808901ea04e41d98bf304e600dc049818a8083008402040338042397472d804d0072029404a819304e6004c8af803321c601060bd9162806700840199067006b06048b1403380424c3c853816f22c500860108033030205bc0bd804f008211d401a804d043a0814052839701f606fc192825f27ea043c36a806b00e100d60278021006605ec0b7818109ca037404780370276009c031803500ae2e8c1eb828505020f041bc861f0dda433c0558276806b009c828909f155a442c27f803480c713940db86f300ee0a0420c805722362ab488590fd0a3a325a02bc08f089e2e9201bd5f3006d013e010803302f606040008273012a00e4047804f2be644cc0408bd2809f000409d8027173d00ce010805702e605840278033011e139484690c90e0e02bc7c8887710e6498c42f847d24161bb407b80b500c610e48f740b589ca023c90684510f9a058406e80010c4e042406580db03dd015e889804f0066023c01084e501ba00042278057016a03b405e8bf3184609cc1e080372172132c2578c2c817b0f5c142828106f21bb413b40b589ca059c846809382ce06f4047844f01ba041c044813907660eb41f3842504e6071401b408980022e7c5d28273064e1bcc01b40578066008406e805702ce04ec013851300c62ea202bd1ef09ca023c227810d0e0e024c611404f8066023c01084e501ba011c00e81df017a013c37687cd0502444c227842501b247bc0868ba4809f00cc00e81df017a11d401f80470042013c194820b0152444c02b8395008e023c272844f01120d8c0a08ba52a56043473e8384811306e400c8089008e0df41ba8351016a08d42ed85ab09da0184119850d1ebd02d606e831103f6109428880be809f00cc00e81df017a00fc1ca804704420504a9580b50032045411080470042068416b8089006600740ef80bd035e037400080b500b2015c15d8389009d02f602393fd099600da027c047011e13940d4804f0c2602f41a191132192483422a8292817b1f3417340b58442011c01081a1011200740ef8475007e0e5401984e501ba02941cb842101de35e41c69323016a193408c8424816b011c01b835b00c2056c2f192ff046900ce010804d043a00e40528397012a0994139820501f600cc00e80a3016a10841fb824501ae01fa05ace8306d9028e095809b840e01fa019c04d014a00e404a802104e6081407d803302e6059c2014033809a029401c8095004209cc10280fb072e0874019816103b601fc1fb821f0daa01ce23382348067087402680a5031610b40514021a88a05fc019804d007202940bc818502da007435a840300420caa019c17f288a00040478073030a00748a4920504aa00cc37686e9241a03dc0408483012e481c0918d1f0976221467f892509d60b0c34c4033800202f490591c9016a0dc40194073811e05fca22811f04aa44cc82f9143229206dc379913722a2026c8a586e900e5047e08f817f025206148f7908d0a26042c63d8179027504a60bf8128829704ec097c0271739047e0bf811f02530614031411f82fe047c0c28512823f51140818209076e02040db817f030a47bc00e908d2392481420c810b054d000600082ad012a00e40478475023e0ac415784e5030a452208fc001055a025401c808f08ea449c1d3818522c502f625f836a813b013410e8205007a10841cb81490442055c1c6823f048a06c46d1807f281e02f41e582ca802f013409581b0800300047de4013809a08740ff803d04220292000cfaf00263edcaf980011f5e004c7db8619021e00c417c8f87002e3f1c7e681cd0376212c7d289331f3a0ada000c11f1f5e004c7db8619021e0004083809c823f047c00040138002004c08fc17d0385004e0098fc3000205c47b393210139005e0098fc31f5e0be4000861902e23d9c0be81c3021e005c3768fce821f07fc276401780021154315809c80273ebc71a8e3305f200041f982ad008e097c08781c300263f1c0cb84bb002e067437686b91ece3f3c0c184551eaa041c05781cd00de212427e84ff13564b347db81d10f86079200bcfaf055a0fcc08780131f8e12ec02381c3006200047e681bb1f4a005c7db81ab03d23d9c4228847048202760c18f548027) (ReplayFast.packedGroup 6 0x1041fb408580022fec5cf8bf9180a15242e491f680f70004027825f01d61b54998822107ee044c36181a9028609f431d80fe80db013405780b5024e017c1e484ed014a07e4036807b010a16844bd83850172577a042c06d024e02bc27681f9009a029405a808508060324aef4085824e02bc08780b502e2087422b82a102d6027a03dc04d024e0e5c05280b5015e01ec05d959c80f713b403c804d06ba07e417d80a50792087402f825f0b4225ec03d8385053e04ac01580ad014101b60578127009a0d7427681f9014a0f2410e810f00be02d4036825f0b4225ec03d838505360a84042812b03c20eb405083ef0839021609380af09da07e4036825f0d7e051c10e82a10536013405285a112f60f2402f8385017e0d7417d810f016a02e4062808507de11b420e9467019501b605f80af024e13b40fc821d016a03042d3817108ae232414d829f02d602ec036929100fa171205dc127043a115c0b5829f015e13b4035810f083201341ae81f905f6029402f957700f202f405d406d81b600f404d806c81b70214062cbaf18be2ff40e7826f081e30d2060c127009a02940b180af09da07e420183972b3a03e4062810f016a0304ae380cb88023eda060c0af024e013427681f9014a100c05a83972b3a01ac07c80c5021e10640608fb6819300f40fb832a818b01342418217007a01fa05dd3df08ae02ec3de8a3c818303046fc8df30a8632ba060c0c1194a15246f740c18aaa14f465540bf816a3dd205ec4f3005502d601c816f012a013410e80a505360a5c12f80b18656100a057c14d009a0e5c30380a5015e5674058835d0806187c1fa84eb05f6021c35881010b82031a057c0b1029a01341ae821d08ae0a6c275816b02de06f430f8101015e0bec05f8205018102c6058814d0c3e181c05780b502de3f3a05cc03d013502d690a804d072e0294201959d02c60e3c07c80b5240243549909098816b087402f804d043600ec10c81f9047a01fa058c14d0c3e4484026814d0c3e0d74080821d015e02d410281f9017a138c14d82a1053e02c40b7816b017202fc060c5c102e202141408d24817f521cabf80868163013405286070be6100c19580391ee602c488f40bd83f2013405283970c3e0404303832f08ae100cace83f5010e1ac406340b5829a013430f835d05f502be30c814c815703cc0a040a7807601fa045d59d02c6014c043803d246901a61da806280b32edc5d987f51769015625c84bb23f501161dd8140801701c400486ed09da12a4033800b020a03d4020810f0afa162401893e700b2022c2d38403008a01a442489ab00a9022e03885c5046a1b5403e936704164dfc20d827c80b30b241484055811e00247ba8fc311a6064c0eb8fce80830324030833b043a1b5412f84570805002e37680c909da029c005853b00c20cec10e803d013601dc07080230b7224ea005c6ed00ce032427680710012016403080af001615bc7e793e70af20fd41eb828102e202aa005c0af019213b402c806100120104376807100be015407485990116097c0ce83cd0a461ae4005408b86f614e438b84f5011502be0388059019213b403080090dda019c1a0857b00aa25bc1bd837727ce022c2d380ab837e58b2045c5c5061a09843e3817102c5016627681ff00b1019e07b86d304bd018e1eb827e80b301c47db40558dda029c0388009021e01bc02a839704160d7403b827f07f616644748fcf02b2065c7e34055821e01bc07480c90dda029c02f800d003601541b68391015206e402c859906de55ec3c640598a7213d46d18df100cd010606484ed0dda029c038804300820164031807f00c2060c28590b5074209f43c6859900ee015454a8da30222097c29c407780be0e5ca6a80a480c713b4064804100b2010c37680a7003e01bc026821d03fe0d740158217043e0fec0709281042a480458b85b707d9016602180a306a2018428580e68083006405980c50415007e1eb814e8013001c0bb800702f6007c03b8059043a0a2c000800702ca071c004817b0242011c510806b083201341cb805703f21884020943304a2554c0318d5a8083048402f80411cfa0e7a03bc00700b205ec00f805f00ee010471a839e80ef0164003817b003e087451081f905160004090804700d61064310817d00ed018e6ab85c91acd007e0038a2102ca01640fc817d00c6007c7e34063809a02940d1839700be000404283c90155007e00f8007144201640fc817d009a02940d1806b011604840238419072e0874310816500be018c1e480770157010401e81f7069609ec0154077a86609bcaef8d5b1aae4a4c29e85491aca354caaf8c8e80c708841fb827d00c650cc06095df1ac6355cae3853d1aa5007e0038a2100b207e417d87f302fa0134035808b0242011c20c8397043a015c3108165038e47ec03b804f000205d41fb827d00c650ccaa980c11ace34ec00f8d5680ef016409080731f6d017603783b1077215e202cc1c7005a05ec003c0070242016433d853b00ba0204038807680bb001c0908059032e12ec29d8bdd097e01dc010c67b006201c40108089026a19244bb81bb226d01660038121008e017c90392051d06132c37486f32416030c90687d1189612bc8e48059056e01741cb86a326962fb40328bb681274e1c17d84fb04cd001e8f78fbd02e6058403880212b26)))) (q (q (ReplayFast.packedGroup 6 0x8c00284cb001600b401b87f300a20a0400f89b900d201bc3f980410006014e2b681971f75014600180370fe604cc00287f3004601442c6804100f501463f980318082031a002c003000a002c0a6803101ca03643f9802327fa03dc059803700de1f34140803f00e238c406340318006053400284ed0fe6008c9fe80f7001602cc01b806f0f9a0a0401f80c70b22160c07340058006008c01b87f3000a01a401880510b2204cc03d405180160534011802d011e00143f9806900f100c63f98030800b1fcc002803181ee05349fe8022800b000c01b87f302660534011800b005a00dc02f87f30a9a031c1eb828101fa001400f811d00a615b2016c1ff00a1002e00587f301ee00b4018803700ae1fcc19380c680b707fc043405380ca02845db402d806200dc016806f00ae008c0a687f30eca01a4046805300f616442c6805b072e01340478079808e01e202dc00300de06240de805f0722040c04381f100b6023a048c19717b902363f9805700d200c401b802d00de008c029807b0b1a0ee41dd8087011e1fcc034807983e2016e22a8f7480a71fcc07b800b806e00b4037800a806300dc20d802d8fe60264001814d0fe600b4018801d01ed00c60018057032100b6001805703221fcc02b8281004605340188047005a013c09a82fb09961e04276872d03e60212018c7f300ae0662016c03903fe020a011c003029a001c00180370fe601e4016806f0f9a000c0a6805b003a1fcc0188053007e0e5401180c7008a031c047814d0fe613ac023808508aa07c2011c14d0fe6013410e8023014a176c05d80b8810b000c889405380de1fcc029405b800601bc3f9862d01ee014e04c807a805b000c03c8037029a1fcc046805b0c5a024404c8053005a30ca029c0030fe618b40a68053010a008c1f6409980061f32048c003269e443c2fa9104805b1fcc1cd802c80b7016c00181e70121016e0d3800b00b6108a046c079006e023405480af01223edc0478455029a12e404c40af8fe600c43f9814d00460134052821d072a017c05780bb051600ec05a825101460db205dc3ed0bb610aa057c7f3029a008c02680a5007602bc1f685db0171008e01d805f0eca008c0fc821a817301341cb821d09d608d4041829b07ed02be02680a50fe602bc2ed8003043a08d414d83f0816b000c388871b0f8902be0a687f305f607e427640a98152000c3f9862d083601ea056c04d0076012c0158245084102a63f980f680a7014c10e408d811a1fcc00580f6811b106c042c0030fe6002c316807b80f630f461d87f7186501ee03d8c75100a319a03dc7f90ffe319203cc0370fe60c9a037c2c1009d019e0bf805d80063ef2011c02307760ee403f40538fe61b6c0614051825a00ec029404985020fd40b68e08808f040c02f87650d62521c1dc806f0026093a01bc14d008e30140248bf30ff21ffc3fe8c0317f6300412981c109d600da024c047180a015c0a687f300c6007c1d983b5006e30043fd84eb17f5011e3f98041806203da01bcb9f17a62fd40328086806304043f383350db61794054402f800e053200dc2a500360d72005c003008e04fa001c003029900161be838904fd000e002800b00061fccaf982fa804f104c140400b829a002c010c135009d002e02b800b0d7a0a4412f82c88017010403c8001000a1ba430c80030fe6019c005805d04a244cc5e940038082000c04780050a76053402b805f0c320084027818100e20614144813527f2304caf981eb2266120c04094f302de023417d81fd1a26045c3018ce7121a2bfc9eb8d1d0eca1df42c3881b164d00860a68041005a000e0a6800527f60534020802700063f3c0109218800701040a6804900063e9401091ce800701041b48003029a071c00280311f8e00dc0c2914d09ca0ad40174031829a010401881bb00423f32024c6ed0299009e0a695f3000b00140c28fb7008200140c18171030a009c03c8049055602bc43f4049800a06140288fce800b00147db8051004e01040c080ad00910016013804100a204340248015010a009c0208051021a012400a839b03b221fc440884710e20b8c5638005252a3d547e1816b25923d9a03cc08f00810146020808f029a1bcc013804100f601e402880b509ca113c00a8fc71f86074c44189e4816b05343798027008201ec03c8051030605c4057884503a63f1a057c8471eaa09047b3407b80a23eda03cc07900a3053402b8041030201c409d808f0de644cc040812e8093009c02b8041030204ec03d402780ae010401384b92215009e02b8f7500ae009c0578041011e0534027818100e20a2409a90dd07920574046825502c608240a5402780ae1e5402b80af213e0104047814d1eea01c40c290fd20a2139401390dd00920142057c05702de3dd2056c107021a421a050c3df011e007c03183b5081210445ce8bb317422ed40cb82552ae102162fb8fc280f70a041cd8ba480f3015c020806d9f6e04347ba40418082015e004814c8083049c020804d072e087402f806d03f257cc374842107ee0e34043821b2b0d01060268397043a01b402b80f5010a043c276800f008201e403d84210532027e12284852b0d015e02b80858c3e181c0268397014a0874275808b05f61b5422b4057843a01341cb80a500da013c08784ed001e01ec20c8057010a094401e80fb00fe) (q (ReplayFast.packedGroup 5 0x4e00180010016001c1cd817f1f7d00360058007005a023c227806709c9001e0018fbd0006002c003801b038e0074047844f009e01c41e484e500de05b404a800d072e02940b1959d0412004c241913317ca2e7408681cf17c61894aa940138de6006a003c00b038e004c00480068027000c00f85130026006c3798483005e025c62840278dda108200fc0010026007c02680a5072e087400d805f0016071c22486250de607fc376808b037a009c09b80310eca15fcaaf86fb1036204418a81ed04a22fec5fc8c0517ee078c60140318006004c00d86f3043a07fc00581c7009a0e5c052801f0c4a022c0de805f0dda009c09b8d79246a120c3194027800607fc10e805b246a0ee4049859f056e0922011c7bf0eb5004e00d80230006017c31281ff00261c4438f851700e9008e00581c7004600f402680a5004e07dc07140278016071c011803d043a006c3768026805f000c2324027809a0e5c21083f7013e01fa011c0030311007e001804d0016071c00e81950311006e005839b003e002400d401f8006000484780030002007c00e8fbe803f000400583a3020e0e6c0e3801b00de5114027809502da0f24006840306f603d41048b9f0626388a00dc00300023efa005c003005e0212004c03900de0252003c04f0006062c002c04d014a087401c80950536055411a4001800a0004001814d000a002c0038009055a1fcc02e8095001a00e401f80a5011e0074024801b02da054c0d983a7073630ec1f591308037000c3f9814d000a002c0038009055a017404a800d014a00fc00e80490072023c1cb820b00820f240c581632b3a082400d86fb083a0a841e882350b661c5c3c7878d0996008a00dc00300ba0014156814d012a00fc00e800d014a002c00487f3009200c2003c003029a001c00d8005055a002c3f980270082031c031801f0b35009e00d8005055a05343f98027000207dc023822c804f1fcc0348005001a00f410580a50002017c3f983c900820724001800b00f6023c002814d0fe6011c275802383e20c4c01a401b800a0ab400587f30066006c0208023018e1a9417d40238006053401987f30046009c003801e804f000c0a687f3000a0ab401389dc80471fcc020800b007a089401b8023076a0ecc2b686a70a9a019402c403780060014156847500460ed400580528047000c0a687f3004500ce0008004804f0ea4011c00700c5002e0018005055a002c23a8fbc80170014000800300ae0014156814d0fe60f2402e809504c2003401c803f004e1f340d280a5072e00740b685b32b3a058c10481b3011e053410587f308aa00cc0704005800605340038003029a) (ReplayFast.packedGroup 4 0x6e37980128033004c379804d000e00ec10e80130032006c03f801f01ad006e02683970036087200fc245004d006602680a5000e00ec10e80110026017c22483c90906006438887150f7e0d6400f802501aa0c3c3bf8022803f00ec026802b00960a7420e40198022004c241821d05160134003800d00be002c0e3801906f60df4095821b014e01ac143816903fa100c309803b043a013402f80eb0e5e02dc09e83d28033004410e83c9009a0294003803b02fe003402f8077049e1e4403f8083135e000c0069581036a3eda008c00700be010c00892db0032013410e82050146086438895608033001c00894e325b605a41ff820f0792004c0bf86f3000600343568013000e002c0e38449041a37f41db861d003202cc0528613003e01840ad85e7105a01f40a2401f8016003402a8e37174d0046000800706ae08040bf83df001a002c0e38fb7002201b400f84b918362e9c07a80450282311c1db80912921007e00986f30006003400581c7000e05fc008806d00260cec1058397003e3eec0cb801b1739007e006833b014a0044105800b0026071c05586ed04410046006800702fe3edc00983570086013410e8205003e0e5c035802d013a0fdc056807f002239a4068926f036900b63768012803f01341cb821d0086020c00dc6ed07ed))) (q (ReplayFast.packedGroup 3 0x740a6401189da0532007c6f302990036309814c8017053400586f30003000c000920c80170534001805d00e2025c0444007829a002c0e38007001a004c00c804d00760294379801b089e00440b38095009e272400780fb0792012c20180d301aa033430980a7049e0ee41b982e48023002c0e38007001a004400c801b089e00ec02682cd002e00ac00a80b2802f000c0038019004a005c053821d048a002c0e3800d0022006c02680a5072e00ec02f818d02a606f41a48d9b0136039c1378cb101e20f8a00bc03b0236005a00dc01109c90066008800b01be023a008c00300220064047801b010244cc241809717c9) (q (ReplayFast.packedGroup 2 0x142e3800d032a01740048039012a013c00a802100060044014829b052e02b41e4800f2866004c11a80d701aa07ac2f280a7081a093c1dc8006800b017400c800b0036005c01c8095009e0a5c03980050161006e00b80a48033002c10e40178016013200ac0710299004e035814c800f001c06740038006) (ReplayFast.packedGroup 0 0x32000400b801b0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36688 : (runProg 6 (evenMask 217) (s36688,get4 s36688 0) p36688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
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
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h78 h98 h103 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have u40 := (R u38 (R u37 (R u34 Z1906 34) 37) 38)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36688 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3276,Z7109,(R u1 Z3 1)⟩,⟨Z883,Z4216,(R (R Z7831 u54 54) u118 118),Z883⟩,⟨Z1533,(R (R Z4810 u8 8) u72 72),Z1533,Z1533⟩,⟨(R Z2460 u40 40),Z5846,(R Z2460 u40 40),(R Z2460 u40 40)⟩⟩,⟨⟨(R Z189 u72 72),Z3471,(R (R (R Z7269 u40 40) u54 54) u118 118),(R Z189 u72 72)⟩,⟨Z1038,Z4378,Z1038,Z1038⟩,⟨Z1657,Z4949,Z1657,Z1657⟩,⟨Z2651,(R (R (R Z6662 u46 46) u54 54) u118 118),Z2651,Z2651⟩⟩,⟨⟨(R u91 Z558 91),Z3752,(R Z7463 u40 40),(R u91 Z558 91)⟩,⟨Z1196,Z4532,Z1196,Z1196⟩,⟨(R Z2140 u46 46),Z5377,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨(R u120 (R Z2909 u118 118) 120),(R Z6823 u46 46),(R u120 (R Z2909 u118 118) 120),(R u120 (R Z2909 u118 118) 120)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4004 u8 8) u72 72),(R Z7667 u46 46),(R u78 Z715 78)⟩,⟨(R u91 Z1384 91),Z4688,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2260,Z5530,Z2260,Z2260⟩,⟨Z3092,(R Z6959 u6 6),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u120 Z3304 120),(R Z7152 u46 46),(R u65 Z29 65)⟩,⟨Z922,Z4258,Z922,Z922⟩,⟨(R u27 Z1554 27),(R (R Z4836 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2476,(R Z6034 u6 6),Z2476,Z2476⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3545,Z7313,(R (R Z326 u5 5) u39 39)⟩,⟨Z1083,Z4418,Z1083,Z1083⟩,⟨(R Z1812 u103 103),Z5021,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2679 120),(R Z6722 u6 6),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z598,Z3792,(R (R Z7487 u54 54) u118 118),Z598⟩,⟨Z1228,Z4568,Z1228,Z1228⟩,⟨Z2194,Z5409,Z2194,Z2194⟩,⟨(R u121 Z2938 121),(R Z6863 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z754,(R (R Z4040 u8 8) u72 72),(R (R Z7715 u54 54) u118 118),Z754⟩,⟨(R u27 Z1401 27),(R (R Z4738 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),Z5606,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3137 121),(R Z7004 u6 6),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,(R (R Z7185 u54 54) u118 118),(R u65 Z67 65)⟩,⟨(R u91 Z970 91),Z4294,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1592 91),(R (R Z4861 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2532 121),(R (R Z6282 u54 54) u118 118),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z475,Z3593,(R Z7377 u46 46),Z475⟩,⟨Z1129,Z4460,Z1129,Z1129⟩,⟨Z1850,Z5258,Z1850,Z1850⟩,⟨(R u101 Z2746 101),Z6750,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z616,Z3858,Z7547,Z616⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4604,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2226,Z5457,Z2226,Z2226⟩,⟨(R u57 Z2954 57),(R Z6897 u6 6),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z774,Z4078,Z7780,Z774⟩,⟨Z1455,(R (R Z4773 u8 8) u72 72),Z1455,Z1455⟩,⟨(R u78 Z2371 78),Z5718,(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨Z3200,(R Z7027 u6 6),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z141,Z3417,Z7215,Z141⟩,⟨Z1014,Z4336,Z1014,Z1014⟩,⟨Z1636,(R (R Z4884 u8 8) u72 72),Z1636,Z1636⟩,⟨Z2616,(R (R Z6482 u54 54) u118 118),Z2616,Z2616⟩⟩,⟨⟨(R u78 Z502 78),Z3645,(R Z7417 u46 46),(R u78 Z502 78)⟩,⟨Z1164,Z4494,Z1164,Z1164⟩,⟨(R u101 Z1899 101),Z5338,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2847,(R Z6787 u46 46),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z699 78),Z3883,(R Z7619 u46 46),(R u78 Z699 78)⟩,⟨Z1356,Z4646,Z1356,Z1356⟩,⟨Z2242,Z5492,Z2242,Z2242⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6925 u6 6),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z809,Z4114,(R (R (R Z7809 u40 40) u54 54) u118 118),Z809⟩,⟨Z1501,(R (R Z4791 u8 8) u72 72),Z1501,Z1501⟩,⟨Z2418,Z5773,Z2418,Z2418⟩,⟨Z3245,Z7054,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3291,Z7114,(R u1 Z15 1)⟩,⟨Z898,Z4226,(R Z7838 u46 46),Z898⟩,⟨Z1537,(R (R Z4814 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2464,Z5854,Z2464,Z2464⟩⟩,⟨⟨(R Z193 u72 72),Z3493,(R Z7278 u46 46),(R Z193 u72 72)⟩,⟨Z1042,Z4388,Z1042,Z1042⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4957,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2661,(R (R Z6680 u54 54) u118 118),Z2661,Z2661⟩⟩,⟨⟨Z578,Z3757,Z7470,Z578⟩,⟨Z1200,Z4544,Z1200,Z1200⟩,⟨Z2155,Z5383,Z2155,Z2155⟩,⟨(R u57 Z2923 57),(R Z6848 u40 40),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u78 Z719 78),(R (R Z4012 u8 8) u72 72),Z7671,(R u78 Z719 78)⟩,⟨(R u91 Z1389 91),Z4702,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2264,Z5542,Z2264,Z2264⟩,⟨Z3097,(R Z6970 u6 6),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3309,(R Z7159 u46 46),(R u65 Z33 65)⟩,⟨Z930,Z4266,Z930,Z930⟩,⟨(R u27 Z1564 27),(R (R Z4846 u8 8) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2480,(R Z6056 u6 6),Z2480,Z2480⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3563,Z7336,(R (R Z350 u72 72) u103 103)⟩,⟨Z1093,Z4430,Z1093,Z1093⟩,⟨Z1818,Z5029,Z1818,Z1818⟩,⟨(R u120 Z2686 120),(R Z6727 u6 6),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z604,Z3818,Z7503,Z604⟩,⟨(R u120 Z1236 120),Z4580,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2205,Z5417,Z2205,Z2205⟩,⟨(R u121 Z2942 121),Z6867,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z759,(R (R Z4048 u8 8) u72 72),(R (R Z7727 u54 54) u118 118),Z759⟩,⟨(R u91 Z1421 91),(R (R Z4742 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),Z5636,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3144 121),(R (R Z7009 u6 6) u40 40),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,(R Z7194 u40 40),(R u1 Z92 1)⟩,⟨(R u91 Z979 91),Z4308,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1606,(R (R Z4866 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u34 Z2557 34),(R (R Z6340 u54 54) u118 118),(R u34 Z2557 34),(R u34 Z2557 34)⟩⟩,⟨⟨(R Z484 u14 14),Z3613,(R (R (R Z7385 u46 46) u54 54) u118 118),(R Z484 u14 14)⟩,⟨Z1138,Z4468,Z1138,Z1138⟩,⟨Z1854,Z5271,Z1854,Z1854⟩,⟨(R (R (R Z2827 u39 39) u53 53) u56 56),Z6757,(R (R (R Z2827 u39 39) u53 53) u56 56),(R (R (R Z2827 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z3862,(R (R (R Z7554 u46 46) u54 54) u118 118),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨Z1330,Z4618,Z1330,Z1330⟩,⟨Z2230,Z5463,Z2230,Z2230⟩,⟨(R u121 Z2974 121),(R Z6908 u6 6),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z783,Z4086,(R (R (R Z7784 u46 46) u54 54) u118 118),Z783⟩,⟨Z1470,(R (R Z4777 u8 8) u72 72),Z1470,Z1470⟩,⟨Z2388,Z5737,Z2388,Z2388⟩,⟨(R Z3208 u118 118),(R Z7032 u6 6),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3434,Z7226,(R Z163 u8 8)⟩,⟨Z1021,Z4344,Z1021,Z1021⟩,⟨Z1643,(R (R Z4889 u8 8) u72 72),Z1643,Z1643⟩,⟨Z2626,(R (R Z6522 u54 54) u118 118),Z2626,Z2626⟩⟩,⟨⟨Z512,Z3708,Z7427,Z512⟩,⟨Z1177,Z4508,Z1177,Z1177⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5350,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u120 Z2891 120),Z6794,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z3976 u8 8) u72 72),Z7629,(R u78 Z703 78)⟩,⟨(R u27 Z1369 27),Z4654,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2248,Z5500,Z2248,Z2248⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6931 u6 6),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u78 Z816 78),Z4190,(R (R (R Z7816 u40 40) u54 54) u118 118),(R u78 Z816 78)⟩,⟨Z1507,(R (R Z4796 u8 8) u72 72),Z1507,Z1507⟩,⟨(R Z2429 u103 103),Z5780,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3258,(R (R Z7065 u54 54) u118 118),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3295 120),(R (R Z7125 u54 54) u118 118),(R u65 Z21 65)⟩,⟨Z908,Z4236,Z7844,Z908⟩,⟨Z1541,(R (R Z4819 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2468,Z5982,Z2468,Z2468⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3512,Z7283,(R u101 (R u65 Z239 65) 101)⟩,⟨(R (R Z1065 u5 5) u53 53),Z4396,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1765,Z4963,Z1765,Z1765⟩,⟨(R Z2668 u56 56),(R (R Z6702 u54 54) u118 118),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z588,Z3763,(R Z7475 u46 46),Z588⟩,⟨Z1206,Z4552,Z1206,Z1206⟩,⟨(R Z2164 u98 98),Z5394,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨(R u121 Z2930 121),Z6852,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z723 78),(R (R Z4020 u8 8) u72 72),(R Z7676 u46 46),(R u78 Z723 78)⟩,⟨(R u91 Z1393 91),Z4724,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2268,Z5579,Z2268,Z2268⟩,⟨Z3102,(R (R Z6976 u6 6) u46 46),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3319,(R (R Z7170 u54 54) u118 118),(R u34 (R u1 Z39 1) 34)⟩,⟨Z934,Z4276,Z934,Z934⟩,⟨(R u27 Z1571 27),(R (R Z4851 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2486,(R Z6086 u6 6),Z2486,Z2486⟩⟩,⟨⟨(R u1 Z417 1),Z3569,(R (R Z7340 u54 54) u118 118),(R u1 Z417 1)⟩,⟨Z1097,Z4438,Z1097,Z1097⟩,⟨Z1826,Z5039,Z1826,Z1826⟩,⟨(R u120 Z2691 120),Z6733,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z608,Z3823,(R Z7516 u46 46),Z608⟩,⟨(R u120 Z1245 120),Z4588,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2217,Z5432,Z2217,Z2217⟩,⟨Z2946,(R Z6872 u46 46),Z2946,Z2946⟩⟩,⟨⟨Z764,Z4060,(R Z7771 u40 40),Z764⟩,⟨(R u91 Z1425 91),(R (R Z4746 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),Z5660,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3158,(R (R Z7015 u6 6) u40 40),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3384,(R (R Z7199 u54 54) u118 118),(R u65 Z117 65)⟩,⟨Z989,Z4318,Z989,Z989⟩,⟨Z1621,(R (R Z4870 u8 8) u72 72),Z1621,Z1621⟩,⟨(R (R Z2588 u98 98) u118 118),(R (R Z6390 u54 54) u118 118),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩⟩,⟨⟨Z489,Z3619,Z7394,Z489⟩,⟨(R Z1145 u118 118),Z4476,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1864,Z5320,Z1864,Z1864⟩,⟨(R u120 Z2833 120),(R (R Z6761 u54 54) u118 118),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u78 Z645 78),Z3868,(R (R Z7565 u54 54) u118 118),(R u78 Z645 78)⟩,⟨Z1347,Z4626,Z1347,Z1347⟩,⟨Z2234,Z5474,Z2234,Z2234⟩,⟨(R u121 Z2978 121),(R Z6912 u6 6),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4094,Z7792,(R (R Z798 u8 8) u14 14)⟩,⟨Z1482,(R (R Z4783 u8 8) u72 72),Z1482,Z1482⟩,⟨(R (R Z2403 u39 39) u45 45),Z5752,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3219,(R Z7036 u6 6),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3443,(R (R Z7235 u54 54) u118 118),(R Z167 u8 8)⟩,⟨Z1029,Z4358,Z1029,Z1029⟩,⟨Z1648,(R (R Z4901 u8 8) u72 72),Z1648,Z1648⟩,⟨Z2641,Z6588,Z2641,Z2641⟩⟩,⟨⟨(R u91 Z541 91),Z3718,(R (R Z7431 u54 54) u118 118),(R u91 Z541 91)⟩,⟨Z1186,Z4516,Z1186,Z1186⟩,⟨(R u121 Z2093 121),Z5364,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2895 120),(R Z6800 u46 46),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u78 Z707 78),(R (R Z3988 u8 8) u72 72),Z7653,(R u78 Z707 78)⟩,⟨(R u27 Z1376 27),Z4666,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2252,Z5508,Z2252,Z2252⟩,⟨Z3073,(R (R Z6940 u6 6) u46 46),Z3073,Z3073⟩⟩,⟨⟨Z830,Z4200,(R Z7821 u46 46),Z830⟩,⟨Z1515,(R (R Z4801 u8 8) u72 72),Z1515,Z1515⟩,⟨(R Z2434 u103 103),Z5793,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3263,(R Z7076 u46 46),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,(R (R Z7142 u54 54) u118 118),(R u65 Z25 65)⟩,⟨Z914,Z4248,(R (R Z7850 u54 54) u118 118),Z914⟩,⟨(R u78 Z1545 78),(R (R Z4827 u8 8) u72 72),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2472,Z6016,Z2472,Z2472⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3521,(R (R Z7291 u54 54) u118 118),(R (R Z321 u5 5) u8 8)⟩,⟨Z1070,Z4410,Z1070,Z1070⟩,⟨(R (R Z1788 u33 33) u39 39),Z5001,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2673 u56 56),(R Z6714 u6 6),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z592,Z3784,Z7479,Z592⟩,⟨(R (R Z1224 u8 8) u56 56),Z4560,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2169 u98 98),Z5402,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨(R u121 Z2934 121),(R Z6856 u40 40),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z733,(R (R Z4028 u8 8) u72 72),(R (R Z7685 u54 54) u118 118),Z733⟩,⟨(R u27 Z1397 27),Z4732,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2272,Z5591,Z2272,Z2272⟩,⟨(R u57 Z3112 57),(R Z6981 u6 6),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3331,(R Z7180 u40 40),(R u65 Z62 65)⟩,⟨(R u27 Z945 27),Z4286,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1585 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2516 121),Z6126,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u65 Z443 65),Z3578,(R (R Z7367 u54 54) u118 118),(R u65 Z443 65)⟩,⟨Z1123,Z4446,Z1123,Z1123⟩,⟨(R u34 Z1833 34),Z5202,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u101 Z2738 101),(R Z6742 u46 46),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z612,Z3833,Z7537,Z612⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4596,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2222,Z5443,Z2222,Z2222⟩,⟨(R u57 Z2950 57),(R (R Z6881 u54 54) u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z770,Z4070,(R Z7776 u46 46),Z770⟩,⟨(R u91 Z1429 91),(R (R Z4769 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u78 Z2362 78),Z5708,(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨Z3188,(R Z7021 u6 6),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3390,(R Z7209 u46 46),(R u65 Z127 65)⟩,⟨Z1005,Z4328,Z1005,Z1005⟩,⟨Z1628,(R (R Z4880 u8 8) u72 72),Z1628,Z1628⟩,⟨(R (R Z2592 u98 98) u118 118),Z6434,(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩⟩,⟨⟨(R u78 Z497 78),Z3637,(R Z7403 u40 40),(R u78 Z497 78)⟩,⟨Z1151,Z4484,Z1151,Z1151⟩,⟨(R Z1868 u98 98),Z5327,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u120 Z2839 120),Z6765,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u78 Z651 78),Z3879,(R (R Z7585 u54 54) u118 118),(R u78 Z651 78)⟩,⟨Z1352,Z4638,Z1352,Z1352⟩,⟨Z2238,Z5485,Z2238,Z2238⟩,⟨(R u121 Z2982 121),(R Z6919 u6 6),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4102,(R (R Z7804 u40 40) u46 46),(R (R Z803 u8 8) u14 14)⟩,⟨Z1496,(R (R Z4787 u8 8) u72 72),Z1496,Z1496⟩,⟨Z2409,Z5758,Z2409,Z2409⟩,⟨Z3234,(R Z7047 u46 46),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z182,Z3449,(R Z7259 u46 46),Z182⟩,⟨Z1034,Z4366,Z1034,Z1034⟩,⟨Z1653,Z4939,Z1653,Z1653⟩,⟨Z2646,(R (R (R Z6620 u40 40) u54 54) u118 118),Z2646,Z2646⟩⟩,⟨⟨(R u91 Z550 91),Z3724,Z7456,(R u91 Z550 91)⟩,⟨Z1190,Z4524,Z1190,Z1190⟩,⟨(R u121 Z2109 121),Z5370,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2905 120),(R Z6810 u40 40),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u78 Z711 78),(R (R Z3996 u8 8) u72 72),Z7658,(R u78 Z711 78)⟩,⟨(R u91 Z1380 91),Z4674,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2256,Z5519,Z2256,Z2256⟩,⟨Z3077,(R Z6947 u6 6),Z3077,Z3077⟩⟩,⟨⟨(R u65 Z866 65),Z4208,Z7825,(R u65 Z866 65)⟩,⟨(R Z1525 u14 14),(R (R Z4805 u8 8) u72 72),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2445,Z5817,Z2445,Z2445⟩,⟨Z3268,Z7088,Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3277,Z7111,(R u1 Z5 1)⟩,⟨Z884,Z4218,(R Z7833 u46 46),Z884⟩,⟨(R u78 Z1534 78),(R (R Z4811 u8 8) u72 72),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2461 u40 40) u46 46),Z5850,(R (R Z2461 u40 40) u46 46),(R (R Z2461 u40 40) u46 46)⟩⟩,⟨⟨(R Z190 u72 72),Z3472,(R Z7272 u46 46),(R Z190 u72 72)⟩,⟨Z1039,Z4382,Z1039,Z1039⟩,⟨Z1658,Z4950,Z1658,Z1658⟩,⟨Z2655,(R (R (R Z6664 u46 46) u54 54) u118 118),Z2655,Z2655⟩⟩,⟨⟨Z560,Z3753,(R (R (R Z7465 u40 40) u54 54) u118 118),Z560⟩,⟨Z1197,Z4534,Z1197,Z1197⟩,⟨Z2144,Z5379,Z2144,Z2144⟩,⟨(R u120 Z2910 120),Z6825,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z4006 u8 8) u72 72),Z7668,(R u78 Z716 78)⟩,⟨(R u91 Z1385 91),Z4690,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2261,Z5537,Z2261,Z2261⟩,⟨Z3094,(R Z6966 u6 6),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u120 Z3305 120),Z7153,(R u65 Z30 65)⟩,⟨Z924,Z4260,Z924,Z924⟩,⟨(R u27 Z1558 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2477,(R Z6038 u6 6),Z2477,Z2477⟩⟩,⟨⟨Z343,Z3547,(R Z7314 u46 46),Z343⟩,⟨Z1089,Z4420,Z1089,Z1089⟩,⟨(R Z1813 u103 103),Z5022,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2680 120),(R (R Z6723 u6 6) u40 40),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z600,Z3793,Z7489,Z600⟩,⟨(R u120 Z1231 120),Z4570,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2197,Z5410,Z2197,Z2197⟩,⟨(R u121 Z2939 121),Z6864,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z755,(R (R Z4042 u8 8) u72 72),(R Z7719 u46 46),Z755⟩,⟨(R u27 Z1402 27),(R (R Z4739 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),Z5607,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3138 121),(R Z7005 u6 6),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,Z7188,(R u65 Z69 65)⟩,⟨(R u91 Z971 91),Z4296,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1596 91),(R (R Z4862 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2537,Z6306,Z2537,Z2537⟩⟩,⟨⟨(R Z480 u14 14),Z3598,Z7378,(R Z480 u14 14)⟩,⟨Z1132,Z4462,Z1132,Z1132⟩,⟨Z1851,Z5259,Z1851,Z1851⟩,⟨(R Z2748 u118 118),Z6752,(R Z2748 u118 118),(R Z2748 u118 118)⟩⟩,⟨⟨Z617,Z3859,(R (R Z7549 u54 54) u118 118),Z617⟩,⟨Z1307,Z4612,Z1307,Z1307⟩,⟨Z2227,Z5458,Z2227,Z2227⟩,⟨(R u57 Z2955 57),(R (R (R Z6898 u6 6) u54 54) u118 118),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z775,Z4080,Z7781,Z775⟩,⟨Z1461,(R (R Z4774 u8 8) u72 72),Z1461,Z1461⟩,⟨(R u78 Z2374 78),Z5722,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨Z3203,(R (R (R Z7028 u6 6) u54 54) u118 118),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z149,Z3418,(R Z7221 u46 46),Z149⟩,⟨Z1016,Z4338,Z1016,Z1016⟩,⟨Z1640,(R (R Z4886 u8 8) u72 72),Z1640,Z1640⟩,⟨Z2618,(R Z6510 u46 46),Z2618,Z2618⟩⟩,⟨⟨(R u78 Z503 78),Z3647,(R (R Z7420 u54 54) u118 118),(R u78 Z503 78)⟩,⟨Z1167,Z4496,Z1167,Z1167⟩,⟨(R u101 Z1901 101),Z5340,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2850,Z6788,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z700 78),Z3885,(R (R (R Z7620 u46 46) u54 54) u118 118),(R u78 Z700 78)⟩,⟨Z1357,Z4648,Z1357,Z1357⟩,⟨Z2243,Z5494,Z2243,Z2243⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6927 u6 6),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z810,Z4116,(R (R (R Z7812 u40 40) u54 54) u118 118),Z810⟩,⟨Z1502,(R (R Z4792 u8 8) u72 72),Z1502,Z1502⟩,⟨Z2421,Z5774,Z2421,Z2421⟩,⟨Z3247,Z7056,Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u120 Z3292 120),(R (R Z7115 u54 54) u118 118),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z901,Z4228,(R (R (R Z7840 u46 46) u54 54) u118 118),Z901⟩,⟨(R u78 Z1538 78),(R (R Z4815 u8 8) u72 72),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2465,Z5872,Z2465,Z2465⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3495,(R Z7279 u46 46),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1043,Z4390,Z1043,Z1043⟩,⟨(R u38 (R u34 Z1723 34) 38),Z4958,(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨Z2662,(R (R Z6690 u54 54) u118 118),Z2662,Z2662⟩⟩,⟨⟨Z580,Z3758,(R (R Z7471 u54 54) u118 118),Z580⟩,⟨Z1201,Z4546,Z1201,Z1201⟩,⟨Z2156,Z5387,Z2156,Z2156⟩,⟨(R u57 Z2924 57),Z6849,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u78 Z720 78),(R (R Z4014 u8 8) u72 72),(R Z7673 u46 46),(R u78 Z720 78)⟩,⟨(R u91 Z1390 91),Z4704,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2265,Z5544,Z2265,Z2265⟩,⟨Z3099,(R Z6973 u6 6),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 Z3310 120),(R (R (R Z7160 u46 46) u54 54) u118 118),(R u65 Z34 65)⟩,⟨Z931,Z4270,Z931,Z931⟩,⟨(R u27 Z1565 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2481,(R (R Z6070 u6 6) u40 40),Z2481,Z2481⟩⟩,⟨⟨(R Z352 u103 103),Z3564,(R Z7337 u46 46),(R Z352 u103 103)⟩,⟨Z1094,Z4432,Z1094,Z1094⟩,⟨(R u34 Z1820 34),Z5030,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2687,(R (R (R Z6728 u6 6) u54 54) u118 118),Z2687,Z2687⟩⟩,⟨⟨Z605,Z3820,(R Z7506 u46 46),Z605⟩,⟨Z1238,Z4582,Z1238,Z1238⟩,⟨Z2207,Z5420,Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z6868,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z760,Z4054,(R (R Z7730 u54 54) u118 118),Z760⟩,⟨(R u91 Z1422 91),(R (R Z4743 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),Z5653,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3149 121),(R (R Z7011 u6 6) u40 40),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3357,Z7195,(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z4310,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1616,(R (R Z4867 u8 8) u72 72),Z1616,Z1616⟩,⟨(R Z2563 u54 54),Z6348,(R Z2563 u54 54),(R Z2563 u54 54)⟩⟩,⟨⟨(R Z485 u14 14),Z3614,Z7388,(R Z485 u14 14)⟩,⟨Z1142,Z4470,Z1142,Z1142⟩,⟨Z1861,Z5314,Z1861,Z1861⟩,⟨(R (R (R Z2829 u39 39) u53 53) u56 56),(R Z6758 u46 46),(R (R (R Z2829 u39 39) u53 53) u56 56),(R (R (R Z2829 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),Z3863,(R (R Z7558 u54 54) u118 118),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨Z1331,Z4620,Z1331,Z1331⟩,⟨Z2231,Z5468,Z2231,Z2231⟩,⟨(R u121 Z2975 121),(R (R Z6909 u6 6) u40 40),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z784,Z4088,(R Z7785 u46 46),Z784⟩,⟨Z1473,(R (R Z4778 u8 8) u72 72),Z1473,Z1473⟩,⟨Z2389,Z5746,Z2389,Z2389⟩,⟨(R Z3209 u118 118),(R Z7033 u6 6),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3437,Z7231,(R Z164 u8 8)⟩,⟨Z1025,Z4346,Z1025,Z1025⟩,⟨Z1644,(R (R Z4891 u8 8) u72 72),Z1644,Z1644⟩,⟨Z2630,(R (R Z6524 u54 54) u118 118),Z2630,Z2630⟩⟩,⟨⟨(R u27 Z518 27),Z3713,(R Z7428 u46 46),(R u27 Z518 27)⟩,⟨Z1180,Z4510,Z1180,Z1180⟩,⟨(R u120 Z2054 120),Z5352,(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2892 120),Z6795,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z3982 u8 8) u72 72),(R (R Z7630 u54 54) u118 118),(R u78 Z704 78)⟩,⟨(R u27 Z1371 27),Z4656,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2249,Z5502,Z2249,Z2249⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6933 u6 6),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u78 Z819 78),Z4194,(R Z7818 u46 46),(R u78 Z819 78)⟩,⟨Z1509,(R (R Z4797 u8 8) u72 72),Z1509,Z1509⟩,⟨(R Z2430 u103 103),Z5786,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3259,Z7067,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3297,Z7138,(R u65 Z22 65)⟩,⟨Z910,Z4242,(R (R Z7846 u54 54) u118 118),Z910⟩,⟨(R u78 Z1542 78),(R (R Z4820 u8 8) u72 72),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2469,Z5986,Z2469,Z2469⟩⟩,⟨⟨(R u78 Z290 78),Z3515,(R (R Z7284 u54 54) u118 118),(R u78 Z290 78)⟩,⟨(R (R Z1066 u5 5) u53 53),Z4400,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨Z1773,Z4964,Z1773,Z1773⟩,⟨(R Z2669 u56 56),(R (R Z6704 u54 54) u118 118),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨Z589,Z3764,(R (R (R Z7476 u46 46) u54 54) u118 118),Z589⟩,⟨Z1212,Z4554,Z1212,Z1212⟩,⟨(R Z2165 u98 98),Z5397,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨(R u121 Z2931 121),(R (R Z6853 u54 54) u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z724,(R (R Z4022 u8 8) u72 72),(R (R Z7679 u54 54) u118 118),Z724⟩,⟨Z1394,Z4726,Z1394,Z1394⟩,⟨Z2269,Z5580,Z2269,Z2269⟩,⟨Z3103,(R Z6977 u6 6),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,(R (R Z7171 u54 54) u118 118),(R u1 Z43 1)⟩,⟨Z935,Z4278,Z935,Z935⟩,⟨(R u27 Z1572 27),(R (R Z4852 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2487,(R (R (R Z6090 u6 6) u54 54) u118 118),Z2487,Z2487⟩⟩,⟨⟨(R u65 Z434 65),Z3570,Z7341,(R u65 Z434 65)⟩,⟨Z1100,Z4440,Z1100,Z1100⟩,⟨Z1827,Z5041,Z1827,Z1827⟩,⟨(R u120 Z2692 120),Z6734,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z609,Z3824,(R (R Z7519 u54 54) u118 118),Z609⟩,⟨(R Z1248 u72 72),Z4590,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2219,Z5436,Z2219,Z2219⟩,⟨(R u57 Z2947 57),Z6874,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z765,Z4064,(R Z7772 u40 40),Z765⟩,⟨(R u91 Z1426 91),(R (R Z4748 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2325,Z5661,Z2325,Z2325⟩,⟨(R Z3180 u54 54),(R (R Z7016 u6 6) u46 46),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3385,Z7203,(R u65 Z118 65)⟩,⟨Z999,Z4320,Z999,Z999⟩,⟨Z1622,(R (R Z4873 u8 8) u72 72),Z1622,Z1622⟩,⟨(R Z2589 u118 118),(R (R Z6392 u54 54) u118 118),(R Z2589 u118 118),(R Z2589 u118 118)⟩⟩,⟨⟨(R u78 Z491 78),Z3620,(R (R Z7395 u54 54) u118 118),(R u78 Z491 78)⟩,⟨(R Z1146 u118 118),Z4478,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R Z1865 u98 98),Z5321,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u120 Z2834 120),Z6762,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u78 Z647 78),Z3873,Z7571,(R u78 Z647 78)⟩,⟨Z1348,Z4628,Z1348,Z1348⟩,⟨Z2235,Z5475,Z2235,Z2235⟩,⟨(R u121 Z2979 121),(R Z6913 u6 6),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4096,(R (R Z7794 u54 54) u118 118),(R (R Z799 u8 8) u14 14)⟩,⟨Z1487,(R (R Z4784 u8 8) u72 72),Z1487,Z1487⟩,⟨(R (R Z2404 u39 39) u45 45),Z5753,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3221,Z7039,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z175,Z3445,Z7239,Z175⟩,⟨Z1030,Z4360,Z1030,Z1030⟩,⟨Z1649,(R (R Z4902 u8 8) u72 72),Z1649,Z1649⟩,⟨Z2642,(R (R Z6590 u54 54) u118 118),Z2642,Z2642⟩⟩,⟨⟨(R u91 Z544 91),Z3719,(R (R Z7441 u54 54) u118 118),(R u91 Z544 91)⟩,⟨Z1187,Z4518,Z1187,Z1187⟩,⟨(R u121 Z2100 121),Z5365,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2902 120),Z6802,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u78 Z708 78),(R (R Z3990 u8 8) u72 72),(R Z7654 u46 46),(R u78 Z708 78)⟩,⟨(R u27 Z1377 27),Z4668,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2253,Z5509,Z2253,Z2253⟩,⟨Z3074,(R Z6941 u6 6),Z3074,Z3074⟩⟩,⟨⟨(R u1 Z836 1),Z4202,(R Z7822 u46 46),(R u1 Z836 1)⟩,⟨Z1518,(R (R Z4802 u8 8) u72 72),Z1518,Z1518⟩,⟨Z2435,Z5796,Z2435,Z2435⟩,⟨Z3264,Z7078,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z3301 120),(R Z7145 u40 40),(R u65 Z26 65)⟩,⟨Z916,Z4250,(R (R Z7852 u54 54) u118 118),Z916⟩,⟨(R u78 Z1546 78),(R (R Z4828 u8 8) u72 72),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2473,(R (R Z6018 u54 54) u118 118),Z2473,Z2473⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3522,Z7298,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1072,Z4412,Z1072,Z1072⟩,⟨(R (R Z1791 u33 33) u39 39),Z5011,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u120 Z2674 120),(R Z6716 u6 6),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z593,Z3786,(R (R Z7480 u54 54) u118 118),Z593⟩,⟨(R (R Z1225 u8 8) u56 56),Z4562,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2170,Z5403,Z2170,Z2170⟩,⟨(R u121 Z2935 121),(R Z6859 u40 40),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z739,(R (R Z4030 u8 8) u72 72),(R (R Z7686 u54 54) u118 118),Z739⟩,⟨(R u27 Z1398 27),(R (R Z4734 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2273,Z5596,Z2273,Z2273⟩,⟨(R u57 Z3118 57),(R (R (R Z6989 u6 6) u54 54) u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3333,Z7181,(R u65 Z63 65)⟩,⟨(R u27 Z954 27),Z4288,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1586 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2519 121),(R Z6138 u40 40),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u65 Z450 65),Z3579,(R Z7370 u40 40),(R u65 Z450 65)⟩,⟨Z1124,Z4448,Z1124,Z1124⟩,⟨(R u34 Z1834 34),Z5211,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u101 Z2740 101),Z6744,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z613,Z3835,(R Z7542 u40 40),Z613⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4598,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2223,Z5448,Z2223,Z2223⟩,⟨(R u57 Z2951 57),(R (R Z6882 u54 54) u118 118),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z771,Z4072,Z7777,Z771⟩,⟨(R u91 Z1430 91),(R (R Z4770 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u78 Z2365 78),Z5710,(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨Z3194,(R (R Z7023 u6 6) u46 46),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,Z7210,(R u65 Z129 65)⟩,⟨Z1008,Z4330,Z1008,Z1008⟩,⟨Z1629,(R (R Z4881 u8 8) u72 72),Z1629,Z1629⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z6438 u54 54) u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩⟩,⟨⟨(R u78 Z498 78),Z3639,(R Z7405 u46 46),(R u78 Z498 78)⟩,⟨Z1152,Z4486,Z1152,Z1152⟩,⟨Z1869,Z5329,Z1869,Z1869⟩,⟨(R u120 Z2841 120),Z6775,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z660,Z3880,(R (R Z7602 u54 54) u118 118),Z660⟩,⟨Z1353,Z4640,Z1353,Z1353⟩,⟨Z2239,Z5488,Z2239,Z2239⟩,⟨Z2998,(R Z6920 u6 6),Z2998,Z2998⟩⟩,⟨⟨(R u78 Z804 78),Z4104,(R (R (R (R Z7805 u40 40) u46 46) u54 54) u118 118),(R u78 Z804 78)⟩,⟨Z1498,(R (R Z4788 u8 8) u72 72),Z1498,Z1498⟩,⟨Z2412,Z5763,Z2412,Z2412⟩,⟨Z3236,Z7049,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z183,Z3460,Z7261,Z183⟩,⟨Z1035,Z4368,Z1035,Z1035⟩,⟨Z1654,Z4943,Z1654,Z1654⟩,⟨Z2647,(R (R Z6642 u54 54) u118 118),Z2647,Z2647⟩⟩,⟨⟨(R u91 Z554 91),Z3725,Z7457,(R u91 Z554 91)⟩,⟨Z1193,Z4526,Z1193,Z1193⟩,⟨Z2112,Z5371,Z2112,Z2112⟩,⟨(R u120 (R Z2906 u118 118) 120),(R (R Z6815 u54 54) u118 118),(R u120 (R Z2906 u118 118) 120),(R u120 (R Z2906 u118 118) 120)⟩⟩,⟨⟨(R u78 Z712 78),(R (R Z3998 u8 8) u72 72),(R (R Z7661 u40 40) u46 46),(R u78 Z712 78)⟩,⟨(R u91 Z1381 91),Z4676,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2257,Z5521,Z2257,Z2257⟩,⟨Z3089,(R Z6950 u6 6),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z868 65),Z4210,(R (R Z7827 u54 54) u118 118),(R u65 Z868 65)⟩,⟨Z1527,(R (R Z4806 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2454,Z5818,Z2454,Z2454⟩,⟨Z3270,(R (R Z7092 u54 54) u118 118),Z3270,Z3270⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3280,(R Z7112 u46 46),(R u1 Z9 1)⟩,⟨Z894,Z4222,(R (R (R Z7834 u46 46) u54 54) u118 118),Z894⟩,⟨Z1535,(R (R Z4812 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2462,Z5851,Z2462,Z2462⟩⟩,⟨⟨Z191,Z3489,Z7274,Z191⟩,⟨Z1040,Z4384,Z1040,Z1040⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4953,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2656,Z6676,Z2656,Z2656⟩⟩,⟨⟨Z565,Z3754,(R Z7468 u46 46),Z565⟩,⟨Z1198,Z4536,Z1198,Z1198⟩,⟨Z2147,Z5381,Z2147,Z2147⟩,⟨(R u120 (R Z2911 u118 118) 120),(R (R Z6826 u54 54) u118 118),(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨(R u78 Z717 78),(R (R Z4008 u8 8) u72 72),Z7669,(R u78 Z717 78)⟩,⟨(R u91 Z1387 91),Z4692,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2262,Z5539,Z2262,Z2262⟩,⟨Z3095,(R Z6967 u6 6),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z3307 120),Z7154,(R u65 Z31 65)⟩,⟨Z925,Z4262,Z925,Z925⟩,⟨(R u27 Z1559 27),(R (R Z4842 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2478,(R Z6044 u6 6),Z2478,Z2478⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3550,(R (R Z7317 u54 54) u118 118),(R (R Z348 u72 72) u103 103)⟩,⟨Z1091,Z4422,Z1091,Z1091⟩,⟨(R Z1814 u103 103),Z5023,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2684 120),(R Z6724 u6 6),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z602,Z3794,Z7490,Z602⟩,⟨Z1232,Z4572,Z1232,Z1232⟩,⟨Z2201,Z5411,Z2201,Z2201⟩,⟨(R u121 Z2940 121),Z6865,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z757,(R (R Z4044 u8 8) u72 72),(R (R (R Z7720 u46 46) u54 54) u118 118),Z757⟩,⟨(R u27 Z1403 27),(R (R Z4740 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),Z5608,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3142 121),(R (R (R Z7006 u6 6) u54 54) u118 118),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z88,Z3352,Z7190,Z88⟩,⟨(R u91 Z973 91),Z4304,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1597 91),(R (R Z4863 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,Z6324,Z2541,Z2541⟩⟩,⟨⟨(R Z481 u14 14),Z3599,(R (R Z7380 u54 54) u118 118),(R Z481 u14 14)⟩,⟨Z1133,Z4464,Z1133,Z1133⟩,⟨Z1852,Z5262,Z1852,Z1852⟩,⟨Z2806,Z6755,Z2806,Z2806⟩⟩,⟨⟨Z618,Z3860,(R Z7552 u46 46),Z618⟩,⟨Z1324,Z4614,Z1324,Z1324⟩,⟨Z2228,Z5461,Z2228,Z2228⟩,⟨(R u57 Z2956 57),(R Z6902 u6 6),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z776,Z4082,(R Z7782 u46 46),Z776⟩,⟨Z1467,(R (R Z4775 u8 8) u72 72),Z1467,Z1467⟩,⟨(R Z2376 u102 102),Z5735,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3205 u118 118),(R Z7030 u6 6),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨Z161,Z3432,Z7223,Z161⟩,⟨Z1018,Z4340,Z1018,Z1018⟩,⟨Z1641,(R (R Z4887 u8 8) u72 72),Z1641,Z1641⟩,⟨Z2619,(R Z6512 u46 46),Z2619,Z2619⟩⟩,⟨⟨(R u78 Z504 78),Z3649,Z7421,(R u78 Z504 78)⟩,⟨Z1175,Z4504,Z1175,Z1175⟩,⟨(R u101 Z1902 101),Z5341,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2858 u103 103),Z6789,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u78 Z701 78),Z3886,(R (R Z7624 u54 54) u118 118),(R u78 Z701 78)⟩,⟨Z1358,Z4650,Z1358,Z1358⟩,⟨Z2244,Z5496,Z2244,Z2244⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6928 u6 6),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z813,Z4118,(R Z7813 u40 40),Z813⟩,⟨Z1504,(R (R Z4793 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2424,Z5776,Z2424,Z2424⟩,⟨Z3251,Z7061,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3293,Z7119,(R u65 Z19 65)⟩,⟨Z904,Z4230,(R (R (R Z7841 u46 46) u54 54) u118 118),Z904⟩,⟨Z1539,(R (R Z4816 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2466,Z5963,Z2466,Z2466⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3508,(R (R (R Z7280 u46 46) u54 54) u118 118),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1044,Z4392,Z1044,Z1044⟩,⟨(R u34 Z1726 34),Z4959,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2663,(R (R Z6692 u54 54) u118 118),Z2663,Z2663⟩⟩,⟨⟨Z583,Z3760,Z7472,Z583⟩,⟨Z1202,Z4548,Z1202,Z1202⟩,⟨Z2159,Z5390,Z2159,Z2159⟩,⟨(R u57 Z2926 57),(R Z6850 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z721 78),(R (R Z4016 u8 8) u72 72),(R Z7674 u46 46),(R u78 Z721 78)⟩,⟨(R u91 Z1391 91),Z4706,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2266,Z5545,Z2266,Z2266⟩,⟨Z3100,(R (R Z6974 u6 6) u40 40),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3313,(R (R Z7164 u54 54) u118 118),(R u1 Z37 1)⟩,⟨Z932,Z4272,Z932,Z932⟩,⟨(R u27 Z1566 27),(R (R Z4849 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2484,(R Z6076 u6 6),Z2484,Z2484⟩⟩,⟨⟨Z406,Z3566,Z7338,Z406⟩,⟨Z1095,Z4434,Z1095,Z1095⟩,⟨(R u34 Z1821 34),Z5033,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2688,(R Z6730 u6 6),Z2688,Z2688⟩⟩,⟨⟨Z606,Z3821,(R (R Z7509 u54 54) u118 118),Z606⟩,⟨(R u120 Z1240 120),Z4584,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2209,Z5421,Z2209,Z2209⟩,⟨(R u121 Z2944 121),(R Z6870 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z761,Z4056,(R (R Z7731 u54 54) u118 118),Z761⟩,⟨(R u91 Z1423 91),(R (R Z4744 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z5654,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3150 121),(R (R Z7012 u6 6) u40 40),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3359,(R Z7196 u46 46),(R u65 Z115 65)⟩,⟨(R u91 Z982 91),Z4312,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1617,(R (R Z4868 u8 8) u72 72),Z1617,Z1617⟩,⟨Z2571,Z6358,Z2571,Z2571⟩⟩,⟨⟨(R u78 Z486 78),Z3615,(R (R Z7389 u54 54) u118 118),(R u78 Z486 78)⟩,⟨(R Z1143 u118 118),Z4472,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1862,Z5315,Z1862,Z1862⟩,⟨(R (R (R Z2830 u39 39) u53 53) u56 56),Z6759,(R (R (R Z2830 u39 39) u53 53) u56 56),(R (R (R Z2830 u39 39) u53 53) u56 56)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z3864,(R (R Z7561 u54 54) u118 118),(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨Z1332,Z4622,Z1332,Z1332⟩,⟨Z2232,Z5472,Z2232,Z2232⟩,⟨(R u121 Z2976 121),(R Z6910 u6 6),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z787,Z4090,(R (R Z7788 u54 54) u118 118),Z787⟩,⟨Z1475,(R (R Z4781 u8 8) u72 72),Z1475,Z1475⟩,⟨Z2392,Z5750,Z2392,Z2392⟩,⟨(R Z3210 u118 118),(R (R (R Z7034 u6 6) u54 54) u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨Z165,Z3439,(R Z7232 u46 46),Z165⟩,⟨Z1026,Z4348,Z1026,Z1026⟩,⟨Z1645,(R (R Z4892 u8 8) u72 72),Z1645,Z1645⟩,⟨Z2632,Z6526,Z2632,Z2632⟩⟩,⟨⟨(R u27 Z522 27),Z3715,Z7429,(R u27 Z522 27)⟩,⟨Z1182,Z4512,Z1182,Z1182⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5361,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u120 Z2893 120),Z6797,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z3984 u8 8) u72 72),(R (R Z7631 u54 54) u118 118),(R u78 Z705 78)⟩,⟨(R u27 Z1372 27),Z4662,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2250,Z5506,Z2250,Z2250⟩,⟨Z3052,(R Z6934 u6 6),Z3052,Z3052⟩⟩,⟨⟨Z822,Z4196,(R Z7819 u46 46),Z822⟩,⟨Z1511,(R (R Z4798 u8 8) u72 72),Z1511,Z1511⟩,⟨(R Z2432 u103 103),Z5789,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3260,Z7073,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3298 120),(R Z7139 u46 46),(R u65 Z23 65)⟩,⟨Z911,Z4244,(R (R Z7847 u54 54) u118 118),Z911⟩,⟨(R u78 Z1543 78),(R (R Z4821 u8 8) u72 72),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2470,Z5993,Z2470,Z2470⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3517,(R (R Z7287 u54 54) u118 118),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z1067 u5 5) u53 53),Z4402,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R (R Z1786 u33 33) u39 39),Z4990,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2670 u56 56),(R (R Z6706 u54 54) u118 118),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z590,Z3776,(R Z7477 u46 46),Z590⟩,⟨(R Z1222 u8 8),Z4556,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2167 u98 98),Z5400,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨(R u121 Z2932 121),Z6854,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z726,(R (R Z4024 u8 8) u72 72),(R (R Z7682 u54 54) u118 118),Z726⟩,⟨(R u27 Z1395 27),Z4728,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2270,Z5584,Z2270,Z2270⟩,⟨Z3105,(R Z6978 u6 6),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3323,Z7176,(R u34 (R u1 Z44 1) 34)⟩,⟨Z936,Z4280,Z936,Z936⟩,⟨(R u91 Z1580 91),(R (R Z4853 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2488,(R (R (R Z6092 u6 6) u54 54) u118 118),Z2488,Z2488⟩⟩,⟨⟨(R u65 Z437 65),Z3572,(R (R Z7350 u54 54) u118 118),(R u65 Z437 65)⟩,⟨Z1106,Z4442,Z1106,Z1106⟩,⟨Z1828,Z5044,Z1828,Z1828⟩,⟨Z2693,Z6739,Z2693,Z2693⟩⟩,⟨⟨Z610,Z3825,(R Z7531 u40 40),Z610⟩,⟨Z1254,Z4592,Z1254,Z1254⟩,⟨Z2220,Z5440,Z2220,Z2220⟩,⟨(R u57 Z2948 57),(R (R Z6875 u54 54) u118 118),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z766,Z4066,(R (R (R Z7773 u40 40) u54 54) u118 118),Z766⟩,⟨(R u91 Z1427 91),(R (R Z4749 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2358,Z5662,Z2358,Z2358⟩,⟨(R Z3181 u46 46),(R Z7018 u6 6),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3386,Z7204,(R u65 Z125 65)⟩,⟨Z1001,Z4324,Z1001,Z1001⟩,⟨Z1626,(R (R Z4876 u8 8) u72 72),Z1626,Z1626⟩,⟨(R (R Z2590 u98 98) u118 118),Z6398,(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩⟩,⟨⟨(R u78 Z492 78),Z3632,(R (R Z7396 u54 54) u118 118),(R u78 Z492 78)⟩,⟨(R Z1147 u118 118),Z4480,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1866 u98 98),Z5322,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u120 Z2836 120),Z6763,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R u78 Z648 78),Z3874,Z7574,(R u78 Z648 78)⟩,⟨Z1349,Z4630,Z1349,Z1349⟩,⟨Z2236,Z5478,Z2236,Z2236⟩,⟨(R u121 Z2980 121),(R (R (R Z6914 u6 6) u54 54) u118 118),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4098,(R (R (R Z7800 u40 40) u54 54) u118 118),(R (R Z801 u8 8) u14 14)⟩,⟨Z1494,(R (R Z4785 u8 8) u72 72),Z1494,Z1494⟩,⟨(R (R Z2406 u39 39) u45 45),Z5754,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3232,Z7041,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z176,Z3446,Z7241,Z176⟩,⟨Z1031,Z4362,Z1031,Z1031⟩,⟨Z1650,(R (R Z4903 u8 8) u72 72),Z1650,Z1650⟩,⟨Z2644,(R (R Z6592 u54 54) u118 118),Z2644,Z2644⟩⟩,⟨⟨(R u91 Z546 91),Z3721,Z7454,(R u91 Z546 91)⟩,⟨Z1188,Z4520,Z1188,Z1188⟩,⟨(R u121 Z2102 121),Z5366,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2903 120),(R (R Z6803 u54 54) u118 118),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u78 Z709 78),(R (R Z3992 u8 8) u72 72),Z7656,(R u78 Z709 78)⟩,⟨(R u91 Z1378 91),Z4670,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2254,Z5510,Z2254,Z2254⟩,⟨Z3075,(R (R (R Z6943 u6 6) u54 54) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z859 65),Z4204,Z7823,(R u65 Z859 65)⟩,⟨(R Z1521 u14 14),(R (R Z4803 u8 8) u72 72),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2441,Z5799,Z2441,Z2441⟩,⟨Z3265,(R (R Z7079 u54 54) u118 118),Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3302,(R Z7148 u40 40),(R u65 Z27 65)⟩,⟨Z920,Z4252,Z920,Z920⟩,⟨Z1548,(R (R Z4830 u8 8) u72 72),Z1548,Z1548⟩,⟨Z2474,Z6026,Z2474,Z2474⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3524,Z7300,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1079,Z4414,Z1079,Z1079⟩,⟨Z1799,Z5012,Z1799,Z1799⟩,⟨Z2677,(R Z6717 u6 6),Z2677,Z2677⟩⟩,⟨⟨Z595,Z3787,(R (R Z7483 u54 54) u118 118),Z595⟩,⟨(R (R Z1226 u8 8) u56 56),Z4564,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2175,Z5405,Z2175,Z2175⟩,⟨(R u121 Z2936 121),(R (R (R Z6860 u40 40) u54 54) u118 118),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z749,(R (R Z4032 u8 8) u72 72),(R (R Z7702 u54 54) u118 118),Z749⟩,⟨(R u27 Z1399 27),(R (R Z4735 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2274,Z5601,Z2274,Z2274⟩,⟨(R u121 Z3132 121),(R (R Z7001 u6 6) u40 40),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,(R Z7182 u46 46),(R u65 Z64 65)⟩,⟨(R u91 Z964 91),Z4290,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1590 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2525 121),(R (R Z6158 u54 54) u118 118),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z455,Z3589,(R Z7372 u40 40),Z455⟩,⟨Z1126,Z4450,Z1126,Z1126⟩,⟨Z1838,Z5215,Z1838,Z1838⟩,⟨(R u101 Z2742 101),(R (R Z6745 u54 54) u118 118),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z614,Z3841,(R (R (R Z7543 u40 40) u54 54) u118 118),Z614⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4600,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2224,Z5452,Z2224,Z2224⟩,⟨(R u57 Z2952 57),(R Z6889 u6 6),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z772,Z4074,Z7778,Z772⟩,⟨Z1446,(R (R Z4771 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2367,Z5714,Z2367,Z2367⟩,⟨Z3196,(R (R (R (R Z7024 u6 6) u46 46) u54 54) u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3413,Z7211,(R u65 Z130 65)⟩,⟨Z1011,Z4332,Z1011,Z1011⟩,⟨Z1631,(R (R Z4882 u8 8) u72 72),Z1631,Z1631⟩,⟨Z2594,(R (R Z6440 u54 54) u118 118),Z2594,Z2594⟩⟩,⟨⟨Z499,Z3642,(R (R Z7408 u54 54) u118 118),Z499⟩,⟨Z1158,Z4488,Z1158,Z1158⟩,⟨(R Z1870 u98 98),Z5334,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2843,(R (R Z6776 u54 54) u118 118),Z2843,Z2843⟩⟩,⟨⟨Z670,Z3881,(R (R (R Z7609 u40 40) u54 54) u118 118),Z670⟩,⟨Z1354,Z4642,Z1354,Z1354⟩,⟨Z2240,Z5489,Z2240,Z2240⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6923 u6 6),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u78 Z806 78),Z4110,(R (R Z7807 u40 40) u46 46),(R u78 Z806 78)⟩,⟨Z1499,(R (R Z4789 u8 8) u72 72),Z1499,Z1499⟩,⟨Z2414,Z5767,Z2414,Z2414⟩,⟨Z3237,(R (R Z7050 u54 54) u118 118),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z187,Z3469,(R (R Z7262 u54 54) u118 118),Z187⟩,⟨Z1036,Z4370,Z1036,Z1036⟩,⟨Z1655,Z4945,Z1655,Z1655⟩,⟨Z2649,(R (R Z6644 u54 54) u118 118),Z2649,Z2649⟩⟩,⟨⟨(R u91 Z555 91),Z3726,(R (R Z7458 u54 54) u118 118),(R u91 Z555 91)⟩,⟨Z1194,Z4528,Z1194,Z1194⟩,⟨Z2117,Z5372,Z2117,Z2117⟩,⟨(R u120 (R Z2907 u118 118) 120),Z6820,(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩⟩,⟨⟨(R u78 Z713 78),(R (R Z4000 u8 8) u72 72),(R Z7663 u40 40),(R u78 Z713 78)⟩,⟨(R u91 Z1382 91),Z4684,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2258,Z5523,Z2258,Z2258⟩,⟨Z3090,(R Z6954 u6 6),Z3090,Z3090⟩⟩,⟨⟨(R u65 Z875 65),Z4212,Z7828,(R u65 Z875 65)⟩,⟨(R u78 Z1529 78),(R (R Z4807 u8 8) u72 72),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R (R Z2456 u40 40) u46 46),Z5820,(R (R Z2456 u40 40) u46 46),(R (R Z2456 u40 40) u46 46)⟩,⟨Z3271,(R Z7101 u46 46),Z3271,Z3271⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3283,Z7113,(R u1 Z10 1)⟩,⟨Z896,Z4224,(R (R (R Z7837 u46 46) u54 54) u118 118),Z896⟩,⟨(R u78 Z1536 78),(R (R Z4813 u8 8) u72 72),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2463,Z5852,Z2463,Z2463⟩⟩,⟨⟨(R Z192 u72 72),Z3491,(R (R Z7275 u54 54) u118 118),(R Z192 u72 72)⟩,⟨Z1041,Z4386,Z1041,Z1041⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4954,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2657,(R (R Z6678 u54 54) u118 118),Z2657,Z2657⟩⟩,⟨⟨Z576,Z3756,Z7469,Z576⟩,⟨Z1199,Z4542,Z1199,Z1199⟩,⟨Z2150,Z5382,Z2150,Z2150⟩,⟨(R u57 Z2917 57),(R (R Z6836 u54 54) u118 118),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z718 78),(R (R Z4010 u8 8) u72 72),(R (R Z7670 u54 54) u118 118),(R u78 Z718 78)⟩,⟨(R u91 Z1388 91),Z4700,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2263,Z5540,Z2263,Z2263⟩,⟨Z3096,(R (R (R Z6968 u6 6) u54 54) u118 118),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z3308 120),(R (R Z7155 u54 54) u118 118),(R u65 Z32 65)⟩,⟨Z927,Z4264,Z927,Z927⟩,⟨(R u27 Z1560 27),(R (R Z4843 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2479,(R Z6054 u6 6),Z2479,Z2479⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3551,(R (R Z7329 u54 54) u118 118),(R (R Z349 u72 72) u103 103)⟩,⟨Z1092,Z4426,Z1092,Z1092⟩,⟨(R Z1817 u103 103),Z5026,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2685 120),(R Z6726 u6 6),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z603,Z3799,(R (R Z7498 u54 54) u118 118),Z603⟩,⟨(R u120 Z1234 120),Z4578,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2203,Z5415,Z2203,Z2203⟩,⟨(R u121 Z2941 121),(R (R Z6866 u54 54) u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z758,(R (R Z4046 u8 8) u72 72),(R (R Z7724 u54 54) u118 118),Z758⟩,⟨(R u27 Z1404 27),(R (R Z4741 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),Z5619,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3143 121),(R Z7008 u6 6),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3353,Z7193,(R u1 Z89 1)⟩,⟨(R u91 Z977 91),Z4306,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1598 91),(R (R Z4865 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u34 Z2544 34),(R (R Z6338 u54 54) u118 118),(R u34 Z2544 34),(R u34 Z2544 34)⟩⟩,⟨⟨(R Z482 u14 14),Z3603,(R Z7384 u46 46),(R Z482 u14 14)⟩,⟨Z1135,Z4466,Z1135,Z1135⟩,⟨Z1853,Z5270,Z1853,Z1853⟩,⟨Z2824,(R Z6756 u40 40),Z2824,Z2824⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z3861,(R Z7553 u46 46),(R (R Z639 u5 5) u14 14)⟩,⟨Z1329,Z4616,Z1329,Z1329⟩,⟨Z2229,Z5462,Z2229,Z2229⟩,⟨(R u121 Z2973 121),(R Z6905 u6 6),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z777,Z4084,(R Z7783 u46 46),Z777⟩,⟨Z1469,(R (R Z4776 u8 8) u72 72),Z1469,Z1469⟩,⟨Z2382,Z5736,Z2382,Z2382⟩,⟨(R Z3206 u118 118),(R (R (R Z7031 u6 6) u54 54) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3433,(R (R Z7224 u54 54) u118 118),(R Z162 u8 8)⟩,⟨Z1019,Z4342,Z1019,Z1019⟩,⟨Z1642,(R (R Z4888 u8 8) u72 72),Z1642,Z1642⟩,⟨Z2623,Z6518,Z2623,Z2623⟩⟩,⟨⟨Z509,Z3651,Z7425,Z509⟩,⟨Z1176,Z4506,Z1176,Z1176⟩,⟨(R u101 Z1903 101),Z5346,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2890 120),(R (R Z6790 u54 54) u118 118),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z3974 u8 8) u72 72),(R (R Z7627 u54 54) u118 118),(R u78 Z702 78)⟩,⟨(R u27 Z1365 27),Z4652,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2245,Z5498,Z2245,Z2245⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z6929 u6 6) u54 54) u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z815 78),Z4120,(R (R (R Z7815 u40 40) u54 54) u118 118),(R u78 Z815 78)⟩,⟨Z1505,(R (R Z4794 u8 8) u72 72),Z1505,Z1505⟩,⟨Z2427,Z5778,Z2427,Z2427⟩,⟨Z3257,Z7064,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3294,(R Z7122 u46 46),(R u65 Z20 65)⟩,⟨Z906,Z4234,(R (R Z7843 u54 54) u118 118),Z906⟩,⟨(R u78 Z1540 78),(R (R Z4817 u8 8) u72 72),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2467,Z5974,Z2467,Z2467⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3510,(R Z7282 u46 46),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1063 u5 5),Z4394,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z4960,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2667,Z6698,Z2667,Z2667⟩⟩,⟨⟨Z587,Z3762,(R Z7474 u46 46),Z587⟩,⟨Z1203,Z4550,Z1203,Z1203⟩,⟨Z2162,Z5391,Z2162,Z2162⟩,⟨(R u57 Z2929 57),Z6851,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z722 78),(R (R Z4018 u8 8) u72 72),(R (R (R Z7675 u46 46) u54 54) u118 118),(R u78 Z722 78)⟩,⟨(R u91 Z1392 91),Z4708,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2267,Z5578,Z2267,Z2267⟩,⟨Z3101,(R Z6975 u6 6),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,(R (R Z7167 u54 54) u118 118),(R u1 Z38 1)⟩,⟨Z933,Z4274,Z933,Z933⟩,⟨(R u27 Z1570 27),(R (R Z4850 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2485,(R Z6082 u6 6),Z2485,Z2485⟩⟩,⟨⟨(R u1 Z411 1),Z3568,Z7339,(R u1 Z411 1)⟩,⟨Z1096,Z4436,Z1096,Z1096⟩,⟨(R u34 Z1822 34),Z5036,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u120 Z2690 120),Z6731,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z607,Z3822,Z7515,Z607⟩,⟨(R u120 Z1242 120),Z4586,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2214,Z5431,Z2214,Z2214⟩,⟨(R u121 Z2945 121),(R (R (R Z6871 u46 46) u54 54) u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z763,Z4058,(R Z7769 u40 40),Z763⟩,⟨(R u91 Z1424 91),(R (R Z4745 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z5656,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3155,(R (R (R (R Z7013 u6 6) u40 40) u54 54) u118 118),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3382,Z7198,(R u65 Z116 65)⟩,⟨Z985,Z4316,Z985,Z985⟩,⟨Z1620,(R (R Z4869 u8 8) u72 72),Z1620,Z1620⟩,⟨Z2582,(R Z6378 u46 46),Z2582,Z2582⟩⟩,⟨⟨Z488,Z3616,(R (R Z7392 u54 54) u118 118),Z488⟩,⟨(R Z1144 u118 118),Z4474,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1863,Z5317,Z1863,Z1863⟩,⟨(R (R Z2831 u39 39) u56 56),Z6760,(R (R Z2831 u39 39) u56 56),(R (R Z2831 u39 39) u56 56)⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3866,(R (R Z7564 u54 54) u118 118),(R (R Z644 u5 5) u45 45)⟩,⟨Z1344,Z4624,Z1344,Z1344⟩,⟨Z2233,Z5473,Z2233,Z2233⟩,⟨(R u121 Z2977 121),(R (R Z6911 u6 6) u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z796,Z4092,(R (R Z7791 u54 54) u118 118),Z796⟩,⟨Z1481,(R (R Z4782 u8 8) u72 72),Z1481,Z1481⟩,⟨Z2401,Z5751,Z2401,Z2401⟩,⟨Z3211,(R (R (R Z7035 u6 6) u54 54) u118 118),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3441,Z7234,(R Z166 u8 8)⟩,⟨Z1027,Z4352,Z1027,Z1027⟩,⟨Z1646,(R (R Z4895 u8 8) u72 72),Z1646,Z1646⟩,⟨Z2639,(R Z6570 u40 40),Z2639,Z2639⟩⟩,⟨⟨(R u27 Z531 27),Z3716,Z7430,(R u27 Z531 27)⟩,⟨Z1184,Z4514,Z1184,Z1184⟩,⟨(R u57 Z2067 57),Z5363,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u120 Z2894 120),Z6799,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u78 Z706 78),(R (R Z3986 u8 8) u72 72),(R (R Z7640 u54 54) u118 118),(R u78 Z706 78)⟩,⟨(R u27 Z1374 27),Z4664,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2251,Z5507,Z2251,Z2251⟩,⟨Z3069,(R (R Z6938 u6 6) u40 40),Z3069,Z3069⟩⟩,⟨⟨(R Z828 u72 72),Z4198,(R (R (R Z7820 u46 46) u54 54) u118 118),(R Z828 u72 72)⟩,⟨Z1513,(R (R Z4800 u8 8) u72 72),Z1513,Z1513⟩,⟨(R Z2433 u103 103),Z5790,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3262,Z7075,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z3299 120),Z7141,(R u65 Z24 65)⟩,⟨Z913,Z4246,(R (R Z7849 u54 54) u118 118),Z913⟩,⟨Z1544,(R (R Z4826 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2471,Z6014,Z2471,Z2471⟩⟩,⟨⟨Z300,Z3519,(R (R Z7290 u54 54) u118 118),Z300⟩,⟨Z1069,Z4404,Z1069,Z1069⟩,⟨(R (R Z1787 u33 33) u39 39),Z4994,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2672 u56 56),(R (R Z6708 u54 54) u118 118),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z591,Z3780,(R Z7478 u46 46),Z591⟩,⟨(R Z1223 u56 56),Z4558,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2168 u98 98),Z5401,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2933 121),Z6855,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z728,(R (R Z4026 u8 8) u72 72),Z7683,Z728⟩,⟨(R u27 Z1396 27),Z4730,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2271,Z5587,Z2271,Z2271⟩,⟨(R u57 Z3106 57),(R (R (R Z6979 u6 6) u54 54) u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3326,Z7179,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u27 Z941 27),Z4282,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1584 91),(R (R Z4854 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),Z6122,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u65 Z441 65),Z3574,Z7366,(R u65 Z441 65)⟩,⟨Z1122,Z4444,Z1122,Z1122⟩,⟨(R u34 Z1832 34),Z5056,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2697,(R Z6740 u40 40),Z2697,Z2697⟩⟩,⟨⟨Z611,Z3830,(R (R Z7536 u54 54) u118 118),Z611⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4594,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2221,Z5441,Z2221,Z2221⟩,⟨(R u57 Z2949 57),(R (R Z6878 u54 54) u118 118),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z768,Z4068,(R Z7774 u40 40),Z768⟩,⟨(R u91 Z1428 91),(R (R Z4750 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,Z5691,Z2361,Z2361⟩,⟨Z3187,(R (R (R Z7019 u6 6) u54 54) u118 118),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3388,Z7208,(R u65 Z126 65)⟩,⟨Z1002,Z4326,Z1002,Z1002⟩,⟨Z1627,(R (R Z4877 u8 8) u72 72),Z1627,Z1627⟩,⟨(R Z2591 u98 98),Z6402,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u78 Z496 78),Z3633,Z7399,(R u78 Z496 78)⟩,⟨Z1148,Z4482,Z1148,Z1148⟩,⟨(R Z1867 u98 98),Z5324,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2837 120),Z6764,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u78 Z650 78),Z3875,(R (R Z7575 u54 54) u118 118),(R u78 Z650 78)⟩,⟨Z1350,Z4632,Z1350,Z1350⟩,⟨Z2237,Z5482,Z2237,Z2237⟩,⟨(R u121 Z2981 121),(R Z6918 u6 6),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z802 u8 8),Z4100,(R (R Z7803 u40 40) u46 46),(R Z802 u8 8)⟩,⟨Z1495,(R (R Z4786 u8 8) u72 72),Z1495,Z1495⟩,⟨(R Z2407 u39 39),Z5755,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3233,Z7044,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z181,Z3447,(R (R Z7245 u54 54) u118 118),Z181⟩,⟨Z1032,Z4364,Z1032,Z1032⟩,⟨Z1651,Z4931,Z1651,Z1651⟩,⟨Z2645,(R (R (R Z6618 u40 40) u54 54) u118 118),Z2645,Z2645⟩⟩,⟨⟨(R u91 Z548 91),Z3722,(R Z7455 u46 46),(R u91 Z548 91)⟩,⟨Z1189,Z4522,Z1189,Z1189⟩,⟨(R u121 Z2106 121),Z5368,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2904 120),Z6809,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u78 Z710 78),(R (R Z3994 u8 8) u72 72),(R (R Z7657 u54 54) u118 118),(R u78 Z710 78)⟩,⟨(R u91 Z1379 91),Z4672,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2255,Z5518,Z2255,Z2255⟩,⟨Z3076,(R Z6945 u6 6),Z3076,Z3076⟩⟩,⟨⟨(R u65 Z862 65),Z4206,(R (R Z7824 u54 54) u118 118),(R u65 Z862 65)⟩,⟨(R Z1524 u14 14),(R (R Z4804 u8 8) u72 72),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2442,Z5804,Z2442,Z2442⟩,⟨Z3267,(R Z7087 u40 40),Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3303,(R (R (R Z7149 u40 40) u54 54) u118 118),(R u65 Z28 65)⟩,⟨Z921,Z4256,Z921,Z921⟩,⟨Z1553,(R (R Z4832 u8 8) u72 72),Z1553,Z1553⟩,⟨Z2475,(R Z6030 u6 6),Z2475,Z2475⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3525,(R (R Z7304 u54 54) u118 118),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨Z1081,Z4416,Z1081,Z1081⟩,⟨Z1811,Z5015,Z1811,Z1811⟩,⟨(R u120 Z2678 120),(R Z6719 u6 6),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z596,Z3789,(R (R Z7486 u54 54) u118 118),Z596⟩,⟨(R (R Z1227 u8 8) u56 56),Z4566,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2193,Z5407,Z2193,Z2193⟩,⟨(R u121 Z2937 121),(R Z6861 u40 40),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z752,(R (R Z4038 u8 8) u72 72),(R (R (R Z7709 u40 40) u54 54) u118 118),Z752⟩,⟨(R u27 Z1400 27),(R (R Z4736 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2275,Z5605,Z2275,Z2275⟩,⟨(R u121 Z3136 121),(R Z7002 u6 6),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,Z7184,(R u65 Z66 65)⟩,⟨(R u91 Z967 91),Z4292,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1591 91),(R (R Z4860 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2529 121),(R (R Z6222 u54 54) u118 118),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z459,Z3591,(R (R (R Z7374 u40 40) u54 54) u118 118),Z459⟩,⟨Z1127,Z4452,Z1127,Z1127⟩,⟨Z1849,Z5228,Z1849,Z1849⟩,⟨(R u101 Z2745 101),Z6748,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z615,Z3854,(R Z7546 u46 46),Z615⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4602,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2225,Z5454,Z2225,Z2225⟩,⟨(R u57 Z2953 57),(R (R Z6893 u6 6) u40 40),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z773,Z4076,(R (R Z7779 u54 54) u118 118),Z773⟩,⟨Z1447,(R (R Z4772 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u78 Z2368 78),Z5715,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨Z3197,(R (R Z7026 u6 6) u46 46),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z139,Z3415,(R (R Z7212 u54 54) u118 118),Z139⟩,⟨Z1013,Z4334,Z1013,Z1013⟩,⟨Z1635,(R (R Z4883 u8 8) u72 72),Z1635,Z1635⟩,⟨Z2600,Z6458,Z2600,Z2600⟩⟩,⟨⟨Z501,Z3644,(R Z7415 u40 40),Z501⟩,⟨Z1160,Z4492,Z1160,Z1160⟩,⟨(R u101 Z1898 101),Z5337,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2845,Z6786,Z2845,Z2845⟩⟩,⟨⟨(R u78 Z698 78),Z3882,(R (R Z7615 u54 54) u118 118),(R u78 Z698 78)⟩,⟨Z1355,Z4644,Z1355,Z1355⟩,⟨Z2241,Z5491,Z2241,Z2241⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6924 u6 6) u40 40),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u78 Z807 78),Z4112,(R Z7808 u40 40),(R u78 Z807 78)⟩,⟨Z1500,(R (R Z4790 u8 8) u72 72),Z1500,Z1500⟩,⟨Z2415,Z5768,Z2415,Z2415⟩,⟨Z3240,Z7052,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3470,(R Z7265 u40 40),(R Z188 u72 72)⟩,⟨Z1037,Z4372,Z1037,Z1037⟩,⟨Z1656,Z4946,Z1656,Z1656⟩,⟨Z2650,(R Z6656 u46 46),Z2650,Z2650⟩⟩,⟨⟨(R u91 Z557 91),Z3729,(R (R Z7462 u40 40) u46 46),(R u91 Z557 91)⟩,⟨Z1195,Z4530,Z1195,Z1195⟩,⟨(R u34 Z2132 34),Z5376,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨(R u120 (R Z2908 u118 118) 120),Z6822,(R u120 (R Z2908 u118 118) 120),(R u120 (R Z2908 u118 118) 120)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4002 u8 8) u72 72),(R (R (R Z7664 u40 40) u54 54) u118 118),(R u78 Z714 78)⟩,⟨(R u91 Z1383 91),Z4686,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2259,Z5529,Z2259,Z2259⟩,⟨Z3091,(R (R (R Z6956 u6 6) u54 54) u118 118),Z3091,Z3091⟩⟩,⟨⟨Z878,Z4214,(R (R Z7830 u54 54) u118 118),Z878⟩,⟨Z1530,(R (R Z4808 u8 8) u72 72),Z1530,Z1530⟩,⟨(R Z2458 u46 46),Z5822,(R Z2458 u46 46),(R Z2458 u46 46)⟩,⟨Z3274,(R (R Z7104 u54 54) u118 118),Z3274,Z3274⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36688 ok36688)
