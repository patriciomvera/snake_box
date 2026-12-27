import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s35579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2007267) (lf 122056797306916) (lf 57349)) (node (lf 8117414157133615939732) (lf 3211631) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1396149973103722518) (lf 1135039060579942512) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 12617996332616565440534) (lf 129751768203276) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 13355835527) (lf 139105067180253) (lf 120958090969136) (lf 13355835527)) (node (lf 12953329817) (lf 1080947480969371672) (lf 12953329817) (lf 12953329817)) (node (lf 95509714816837451367415836) (lf 9150368772665060474908) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 105785658228184424664186910) (lf 107761669537806) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 14161191059) (lf 3227913) (lf 14161191059) (lf 14161191059)) (node (lf 89462576903014139050622984) (lf 864783496760524840) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12953575585) (lf 8265096202707324796972) (lf 12953575585) (lf 12953575585)) (node (lf 130307497435301) (lf 122055723565076) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 101715631349897) (lf 3440961) (lf 101715631349897) (lf 101715631349897)) (node (lf 131404458745999) (lf 1116999922052169780) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 8117414143935113560072) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 120957017227296) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 1335429) (lf 7852433461) (lf 108864268189756) (lf 1335429)) (node (lf 88521357615255) (lf 3408249) (lf 88521357615255) (lf 88521357615255)) (node (lf 3825541145) (lf 8412490000317058220056) (lf 3825541145) (lf 3825541145)) (node (lf 6376087579) (lf 108861046964236) (lf 6376087579) (lf 6376087579))) (node (node (lf 1171595) (lf 1720444884832075838) (lf 122058407919676) (lf 1171595)) (node (lf 29140078370853) (lf 864776899690758172) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472861) (lf 8265006121918684200988) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 130851414065166) (lf 1843297) (lf 1843297))) (node (node (lf 99516071190675) (lf 3277077) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416524453) (lf 1144006673658003496) (lf 12416524453) (lf 12416524453)) (node (lf 1630403) (lf 9298023803242437673012) (lf 1630403) (lf 1630403)) (node (lf 1071983720075411622) (lf 90170288537626) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 102814874558611) (lf 3162443) (lf 102814874558611) (lf 102814874558611)) (node (lf 62126769446957) (lf 1008911878976176192) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714439) (lf 8781713103371979554824) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332567834702) (lf 8117459193125526880288) (lf 110621361578709332567834702) (lf 110621361578709332567834702)))) (node (node (node (lf 2483101701) (lf 25233924152) (lf 120960238452816) (lf 2483101701)) (node (lf 8191075032088930599054) (lf 3408255) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1414197357364871227) (lf 7895918118056491204636) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 68725718605909) (lf 8707863078881247084556) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 7600842271574514024582) (lf 17114833121) (lf 114362497499206) (lf 7600842271574514024582)) (node (lf 125906229469349) (lf 1144000076588236828) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341807) (lf 8486529180390187106332) (lf 4228341807) (lf 4228341807)) (node (lf 15101304993) (lf 7305649324896429572116) (lf 15101304993) (lf 15101304993))) (node (node (lf 2080579607) (lf 3309861) (lf 2080579607) (lf 2080579607)) (node (lf 59926403915789) (lf 1035935128222482476) (lf 59926403915789) (lf 59926403915789)) (node (lf 6912794631) (lf 6051171642093026263048) (lf 6912794631) (lf 6912794631)) (node (lf 136355549839528) (lf 8117360110635189665818) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 51129237069837) (lf 3490135) (lf 51129237069837) (lf 51129237069837)) (node (lf 16174686381) (lf 1117009268907638868) (lf 16174686381) (lf 16174686381)) (node (lf 102157552558725185994768402) (lf 5903651734897633214476) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856946257) (lf 120957285662756) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 13221666949) (lf 17114816699) (lf 7305793455477668479024) (lf 13221666949)) (node (lf 10625756950164884652056) (lf 711652313336627224) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 33539064504365) (lf 6862963500321660567580) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232520916) (lf 8117306060842591354894) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 11879587977) (lf 16711950529) (lf 129756331606096) (lf 11879587977)) (node (lf 11342766243) (lf 1026927928028200990) (lf 11342766243) (lf 11342766243)) (node (lf 9371810785588751483038) (lf 7896071247040891846696) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930162274341) (lf 8781442893991406600212) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1253401) (lf 3506485) (lf 1253401) (lf 1253401)) (node (lf 1062952877763625100) (lf 1026927929101942830) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 745551) (lf 90169080578056) (lf 745551) (lf 745551)) (node (lf 68726792478765) (lf 122056126218266) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 103914386186389) (lf 3490145) (lf 103914386186389) (lf 103914386186389)) (node (lf 101716973625493) (lf 1117015865977405536) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785941) (lf 8191075021639542636556) (lf 121510330785941) (lf 121510330785941)) (node (lf 132507191877809) (lf 8707709969688055742500) (lf 132507191877809) (lf 132507191877809))))) (node (node (node (node (lf 548869) (lf 1859795) (lf 8781641061171104284708) (lf 548869)) (node (lf 1302559) (lf 3441009) (lf 1302559) (lf 1302559)) (node (lf 1564839) (lf 1144052856904466556) (lf 1564839) (lf 1564839)) (node (lf 122060220809414) (lf 7674638245168773726220) (lf 122060220809414) (lf 122060220809414))) (node (node (lf 2751668233) (lf 16980549853) (lf 8191345257408394657840) (lf 2751668233)) (node (lf 8265006124671624773784) (lf 1135014318682636312) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557187741) (lf 7084360458003596869660) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025162911) (lf 8117459183229922230286) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1220629) (lf 3260685) (lf 1220629) (lf 1220629)) (node (lf 10920724719606218145800) (lf 963877533915988008) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953559217) (lf 8855446056262632734764) (lf 12953559217) (lf 12953559217)) (node (lf 61029808365639) (lf 87971265249306) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 828746454143238280) (lf 3547567) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1071961176731410574) (lf 954870335869190202) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465167) (lf 8781532959386884407304) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 7674638256163890004000) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335431) (lf 16712114357) (lf 130854501072956) (lf 1335431)) (node (lf 88521357582479) (lf 3506553) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622761) (lf 7822203197156533583896) (lf 12416622761) (lf 12416622761)) (node (lf 14832853203) (lf 8781541968785162420236) (lf 14832853203) (lf 14832853203))) (node (node (lf 1206988890263601156) (lf 17114816751) (lf 8707854098070271393852) (lf 1206988890263601156)) (node (lf 55528894341157) (lf 963877533110681628) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905906333) (lf 8855392004271011168284) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332555735073) (lf 7231817312605183361044) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 99516339658901) (lf 3490073) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879653513) (lf 878300894926897196) (lf 11879653513) (lf 11879653513)) (node (lf 6778691653) (lf 9298113878533520130106) (lf 6778691653) (lf 6778691653)) (node (lf 16712081639) (lf 96767358402586) (lf 16712081639) (lf 16712081639))) (node (node (lf 8043618172539944263818) (lf 3293515) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11216124835161333678124) (lf 1080969473014235200) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040714383) (lf 78074720927756) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735727) (lf 120957017227296) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 4630618117) (lf 8523849851) (lf 1802332) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 3539327) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001394393243) (lf 9297870667660967264284) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057693) (lf 7305577264003856629774) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 10805698697) (lf 17114800321) (lf 8781587036667273412678) (lf 10805698697)) (node (lf 8412526040113757855906) (lf 774706006654812190) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341871) (lf 9150666010240467468316) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 8781388850795878055956) (lf 15504023779) (lf 15504023779))) (node (node (lf 2080563207) (lf 3457321) (lf 2080563207) (lf 2080563207)) (node (lf 130304007577765) (lf 1116999921515298860) (lf 130304007577765) (lf 130304007577765)) (node (lf 963883583311200390) (lf 81372987424776) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255283307) (lf 8117414153830718210074) (lf 8255283307) (lf 8255283307))) (node (node (lf 51129505521685) (lf 3195229) (lf 51129505521685) (lf 51129505521685)) (node (lf 8855301943827497320616) (lf 1008923977362178134) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14698602707) (lf 7674539165976971395084) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792662171728) (lf 7231916400593078714404) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 1006706695) (lf 2072701) (lf 8707746005082144538672) (lf 1006706695)) (node (lf 10805829789) (lf 783709907374686232) (lf 10805829789) (lf 10805829789)) (node (lf 68723570860077) (lf 8264916049926136627228) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232471708) (lf 107761669537806) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 792721504878035080) (lf 1144052860462039232) (lf 8781650092559614853200) (lf 792721504878035080)) (node (lf 11745419427) (lf 1116999920575774750) (lf 11745419427) (lf 11745419427)) (node (lf 35738222010401) (lf 9298113868637915480104) (lf 35738222010401) (lf 35738222010401)) (node (lf 15369789637) (lf 7305793440084505690132) (lf 15369789637) (lf 15369789637))) (node (node (lf 31338296188949) (lf 3424567) (lf 31338296188949) (lf 31338296188949)) (node (lf 61026184060967) (lf 1116999921649516590) (lf 61026184060967) (lf 61026184060967)) (node (lf 876635) (lf 8191093033839028895752) (lf 876635) (lf 876635)) (node (lf 68726792429613) (lf 8781641055673546145818) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 121508719730843) (lf 3457381) (lf 121508719730843) (lf 121508719730843)) (node (lf 134702322458773) (lf 1035953271707844708) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206549) (lf 7674584201973245181964) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177937) (lf 8781532974780047196196) (lf 16175177937) (lf 16175177937))))) (node (node (node (node (lf 548871) (lf 8121131109) (lf 108863462883376) (lf 548871)) (node (lf 34636831121423) (lf 3359091) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515577) (lf 8264843990133075312664) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 8707655913298387664908) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 10268778629) (lf 16980353213) (lf 8781713125362212110384) (lf 10268778629)) (node (lf 11208532131) (lf 878294296783290396) (lf 11208532131) (lf 11208532131)) (node (lf 103916399599773) (lf 7822257242551085383708) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699612319) (lf 114358739402766) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 46731190542357) (lf 3211535) (lf 46731190542357) (lf 46731190542357)) (node (lf 11342766245) (lf 1026927928699289640) (lf 11342766245) (lf 11342766245)) (node (lf 12953460897) (lf 9298239971626505338924) (lf 12953460897) (lf 12953460897)) (node (lf 1612349146650951718) (lf 87971265249306) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 32437673631771) (lf 3260741) (lf 32437673631771) (lf 32437673631771)) (node (lf 26941189365801) (lf 1035935129162006586) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449862223) (lf 8707754990291166740488) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 103364830920736) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 1597579) (lf 16443547861) (lf 120959433146436) (lf 1597579)) (node (lf 122608365609119) (lf 3375485) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526425) (lf 8855392002071987912728) (lf 12953526425) (lf 12953526425)) (node (lf 16846151899) (lf 8707800028486463782924) (lf 16846151899) (lf 16846151899))) (node (node (lf 774704907278172292) (lf 17114718399) (lf 8191246189211708604484) (lf 774704907278172292)) (node (lf 88255274414894044026257412) (lf 1026927927893983260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401632412) (lf 8265105201110486532124) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025212113) (lf 87970862596116) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 117110136316053) (lf 3277083) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538393350181) (lf 878307491996762156) (lf 33538393350181) (lf 33538393350181)) (node (lf 125357547602052) (lf 9298167936022699835476) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175112361) (lf 114359544709146) (lf 16175112361) (lf 16175112361))) (node (node (lf 18143888236565) (lf 3293521) (lf 18143888236565) (lf 18143888236565)) (node (lf 106114751783081) (lf 1135014321366990912) (lf 106114751783081) (lf 106114751783081)) (node (lf 7584096337) (lf 5903624713299868942348) (lf 7584096337) (lf 7584096337)) (node (lf 140203773255855) (lf 8707854082677108604960) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 9463472261) (lf 8523833435) (lf 122060555403356) (lf 9463472261)) (node (lf 35736342749209) (lf 107214463729675) (lf 35736342749209) (lf 35736342749209)) (node (lf 1126004373065261210) (lf 7822176177757792567324) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12839492374438441861148) (lf 7674539167076483022862) (lf 12839492374438441861148) (lf 12839492374438441861148))) (node (node (lf 14027071631) (lf 16980582641) (lf 130855172161606) (lf 14027071631)) (node (lf 8412526040113757855876) (lf 837756401438113822) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575583) (lf 7084306415907579953182) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 108861583835156) (lf 15504007331) (lf 15504007331))) (node (node (lf 10268893319) (lf 3178801) (lf 10268893319) (lf 10268893319)) (node (lf 103915460010125) (lf 1144021519279570988) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436399685) (lf 7231817306008113594376) (lf 5436399685) (lf 5436399685)) (node (lf 15906726115) (lf 108861986488346) (lf 15906726115) (lf 15906726115))) (node (node (lf 33537050976269) (lf 3162463) (lf 33537050976269) (lf 33537050976269)) (node (lf 64324987297813) (lf 1117010368419266646) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995624981) (lf 87970325725196) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175194349) (lf 8117360116132747804708) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 2617368583) (lf 14020088513050675347548) (lf 8117459201921619902512) (lf 2617368583)) (node (lf 123705863954585) (lf 954846693215076376) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311925) (lf 9150359765465805717532) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701911) (lf 122055320911886) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 936845490254889096) (lf 3162371) (lf 130856648556636) (lf 936845490254889096)) (node (lf 15503515783) (lf 1144021518340046878) (lf 15503515783) (lf 15503515783)) (node (lf 11806208975238779568160) (lf 6862999537914772619308) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 125909316706469) (lf 108861583835156) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10330428900450345598984) (lf 3359035) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 61026049777679) (lf 878304193998700596) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925327) (lf 114358336749576) (lf 1925327) (lf 1925327)) (node (lf 13429788191944845590572) (lf 90170691190816) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 121506840682637) (lf 3457383) (lf 121506840682637) (lf 121506840682637)) (node (lf 1098979476296204436) (lf 1144039662764933220) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1098999269653364884) (lf 96766418878476) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1974449) (lf 8191246171619522560036) (lf 1974449) (lf 1974449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389566549) (lf 122057602613296) (lf 77978150488493595035746308)) (node (lf 52228882915343) (lf 3506547) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120639541) (lf 6420241640352802766872) (lf 8120639541) (lf 8120639541)) (node (lf 8255152219) (lf 8707709956493916209164) (lf 8255152219) (lf 8255152219))) (node (node (lf 106507) (lf 139104127525053) (lf 8117459208518689669180) (lf 106507)) (node (lf 1351717) (lf 878297595318222876) (lf 1351717) (lf 1351717)) (node (lf 106115557138589) (lf 9150422815860589019164) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194654) (lf 8781587005880947834894) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 83418980732527781374738436) (lf 3326223) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716705222821) (lf 1116985075893731368) (lf 101716705222821) (lf 101716705222821)) (node (lf 581699) (lf 9298167915131978907694) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 6936714446720102334490) (lf 16040911015) (lf 16040911015))) (node (node (lf 85232590831888008332066826) (lf 3408201) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 62125695688745) (lf 1135014320964337722) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966989007) (lf 120955406614536) (lf 14966989007) (lf 14966989007)) (node (lf 69826438324271) (lf 107762877497376) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 7158066364012550996100) (lf 25233924212) (lf 120959567364166) (lf 7158066364012550996100)) (node (lf 122608365592731) (lf 3473789) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711622809) (lf 6420178592157042720796) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 129751768203276) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 9961593097067773902854) (lf 140203773386943) (lf 122058944790596) (lf 9961593097067773902854)) (node (lf 125905692565667) (lf 1080971123422527516) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362592315) (lf 8855446047466539712540) (lf 4362592315) (lf 4362592315)) (node (lf 123710025113761) (lf 8117288049742616723476) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7822230220957885309074) (lf 3277089) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 59927477755949) (lf 963877534184423468) (lf 59927477755949) (lf 59927477755949)) (node (lf 5839118407) (lf 76974940848136) (lf 5839118407) (lf 5839118407)) (node (lf 1117024664420122792) (lf 129752707727386) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 15944730714125) (lf 3490133) (lf 15944730714125) (lf 15944730714125)) (node (lf 106114751766697) (lf 1026937276360065108) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (node (lf 9372026984762365821102) (lf 107763145932836) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 10000375941) (lf 16980599003) (lf 130856782774366) (lf 10000375941)) (node (lf 53328528777241) (lf 125357412614155) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738222026805) (lf 9297915703657241051164) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766813) (lf 90169483231246) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 14026907785) (lf 16980517057) (lf 8781650087062056714310) (lf 14026907785)) (node (lf 6912548903) (lf 954870333990141982) (lf 6912548903) (lf 6912548903)) (node (lf 17114325179) (lf 9371720695450234617886) (lf 17114325179) (lf 17114325179)) (node (lf 59930162520101) (lf 130851816718356) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 10671546503) (lf 3375413) (lf 10671546503) (lf 10671546503)) (node (lf 846773498580074636) (lf 864786795295408174) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 180325276237892) (lf 7305631303900850290696) (lf 180325276237892) (lf 180325276237892)) (node (lf 1126030764565946594) (lf 114359544709146) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 88521223397525) (lf 3342687) (lf 88521223397525) (lf 88521223397525)) (node (lf 11363716797751741415444) (lf 1035951072684589152) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 64327135043605) (lf 7305631306099873546252) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974511) (lf 7231970443788607258660) (lf 1974511) (lf 1974511)))) (node (node (node (lf 11208302727) (lf 14020088509751603462204) (lf 8117504237917893689392) (lf 11208302727)) (node (lf 10805813401) (lf 1008913529116033048) (lf 10805813401) (lf 10805813401)) (node (lf 33538661785629) (lf 7084333436405832597532) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364451359) (lf 7231970431693979353102) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 5570207763) (lf 3514795) (lf 8781650099156684619868) (lf 5570207763)) (node (lf 22542605918217) (lf 878297596123529256) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691421873) (lf 7084387488397454164012) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547845) (lf 114359142055956) (lf 16443547845) (lf 16443547845))) (node (node (lf 88520954929289) (lf 3309885) (lf 88520954929289) (lf 88520954929289)) (node (lf 131403519221927) (lf 1008913530995081268) (lf 131403519221927) (lf 131403519221927)) (node (lf 1925339) (lf 96766150443016) (lf 1925339) (lf 1925339)) (node (lf 132507057823917) (lf 107762877497376) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 121508719730837) (lf 3260781) (lf 121508719730837) (lf 121508719730837)) (node (lf 466967) (lf 1144040762276560998) (lf 466967) (lf 466967)) (node (lf 1761367) (lf 114358605185036) (lf 1761367) (lf 1761367)) (node (lf 1007715) (lf 8117504231320823922724) (lf 1007715) (lf 1007715)))))) (node (node (node (node (node (lf 90117) (lf 2007251) (lf 129753378816036) (lf 90117)) (node (lf 8117414157133615939724) (lf 3285391) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564857) (lf 1144046259834699888) (lf 1564857) (lf 1564857)) (node (lf 122609976631495) (lf 130851279847436) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 13355901063) (lf 139105067180221) (lf 122057602613296) (lf 13355901063)) (node (lf 15100813465) (lf 1080971123154092056) (lf 15100813465) (lf 15100813465)) (node (lf 95509714830349899516968988) (lf 9297942725255005323292) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105785658228184424664121374) (lf 8191237152325639897102) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 10920724719606218145828) (lf 878307491728326696) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115557171377) (lf 9298113870836938735660) (lf 106115557171377) (lf 106115557171377)) (node (lf 134705543946405) (lf 129752305074196) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 6789122479188201341064) (lf 3473729) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855780697969049742) (lf 1135014320561684532) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465223) (lf 7305793433487435923464) (lf 5436465223) (lf 5436465223)) (node (lf 1135039063399415980) (lf 122056528871456) (lf 1135039063399415980) (lf 1135039063399415980)))) (node (node (node (lf 1597573) (lf 16980582645) (lf 1540156) (lf 1597573)) (node (lf 88521357615247) (lf 3424633) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639529) (lf 8855211858086892765208) (lf 8120639529) (lf 8120639529)) (node (lf 6107586587) (lf 8117459182130410602508) (lf 6107586587) (lf 6107586587))) (node (node (lf 1269899) (lf 1720444884831944766) (lf 129754989428796) (lf 1269899)) (node (lf 55528357437477) (lf 878307490923020316) (lf 55528357437477) (lf 55528357437477)) (node (lf 103915996946589) (lf 8855301932278463594524) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690051153) (lf 8781650056275731136526) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 117108257235091) (lf 3375385) (lf 117108257235091) (lf 117108257235091)) (node (lf 11342749833) (lf 1144021519011135528) (lf 11342749833) (lf 11342749833)) (node (lf 1728707) (lf 8855446060660679245876) (lf 1728707) (lf 1728707)) (node (lf 16175128805) (lf 8117306067439661121562) (lf 16175128805) (lf 16175128805))) (node (node (lf 120409073901723) (lf 3195211) (lf 120409073901723) (lf 120409073901723)) (node (lf 62126769446953) (lf 1008913531800387648) (lf 62126769446953) (lf 62126769446953)) (node (lf 13893165199) (lf 78074720927756) (lf 13893165199) (lf 13893165199)) (node (lf 110620845065368920025317422) (lf 114359947362336) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 4630585349) (lf 2040053) (lf 122059750096976) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 3441023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11585104751533025091610) (lf 8264852999531353325596) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 68725718605853) (lf 8781650055176219508748) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 9597722761) (lf 17114833089) (lf 8117504250012521594950) (lf 9597722761)) (node (lf 125906229502117) (lf 1144021518205829148) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228341791) (lf 8855464061865049227292) (lf 4228341791) (lf 4228341791)) (node (lf 15101206689) (lf 7674584206371291693076) (lf 15101206689) (lf 15101206689))) (node (node (lf 1677910023) (lf 3375401) (lf 1677910023) (lf 1677910023)) (node (lf 59927477723149) (lf 1080958477897957420) (lf 59927477723149) (lf 59927477723149)) (node (lf 56630151012359) (lf 78074452492296) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925227) (lf 8781442897289941483546) (lf 1925227) (lf 1925227))) (node (node (lf 51131384569883) (lf 3539287) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953460905) (lf 1135023663659057236) (lf 12953460905) (lf 12953460905)) (node (lf 14430150867) (lf 84671790792716) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946225) (lf 122056797306916) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 13221798021) (lf 16846250171) (lf 107763951239216) (lf 13221798021)) (node (lf 10625756967207516225564) (lf 756688309610414104) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 33539064504349) (lf 7084324429206577840156) (lf 33539064504349) (lf 33539064504349)) (node (lf 1008927827197329564) (lf 8707601871202370748430) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 14027071625) (lf 16175079617) (lf 130855843250256) (lf 14027071625)) (node (lf 11745435815) (lf 1035935127282958366) (lf 11745435815) (lf 11745435815)) (node (lf 1581121) (lf 8855301938875533361192) (lf 1581121) (lf 1581121)) (node (lf 64328208785445) (lf 103364025614356) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 18143619768341) (lf 3522869) (lf 18143619768341) (lf 18143619768341)) (node (lf 8707709976289488437388) (lf 1035935128356700206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 876623) (lf 7305649318299359805448) (lf 876623) (lf 876623)) (node (lf 68727060930661) (lf 129752707727386) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 121506572230805) (lf 3514795) (lf 121506572230805) (lf 121506572230805)) (node (lf 103915996881045) (lf 1135030260728823904) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 90169349013516) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974509) (lf 8781496945983028166692) (lf 1974509) (lf 1974509))))) (node (node (node (node (lf 90119) (lf 137455329886418) (lf 8707863092075386617892) (lf 90119)) (node (lf 18144022454287) (lf 3457393) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564823) (lf 6346382606463792283672) (lf 1564823) (lf 1564823)) (node (lf 122060220809366) (lf 96766418878476) (lf 122060220809366) (lf 122060220809366))) (node (node (lf 9740061028098481635332) (lf 16980549821) (lf 8781641067768174051376) (lf 9740061028098481635332)) (node (lf 1335331) (lf 711654512359882780) (lf 1335331) (lf 1335331)) (node (lf 103916399665325) (lf 8264952078723155656732) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862815) (lf 8191246159524894654478) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 29138736029715) (lf 3293453) (lf 29138736029715) (lf 29138736029715)) (node (lf 10920724719606218129416) (lf 1008898684836642856) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12953559201) (lf 9298167914032467279916) (lf 12953559201) (lf 12953559201)) (node (lf 1612349146651181126) (lf 6936696432321592819738) (lf 1612349146651181126) (lf 1612349146651181126))) (node (node (lf 828750302635278472) (lf 3178821) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8781505959783715618958) (lf 963877535123947578) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6375989319) (lf 108860778528776) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 96767761055776) (lf 62129856929895) (lf 62129856929895)))) (node (node (node (lf 1597575) (lf 16980549861) (lf 108864805060676) (lf 1597575)) (node (lf 122606352326807) (lf 3539321) (lf 122606352326807) (lf 122606352326807)) (node (lf 12416622745) (lf 7822284261949826400280) (lf 12416622745) (lf 12416622745)) (node (lf 16846135515) (lf 114358605185036) (lf 16846135515) (lf 16846135515))) (node (node (lf 1206988891270258698) (lf 17114816735) (lf 8781641074365243818044) (lf 1206988891270258698)) (node (lf 88253503491431971867082756) (lf 1008892087766876188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7084401006900703232156) (lf 9150539909450900865052) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1585320401457348640) (lf 7674539170375017906196) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 117108525703317) (lf 3522841) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416524425) (lf 837764098019508268) (lf 12416524425) (lf 12416524425)) (node (lf 11953940565910645915652) (lf 8265096213702441074752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175128745) (lf 103364428267546) (lf 16175128745) (lf 16175128745))) (node (node (lf 8043618171440365453450) (lf 3342667) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11216124835161333661736) (lf 1080971125838446656) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8781650092566125265038) (lf 8117206980551277395980) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407411994799) (lf 122056528871456) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 2483200005) (lf 8389615723) (lf 1818718) (lf 2483200005)) (node (lf 1318945) (lf 107212852920331) (lf 1318945) (lf 1318945)) (node (lf 138001528610971) (lf 9371657643955939688476) (lf 138001528610971) (lf 138001528610971)) (node (lf 68725718556701) (lf 7674512145478718750734) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 11879440521) (lf 17114734817) (lf 120959567364166) (lf 11879440521)) (node (lf 8412490009117514285188) (lf 878296495940796446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341855) (lf 9298239962830412316700) (lf 8523341855) (lf 8523341855)) (node (lf 15772459235) (lf 96766955749396) (lf 15772459235) (lf 15772459235))) (node (node (lf 5838725143) (lf 3522857) (lf 5838725143) (lf 5838725143)) (node (lf 103915728511117) (lf 1135001673426501676) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035941177349128326) (lf 81372987424776) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449960547) (lf 7305793443383040573466) (lf 7449960547) (lf 7449960547))) (node (node (lf 33537319477261) (lf 3277149) (lf 33537319477261) (lf 33537319477261)) (node (lf 1482805) (lf 1026938375871692886) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 84671790792716) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662171696) (lf 7305703376888051138596) (lf 1657386792662171696) (lf 1657386792662171696)))) (node (node (node (lf 1543577607) (lf 68727732019293) (lf 8781532981377116962864) (lf 1543577607)) (node (lf 106113677910173) (lf 878300893584719896) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860061) (lf 8412490002516081475612) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 114358739402766) (lf 1826911) (lf 1826911))) (node (node (lf 936836692953890952) (lf 1144052859925168320) (lf 8781713142954398154832) (lf 936836692953890952)) (node (lf 15503515811) (lf 1134993976845107230) (lf 15503515811) (lf 15503515811)) (node (lf 35738221944865) (lf 8855446054063609479208) (lf 35738221944865) (lf 35738221944865)) (node (lf 15369789605) (lf 107762072190996) (lf 15369789605) (lf 15369789605))) (node (node (lf 10330320810210796666888) (lf 3473719) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 34637904994319) (lf 1135002772938129454) (lf 34637904994319) (lf 34637904994319)) (node (lf 12175328519692063621130) (lf 8781388844198808289288) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 13429788193594314408036) (lf 90170691190816) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 88521223348365) (lf 3359079) (lf 88521223348365) (lf 88521223348365)) (node (lf 846777897163456660) (lf 1080989267981631588) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 134704470204565) (lf 90169349013516) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177905) (lf 7674737337554715590692) (lf 16175177905) (lf 16175177905))))) (node (node (node (node (lf 286739) (lf 8121131093) (lf 114361021104176) (lf 286739)) (node (lf 52229017165839) (lf 3391859) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543157) (lf 8855139800492854706200) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 7305757406889440149516) (lf 1794139) (lf 1794139))) (node (node (lf 11342651529) (lf 139104664527069) (lf 7305793462074738245692) (lf 11342651529)) (node (lf 15235063971) (lf 774704907143184412) (lf 15235063971) (lf 15235063971)) (node (lf 139100906021037) (lf 8264979100320919928860) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579551) (lf 8117504219226196017166) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 46732801155093) (lf 3244303) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318121824393) (lf 1035935127954047016) (lf 97318121824393) (lf 97318121824393)) (node (lf 7121298999747529801888) (lf 9372026947921477763116) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911075) (lf 8117288053041151606810) (lf 16040911075) (lf 16040911075))) (node (node (lf 32437673615379) (lf 3342661) (lf 32437673615379) (lf 32437673615379)) (node (lf 35737416622125) (lf 1080971125435793466) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989263) (lf 8781541966586139164680) (lf 6375989263) (lf 6375989263)) (node (lf 62129856897071) (lf 8117414157129253093408) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 1335443) (lf 16443547829) (lf 130855037943876) (lf 1335443)) (node (lf 87421577519247) (lf 3391869) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711688377) (lf 9298113859841822457880) (lf 16711688377) (lf 16711688377)) (node (lf 14967070875) (lf 8781587004781436207116) (lf 14967070875) (lf 14967070875))) (node (node (lf 1171471) (lf 17114587327) (lf 8781541999571487998020) (lf 1171471)) (node (lf 88255274414894044227608580) (lf 1035935127148740636) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9298010295745849426076) (lf 8855401011470265925660) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101321437) (lf 6936696429023057936404) (lf 15101321437) (lf 15101321437))) (node (node (lf 117110136348821) (lf 3359007) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941055082509) (lf 954857688331354156) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276495052932) (lf 9298185950421209350228) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16711983273) (lf 1261594) (lf 16711983273) (lf 16711983273))) (node (node (lf 18143888236557) (lf 3342673) (lf 18143888236557) (lf 18143888236557)) (node (lf 11879702697) (lf 1144021520621748288) (lf 11879702697) (lf 11879702697)) (node (lf 1513271053890756686) (lf 81373255860236) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9372026984762366017742) (lf 8781641058972081029152) (lf 9372026984762366017742) (lf 9372026984762366017742)))) (node (node (node (lf 10000343173) (lf 8523833403) (lf 129757136912476) (lf 10000343173)) (node (lf 53328528793625) (lf 107214866432011) (lf 53328528793625) (lf 53328528793625)) (node (lf 137451571470490) (lf 8264898035527627112476) (lf 137451571470490) (lf 137451571470490)) (node (lf 12839492372788973043740) (lf 84671925010446) (lf 12839492372788973043740) (lf 12839492372788973043740))) (node (node (lf 14027202703) (lf 16980582625) (lf 8191345269503022563398) (lf 14027202703)) (node (lf 1368103) (lf 878304192522305566) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 6420241643651337650206) (lf 17114341567) (lf 17114341567)) (node (lf 8634112179769926238370) (lf 1212436) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14429659287) (lf 3211569) (lf 14429659287) (lf 14429659287)) (node (lf 130304812884133) (lf 878300895061114926) (lf 130304812884133) (lf 130304812884133)) (node (lf 4765294601) (lf 7305604282303086018568) (lf 4765294601) (lf 4765294601)) (node (lf 16846266603) (lf 8117459189826991996954) (lf 16846266603) (lf 16846266603))) (node (node (lf 51129237020685) (lf 3211615) (lf 51129237020685) (lf 51129237020685)) (node (lf 11363464596172608667668) (lf 1135024766928781398) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 46734814781461) (lf 6493974566855176880140) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194349) (lf 8191147092427720228900) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 4764852231) (lf 14020088513050675347516) (lf 8191246178216592326704) (lf 4764852231)) (node (lf 12953329823) (lf 954870333587488792) (lf 12953329823) (lf 12953329823)) (node (lf 35738221912093) (lf 9297933718055750565916) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690001951) (lf 130851414065166) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 936845490254872712) (lf 3195139) (lf 129757271130206) (lf 936845490254872712)) (node (lf 8486285992611741450374) (lf 774711504212951080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238779502624) (lf 7084360466799689891884) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16443613413) (lf 8117459186528457113620) (lf 16443613413) (lf 16443613413))) (node (node (lf 10330428900450345582600) (lf 3391803) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 61027123585039) (lf 878307492533633076) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695883) (lf 1114120) (lf 1695883) (lf 1695883)) (node (lf 13429788193594314358828) (lf 8117306070738196004896) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 121508719763613) (lf 3178861) (lf 121508719763613) (lf 121508719763613)) (node (lf 1098981675319459988) (lf 1080990367493259366) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1098995421161226388) (lf 103363488743436) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16174948529) (lf 8707755005684329529380) (lf 16174948529) (lf 16174948529))))) (node (node (node (node (lf 1106053) (lf 8389566517) (lf 129754184122416) (lf 1106053)) (node (lf 52228882882575) (lf 3539315) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362543145) (lf 6641602569237720039448) (lf 4362543145) (lf 4362543145)) (node (lf 6241869851) (lf 7305793435686459179020) (lf 6241869851) (lf 6241869851))) (node (node (lf 122891) (lf 9335178535360133824700) (lf 8781541995173441486908) (lf 122891)) (node (lf 29139809902627) (lf 878300893853155356) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472885) (lf 9297996768450533867548) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161129118) (lf 120955809267726) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 83418980840616371656237074) (lf 3178773) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 97318121808009) (lf 1116999921246863400) (lf 97318121808009) (lf 97318121808009)) (node (lf 680003) (lf 7084387492795500675124) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 7231862351899992031258) (lf 15503777959) (lf 15503777959))) (node (node (lf 85232590957989897477251082) (lf 3424585) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 62126769446959) (lf 1144021520219095098) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730831) (lf 122054918258696) (lf 16040730831) (lf 16040730831)) (node (lf 69826438291503) (lf 8117450185926272122912) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1089541) (lf 206716307144760) (lf 122059079008326) (lf 1089541)) (node (lf 122606218043535) (lf 3539325) (lf 122606218043535) (lf 122606218043535)) (node (lf 9150449853405299277976) (lf 6641539521041959993372) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1810525) (lf 130851279847436) (lf 1810525) (lf 1810525))) (node (node (lf 9961593105863866925062) (lf 1148555359906676926) (lf 129755526299716) (lf 9961593105863866925062)) (node (lf 125906229436579) (lf 1116999920441557020) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592303) (lf 9150593952646429409308) (lf 4362592303) (lf 4362592303)) (node (lf 15101321377) (lf 8781370836397368541204) (lf 15101321377) (lf 15101321377))) (node (node (lf 7822230218758660702340) (lf 3326241) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 59926672416781) (lf 1008900883859898412) (lf 59926672416781) (lf 59926672416781)) (node (lf 6912860231) (lf 76974940848136) (lf 6912860231) (lf 6912860231)) (node (lf 131956832239784) (lf 130852219371546) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 33537051025429) (lf 3359063) (lf 33537051025429) (lf 33537051025429)) (node (lf 11879686313) (lf 1035944475614822484) (lf 11879686313) (lf 11879686313)) (node (lf 5839167571) (lf 81373255860236) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762097385646) (lf 108862657576996) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 11074117765) (lf 16980598971) (lf 130857722298476) (lf 11074117765)) (node (lf 53330676293661) (lf 139651063988235) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026797) (lf 9371702679952213475356) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709890928797) (lf 7305649321597894688782) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 11879587981) (lf 16980385985) (lf 8781713137456840015942) (lf 11879587981)) (node (lf 3154436131) (lf 963877533244899358) (lf 3154436131) (lf 3154436131)) (node (lf 12819226783) (lf 8265096195010743402526) (lf 12819226783) (lf 12819226783)) (node (lf 55531981545509) (lf 7231916391796985692180) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14429708439) (lf 3391797) (lf 14429708439) (lf 14429708439)) (node (lf 1062952877965025444) (lf 878307492130979886) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 180324605132808) (lf 7674566185375712411656) (lf 180324605132808) (lf 180324605132808)) (node (lf 1941613) (lf 8117504225823265783834) (lf 1941613) (lf 1941613))) (node (node (lf 103914654638235) (lf 3375457) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916265447589) (lf 1080987063388209163) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509879364) (lf 7674566187574735667212) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175194321) (lf 7305757420083579682852) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 13355786375) (lf 16980599021) (lf 8191291214212866113584) (lf 13355786375)) (node (lf 106113677893785) (lf 1026927927625547800) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570810925) (lf 7822203199355556839452) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364418591) (lf 7305757407988951777294) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1812127763) (lf 3547567) (lf 8781713150650979549278) (lf 1812127763)) (node (lf 31339370061861) (lf 878300894658461736) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691421857) (lf 9297996777246626889772) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547813) (lf 8707800032884510294036) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520954912905) (lf 3350935) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015240155279) (lf 1026927929504596020) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794187) (lf 7231970428395444469768) (lf 1794187) (lf 1794187)) (node (lf 139104396091565) (lf 108862389141536) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 121508719730829) (lf 3309933) (lf 121508719730829) (lf 121508719730829)) (node (lf 516135) (lf 1117024658312331376) (lf 516135) (lf 516135)) (node (lf 1540282755446358038) (lf 1146892) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1007699) (lf 8707800041680603316260) (lf 1007699) (lf 1007699)))))) (node (node (node (node (node (lf 155653) (lf 2056419) (lf 130852890460196) (lf 155653)) (node (lf 8117414155484147122316) (lf 3309935) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1515687) (lf 1135043458626453624) (lf 1515687) (lf 1515687)) (node (lf 118211661586583) (lf 7231916387398939181068) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 13356032135) (lf 139105067049149) (lf 129754184122416) (lf 13356032135)) (node (lf 123708011454617) (lf 1116999920173121560) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187765) (lf 9371729701549977747484) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424395685918) (lf 7674737325460087685134) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 14161240211) (lf 3195149) (lf 14161240211) (lf 14161240211)) (node (lf 10920688686960707141640) (lf 954855489308098600) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 12953559225) (lf 8855401020266358947884) (lf 12953559225) (lf 12953559225)) (node (lf 9003074083391570215076) (lf 130851816718356) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 720660063086346376) (lf 3506497) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1071961176731410598) (lf 1144021519816441908) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376005711) (lf 107761266884616) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598572) (lf 129753110380576) (lf 1135037413930598572) (lf 1135037413930598572)))) (node (node (node (lf 1138823) (lf 16712114405) (lf 120958896275516) (lf 1138823)) (node (lf 105014166282395) (lf 3449251) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639513) (lf 9150359763266782461976) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357961242) (lf 8191246158425383026700) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1155085) (lf 1720444884026638398) (lf 130854501072956) (lf 1155085)) (node (lf 55528894308389) (lf 954848892238331932) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 8265096193911231774748) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690051105) (lf 5903651739295679725588) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 117108525670547) (lf 3424537) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716705222793) (lf 783720902490964012) (lf 101716705222793) (lf 101716705222793)) (node (lf 1859779) (lf 9298023806540972556346) (lf 1859779) (lf 1859779)) (node (lf 16711999717) (lf 8707601877799440515098) (lf 16711999717) (lf 16711999717))) (node (node (lf 6862900449933387776138) (lf 3244363) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11215908654132681343016) (lf 1026927930309902400) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040845519) (lf 7305550241306580729868) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332567638062) (lf 8117504229121800667168) (lf 110621361578709332567638062) (lf 110621361578709332567638062)))) (node (node (node (lf 1409392645) (lf 2039993) (lf 129756331606096) (lf 1409392645)) (node (lf 8191210140627843104910) (lf 3473791) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105016045559963) (lf 8855148809891132719132) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725987057749) (lf 6051198666989325418510) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 11879440525) (lf 17114800369) (lf 8191291226307494019142) (lf 11879440525)) (node (lf 125906229436549) (lf 756691608145297438) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341883) (lf 9298185919634883772444) (lf 8523341883) (lf 8523341883)) (node (lf 1013431976714698912) (lf 90169885884436) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 5838675991) (lf 3408169) (lf 5838675991) (lf 5838675991)) (node (lf 103915728511141) (lf 1080958476085649452) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768159698950) (lf 8707502788712033533960) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 7305757414586021543962) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143888187405) (lf 3490139) (lf 18143888187405) (lf 18143888187405)) (node (lf 16174686377) (lf 1135023667417153620) (lf 16174686377) (lf 16174686377)) (node (lf 14698586323) (lf 6493947545257412608012) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 129753378816036) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 7231862348606289805445) (lf 16846119099) (lf 8117450194722365145136) (lf 7231862348606289805445)) (node (lf 10625756967207516225560) (lf 774702708119928856) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570860085) (lf 7822194192156302082076) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520860) (lf 96766553096206) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 14027202697) (lf 1144052860462170336) (lf 8707854109065387671632) (lf 14027202697)) (node (lf 11342766215) (lf 1080950781316562974) (lf 11342766215) (lf 11342766215)) (node (lf 35738356260913) (lf 9371810772940340330536) (lf 35738356260913) (lf 35738356260913)) (node (lf 13134604257418382426148) (lf 8117414150532183326740) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 18143619768329) (lf 3359031) (lf 18143619768329) (lf 18143619768329)) (node (lf 1433647) (lf 1080959577409585198) (lf 1433647) (lf 1433647)) (node (lf 647179) (lf 90169080578056) (lf 647179) (lf 647179)) (node (lf 62129722662957) (lf 130852219371546) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 103914386186381) (lf 3539297) (lf 103914386186381) (lf 103914386186381)) (node (lf 134702859460773) (lf 1135030264486920288) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206597) (lf 6936714439023520940044) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175177937) (lf 7305793448880598712356) (lf 16175177937) (lf 16175177937))))) (node (node (node (node (lf 155655) (lf 2007157) (lf 103365904662576) (lf 155655)) (node (lf 52229017165851) (lf 3482023) (lf 52229017165851) (lf 52229017165851)) (node (lf 1368215) (lf 6641530511643681980440) (lf 1368215) (lf 1368215)) (node (lf 118211594469526) (lf 8117360102938608271372) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 10268778631) (lf 16980484317) (lf 8707863098672456384560) (lf 10268778631)) (node (lf 2617548835) (lf 878288799225069596) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665309) (lf 8855247889082935050268) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612375) (lf 8707754993589701623822) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 46732801122323) (lf 3326221) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318121824421) (lf 1008913530189774888) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953526449) (lf 8855464070661142249516) (lf 12953526449) (lf 12953526449)) (node (lf 1612349146651181094) (lf 7231844337501482516506) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 828750302635262088) (lf 3195205) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1071961176664227982) (lf 1008913531397734458) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449731143) (lf 8117459179931387346952) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574827) (lf 8117360113933724549152) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 1204363) (lf 16980549845) (lf 114362363281476) (lf 1204363)) (node (lf 105014166282383) (lf 3187075) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622837) (lf 8855301930079440338968) (lf 16711622837) (lf 16711622837)) (node (lf 14832853147) (lf 8117504218126684389388) (lf 14832853147) (lf 14832853147))) (node (node (lf 9887652997285959254020) (lf 17114816703) (lf 108864805060676) (lf 9887652997285959254020)) (node (lf 88255274414894044227608610) (lf 1008913529384468508) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808194401697964) (lf 9298113862040845713436) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1585320401457250336) (lf 84672327663636) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 99516071190661) (lf 3162395) (lf 99516071190661) (lf 99516071190661)) (node (lf 6789194545579406164104) (lf 878304193461829676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125358554259650) (lf 8412724220483030745172) (lf 125358554259650) (lf 125358554259650)) (node (lf 16711999657) (lf 107762474844186) (lf 16711999657) (lf 16711999657))) (node (node (lf 8043618172539877081226) (lf 3178833) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11879702701) (lf 1116999922857476160) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 8707502790911056789516) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 129753110380576) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 4630683653) (lf 8389615707) (lf 1933420) (lf 4630683653)) (node (lf 35736342749213) (lf 107213926793227) (lf 35736342749213) (lf 35736342749213)) (node (lf 104466222637210) (lf 6346436651858344083484) (lf 104466222637210) (lf 104466222637210)) (node (lf 12839492374438441861204) (lf 84671925010446) (lf 12839492374438441861204) (lf 12839492374438441861204))) (node (node (lf 14026924169) (lf 17114734785) (lf 122059079008326) (lf 14026924169)) (node (lf 8412526037914533249156) (lf 783713205909569566) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575611) (lf 9372026939125384740892) (lf 12953575611) (lf 12953575611)) (node (lf 15369789603) (lf 103364025614356) (lf 15369789603) (lf 15369789603))) (node (node (lf 10268893331) (lf 3359023) (lf 10268893331) (lf 10268893331)) (node (lf 130304812916909) (lf 1135014320024813612) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035945575395639430) (lf 5903651732698609958920) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255299691) (lf 107762474844186) (lf 8255299691) (lf 8255299691))) (node (node (lf 51129505521677) (lf 3293533) (lf 51129505521677) (lf 51129505521677)) (node (lf 64325255864341) (lf 1035945575126450262) (lf 64325255864341) (lf 64325255864341)) (node (lf 8043744303020015894674) (lf 8117261023746805940236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1657386792661942320) (lf 7674638258362913259556) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 2617319431) (lf 68727329366109) (lf 7674737344151785357360) (lf 2617319431)) (node (lf 10805829785) (lf 878304192119652376) (lf 10805829785) (lf 10805829785)) (node (lf 35738221977645) (lf 8486276978811053899804) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701915) (lf 1163278) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 936845489046913160) (lf 1144050660901912768) (lf 122060555403356) (lf 936845489046913160)) (node (lf 11745419399) (lf 1135014319085289502) (lf 11745419399) (lf 11745419399)) (node (lf 96716463925156082222497824) (lf 9298167911833444024360) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 130307497681093) (lf 8117450179329202356244) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10330428900450345598996) (lf 3506487) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 61027123601455) (lf 1135014320159031342) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695939) (lf 103363220307976) (lf 1695939) (lf 1695939)) (node (lf 13429734148749317144620) (lf 6493992592248802672672) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 103914654638229) (lf 3408231) (lf 103914654638229) (lf 103914654638229)) (node (lf 1098981675520925860) (lf 1117018065000661092) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364932) (lf 8117306059743079727116) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057660081) (lf 108862657576996) (lf 132507057660081) (lf 132507057660081))))) (node (node (node (node (lf 548883) (lf 8121131061) (lf 1441840) (lf 548883)) (node (lf 17044242358287) (lf 3424627) (lf 17044242358287) (lf 17044242358287)) (node (lf 3825639465) (lf 7822131139562495524888) (lf 3825639465) (lf 3825639465)) (node (lf 6376104027) (lf 103363488743436) (lf 6376104027) (lf 6376104027))) (node (node (lf 756688309476966532) (lf 139104664527037) (lf 107764756545596) (lf 756688309476966532)) (node (lf 15235080355) (lf 878296495806578716) (lf 15235080355) (lf 15235080355)) (node (lf 139100906021021) (lf 8412553052910864777244) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194702) (lf 8191291195521168441358) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 46732801187861) (lf 3260687) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879653543) (lf 1080956278874701864) (lf 11879653543) (lf 11879653543)) (node (lf 1597507) (lf 8265096203806836424750) (lf 1597507) (lf 1597507)) (node (lf 15504007367) (lf 8707583863400931000346) (lf 15504007367) (lf 15504007367))) (node (node (lf 50031738740763) (lf 3162439) (lf 50031738740763) (lf 50031738740763)) (node (lf 62125695688749) (lf 1116999922454822970) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449731087) (lf 114358336749576) (lf 7449731087) (lf 7449731087)) (node (lf 69826572574767) (lf 8191201133424225517600) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 1597587) (lf 16443416757) (lf 114362497499206) (lf 1597587)) (node (lf 105014032031887) (lf 3416479) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416524441) (lf 6198817663272125448220) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 120955675049996) (lf 14698569883) (lf 14698569883))) (node (node (lf 25840603750407) (lf 140204578824415) (lf 114362363281476) (lf 25840603750407)) (node (lf 99517145063587) (lf 1080949681804935196) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808193998979228) (lf 9371909845535072895004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025212065) (lf 7231844334202947633172) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 6641530511650192507012) (lf 3178785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 59926672416805) (lf 954870334929666092) (lf 59926672416805) (lf 59926672416805)) (node (lf 1026937276495052932) (lf 9298185957018279116896) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712081577) (lf 120956614574106) (lf 16712081577) (lf 16712081577))) (node (node (lf 33537319477275) (lf 3342675) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953460911) (lf 963886881576763476) (lf 12953460911) (lf 12953460911)) (node (lf 16175079633) (lf 6493920523659648335884) (lf 16175079633) (lf 16175079633)) (node (lf 9372026984762366017710) (lf 96768029491236) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 11074084997) (lf 17114833147) (lf 130856648556636) (lf 11074084997)) (node (lf 53330676293663) (lf 107215269134347) (lf 53330676293663) (lf 53330676293663)) (node (lf 137451705688218) (lf 8412471988117571960860) (lf 137451705688218) (lf 137451705688218)) (node (lf 12839492374438441811996) (lf 6936696425724523053070) (lf 12839492374438441811996) (lf 12839492374438441811996))) (node (node (lf 10805682313) (lf 16980582593) (lf 8707854103567829532742) (lf 10805682313)) (node (lf 2751782947) (lf 864777999202385950) (lf 2751782947) (lf 2751782947)) (node (lf 12819325103) (lf 7895981169550786134046) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 120956211920916) (lf 1876069) (lf 1876069))) (node (node (lf 10671546515) (lf 3309873) (lf 10671546515) (lf 10671546515)) (node (lf 130303739076749) (lf 837765197531136046) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436399625) (lf 84671522357256) (lf 5436399625) (lf 5436399625)) (node (lf 16040943843) (lf 8707755000186771390490) (lf 16040943843) (lf 16040943843))) (node (node (lf 51131384569877) (lf 3277151) (lf 51131384569877) (lf 51131384569877)) (node (lf 11363716799950966136868) (lf 1144031966183538774) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 51132995510293) (lf 6936696424625011425292) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107217) (lf 8707655926492527198244) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 9597689991) (lf 14020088513050675216444) (lf 8781541988576371720240) (lf 9597689991)) (node (lf 15100813471) (lf 963877532842246168) (lf 15100813471) (lf 15100813471)) (node (lf 68723839311917) (lf 9371720694350722990108) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701855) (lf 7231916388498450808846) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1204243) (lf 3227907) (lf 130856782774366) (lf 1204243)) (node (lf 1384489) (lf 878296496611885096) (lf 1384489) (lf 1384489)) (node (lf 11806208975238511067168) (lf 8855247897879028072492) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15906676933) (lf 8707754996888236507156) (lf 15906676933) (lf 15906676933))) (node (node (lf 88520954929301) (lf 3440955) (lf 88520954929301) (lf 88520954929301)) (node (lf 11142328850567662002214) (lf 954870335466537012) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1794243) (lf 120955406614536) (lf 1794243) (lf 1794243)) (node (lf 130307900350637) (lf 96767761055776) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 103914386137229) (lf 3195245) (lf 103914386137229) (lf 103914386137229)) (node (lf 516153) (lf 1117019164512288870) (lf 516153) (lf 516153)) (node (lf 9003002017000365523092) (lf 107761535320076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16174948529) (lf 8781541981979301953572) (lf 16174948529) (lf 16174948529))))) (node (node (node (node (lf 1138821) (lf 7852564565) (lf 130853695766576) (lf 1138821)) (node (lf 86440483642843358226989070) (lf 3252619) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362543129) (lf 7084324427007554584600) (lf 4362543129) (lf 4362543129)) (node (lf 6376087635) (lf 107761535320076) (lf 6376087635) (lf 6376087635))) (node (node (lf 221195) (lf 2089087) (lf 114361826410556) (lf 221195)) (node (lf 55528088969251) (lf 837755301926486044) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557073053) (lf 9371783744745506291740) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918370892693662) (lf 122055320911886) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 83418980840616371454885892) (lf 3195157) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879653541) (lf 1134999474403246120) (lf 11879653541) (lf 11879653541)) (node (lf 811075) (lf 9297996781644673400884) (lf 811075) (lf 811075)) (node (lf 131407143526599) (lf 7305649328194964455450) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 85232590957988797898440714) (lf 3457353) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35737416605737) (lf 954870336271843392) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448463) (lf 129751499767816) (lf 14027448463) (lf 14027448463)) (node (lf 61029808201775) (lf 7674737335355692335136) (lf 61029808201775) (lf 61029808201775)))) (node (node (node (lf 872488965) (lf 206716307144760) (lf 129755660517446) (lf 872488965)) (node (lf 122608365592719) (lf 3359103) (lf 122608365592719) (lf 122608365592719)) (node (lf 1531963) (lf 6862900449926877265948) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 8191345237617185357836) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 9961593105864873598986) (lf 17114833145) (lf 130855037943876) (lf 9961593105864873598986)) (node (lf 99517413531813) (lf 1134992877333479452) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592287) (lf 9298167905236374257692) (lf 4362592287) (lf 4362592287)) (node (lf 15101305041) (lf 90169885884436) (lf 15101305041) (lf 15101305041))) (node (node (lf 7822230220957683957892) (lf 3195173) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538124849165) (lf 1008913530458210348) (lf 33538124849165) (lf 33538124849165)) (node (lf 6912925767) (lf 8117197971152999383048) (lf 6912925767) (lf 6912925767)) (node (lf 136354878750888) (lf 7231916395095520575514) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 51129237069845) (lf 3408215) (lf 51129237069845) (lf 51129237069845)) (node (lf 132503030833321) (lf 1080980466318344259) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107603027) (lf 8117234002149041668108) (lf 6107603027) (lf 6107603027)) (node (lf 9372022478413690945710) (lf 114360215797796) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 13221601413) (lf 17114816747) (lf 103365904662576) (lf 13221601413)) (node (lf 53330676293657) (lf 702645114081869848) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026781) (lf 6420241642551826022428) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 7674584203072756809742) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 14027071629) (lf 16712081633) (lf 120960238452816) (lf 14027071629)) (node (lf 6912598055) (lf 1008893187278503966) (lf 6912598055) (lf 6912598055)) (node (lf 17114325167) (lf 9298113863140357341214) (lf 17114325167) (lf 17114325167)) (node (lf 64328745918533) (lf 7305703368091958116372) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 14429642887) (lf 3424565) (lf 14429642887) (lf 14429642887)) (node (lf 1062946280693858444) (lf 954870335063883822) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 180325276237832) (lf 87970057289736) (lf 180325276237832) (lf 180325276237832)) (node (lf 68727060930667) (lf 8781587012478017601562) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 121506840682651) (lf 3408225) (lf 121506840682651) (lf 121506840682651)) (node (lf 103916265447573) (lf 1080987065200279648) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879316) (lf 87970325725196) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16175194289) (lf 103365099356196) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 10134610055) (lf 16980599005) (lf 8707800048277673082928) (lf 10134610055)) (node (lf 12953329821) (lf 1035935126880305176) (lf 12953329821) (lf 12953329821)) (node (lf 68723570810909) (lf 8264925057125391384604) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664186958) (lf 103363622961166) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 26940786647049) (lf 837761898996252712) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575613) (lf 8855301941074556616748) (lf 12953575613) (lf 12953575613)) (node (lf 15369543845) (lf 8781587009179482718228) (lf 15369543845) (lf 15369543845))) (node (node (lf 101715631349909) (lf 3375425) (lf 101715631349909) (lf 101715631349909)) (node (lf 131404458762415) (lf 1035935128759353396) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925259) (lf 7305757404690416893960) (lf 1925259) (lf 1925259)) (node (lf 139104127590573) (lf 114359947362336) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6936696433977169445004) (lf 3342701) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516119) (lf 1117024662070427760) (lf 516119) (lf 516119)) (node (lf 1540278906820018198) (lf 120955675049996) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1666398940121808978) (lf 8781587017975575740452) (lf 1666398940121808978) (lf 1666398940121808978)))))) (node (node (node (node (node (lf 286725) (lf 2056403) (lf 8707854084876131860516) (lf 286725)) (node (lf 8117414157133615890572) (lf 3342703) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515671) (lf 1144050657881211000) (lf 1515671) (lf 1515671)) (node (lf 122609976533143) (lf 7305703363693911605260) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1122313) (lf 16980549869) (lf 130853695766576) (lf 1122313)) (node (lf 15101075617) (lf 1134990678310223896) (lf 15101075617) (lf 15101075617)) (node (lf 106115557187757) (lf 6862999529118679597084) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862871) (lf 108861181181966) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 945840594210685075) (lf 3244301) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 10920724715757726105608) (lf 954870334661230632) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115557105825) (lf 9371909854331165917228) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 8707854076080038838292) (lf 1892455) (lf 1892455))) (node (node (lf 828750302635278484) (lf 3522881) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1071953480082833550) (lf 878307492936286266) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449747535) (lf 8117450172732132589576) (lf 7449747535) (lf 7449747535)) (node (lf 1135039063399366828) (lf 130852622024736) (lf 1135039063399366828) (lf 1135039063399366828)))) (node (node (node (lf 1204359) (lf 16712114389) (lf 129754989428796) (lf 1204359)) (node (lf 122606352326811) (lf 3473785) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526453) (lf 9371720692151699734552) (lf 12953526453) (lf 12953526453)) (node (lf 14967087323) (lf 8707754992490189996044) (lf 14967087323) (lf 14967087323))) (node (node (lf 1206980094170578948) (lf 14093884496544365527102) (lf 8191345264005464424508) (lf 1206980094170578948)) (node (lf 55528088969221) (lf 954870333855924252) (lf 55528088969221) (lf 55528088969221)) (node (lf 139100905971869) (lf 8412670146501176623132) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332689952801) (lf 6936669407425293664276) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 117110136283283) (lf 3473689) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416589993) (lf 878297596391964716) (lf 12416589993) (lf 12416589993)) (node (lf 1613893) (lf 8265096210403906191418) (lf 1613893) (lf 1613893)) (node (lf 15504023721) (lf 8781388854094412939290) (lf 15504023721) (lf 15504023721))) (node (node (lf 8043492070650799079562) (lf 3260747) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11216124826914795126824) (lf 1035935129564659776) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14966972559) (lf 7674485122781442850828) (lf 14966972559) (lf 14966972559)) (node (lf 132507192058031) (lf 8781587015776552484896) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 2483134469) (lf 2056315) (lf 130855843250256) (lf 2483134469)) (node (lf 8191210140627843072142) (lf 3506559) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 138001528627387) (lf 9150296715071022415900) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332555767837) (lf 81373390077966) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 14026924173) (lf 17114800353) (lf 8707800060372300988486) (lf 14026924173)) (node (lf 6641602578041397330052) (lf 878294296917508126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228243487) (lf 9371972895929856196636) (lf 4228243487) (lf 4228243487)) (node (lf 6913040483) (lf 8707601874500905631764) (lf 6913040483) (lf 6913040483))) (node (node (lf 2080563219) (lf 3424553) (lf 2080563219) (lf 2080563219)) (node (lf 97318390243469) (lf 1080971124496269356) (lf 97318390243469) (lf 97318390243469)) (node (lf 1035945575865442498) (lf 6051198663690790535176) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7315742819) (lf 103364428267546) (lf 7315742819) (lf 7315742819))) (node (node (lf 33537319477269) (lf 3178845) (lf 33537319477269) (lf 33537319477269)) (node (lf 16174817457) (lf 1144030866671910996) (lf 16174817457) (lf 16174817457)) (node (lf 14295916691) (lf 6936669403027247153164) (lf 14295916691) (lf 14295916691)) (node (lf 62129722499121) (lf 130852890460196) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1105927) (lf 9372081034554964132026) (lf 8191237171017337569328) (lf 1105927)) (node (lf 10625756967207516209176) (lf 878296495538143256) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 33539064438813) (lf 7895981168451274506268) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763703452) (lf 103363622961166) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 14027202721) (lf 1144052860462170304) (lf 8781641085360360095824) (lf 14027202721)) (node (lf 15503532199) (lf 1080971123556745246) (lf 15503532199) (lf 15503532199)) (node (lf 35738222010417) (lf 8265096200508301541416) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676963) (lf 8707709960891962720276) (lf 15906676963) (lf 15906676963))) (node (node (lf 18143619751945) (lf 3408183) (lf 18143619751945) (lf 18143619751945)) (node (lf 26941189316623) (lf 1080971124630487086) (lf 26941189316623) (lf 26941189316623)) (node (lf 745539) (lf 8117306057544056471560) (lf 745539) (lf 745539)) (node (lf 68727060930605) (lf 8707854079378573721626) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 121506572230797) (lf 3391845) (lf 121506572230797) (lf 121506572230797)) (node (lf 134702859460757) (lf 1144037463741677664) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 7231862344203410636812) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175177905) (lf 107763145932836) (lf 16175177905) (lf 16175177905))))) (node (node (node (node (lf 286727) (lf 8389599349) (lf 107763951239216) (lf 286727)) (node (lf 18144022421519) (lf 3539313) (lf 18144022421519) (lf 18144022421519)) (node (lf 104465954029718) (lf 7822122132363240767512) (lf 104465954029718) (lf 104465954029718)) (node (lf 122060220711062) (lf 8191147079233580695564) (lf 122060220711062) (lf 122060220711062))) (node (node (lf 92919001325703) (lf 16980484285) (lf 8781650074967428808752) (lf 92919001325703)) (node (lf 6644080675) (lf 756690508633669660) (lf 6644080675) (lf 6644080675)) (node (lf 139100906021045) (lf 7084387479601361141788) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245099679) (lf 8781541969884674048014) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 29139004497941) (lf 3162383) (lf 29139004497941) (lf 29139004497941)) (node (lf 92919941079177) (lf 1026913083346157608) (lf 92919941079177) (lf 92919941079177)) (node (lf 12953526433) (lf 9150666019036560490540) (lf 12953526433) (lf 12953526433)) (node (lf 1612345298024710182) (lf 7674566195271317061658) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 1269787) (lf 3227973) (lf 1269787) (lf 1269787)) (node (lf 1450033) (lf 1026927929907249210) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 8191246156226359771144) (lf 5302181903) (lf 5302181903)) (node (lf 62129856929839) (lf 8191147090228696973344) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 1335435) (lf 16980549813) (lf 1605700) (lf 1335435)) (node (lf 122606352326799) (lf 3219847) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526441) (lf 8265096191712208519192) (lf 12953526441) (lf 12953526441)) (node (lf 14967070931) (lf 8191291194421656813580) (lf 14967070931) (lf 14967070931))) (node (node (lf 11611119757) (lf 17114718431) (lf 8117459212916736180292) (lf 11611119757)) (node (lf 88255274378863047984037892) (lf 1026906486276390940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401697948) (lf 9371900838335818137628) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1585320401323032608) (lf 8117261028144852451348) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 117108257235077) (lf 3195163) (lf 117108257235077) (lf 117108257235077)) (node (lf 1417261) (lf 864785695783780396) (lf 1417261) (lf 1417261)) (node (lf 116561454579844) (lf 8855446078252865290324) (lf 116561454579844) (lf 116561454579844)) (node (lf 16712081637) (lf 108861986488346) (lf 16712081637) (lf 16712081637))) (node (node (lf 1286173) (lf 3211601) (lf 1286173) (lf 1286173)) (node (lf 132503030849709) (lf 1135012668542779456) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510223439) (lf 5682263784414951669772) (lf 6510223439) (lf 6510223439)) (node (lf 140203773452463) (lf 130852622024736) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 4630814725) (lf 8389615675) (lf 1949806) (lf 4630814725)) (node (lf 53328528793629) (lf 94567328669740) (lf 53328528793629) (lf 53328528793629)) (node (lf 137451705696443) (lf 6862945485923151052828) (lf 137451705696443) (lf 137451705696443)) (node (lf 12839366271999406669852) (lf 7305604285601620901902) (lf 12839366271999406669852) (lf 12839366271999406669852))) (node (node (lf 11879587983) (lf 17114603713) (lf 129755660517446) (lf 11879587983)) (node (lf 8412526040113556504708) (lf 878300893987373086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 9372062967922403770396) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 107762072190996) (lf 15772475619) (lf 15772475619))) (node (node (lf 10671562903) (lf 3457327) (lf 10671562903) (lf 10671562903)) (node (lf 130304007577741) (lf 1144008872681259052) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466157489704943750) (lf 6051225685288554807304) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 8117450182627737239578) (lf 16040960235) (lf 16040960235))) (node (node (lf 51131384602653) (lf 3342685) (lf 51131384602653) (lf 51131384602653)) (node (lf 33538661720085) (lf 1080981571400237142) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 8707556834106585333772) (lf 1744981) (lf 1744981)) (node (lf 1657386792527724592) (lf 96768029491236) (lf 1657386792527724592) (lf 1657386792527724592)))) (node (node (node (lf 1543626759) (lf 68726792364093) (lf 108863462883376) (lf 1543626759)) (node (lf 106113677910169) (lf 864774700667502616) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977629) (lf 8855211860285916020764) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690034719) (lf 120955809267726) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 936845490254889100) (lf 1135043461647171776) (lf 129757136912476) (lf 936845490254889100)) (node (lf 15503581351) (lf 1144001176099864606) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238779568176) (lf 7084333445201925619756) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 130307497681061) (lf 7674737328758622568468) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10330428896601853558792) (lf 3522871) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 61026184060943) (lf 1144021519413788718) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794255) (lf 107761266884616) (lf 1794255) (lf 1794255)) (node (lf 13429788193594314407980) (lf 7231862355198526914592) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 121506840682645) (lf 3424615) (lf 121506840682645) (lf 121506840682645)) (node (lf 1098981675520925844) (lf 1135032463510175844) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 990909030104334484) (lf 8707601870102859120652) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1974481) (lf 8117459195324550135844) (lf 1974481) (lf 1974481))))) (node (node (node (node (lf 548899) (lf 8389566565) (lf 120958090969136) (lf 548899)) (node (lf 34636696870927) (lf 3473779) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825639449) (lf 8855148807692109463576) (lf 3825639449) (lf 3825639449)) (node (lf 6241869907) (lf 8117414146134136815628) (lf 6241869907) (lf 6241869907))) (node (node (lf 1138699) (lf 139104664395965) (lf 108864268189756) (lf 1138699)) (node (lf 124255955353763) (lf 783712106397941788) (lf 124255955353763) (lf 124255955353763)) (node (lf 106115557138605) (lf 8855274910680699322396) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265145767599913156766) (lf 8707800029585975410702) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 83417800140907063963435012) (lf 3293455) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11342766217) (lf 1080971124227833896) (lf 11342766217) (lf 11342766217)) (node (lf 565315) (lf 9298113871936450363438) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 90170288537626) (lf 16040911047) (lf 16040911047))) (node (node (lf 85231410240267290920763402) (lf 3375433) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35737416622121) (lf 1135009370007896122) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448519) (lf 8707800026287440527368) (lf 14027448519) (lf 14027448519)) (node (lf 61030076833839) (lf 8781496943784004911136) (lf 61030076833839) (lf 61030076833839)))) (node (node (node (lf 1597603) (lf 9298276040562678857908) (lf 1622086) (lf 1597603)) (node (lf 122606218076303) (lf 3441021) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622825) (lf 6346391615862070296604) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 122055186694156) (lf 16846119067) (lf 16846119067))) (node (node (lf 9961448981879698046982) (lf 140204578693311) (lf 120959433146436) (lf 9961448981879698046982)) (node (lf 99517413499043) (lf 1080949679992627228) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564735) (lf 8412724189696705167388) (lf 1564735) (lf 1564735)) (node (lf 15101321425) (lf 87970862596116) (lf 15101321425) (lf 15101321425))) (node (node (lf 7822122132367603810436) (lf 3211553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538393350157) (lf 963864887586111532) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630279) (lf 9298240000213807661152) (lf 1630279) (lf 1630279)) (node (lf 136355549855972) (lf 122056126218266) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 51129505521691) (lf 3391829) (lf 51129505521691) (lf 51129505521691)) (node (lf 16174686383) (lf 1008922877850550356) (lf 16174686383) (lf 16174686383)) (node (lf 131956429430990) (lf 6936642381429482881036) (lf 131956429430990) (lf 131956429430990)) (node (lf 8855513644349823500462) (lf 103365099356196) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 13221568645) (lf 16980599019) (lf 129757271130206) (lf 13221568645)) (node (lf 35736342732825) (lf 117660831105035) (lf 35736342732825) (lf 35736342732825)) (node (lf 1548349) (lf 9150341751067296202780) (lf 1548349) (lf 1548349)) (node (lf 123709890978005) (lf 87970459942926) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 11879424137) (lf 16980517089) (lf 8781641079862801956934) (lf 11879424137)) (node (lf 3154452519) (lf 878307491057238046) (lf 3154452519) (lf 3154452519)) (node (lf 12819325087) (lf 8855211861385427648542) (lf 12819325087) (lf 12819325087)) (node (lf 59930162520133) (lf 122055723565076) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 14429642899) (lf 3326257) (lf 14429642899) (lf 14429642899)) (node (lf 130304812884109) (lf 878304193596047406) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436383241) (lf 8117261021547782684680) (lf 5436383241) (lf 5436383241)) (node (lf 16846282987) (lf 8781541976481743814682) (lf 16846282987) (lf 16846282987))) (node (node (lf 51131384569869) (lf 3318163) (lf 51131384569869) (lf 51131384569869)) (node (lf 11363716799950966136852) (lf 1026943873429831776) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327672045589) (lf 7231844329804901122060) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192107185) (lf 8781442902787499622436) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 10134560903) (lf 14020088513050138345532) (lf 114361021104176) (lf 10134560903)) (node (lf 123708011454623) (lf 1008889888743620632) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311901) (lf 6862972507520915324956) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364451415) (lf 96766553096206) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1812111379) (lf 3326211) (lf 130857722298476) (lf 1812111379)) (node (lf 26940786663461) (lf 783718703467708456) (lf 26940786663461) (lf 26940786663461)) (node (lf 11806208974138999439392) (lf 9297969755648862617644) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 15906676901) (lf 8781541973183208931348) (lf 15906676901) (lf 15906676901))) (node (node (lf 84122774184073) (lf 3522875) (lf 84122774184073) (lf 84122774184073)) (node (lf 91277957943850287122137102) (lf 963877534721294388) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315)) (node (lf 139104396091621) (lf 103364830920736) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 121506572181645) (lf 3244397) (lf 121506572181645) (lf 121506572181645)) (node (lf 466983) (lf 1135033563021803622) (lf 466983) (lf 466983)) (node (lf 1098999269653250196) (lf 108861046964236) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1007733) (lf 114360215797796) (lf 1007733) (lf 1007733))))) (node (node (node (node (lf 1204357) (lf 7852564533) (lf 107764756545596) (lf 1204357)) (node (lf 86441664369572614550798350) (lf 3375481) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8120705081) (lf 7822194189957278826520) (lf 8120705081) (lf 8120705081)) (node (lf 8255168603) (lf 7674737324360576057356) (lf 8255168603) (lf 8255168603))) (node (node (lf 1155211) (lf 69827243663455) (lf 120958896275516) (lf 1155211)) (node (lf 55528894275619) (lf 878304192388087836) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472877) (lf 7822284264148849655836) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371950412022486253726) (lf 129751902421006) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 83418980840616371656237060) (lf 3227925) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101716168319113) (lf 1135014319756378152) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 8412580087702768582708) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 7674584209669826576410) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 102815008792731) (lf 3490121) (lf 102815008792731) (lf 102815008792731)) (node (lf 62125695672361) (lf 963877535526600768) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966972615) (lf 130851011411976) (lf 14966972615) (lf 14966972615)) (node (lf 69826438094895) (lf 108862389141536) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 1409359877) (lf 206716307144760) (lf 1704016) (lf 1409359877)) (node (lf 7010483411371519295630) (lf 3383707) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638710399003) (lf 7822131141761518780444) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057755) (lf 8781641047976964751372) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 11745353871) (lf 17114833137) (lf 8781650085962545086532) (lf 11745353871)) (node (lf 125905692598437) (lf 1135014318951071772) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358271) (lf 9371954881531346681884) (lf 8523358271) (lf 8523358271)) (node (lf 123709890896033) (lf 7231862348601457147924) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7822230220957885309060) (lf 3227941) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 59927477723173) (lf 1026927928967725100) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839052807) (lf 8190984947447971807240) (lf 5839052807) (lf 5839052807)) (node (lf 136355549855912) (lf 96767358402586) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 33537051025421) (lf 3424599) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953460909) (lf 1080980471888609364) (lf 12953460909) (lf 12953460909)) (node (lf 6107586579) (lf 8707529812508821061644) (lf 6107586579) (lf 6107586579)) (node (lf 1974385) (lf 1343524) (lf 1974385) (lf 1974385)))) (node (node (node (lf 11074183301) (lf 17114816731) (lf 8707709976285125509168) (lf 11074183301)) (node (lf 10625612834976808796184) (lf 878287699444989976) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723839311931) (lf 6641602571436743295004) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 90169483231246) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 14027202701) (lf 16712081601) (lf 122059750096976) (lf 14027202701)) (node (lf 6912532487) (lf 1008913529518686238) (lf 6912532487) (lf 6912532487)) (node (lf 17114325151) (lf 7084360464600666636328) (lf 17114325151) (lf 17114325151)) (node (lf 64328745918501) (lf 96766955749396) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 7895918115861830975622) (lf 3473717) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1062952877965025420) (lf 1008913530592428078) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 180325276221448) (lf 8117288043145546956808) (lf 180325276221448) (lf 180325276221448)) (node (lf 68726792478821) (lf 120956614574106) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 86322065875085) (lf 3440993) (lf 86322065875085) (lf 86322065875085)) (node (lf 134702859493557) (lf 1080987068958376032) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330785989) (lf 8117288045344570212364) (lf 121510330785989) (lf 121510330785989)) (node (lf 16175194321) (lf 8117414159328276348964) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 11208351879) (lf 16980598973) (lf 8781587024572645507120) (lf 11208351879)) (node (lf 15100813469) (lf 1080947482781679640) (lf 15100813469) (lf 15100813469)) (node (lf 68723570745373) (lf 8412499009715336232988) (lf 68723570745373) (lf 68723570745373)) (node (lf 105784551419033653416149022) (lf 7305793436785970806798) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 10403094675) (lf 3178761) (lf 10403094675) (lf 10403094675)) (node (lf 31338833158153) (lf 878304193193394216) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575601) (lf 9298023798844391161900) (lf 12953575601) (lf 12953575601)) (node (lf 134706081079493) (lf 120956211920916) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 101715094446217) (lf 3408193) (lf 101715094446217) (lf 101715094446217)) (node (lf 131403519221903) (lf 1080971125033140276) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053962173398139018) (lf 103363220307976) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1135039063399416036) (lf 1310752) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 8117288054694580748428) (lf 3162479) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 319511) (lf 1135039055815114819) (lf 319511) (lf 319511)) (node (lf 1540282755446259734) (lf 122055186694156) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 2056437) (lf 120957285662756) (lf 2056437) (lf 2056437)))))))
set_option maxRecDepth 524288 in
private def p35579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x499e1718384a4cb1fbc2db51ed8c4e47b249dc97b1275498e2bf92618eae1d544055237814248da92fc4eb04c54976287840f108a23ba862d25b21921644862525b8b0e161486c525981ee045a92bc0350afd488635d9220917322e434d52558fbe494e45787b8a4a30d7c637524f9046226a926c4d72497216c22752498a4a202a923c4310a2549161e582b2a38b179c09b45658aca15848e252058a3e4812921c339066e389a486c97b121949063ec88a90f7124e65018938a47748ec4b4523f945e27224b4c969080148f64f7923b944a290a4fcc9f91396194291cc6270d3548de060923580ea03ca918c627115e48c2919c62724631acc34d522f839e1942916c51f00ba1bf4298522b814603fc8ae522981fe18cc0d35227807a02a2912c587209d46f60d9920301ee46f2498ca031261488e3548f98a44322bc34d521f80ae0252445c87f1116202a90ec07b0a95486e1778384a4334854054521790de0d0c0eb876f224e02aa4e6c9fb1399143e280850f081d4856893876ea42743b43548faaa4231c5c2a5520f85ea0eaa906c8ef0f5223a24aac9d712a9482e2909119081e152c2a682e10ae6167c01c85cb0c15482618b840ea40f0cac0bf8094a40b01842f3852ea407026402281c5014d480602280ad224e1db24fdc9d713f51a7603185328d331a742b78698a3ff055c30551fd89160fbc1f6844d00be0adc07f8038a3f721243ca88a0a3f304a48fbc42b07dd47d605191e8a3e707cc0f685f0921f0b5c21048ff921e28b447f51f19ba607047c651ef880e100c12451ed8d6a19924d5c9ab0ad547ae486897b136547a626b844c9203287448051e78faa0e1a8f2d1e5153a11a454951e588d611fc59551e387060bbc3d951e1827a061a8efc57b0ae61a6c5d08694a33710bc04a4a3da33628f28eec91123b728bc4fa51d9a2de0f5a543ca87175d475e09581fea36715cc2db4be383fe2a2a5d0c0a3014213440ad823e95ab2b545d08be314ed2b5656a91b314dd2b5612e8ad4a3ab0a847da51d3813e007401280a1012a03a27a0c1cd1e8147460c88442a39f06dc22151cd81460284577c407080608fa568c4b9097e2b444b18aeea39725f48e4ca3f1479471e31082190331471607b8198a387264c05451c184ea09fc54551bf92222636517898ca37b06648ddc92d120546e62e1860c932724344bd8992a36f274451689ac930f261c4c48a3a92bb28944ae51b582260f5a4b8ca3f12e146ce12a8a6097c7094412e8adc950f2f8c12e8a8696ab12e425d8b54a363136c1c151af878a03ba8d6c0a3091e45626a6c1c11a99468e26d91a2a3570b043c051a5899e46928d4c6e71015469e12283d6a34b0b8c1d88382a3470b8c1c1517b883245ea8d0c4dd0f520b8c1c6519f89ba1eda3bdc09f0ef526ee409911b107e466c4dd5195905e0fc26ecc1d51b99258e26c919491f723ec4b149b7946a26da6ebcdd91bae15446ed519d837a3c328cdca3f143d46162119184a33346041844949941a25221d7c0a1075e461a8cbc0a301421a2c12051958146218422a51939ba237f48c8c1b71b85463e08a864703223aba8c6c98114472894511518b88da45f256ac25315a946260b888f91451461e3d483869423028c50851858612460e41f918192922834513517f884e0fba3bdc77b06bd45f62118815054245ee41f83d5048b256c51042418482102c1225179837a37028bbc261120a45d651789369d4f3a9c0e08ee4a2e723ec4c34ea59d4a05c2492ca2512492846266844c93e328344f848fd91fa28443fe51718712248a8b7c97f12b728d44ad496591fa2594200516d9302251e512894693d728fc4f55133880244cc4915139a272446a752c925144a2602505ca0d1415249e0e68ea488431084184817112922834493516b90660fc28b4c15f081d24a60e081b31d711c463c9853d0e2123e647c8928a2cf218440551659f6a406c1a08df0a01b0d0c8065163909e110288bc861222d0e2651f89ba870f0e1c2048388a2c30a441794921940624828afc5c30be5457631681a6a2b70884207515990b6114a66fc41f0832337a8abc15322ab170c3055153905a226a672c4bb09ea3386200913312f933466708cd10cf633920c6c7ff100e17c20c2c18d080e06128a8c43104de062a8a7c50d09fe103a4c7c9f7129f28744c745f780ba14c22a5c5210a9517be2f788030bed22963ff88070bd90dde26488a506ee2914506894ea29b054c0c5514b826217ca8a4c047066602a48a3c3a7228b24145178952a28724244e5ca03139545063a7857e9283275c4a0513f86de02ea89ec6330afd4496023912501530264054513b8fca1e0205dc09b01751b4636882eb052d44e63fe89bd226f28d45094995945a265289ac7c30ed944ce51f8964a26301cc05d512f920644b6516890ea25705e4207492d945a24b2894c92f145e2442893c9fb13ae242a892c2af2247241c49fca1d127d44861fc83fd09e1447e322881910e927864f189e0a23b12e422d8440a23716ec2fd511985ce103a88bc4d908a9445626c886108a1444e2d480c0a22310c413d8186a21f10c4140818aa21b1ebc885c2ef0e41347e20c841f1a3d44260578279040d441e1dd9105815e0d8a881c413055211b41ea510182a6182a18ac327062a103a87fc41308b213ba87ec6c70e19) (ReplayFast.packedGroup 6 0x4d4e4c992c0a6a3029c9a7c92112114d3619980a8a443488408e534b8c5a444c0d58665044a492a9a4c6f523fd4d1e99f9130a68b164c10c80bc856b0ad401c5343826a20d409b53418d82199299fc911267b2414054533b8ea64ce63a8880aa66f04d409b9335906a0fb2999c0f70372284a998c7eb111a1e0a922c5cf0a52491409c532f921a26aa996d24f10161d4c2bf532b8a3e15fa92ac74f0b421f4492a48ff926223fc04553218b264c82994c03305954ab63809298827f4ab41f74139827e007c09c53278c6a202a4e8c9ed13a21b9294ec77f11262204927929d10154c9626a924aa64706e497652dd8e9e0d2496e5321843202e298fc90501594c76443880aa63722343bf53198e0247fa98bc5c90d1a182a98ac7bf262721a43bf5311920602b2987c0630e0214ca986d12f01594c2e47788ed2613215445d530784d20302982c4d910c222ea8d4c6f323514c0e2b8878093e327c447952dd8fae1e02498c59525b915ae498856aa6031d3c3e88780a25718543274181830244aa97fc90d014d4bf63f386f70f014bee2e78118a5f322bc34a52f781ee06f40cc52f590ca4a32979c15502b200e2978d12d01714bbe498891501714bb607b8198a5d708940d5844f2496201c3ff85f30ccd4ba641887048ebf1d7c32952e78e2e151a89ec5a522794b963ae83aaa5c71b542e78532a5c315e450a52df938e193a96ec069227d4b6e0e080aaa5b3076495b52d792e625fa96ac7bd0d321c1c969c5f90a894b462d1808106ca0302967c29100714b362f1880aa59725dc52452c983a6011405652c78ede4b162b48650a403076490052c38c662852960c5d50a5505f602f817ca57f28143d152bd925a186c95e8198833b24b430d819d257b00544b552bb8c364ae607b819ca56f03fc0d352b5807a029a948c0610bce14ca92dc5a124ab1c5c3db524180d202e2918c33b244d488614f88f0a42301a405d52078b460204060520181fe04da8e3c0a9000202ea8dec69b22f7218426c844ea2970dbc89850ff8432284c862c00d017128fe3a2836f0f490c9604089a686270c4c192840e946b01a4481912d017528ce04e91bc945f02649004a2d86724a7a512c81522f528762d4929094371d5c9204a1980a6481a50bc5a524a928562d292209173169445c4a13813a471a494c1b91251283641a914a8a57145c29545458a3215120cbc09d032d067604e819c833702740cd4199813a066205ec09b017902de04d80b68173026c05c49ff897243fa053c099014d02ae04c80aa815b026405649e3a18a160c92d49a78b4248424c4c5a5246125de4c48976929726244a5492b931224aa4bdca25134d25a6512896891ef25ec47b491992f624624d0ca2f134100665178018927b28bc49e462593c618924e0c9e3138126e64f189b8933f278c4cf49e9941a27a24ceca0d1339279e51a8a1293af28d451949d1946a279a4b9ca3512e5253651f894c926728fc499497993ae25e247aca1d11e925ae516896a91e328b447849c5945a27fa4daca2d13a11ff650d87fc935328643fe49a7942a1ff24d2ca170ff918964e286248b8326d42e0456b934e15aa4d1c9a50ad526864d1856a92db26a42b5496b934215aa200c96d080123ce4b58400803323cc00c48f791ee006247ac8f5003123c64788018a263163c04d9130a3ff015c29851fb899247ea8aec5cb23fd1a7628f869ca227028c8ae4cdf8846337a0d4c0a30351069605181a48357028c0d541ad814606b22a7c5210a9d151e2908546a207028488940c1814203020d3c0a3034d173629185cc8163027c0584ad1903e440a2a6c5210a99152629085488da71494369452d8a3e14b2299c51f0a6514d628f8534940712f456845f78a3e17da4eaca0313a905f6207817d07c204d2381c715101514d603185e50e0614d2959c5a10afd493e315924ea56315bc3314a0593ae2812957c6e90df2202a298c51f0a610a6e14d8116a55b017c16552ab80ee01e420751378e8a1e924b3c86f0ca10b4620087fd226e259a164c321081d0086168802105914aa6631839b18b908ce119840ea49f18a440550c5a18a162c2c690e89e1f27343b84ddb8656103a6e4cddb039637226edcddb037e3c3a4b7c401131225ba8bac8eb249e23b2497ca2f125d3d6e7ad81c3039e3c3a7adcfa5036a3d6a4e4d17513914a9e3a0873f0d921c82952c84311dd14be28f852ea5474a846ea8dc7036e385a950d2a1036607347a452a19f260704785529f867637ca482ca2f12094a76291857ea5370cec81352998a3e018c2985229814648a294bc6270cc54a56437876ea527100c1c25145a28a0ea2948c8b107021ee2947d24b0cc94a262689289048d4a3626b84509b8337040e581b5039e37326e0d28d03ae070c6e0528d9bbe06fc789528b95ea2cc41cb8b2693f3158c2b0886f13f14a262038512a50f17a440592610a4a15fa942c93904bd4a0e27583a893df28944f7495792f6255a940c5c3101527e64fc876ea4ff21144734a1394261ff293ec6a104c549ee01482caa4f3238c6374dc9836a372293bc64f24eb48fc4d749f593ea28bc4d7527386ca0ea248eca2f123949c62f285df24c145460a79150a4df242449c8266933728944cd526d8fb616da935c15b0c19247e50e891ea4d320f44efca2313bd26fe4ef8a25137d)) (q (ReplayFast.packedGroup 6 0x194497f89cea98718cc30194c1820a1732a5fc6b7286552f641685f0a8c746ec05353fd911e1e1a88dc6270d664ff21fcd463015505ce0a5911a82d705cc1fc816aa6db020c9b654bb812610d40c154b9a1fe240aa5bc14f0d2d52d645c8720a9671fcc3a054b18c4e167c34a54af837e43faa56c05d0a6501b60368964a957113c0d554a9a1c2528485d54a7879e3032a52c1b3289d528e04085a30a914b9e2d092e6a943155c6ce549f82a61832a4ec40b0806062a92bd2570355091612283d8a7d300cc1664f3980ae14ca679c219248133c60e880a698c70cf4056447983f602c2097c60d27d2182a091c12f024600e2239c47308f2119c68d4c5f99e2118c62f845918c5118e678845d08c633ca67cc3431e7133c66308cf108de33e27eac337201a406a70ccfd51c31526e86790bb0aa24382952c889254933fe0f984b099f733dc67d8e01067a3f1267dccf7067e0d0c6f14cf7a93633fc67b845919f5526ea4d8cf908ca33caa4dc45f08e233c2a4cc339066a3eda85ad0b52182525e2ab90aca16b154c2aa90b49fc342ec86785531b3905460988fe0829b05440a68038a92b0124054549383e622443344fd586763f5287fc92d225a164c87f54918fa650d2a47c6e7249d51e69a294791222001498f505f82ae00e27f0c83507e13f567f0905f067a3f527f0c33706663f8270ccde51c320cc46f7548d911220c4334548b909250fc43a89d71481276e8e489daa913162405e4c3b843230eaa43cc6f18d61d8c6394de586760cd419c8de4a78320549e05485903611f41eb887911f628ea504ca231411520e4b88a30a90306fc055547f8106152aa3ec05f026951ee07e81349877312461d8465187951e69a28a13a252284aa3bd2ab012951d62978704a8e7240c054526d8b3649b2a38c7450b0e25aaa37c7c70b654bc603492f1120551b63b686d50a6551ae19d87c30edd51a61048696a6f305849bc5467a18a0662a32c1d328a2518e8a1864ea8c318542c289a0a7470dbc9d1545f83660cec055545d8092504a90ad2150159516e0ee9112a8b318cc1138696a5ef186c97b5457a3d616ca975d2eb034d51560bf83dd0269514e48589170152000405c5451808a074c053544f8092029a3afc517009217540e980a71206241c484896b129e272c3af852aa6d7059c0d880f70232246c896892d26d53656408883893cb15442a98d94925724ac4f2544d8c6606a2174c03905d2103a8b6d16d09e9512e0a0825302e1216642b88590afd512613680bf048d511e26488a0a88b006c01482cea88701ec4d34451899a1142a20c8190c9621d2a1fc849114150f640c841d08e246d2a1dc4bd09e150e625391f8a51b067c9465437883e20f48c684f0a86b1d3c3c154338fca16da9e4c09b043218849e480b8a863189c2d2857ea85f011ca16c341015150ae1a380b0a8531d0c4348782a84f25ac4f9876e92bf25244af5425a76e4adaa11c5790f0150860ee862d0cc5507e41d918d09dd4be635992f8a83b01640fb80b0a83717ac96654118fce01741a786f528215066319941783be4adaa0ac03d282707340535411816214cc32f8786a5f3169497c540f83b2089c95b53398f0e1e0442b9338a81b1bd4948540b8682409aa04c6f52601501e44686c10cca50162bc877ea8071d4c3a885e52803177c40553ff923226ca4dec9bd0bf54ff64468660a7f7449c05453f98c3626829fbc04501514fd61d380bd27e744b44a853f18a421b3436480390a9a152c2cf915ca7df1acc33253ed8b26084c05e53eb8e36103a9f4c59f0a954f9e2158186a7cb44b49e553e3804e02529f0c633048d4f7e3a787b8a79324644d55229846e48a295fc833279125b695f896ca7bb113c431857ea7b7216c22853d982c204ea9ebc3350e8a4f449cf53d5801a022a9e9c6310c5e1bb29e8c9fb12d94f3e02786e10a554f2e03993caa79b165405c53cb8b1e02e29e4c2c307d90ae636482eb05720a5a9e3c67f0bf215229e2c36f01794f0e0d5924d034d44fe2ca913ea783106441d53bf881a0e129dec6650cc620b442b880aa77703dc14d53b9848e4ede26b81aaa76b275c43953b399c213ba9d8c5c30be14ebe0c68758a75b084c3529370a75718dc31a86ed8dda1bfc40553a99222476c89a53a7a2564d9c9d2c919139d4e8e1058595017a1e8c5028916a6d701a49b553a1841649029cfc6e122694e7602985e7252204dc09e883302fe0fb289ac7452269376e18b8ddaa7371c1c3d053998b2225aa9cbc52917494e562f0933aa727030411dc23b047a103a9c8c5cb0c1944ae352912aa71f003408c538d83c64e2e07f81aaa71315fc0d58863089d4e1e08086030b994e1615d803892ef25dc3fe53838806090a9c0c291081d0a6e1068621033101fe14d88f080fb01f403f840e846708d4119537f937226a29bed33b0afd4dee9bd8094a5df186c10592ef03314dee19480eea6f303d408c537780520b329bac96512860c229b9c96f13854ace29092b2a6e34d9c130893912294dbe02a8095063603ba9b6c085081d4d9e2c99366a6d7082c2b2c56501714da607b8118a6cf084c05c536580e6163c10581b326c702e489780a6a6c3224c2f48666a6bf1d3c89ec0a322794b7638092dca6bb10ac0c5535b8dea17da9acc7170e754d5e1aa935580b602c2959c74f2565) (q (ReplayFast.packedGroup 6 0x2abeaa6836f209e253458083990fa62ea24a6c57b09d654f47bf48a79e4243fc80043af814655344818f33032b43fc825414392f602b404f83af06c20d7c1de82c3071e0efc1d683c1032a050a1bac41b22da0c0a0cac903225a5534051809f1e66408c82690ff209606544539049040621bc1348b1d175e2dac5018374914f15ec051809f114e20d41f486610d6a07f2453c57b0d6619844778133090310b41f74195920655340518f3321fe412c8269023225a242c4bc877b0796025c00e8869105e46b4241848116aa2534299902f0a2e2abc457904f0b2a1d144b58195114d2abe417904b155e46b45aa80a31e6655343bd857d0ae61ee4919904f04121654453c0bd06ea229a557c57b0146027c2b9889b04062154134827f0d352536099865f031a454a453c57d0ae6298c58a8b0f114e2c843dc8795209d229e20e8855113618ec32e865f117a2c2c5828b1904ba1aac40e926886eb106c16b8303128625344b28375042a01bc9e64143871e02b4481892d225a55343bd80a314ba2a845478a97083a0b5c25d830312923ccc479806d828601b21d7c97b015a553404f80a108ae559c24b84a309162a84599835d057a0b0c547956d15422af45579569156a2a7425c884f0f120ebc1cb9014875f240c0518a971e6611041d790ff12e62b0452088a6aad31d8c1d1908496670d147df497b815a242c4a089032a9a0f2c2be80a3013e15cc14c82ab05621b54599956712f6125c2518aa1157a55a4ab7957306ba3d8c87b83ad078243fc3dc88af21e555ce2be95718efe1f44827556f81421e24826834d2adb40541c38397152d55a604f875b0ec60d741e08ab492f72cccab38457015a242c4a083cb05621b54481954d0afa028c04b8a4f15262d2c3c284992aca205c597884f097255a42ca8f33088241344ba87450db225ec311896aaad30f2c056890b12820ac4599956716961b542be8785209e41343ec876316852cce05683cb12162504158956905322a4c36a801d2ada0fcc0998533166614a4817556d8daa15f400e8835105e14cc3c2902f0dc24132ab5c42d10520fb2ab4c2990afa027c1b080ad121625041e582b10daa0d641e0877f105e0fb421682ab05ea1d02ab3c4a7094a2a4aab2c4a3091a2caaaa9c57d0fd2554aab1c2c10f0901b60a0806d2ac3158405c43bd8afa027c21482bd06b20d841f683bd106620bc3bf517f906a04cc8bf555faabe3c440e08fa8aabf06cc0e68f5eaabb3d1c0d98f90aab706fcaacc1cb1e2154fe2428a10aa6b06e4799477baa6a04c4094877b2a7e3dfc0bd80a11cda35cc034809f1bf600f481f85891efe028c79981610af609b4140828301da198c1c7904903824ad45458aa11206241c10a912d1202484404582d708363392aabc57d2aab1facaa9c88f0f0555464a38302aa9f3e441f18f70aa7f54fc051809f1e6606cc6fd553faa6a04a4051953f151655341058f32aa9b0284736553faa6a04c400e877b013e092c050812901d614bc0498a8f02ee028c11f84b709b6134454b8aa1083639b416b809f04960284075808701de0e3c6fd903f205e1624a278903061244b44a1820f12c91dee0518f332a9a1dec0a79535025210ac05180a1049608fc0c584db09a254fc0d98a97154203940499015072e2a3a3bdc09f1bf61deca9c953502525522aa6c77b1efd552e0508e6d0432412a3bdc0a11cda039c80a81612a6a05ec073857b025204c414186632a720a0404f8dfb1ae6412401e806903821dec0538aa1120e0e74a9bc90101151dee21581c115562a84a9b8bc3105e12943bd83ed156a0af41d18a8eaa9302847bf8e6d2a8f06cc1058a8aaa8b551472b820d1d39551610c820b1f55550e80a954186764132a9fc09f1bf554d604f95351bf554f61348a14aa6b028ca9a8f32aa7722643c1553981463ccaa9ac3cb02c254d4769553784f22a4aa9ac04501ee06e49a88116aa6706f46e54bc3aa66191c3248bc2aa672a943228abcaa631484291949eaa5f079c120552d916608c434d54f9a9f219fa4ecc91913b154ae05e93f3075154a60e680aaaa4f1a8434d5525874e106c1d4552386624a0aa90c1fb2a2d547e0f380b0a69b0cdc0eb80aaa2c3011c9a6489786221c6c8b040fb912e202a036c0fb02820662035c06b00d95476498836f2a3533ce2c98cf2aa374fcc1d3551780b6545aa8cc6a90b651ef62bb87bcaa2f0d440585515886a0cb2a89c87d10155446206832caa1f10ac1f5550d852e00e2a85c2f5229153f6a7e80baa7374e6c2a5550982c2099aa83d2750ca154162bb8038841f01bc10780b8aa0720a48fc550181fe4b6431a911329ff4d0c2f68136a4f7006c93d54fd922e28143d254fb8b2e4872a7cc9d9123202e2a7bc1030442069aa7ac3e3058d53ce0f09228a9e30c3c14882c6a9df03f40bb813aa9db07040cc54eba28602aaa74d45728a1539e13a80c0a9cb1a8ca71c5850b650f6620c83d8a9c321bc3a29214831310ac0988188a9bf0b64a6ec6c70e1d536e2c387c10b65495e05186370892495a343c5b70d0e4b9aa6cca4311450f96165802105260f9440554d78c3606dc0cc54d5839e1a9430a8966a9a727d43b653c78c2a26d489686a526ce084c03393c6a9a321a43b554cf867602a2a66c56306821db2a65c5c32993056c30554c78dee1e1aa62c1cd25ff) (ReplayFast.packedGroup 6 0x3c4210ac0a3013e129c10a428d88b6408a10ac65d040506562ff84530796028c00e8f331ae600f40ca81f303da4124769945101ee241c48f811d0b9e1754297902e832b114c0518f330bfe13b410a81950ef6027c0508a8f1516552c35680ed0d720a32356c0a31e662a2caa585070d760a222ffc4ed0afa17fc54982db20460cf41a18fbf25fa41322ffc4ed08a608540ca857d014609f42ff8f331ae6408c01e860105b60cf41a183c51f7e46ac82646018ef629940368b2e8bff09f413f8af316022b142bd80a30ae63ccc811954b08b61a6c4b18afc89db114c0ca877b01460cbc27683bd151e298c13e8b011e6635cc01e806c89db114c10a81950ef6027c050849709462a3c14483bb0d8603b2229c21504961dec00e8025010e0254229832f077a115c245849709462a745508a5d151612e420e814102e2248c4b888a688a7038c0708087049655343bd80a308a61a84143827f238217fc5508a5d1526050420e82db02e2115c47c898509da0ccc1d08f33207e10fcaa5858929d21ad4824445388520384043824b0ef60a3413e86ad14ca22e45978ac916761074a25892311f247244c284f108ae114c595845f169620bc19183ec88a7028c4b18453169e211c30046ad8afa0b6c25381ed08421e14aa14421885220cc16083f085b7405419b9022851b1dec2be82891526405419b833b0666408c8268fbf0936558a10ac195049609a416d8a8f129a0a3404380e10842085454944218ef6297420e832f077a115cab3848b157a2a7442784f1130225f4492897102d6110c022806c851b06541348a8f04ea027c2b980a1051a0af41dd835d286603b2146c26904ea2aac0ca8a8f05b62a4c10a80e7078a40fc2d88ab4842b028480a839323462a5a0cac77b003a009417a8095032a09a410a41958ef60bd400e8025012a065410ac97b14b90656487841b0ef60654146809f01420bd400e8025012a03b4210824b2a9a09fc10a84f5130226144f089250d5a29dc56e8089028205c2356c97b014629fc53085b11eb208643564215851a027c05082f5003a00943bd809501da0edc48781950842092caa6897b14d2298416b841b014613d44c08969042a3cca487c28d013e028417a801d004a1dec04a80ed032a0b6c4878a6f12f702246b9490f849609f41da8a5d15162a5c0a08089121d10864a682db084209f41da8a8b098e2a5a210c94d07fa0fec1258a6f011210824a6ca03097212fc1348ac112c62a7245cca9304fa09a45018b2e8bff09d413f8a0315410a360ca821781ce40520cac2f52a9a02841c782170bfe22e44a6828d073a0cec0ca91e7209925361b787db209d0a3610b82f50bfe22e4071838f2a9a1dec051809f0ae6028414687df070e2c945348a97094602241af94bf1b3522e62b98ab504fe16da2ffc38f0ef6027c00e8025014217fa343c8530c0319d44514217871e0bd43bd809f003a009405082170bff025407642d5801e000404b421787460b6c1cc839f2a9a038c16a821685b709a41398aa085ab44c46b98911007a4c7a10bc0a32a9a0e7c1cc80e3051a0e3c05083a3032a0e1c3df857b0ae6085c7a88f610d721a1c34d428da8f2164c6aa803d261a484210bc1952a9a51e41c780a1070e15ec50a904a832b2d6413e8a9680db55340568903225a24b404b800f0026064c10b820b041243fc2bd80a10bfe01b4169828d05aa0b6c7df80bb20963dfc15e8595151e2bdc827827f075a22e41c1406daa9a025c0568903225a24b4007801303261074036820b041243fc2bd8f7f0c0216540ca8a15209d229e81184412ace128c4278abc8c0302ec672857b227e413c8258a151efd17fe04b80ad1206553487f912d125a003c00981930412082c54985ff0af6028416982d505b62bcc592904b1efe0ecc1c1838704fe22e22ffca93083a5534056890300da44b44968097001e004c0c9820b19c213c427a8195227e25348274193aac2066204bc0ad120e247c481892d2a9a1dec1e580a3014225ec0a18a651526064cab384992aca2cbc25c953921fe01b404b800d00d201cc03885ff07c6229c125820b1592180412048a7965e10745574601883a2a4c2bd80a3013e0824134819903fe188c3008b3b0cc209742e7811d1d6d18063448b3726e618022ffc06d21fe107405188a712ca100449189c102e217fc105825d166e2b243448b3a812f293c04b88f501ee10fe7df83e31da50ebe037807112d101b6496912d00d9064e0a18a93149e1dec53280ad120e240caa680a3012e3ccc81190ff20960ebc597841d159a2cac21f845f16962c141258269159205040c988f500d22c2a582c0a3013e3dfc101825d0cba2cea566c0a31e6615ec2b9896323ea1a6c564827f04163dfa1d7d02301463ccc4848939121625e4aa683cb0af6027c271827d22fe120c7bf820310d2082c93e8660828702b448589792a9a0f2c2be809f02860ebc27183bf092e0d641619023202a120c582886906de55c21d7c14312f60ebc1a98fbe955f44cc0b843af875e2a840a1897b01420ef45478fbf069240541cb83a3152e2ad43e98386875f050c4bd80ad075e3efc25183bd120644b4485954d0ef60f2c05082c30692408c80a8aaf160a139c27584e5129a3dfc1c3904f04d229a45668931227e0504585c17100e244ca582c97912aa15f41d493150905)))) (q (q (ReplayFast.packedGroup 6 0x3e5631681e90ccd3c2e0ed8445044a0692752c2270c66076c0d34dc18d4a33e630a946499cb273c486945099c31ac49474bdd8dee0b2a5d7c36f22912ea63e3833b174354648f5952896d7165c2a44b598b3e15fa5aac12100712d3e0349366967718543284b378c3a2cce47e8a3110e92cbe2919248965706c49dd4b2183624da258ed23f23b6193c2b4876c9633022c00782ae8caf147c2ef865724c52c3e37e92988b17146430a858b12d52c2e36a852c960b01842984b018c66503a57ec6f50a612bae2c993c695cb015c29741a383464bd256ec2130b261a9430a94f895ab164c05c4acd80b202c2564c5c30c112b1630a93989583084c9b84ab589264c923ddc4c510a6110496588a08f6b1eec2b887b4955f03fc0d24aa58a42021496747b182a6061a3d6c7ad0f6215fa550cf0b04323e5254ec84f10e92a5e40b884f0ec621ca549c81f07ad299640b8a64951f37049514a8b8ce605ca543c835026247da53fc47514ef1da44394a6f884620ea534c47b05520f52532c769109e11a44394a6388462102343c4c50d0d29862be8573014229768f18386949f050420e8ea52875290640a941e942f1e5482d4a15821e3b32501c80f1075261635b85b692f7206c1eb4979902a0f524b1c82f07d925368b98a0e921f3edca058df2917304a40c348a7825207f23bdc02f003a1ab618d82ca8c03212445144ed89aa1152241d2f12569114e4be91c9114110fe00e87250a6101b604f806d1bf50ef64eb8a20851b1654a7e4097a7fe4d12036c06d012e54e40d98f7e84a70124a168993279d050e89182b0812f01b40d7857b012e1b043328891028508560df81d11d59050e0519023037e3cca05bc80f286d025e0518f3300da0704824406d81463ccc0a1806d016e082404b9049032b186ca7691bb0155025e0098005012d02de05b81952a9101b603680b7032a552419780b723ea085455e91e52045085605b91f5153a065410a828d1541085605180a1048215ec2b98ba111b6230c34a406d8ef602dc52e81952a9a115c03691ad2ace126c54e8aa1042a223c05180a1048219ac20e84b92a823dfc277825d12fa2aac8e4919712462b0210ad5471efd01b605b954d00da551c0ca8f7e80db050c05b81950ef615ec051801d0ae600b40508209048201b45498215026e173c824861b04a612c421e896309ae066c11f892d138e193c0ad86a10d29094e084843f0666142480a4215842a06548e683cb1da6011407b82530b9e4d4408e4253803a14cc41986fd07e101b60a1877b016e29740ca832f092e2a840368005008a094c75b8eff29ae46eca944253865e1dec05b8a5d092e2a84036804708ae050c0ca801d005a0f8c09b954f1ffe173c12e861b07f108563bd80b714ba08541978497154201b40248045008e3bac1f18fe6842b40bc05b81430ef600740168215026e2a9476985d520910856a278907129e012405b8a93157a050c0ca954d0afa00942b985cf106a14ac2f686d50ed2170c3c285491efe4d948674143816e065405180a10286085412942d58cce1b542e7852a84a72a4c2bd80a1130a199435688b91515085610a8a8b048215ec44893ee842b15ec05086ad032722443324143816e06542bd80a30142050c25286650d5a229c545414382861dec00e8025077a02520a1c32f0ef602dc52e8195013e007401680a101d20efc550806d007a01240228d4b238a361205bc0b7008e3efc0518215032a027c251820303fa02dc02482c3252240ba05bc215065e0b540518195013e128c101954d0ef6050c0568013120644b449680b70412094c1df81930d662b547bf419381460284aa28f1126ce3d8205bc57d014602e405b81930b12164c2ca83651eb23d8450b8f6484a7128c1de91d2842b0654129821508a6027c05090230906555caa980ee89071dec04f801d004a0284aa09015078a1fd404a80ea88a7115c1a182db0fd6413210ac253032a1dec1e580a3013e299410a84570406114c59584ed165e117c2418b4a89db2364471894c88a71dec2b989632a7e47d49198452842b0654aa68215014612347c88f4723ea082c5644215842a094c0ca84ed0c0212644a644ed91c6243a10ac253032a46b410a88d90c01094e0ca877b0796028c04f80a109da25ec8d684a7040626145328b3b09063e44300825311862b248ef82408907028c04f8203130a21a4055890b12f22c142414985a0460d0c446904c92f713b40ca877b0afa1e0c4a68457093212343008f7f150e41343b38ba914fe09745ee4973881a0e32300c1950ef6028c5328b3b165e2cac20e825d09723c442788601130200f4022892502d525362bd80a3013e07f410181330cc113b60ca857d042a1e0c276845709321234487894d01463ccc7bf904b209a552c3108341146610fa4a6c1950146027c8268341087e042435981fe9247214c451490f832a028c0508b4b165e2cac25c884f121e2b2412091970cd62d3c4518a4112e61102487cb2f0ef6299420e8195014605041288f1109e218044c0803d008a24940b744ed8afa065410a87832a9a028c04f80a1040622e42768ac90d5a3c44359865d84263d82276c0a109da1ab432e48b981460284453c6b304811ab635995448cbb2b945758767209917fe23a8767214513b60518cf91e8d114e05180a114ca2b24597954504a2) (ReplayFast.packedGroup 6 0xf847db8fbe87c3401437083e082c7552482687c70092533c48289af2926412caa4904d2b720124a678905135e058ca6d904e82c71aa482486a12a924134adc95bb0b4602042a486070a961c1c3e38049299e155c4858a05014a189c0b1927306da0d9491b823d01e64fac76952738b4602046cf8f0527d608f4459869a87c344d482741638d52552482695b92b760a643e38049299e24144d794930aae241c4a78903125a242c4aa89fb0676026428b83e10a561b7436b904f02c651c21f0d2730d42173c29491350eda1dcc2b4886925da19a41f08f64ab77154481b55b98aa20c9481b43e1846e07a490383e1214949ce104825524e6481aaa6c1dd2a9956de28581db051156be0e68262a8c706cca31829aaafb149414980388c3f1d3430f896aaa5b18b40d6429b83660a6a89bc7450f820264054890b120624145029471135e1e8433685b293db21044edca3d1141188e45189db0d550da602494cf120a26bc4858a0513f6240c19d80990a2e54b46c985b30e8a51c489a86a10ede213436e86d70c7e36343118d8f0cda187489b87a113ce0da44f694dc8c47184c3a285a7045e1e9434d836506d222743d487a1004e537411189ed1aa6188c4f35147a28e533a1b6c5872b5d058e3a294cf121627eca35884d120e247c4aa833b038a189408c825d02d2058c1d483ab06da0da4abe462581f203dc31255b586663fcaad9c427081d56c608085ec8f53169c11780c08e731ea43d78738ab5f1d143d155ad864a362a4e6c9cd0ee556ae2e18136a3cf17e410491e6ab53183434f55a7867221bc3b955a590de070c32842238446516aad1ca8707de20bc33455a1899e0e1292cc1b502ce0f3c92c559f8e8a2b12acec8690cd1566e41885ec8b1b1d142c6896a93531d142c689a08c4b18944d4471f8e3e153aaccc5d51f51565e7d4886f1f2145368ae813d026e10ac8a655958e0e152aac6c09d2b19564e5128d0ea7df189c9f75591867221bc963c1cf258d4e2e0ef938a93a31b1c4e8870cab1f0274a7853d984c203d49ec43e186ca4a0a0bfc17f07c1563630d9470a77f102c9df558b89a21274289558988e22892ac3c6e11f9d56163708beaab0707ec7ee50898d524222ac0c2bd0852128c1f540fd80a605dc07e8136863f0c7c187840eaaff07840d5557d92ca250c183557b829e103a1f0c3e128f94a0e19c9282aaf305dc07e815eaaef0834ab65575838e497aab9c6a724254fae50c93eb0a95555e02a831f2aad55c61d492d184124b42ab7c033058d55b60da925ea52b0ce494a52ed83624bb2ab3c61b2acd509e3a287c3284d2c664a08901163155a6009811caacf06dc32753d78a2e4f5aab2c0ff03c204da96fc6150d4a07242ea92de8623027430d951928e226b2164c3110591549ea8c91c713591e963a289af1402536ca9387a4aac715447105527913a549aab0c62d0ccd5526aa4903eaaaf0f84163512b839244aaaa9c5052799553e07f81e128f944ae2ea912aaa9b18b40d4542d8c6650b2aa5c3e3030d5526a9e9542aa8f1b8419a876caa87155c6b9553fa77a15faa45c5d5291554f60618dfaa9a71344289538d83be2aba9c2d4d3292527260e786a529aa272492f4f138396098a494c62d2719249e4948927038a074c78949279252249c7575329858a4e12950c01f265148a618c83e10041429e103942d04053e4e2bc87829d7306bc0e581c52542429c9148ee49d673ae40eb81d31d653ae67c981d11d713e5e7cb81d71f6554e62e185eca1f3161c2c290f8aa5b161c2c18d92aa0322643c354fd869a54eaa7cc1cd225553d63bf85790cc153c62c2862112d5531e3f394c687b70c641ed419b8c4208340cd54ef8d521a9c828415582aa053ca3e54ed8b4e08dc1d680c0a9c720c42f954e181fe078402f83e3027952fe31b9326a9271a9ca7154818af21e12a3cc9af29c951561128aa502f95126a2b80a6a873008c01b82c6a86f169c06043db87b60082a16c0ff0359507e2b88784a81f20cc1f6540b82b6103a9e6c4ad033e12d29e4d14f07914f1e0a78186a7770f8c010539fa3d654628dbc563236d47160ab91c4a7330764a80537386865382977c59327914af60db92ee833b02740ce51c7813a4af253fc81714fd293e2c491c688e70944527419583820652231c47308c528fe3e18a3ea42f026490b527d869249f2534c81714d14dc635d952c99e30134678536b902220fa9b4c03f26d54d4e1a194809fab115c7ea500d867640329a8c05328a94d1626d94488b83146c2e052c1809a4b02388c2dd0e214c7e02994ee92f310644bc531580aa53c2986c4bf0c01248e262892287b320541ec52fd8b3252fa97ac6c129254b0e11392c2a57706f495d52f18b4e08f426e80c0a2ff12648bf52cf80ba14ba0a8c42b02a14b2e4179438a547054c8dc528f8ae21e0a09fc13f004149f63f386f724d322343c3526389ae49260a78246a46718b40ee8664a457133c1c5520191323e528fac7c30f45479e30a867ea3c71e6434151df8f2a1a0a8dbc6150d461e3c3cc94e5236e1a0a8e9c5cf238147361f3880aa38b054c30294fea383014c0bd9200a33f467c3d946ad80aa1ab28d6c6b50cc546ae02f94f4a34701249a994508d3b1bf434e516d80ba02c28a9c167022d44ce0f1922aa2471af42db505b8c561bb27dbc335273d)) (q (ReplayFast.packedGroup 6 0x181c301871b0e2a08f4a6881b1182e08dc6e5423d8fe208f48a7964c982f481c1db83b5182e093461654d182ce02042d195951c794c2e69c903f1492059c04085a30f821d14aa7854b0e0e4c2ca6d8e3d135e26c40d781c923b628141b68365240e056c30585c90b8638d433394d10a594c2e3538e369c7b1f04a6d89b1136624ec502826125a20db2609c6a90d4e38f2524c1670102168c3e085870e8a1e2404c9203038a242c4818909120a281449c89af29b6524caa7854b0e0e0db43d083650992481c104815b04be138c98580cb030a0e3c38d87f1046e1f045408c1328e207f44288457114629248b984ef082208ea985c6a1242602042d1854b2a9e182c3f885df26161c9429650dfac8e437ab25d1550ccd1a4e419880a847b453c3f8823d0d260c54b25564d985a095460b564b881e21143a088e708761bf437c888b07e5591e35290dca6174c2c476837b09be481aaf4d14f2bab100c9854d39a07e032cb238d850196352c06589e51a7202042d187c10b0e1d14901890b120a553c2a58a05135e1c1c38d94930b660db43d086a106ca2274903815b019657548a795e8ac8f40fc85a85571dd6591c70e5649838e304ab23c1670102168c3e085870e8a480c0e2890b121224145028939135e524c2d986a10a961c1c38d836d0f420d9444e92070412097c27190b92bd31fc4af488ec846708cc207837b0181590e3e087450bce4a4436a95c30ed60d0c43496432045571e37e831d2b8d591605495290156011c6c08d871acd590e0fc8666a91f1bcca47561b819635da9ddc7090ff94e4e0d98f4ea357017c1a2831d07c646aa080c101027948a62b78666a35704f401991aa9b0f0c7437e93ba8ad7169c02f9229059649ec95082912c364e4a0cdc6210ad6066a6a8cd872b1a3542b20c5cf259d568e21595a2ac7f08dc060563d8d5253a2b1dc8690ca9534636a94d0ac734dfc2aa903ea0b718a482d563787660302b1ad24f0d66198447585df1156202a9bfc0cb1ae5176e9bf85daac671a9ca315631aa323662b17c6f50a5954061a686f52a0158b607f957eac57108c181562990de195269cc0cb1a7148ee274923aa9e327ccae154638c4208340d980990b22518c0538015120624144da94f1135e1a0c3c6949298c7011c63153318ae24cc2b13c6d523fd589659482a5167d588e0a9860eac43524c85c561fa03e0cf47dc561d879e0ac26dcd61d1b72012c6f3561d808e011475f414383a20f3c0a180ac93eb27d4ae1561b81420dec1744f4980aa37aa6f0c6a90d463782783c0d71bd5390e2c385851c853b9e0dc8f489d5f3b9c0e98f069d4f3a9c0df81d71d5d5666acc8eb6ac33073475c5617829e090aaa4c8992a915856344860aac272244aa448858e8a28ba07dc88501f55846a2b80a898cf31a461b867318cd583e2f08101026d355e0e68d749a9b35340e681b31aad51560f79454a7c34f840d5560d894604ea18cc5d521dd0c3618c830d081d535e11284452a99431610590c529ad582e24481ac96d701ec5b54c8b83ba322ab04c1050be5580e0738eb0a9eb3b3419e8ebc9adb223436094f49ac335b419e8d60a1531014b014f0783a242a2773cee703ae3c1ab03c1c121fd58163a7931aac07100c1c65339869a1e1c44a9338a35b189c0f791aca7fb0d349fe56018af2199a751c5871d4552ce46994b2a52f1ac494b55ff81fe076409a4f0983823c22afec20b29ad123e247813cabf7223c7c955f990f6202a6afc8990f0935366a68d5ea6071f9c98155f783823c5aa80c7e72a0157d610993caabe710e40c355f189a61ee299ec049267957be26b824686fb21f4475437986f20df2af6c1e1256d0df61be840e9b03072c0e68d808b7f16fc599524da26624a49269236abcb1fc4af255eba392228aaf4c8450475579ead58f7eabcb14241e455c78686571aaf1c5511de105f60ec817c87b70d141ed55e186823f1aaefcd9b0aa64332aeecd990aa6432aaedc55121a1576686f8551219927964f285272baf42d46c555d5a1be155c6cd55d388121c824c9d2c913264b02997c745265d4fee370876ca32b4fec3b944ab8962465425555d18b2625aa4c8c345079124864c88921023d573e4fd95c4ab9b03946b955cb906647da2a6c07b0a9957261a08fbe82fb03fc0be55c7a77635b2a2ac62d29ee51529ddc345277551560f7805f014618b496c80ff28a94fee02493faab77173c97a55b98fe2168438b95bb28fe56e418a55c58e8a1f043b755c38e8a1f043b655bb8fe256eaae0d4bf035956fe74885511d0d56aead595bd81c235ca9b9c1d726e556ae07395aaab5b56b44158740ab77168438b89a70e7e51fc0428845081e56e61be88b10f6956b63a0873f0d921c12ad5c557207d558635e926caa9f02042a453d9853608349ec55498c5a07a433252ed87c6553a939c6bd24c948de0f19560967706e4053416382c640523d2d5ab0c150f8639488e881fb182440185c301fa4c7c0f683ec86d31a9459d416382c640fa117c3330676400a0b1c1632a92012429385170aae15441f092370f8e0cec11780c91b3e0da46cd85870102168c2a58707226d08be02494cf120a240c3e380990a2e169c064822f1b3e0da4903858728e20d9430987a4a46f0324a5443e1819256b20b1cf7f2a9241340b18049299e242c4fd95b90676) (q (ReplayFast.packedGroup 6 0x381685d8e05066a379aa8dd51b017559ce0299398ace307249d6566f8d425192b36c62d03c6198aa68d4f9039a4e9c4e7800126472434a0951bb8c6e534259dc045264646ec59d539d838a45dc9014f9580ae03fc0f185e7273a123e2478f94acd7079c1a7916ca68322349a0566982c603b2b27c7530ae201ec572964f2ccf170c2a456658c66028c5acc52116b1598e1ab8478acc31f1489689ad2a31597e497912d21895976896913eacb7500c99551ad8bce46b294ac7450f864a52b2cc22728b5595e28f88a4acab2414b215431846e1a6a938c09f259e49c4a1855918d521f1ca8c89af247e476cac8549186ae223ca4856538d6e49b2b28c6b10c4e22640fc8664a9571f142c385b2815b00f4056543783ca545a9d8c075286d4b1610593ca991f02ac485890913f6272c9628770891f07e407f848f125103f607e860e9913209c9d843d9821e0f623d8c251287510c614284310f61321e1ea895f060d317e2f780ff02fe028c45280552556317c0988177081e0c7c14882cd007220c45974c5f8bde03fc452934325da17b42e294aa88c7317c2318c8f190e116c6444c8f88da11846474dc780be0f8c16741bd9c2e36dc0de8dc68ea31d44369564f8dda47fab04d45b22665822a18c51f28614dde02a9377012959364298440ac8f0e742775645911a5242b21c1c1014d58c60df83370159172e2e58157020d50ae02d942a95ab01a456a56298102168c2a54199925e0662b10c5892421494e2d29252ac3b0d2418e86f70041575e17e9148ab9f1d3ca1855c78196058a035c06b12f933e63518cf8ab2b26bc4d68905225a293aab9c5ad01dd553e510883caa4f02cc0775235a46a440aa86c6f50efd4f969f983a4a73f223c3bf537f8efa1c12985c0af187131e60578c78a5a34fcc94152158ad2194a7a9d12f289d36060528d809d73012cb0e4e3da47e162404d86a9036e186ca8c89a10eba19426c7c5890416490489689ad122248fc034809b0d5206dc30d92bd2a32194400a875d134136364d694da9b0f4f944814d818b5a021c0754d6986fe16a43a787d70f6d355e2098d5388b247644ff4d5190362a726a7c18f03fd304e1ab80b0949303dc95e456b8102168c29080a12a9e152c8ae871b2a1914d6379932c847b58e411e903f0ad614d471087c10b0e1d140658c13149248146c681cd242e54646be89af135a53cc4828d532c9e029a524cc130f82161c9cf8a489a9b06cc7a94d3f868250bc69ed1272b85304e06595d68a6b15ac81f823d2c7238843e08745019602646098d8f292626bc48291db285e358c69e85351b1a0734aca94608a6b4a4429a86f1249e590a69ec0cb182627946c14c138f82161c9cf94971493481481c456ba07e08f46a892051a9a304c2b580811492168c2a587070f82161c3a294db136228141b68365240e08246e58e3519d706dca934c13847a40fc6a88d4d240a032c6098ceb1a7a34fa675c0810b46152c383954f240a01843e080cb29b626c4502836d06ca481c0ad86c50c16178c299914d0e461c9c0d78ceb011238f26a6c0810b46152c38d87152a9e48140658d570ad6181c3018d692c6235344d789ad120a5914a1780a72b8e00246b3958d1a9d35a633587c10b0e4e7c6b489af120a4ad4a1781b31d72361c7914d698f82161c9cf94db0d42557c3f8914f1a924ad4540909f121621a41a195ce9aaf48140658d57261626bc4829645285e571c6b48d670d4e18549684d578102168c2a587072a9e481403087c1019655cca6d89af1362241450292b506da06bc1b2914d240e178ca644d51847a40fc6a880cb1a7608f481f8d511aad35ee00494708017002c00894709aaf155c70e4d5181964854b10937f2c6226bc4d689051af653cc6ab9629001235426bdcd811af558c63e085872c6158a6a2781b31aa958862ab87c10b0e4e7c85b937f8102168caa7854b06fb1fc430386030e2a1c6c1be5215a42a4dfa6abc0cb1aae029a6bdd44f01560d0c6bd530b81964c2a90ac7c10aae58a4b1089af120a4ad4a1781b31f72485479656298aae1f04b1089af120a4ad40e5901eaaff240ca2e54ed926a0982a68c0ff089255fa97dc1cf2c51485697694e122ae528a6a4c5091a73222c540456b8102168c2a587150e36553c30385210142018407f823729da00e4b1b82970dfa15aa540c8ef11d62114459840e86fb453c35992a5101622ac1be423dac72032c11e8d8b2c7208f469c903f1c42032c6a481851de2161c3e0939f0cd600f404c874502ce480c0e28903120e241448f89af29b61a8486587f1161e189c5408fed28e20d0490a8a2f10d2213440b86d90cc2189497d539fa73e50526a4c7c11da2480c48289af2926433211ed03f1a72032c11e94d11a76032cb23964d1a91593e004958cac9b1f042c3963d1b31591e2d180cb0142189c9958d4b0c4e02042d187c10b0e1d14901890b120a28144d794db0d42553c2a586030e0e1b3c9de836d0f420d9444e9207046e07f444885090fe223aaa68c23d207e032ca688d3aab2b002405354d181964c2c4d789052406032c6a4530b8f82524c6cd4d3d9a7a1854a6d92d18102168c2a587072a9e17e43e08587136226b450289b506da4b4433f4c17876e481a11eced3207e34e411e930a94931aa471a423d9492032c0c2808102ce168c3e0954f0a96) (ReplayFast.packedGroup 6 0x31a238fc0850b421c7a65ac2f127010a4614882ca837b32d40de8ea703a63b9a0deccb50379505e09081868cc701b41e38662a7c30b5cb1584231026460a656cc65192211a46564dc99b9242720b9c67b02e5198e3318833105247961e18740862b0c543a04b4b88561bae14081868cc70a04215818b08562d2c8fc83ed150e32c418d87410dd6493c33188db0ccd32c646a88e10cd12e5e37b87409377108c0a5c14b0cf626ea5a5c42b1696032c0c54b4b972e10ac1f6914f052213fc1f7812123f204fc5a58cb126ba02341728a8d1efe3ccc1058e6c972f10ac27f83ef024247e409f818b0196035c6588a8e969713448a84abda3ca2d2c5cb8467157917362e6886710154e0626995b2a303133c17795b297f72fec5fe9328a2a332c411f508d825244426ecc2072a5a07f265accb51bb236bc0e18dbc9bb306ec6ec4cb583a23a9a401c3ef1006041a658d3e1034928466628c9508d231aa178c2eb05e104fe21584cd027e42341f6430d8c9619245db42f185e20b9209fc4cd0856505c658813f255645420d1d62b101e460209fd6d3142210ac266844f081e32d4289941719621ffc1f782d3061a218c8bd924b03464e0454382e505e6199c3f8842b0a2650ac2b6830d071e2a1c3dc813f077e59e28c0d181107159e60c580872cf25b44b6a880f2db2461458356d98c9638d484f96d783963ea2b6acbc1180e2d245fe8b690c961e5423f90aa827f144c1868725077e04fab69c42b099a32d41da8512ada32f1458f8c0510264612b3cca91154e2afc55d88192309505e84691f8a56f0d0c4378c8e996b09bc13d8cb1acf2133465892b7089932c62b78575282d31066208cb5196219ec65f4cb58cea19cc65a4c41988631043388c4aacf310ac26683ef211b1ffc2274e0f9c1e0cdc1a1908c9c1f383c19c8e40aaf331a4639864518c92d56994940e85cb04b45aa42e185ca0b82a41c853066a21cca419578aa230b8c05f9678a97710d4a5d80932a2159ce4b89578a23b12ec88e4b3b8c422ceaac6c6150d465b12a78d58d29e153b60bd9672a647082c87f94eca3bf4c8c4e749d3842618542c486a9122226bc4e980bd23be5462b67d12b0392273c49d8260a74f07249d356cd8d6e4992b65c62703ee179c3598662ad9301a456e5469813644b44b580b90c2651a2b63d12f26cd4cfe024933f26cd49bea0a81cd24dd38f62c4820b257a02e400a8911225a26b471e52d78426444a43bc2bd10ed0b861708038a23b0e4c88e92d709dd5b162ea9464ad871f542db56c18fc60acaafcc2e30715450605085a92281551669e80aaa76b22cc26d869a8cbb5514788865d1ca51e0640a93c10dcf4ed451042b385664cec44386f30f0d0ace3c087830de61b9cafc42ad8082022a003c2b3000e0ab2b5fc5eb29595af63ff88050e095aee40488010bd95ae60a7868b04855ade29096b69413282441d4e5590a62282550caa11ca95ade2cb857ead6b1e44b584d53883e20546a956b38f2a5ac645087cd148b282c522542d810e062a566c1f51599505e226844f01fe18dc9c453d38812100c196537d8a3e4f4c9be53dd8c66505c9c58239286e4f728dec633285a57b48de56af835e45b2b56c0610dda14c2b55c06115f95aa60d996a8a8c71a9c02494629b1b51c46c656a9a1fe240ca5256a7a66644a467949f593ea536ab52c6b12d4716642db515f905a457aa5cc6e11a7d1d7e04c86150b261d7a6e0c5d51b811a164b7896b0d0a270c30e85fca2070e0488153098c6e18d49574acd86ae2b328d3d643038252e2504ca090f99346e42788732906110a43cc2a52b1121de21489628fef21dc3fb88789a0f10a4207427789a209dc12344dd89ba4c2266cc4c322c513de15e956a89e713dc1fa84f2999b11ec2348d1a96cb0a1c2894b258ade15c44334b15990a0e646664af7902a469c9e04af395e62c9457b839516292c961cf839116c92bce5a18af307322c9266acd0719aa19c466c4d078ce619d46834d1d88b611d42368d1cad431014206818aad1f4d9c9ff94928f5302043d480f2ad1b015c813c07b01293b960e681c51dc93f567ea90269aa311946a847b1883a1ec29acc7db26b1562e135958a947f165451f46ef8dde5a3ab26c0c72d19509607f9424aaf31314b2653878c5e4e1a9fec7eb27f901de03b9578a98f0d24a6353918846280a9a2c14f2689055e0ab9390a443012c910407f809601fa96ac5a525a933863138ce0a713028c9c45245809e4912905d36d24154ef62bc93bcacab5954488553785fa00f48b09125120e003ca9b569f81fe509462f569d8bc64abab4dc8310be159862c1966122955a662c9809b225a25ac008936686db1f041b6569780f64faab4ac7450b2247d22c6c5190b1951b61fc890b0b9e27eca365027a01a409ab49d1f701295a4637e91feacbf26bcb2f89ac8a6b1b9c29a568f85261c743a8568d818a058ab45c9af0c7e536ab44c9a700362bf2b43d1352d0b47748a55683a33e0e0ab40c6c324d951ae3a2946aa41f138c90753c5901220042f8528580c214ba889c5952789040e94289148107020c081854902b6444ab3fc5472cfb51fc8aa55b5867656d26f5c3351bd559ee79e9067043239d2b3ad675217559e626d838aacef418c84085d51dbd267e4cf8a288957100c27d84d5095559d61a0833b1f91))))) (q (q (q (ReplayFast.packedGroup 6 0x1b428096a321421d045cb92bf2652383c54a450181de48d490392a6856f1e54a23413f827e4e0402d85010b72198c47281838fc60d7a09fc5b90856140495f828b00b609ec40181c32da61344b6893810cc604fc54388292ad60fbc15b82bd0a1e237c0c581830f76588c62086868f77134434c949f10121724a5a873a8d0f19a487696e517862aaa0c1c521240e01ec07791b3030516e62158501257e5b4c33188e311c21d0415e809327a51406145805b04f6070cb6893810cc604fc28086d5114e1a1c2dc87bb11c61e1c40e8c7319961d9480d481d903a1da47ea8e10903b31d4637879523f61d8c52287ca8f772a1c65686d50cd232f43dd8645202d1eee6398df113a23f522dcc13f2da2070c145805b04f6198c9c08501114e1a1c5438cad0b720cdc1ca83910f76238c3348cbd1bfa191462c828101261fbc07947bb999611a464b45b98a022a1c09f81c30516016c13d866327025b444538cad103a1a1cb6984d1096e10ac61b87bb0b7231a414288e318de0e6462689bb8126062a2dccc750cea16e2453c6d5150e26ec6398c6518ea318442796731462447c54b88a6937726ec4e8c7e30f0d26ee82e929f21451eeeab58299150e31cc6328c7518ba20643dd8c4d0e5a1cd46368c6f0f220b743b189d08f770e6446f8c6e8a030a2c02d827b03865b449c08663027e140482e87bb2ad626ec16088df13b63174626839918dd26ee63f8c6b072a0e44661873518a91eee82e8a87085626ec64a8c7f198e31ac1ca83910f76330c62a879b0e5633024ddd40f058226ec4edd29f0dee428a4ddcc7318ca31d46308c71189a2064b398a1f14dd1406145805b04f6070cb69813f1422140409f828b00b609ec55e9381150e10ac41983ef281e0aecb72818a914f49e4634468798ee320c2348c5c8b7331cc63a8c710c0228f441c427b84f6229a02dd08d00b50dde21182d7060d016e140805b150e16e465883768b732364471866886ef10ac02d93e7283a4afc172818a80b7070cb6984d1096e5b449c0813f150e10ac2dc882f2596258c14c93571136236c46a88d9108e016c4ed89bb06ee30fc63d8caf195632a4628868705ae108c1cc95511485276e65f8c7d194a32ec65c8c5310261e544ed8a6e86ef16e441792cb0856258c9ab889b108e201c46c88d511b65b4c28782990386134425b96d12702198c09f89bb00b630d41bb881316290dde6238ccf1902332462b86870f2a0b5c1cc8a432d660ddc4a385ad01660c1404380f0986b19ac8808c40962b20e450f8a27239225244918c8518b62c5416b962a80b74b2c215896300b621dc05849bb987a327464c86751146290c5118d9514c632541608c4e8b730a2c40181c32da6134425b96d12702198c09f8a870a1e34c469981091a6a32444dd8c3f1872312c6248853103216e441c8c472ad6237c4708323188a310c61a8795073216c4b5845b99032312c50f8a21239226dc8fd8601188a19ac4718c411886440432285b90bb926ee9c081c30516143c6988d331a6a26ec09f8663100604b404f808d1936060c693952c99b723843a04c9b825a027c54380372dc20d6c05849bb950e4d5cab58093011a336ca988aa715762b0c54889bb1551324654f8c771922023466d4c91993637cc54f8a87192210acb6f809f18c2024c0468c4f16aa0e4464a87690a5241a26f9ca87013e5b9c1ad4d358856143c0c54cbd99263a9c65e4d338856143c0c34d3182520802145c42b051609ec45c48018d4a1a8c7c446eb8c5a1982145c13f2da613442158aaf0dd5070eb6984d1027e10ac0d781c3050a0a2c5578186851710ac0e1828511c60a2c47096d3100206bc9aa96eb2a1d34a63ad835a90034afca4e82e581261d020e1c1af2da6134409f828116962abc0e1828b85160b940da81bf1ba10b96aac8dc2851755746f941c3827e5b4c26881af16962abc090812d05024e04543842b013e5b6c33496df2dba2004290935d00f62d54172828b19b63d9c85181cf03863c5266dc09f26ae54b2145c1af0cd20a2c3708cdb1e46349e15b80b099bb53bc7d44cdb8a5233746938cdb1a6206444378f4699bb19246948cdd1a5b093c0c88f1085170a2c49fc93f0c8e1924699493f9a5a192c69a428b835e19a4058828b07960cbc15b956b1e46239402787bf056224fc4fb876d0e8a510c7b48fb3036a42aa7b3d0a31f6206d47b34f239ee63c8c0da8fde90030a0409f81af16965b6c9c088012dd610ac0c58a87013e02343ec88e52ad60adcb7056dfa95a4afc8b64801835e5b6c09f8b4b27025b7c40096eb825a02c2b74c29310152006543809f08564afc40096e7856e5b9604696e187d2048409682e52afa15d42bb95310b99200621583ed2ad6200439080930e795b7eb6f81af150e5b6c09f96d309a22d2c557812d05024e04331842b2dc15b8e0b180f0adc306bc33480b101e24afca5696dd02c64d5c3f1956b11c95b7e140842b01b2062ab6dc1af0856258c5a5812d2db60af405856db969606bc09696db01615b7680f9031039e070c78656db91b2235421592bf0e815b6682e81d703863712b6acce70c9633b2b69c42b0cc659e2b68c6630856133cb3cc2810a2554b6215950f07da0b944008296830710ac17280392a1e01540c1426f84de13441214ee7899e0bb4ad94803885604844014ea788d2) (ReplayFast.packedGroup 6 0x5472005c7c70015001e17d800708260eaa624c14d030d311e28488e6987b1d3c3eb94fc98730d0491346578bca195a61bc09b2ba130d63248bc388fa04544dc424d849a50ea5aac257016d229e45380f29697136cabd4b15903611c41ea4af387ee0fec523c25d09e10b8602b82e1243d05c60a28170938352ec14c8a24937f09fc057820682e719ec26581730c022704523424f849e19cc54589bf0d5512064148480957b067c05f8240955f067c8f445bb905210b41f8415d82ba417a0b7c1450b76044c2fe917102dd04be2e1812e892b12549ed41a18b8e04940d08106937320641eb896111f626e451d85dd0ff621d2555c5970b6d2a5e36a82c4950f196c2f64a61a37e4f3a522c5f92d9128d63a28595135528468978ad493b759049b449278daa570a490ca35244d246e9139127226920064078377129628ac53746cd8eb25ada323c36f0b2a546a1d7c9fb2b85002e2c389f3138a27f44ab912d06de28fc89f80bd0752549425f800b0cf20ebc42894d889f3161c896836f147e44fc05e83a92a4a212425f800b0cf20ebca6c449b80e65972142d12d126105063248874825b242c16289fb0b9e56743b94121934e006c97387570a5e14c42e192ae811f131c0a0896480db1bfc9be405ba21e0a0402d842b2a9601b2046cf8f10023e32036c05b011e20cc24b849b025a01b40468120825b147c29285770e0a1f8c1f24121811e10ac8b58121025a00e43668151106613e414287e328e90a46aaf8e34850b0a14148805b0936239465a873e858b01248e1852a8577148c28f86650be909be16282bb10664ca415a826f0b9b219c59745b9845e37ea218c91b23250f9628f87830e090ef6b00953a85e30ef413d42eba722108c8cc4285850a10ac0c382eb085613e2175c05b119e238c27e8509050a0a44215818b25560bac39f429191c2016c5a583e3024204c4096808f1066237c24b8499090a126c2158669221e1ccc0bd850909fa232404682f107ca1734490904907ca10c42be85b9251e1bd49f585b70c8e0a441cf90148c8f246c8c88dd68b7320cc38291650a3e0e7c1c885b90c8e0a42490cacd22da1c1248dc1cd1e11188e7d08d4d1c4516e62678ee705d113ee05880e887cf013496085d512410a466548cb90c8a332a0c4c927142237346de81b11bbd023e047818900b6125c0478151026210ac148818709f60602148c05505210c3e896891a836f06dc8ce8eb4836f06dc0e48ea8811f016c24b8499169604b4058808f00b6126424d842b061e188c2dc430f88562d2c096805b07c613e4047853307ce125c24c849b061e379c522862389fa23844ed430f8c460f9c02d8b4b07c60a0421584f9011e0c3c5438a610a12290a543c4970932126c2188509107d0c3e311805b16960f8c1f3842b09f2023c24b8499093637bc1878a4514c316d466d4a4588620a8c2be430f8502188c1878a42947b0334ae3408f87ce023c6fe805b169604b424b84990161284650891791b6128460e481b71b5d20fe6f59164903b405c19a8fc090070ef454e43e788560a040c38281103a188c215812d0a6613e41f38741078e02943a090bb0fde290a27cc28113750f9e02d881d085613e4096853300b604845088281103a023c31184970932121424d8457085620fc51e83e70fde1d021f3c3e7014a121407980ef1486028427e880307ca173251ec4310382073414080a5147a290c2da8740948703ccae380ee947b3c344ed84d1155d20fe6388c6b18e6318462688110ec6108c637883f119a287cb398c7494232074311805b08562d2c1f180a509f208ba331c0450cc513e627c83c70121277e7c283411ed5276e4718090903b2074887493f8db223f240ec30f0502016c215818709fa237c4648093011a0bac39d4647903a34643238d16903b192c3248d148b7324fc2dc4431aaf220742188d0a903b192c3248d008afb20742be86490c8a314240ecce919da191c62c45cdac5a46ec993457dadaa314a218c6471a050bc680a8a6115e50bae02d83e7024204b424b848509364604ad982eb04de0ad44338b2f05e22bcc80a42b58afa5412137c57b0aea00e2048c74122321cda047c2b5050a10aca0b82b500b6126424d808f01221ac488085c92c950246215805b0936126415a8285103a276c0479531086204b42428929092e1734914830f0d6609bcb11807b09fa0ba4048430f8a12016a047c2b5119e016c15a828508560c3c047480580a211e2048c09108f2229a187c3e7030d023e02d849b09320ad4142881d13b61734b008497090a10ac187808f07e204b427e83e4845f08bc8b243e58a4a56cc95582950071023e4028525101201541f2808f13b715ec33345cd856a0a149ae430fa49e1732148c30f05210ad6140805b0932126c40e8668811f015404782b4914f03bc04680c0903b10ac098818690074e4c7cd47bd8d4a5b3a3ddc5d51d591a1e6dd95331c69198e0e99451269e047a311c05b0936125c4e845b9998a329c3228cb680b7198c215805b081259e2280c8490cea132c31144c38986474210fc66b043d0a2e33a84cb0c0109ee2358a9c838720e44ef86aa827f15b43de405b827e2354331813f11b610ac145805b04f6200c0e196d309a25b449c0850f11b21404620818b011a024c036953116aa1d02280c42b12c6062c215808d0126)) (q (ReplayFast.packedGroup 6 0x14f45e5536d978a14a45f75361a2ce2e629aecbf10a522f1a9aac52113c94d3e5b0852916b94d06570852915b109c626f82712d714cfe3258ed4a64f14a45eb529f97d614a45df52878a3e148c93cc8350be949a65bc8115176d3bb67768b75021e29ca91acbbf022a2dfa914c823162947ee2ba851f0a46199c41385f29a5b00d40d7857503562e645f28d2d15d947ae2dd9517090147a64168b14a3b320b428f85230bd90a8e567811515b10a86292851f05420a8c5c18bef23a320cc38251c3904e17b28dfc5250a3e209438251b38a4a147c3828733287146762ba8827057546668bd8fa0a32715dc2b69191899e57c28c4c763167d461e8be839f17f9460e011802b050202523d3c0230f4d460628f902e9c0b59d4702517997d61da46005171812a03ca5eec5770aea148c26984cd10ce46a23d3c27d01610fde01b802317b90c2e29285210f4e442a182c30b07ee0c128b5d62505420a8c5bd500f8aee1cd4399877e9a9b39a46a6900e962b2154597448588262c52137c48504dd45961099362a29b1d742c551478aea008c01a962d03c2122c09e5121804600ac9bd4db78aea36da88cc5750ada54c434f470d93e21c3286fcab30a7a2aa2846c61b0b1941a6039933ea0bf0b9c390505b8baa4da2819cb7308ca2e1a80dd39717393f7e32d812b0bdd3f56546825114bd3ece7d9845b08be2d327d9cb3108d22ec27d8cfb1166211845b94fb188b611645944fa19f422cb423d8b989f4311842328b4c9c1f1aa47074f9b873e2cc2784c4231e113e3e5d88b8308b22e627c4c931067644bc9134ee5902620e2759c51f0046148c01a817b29fd36f65518b8708d62ec2189c313279131c6a7790de8d9701ec2a4415780ae18bc8ff969b0a5d00b6141817b02f2015c016859f0a5e36f40ab85c7020e089caa6869910c231c2016c02d02f605e402b851f23fe14bc6de85e50b8e189c99581070d9607746764dbd80ae47fc29788310b8e17c2631c1d118c524ae051862d256505ae355892b02d536de01a81a7092206b2629c74f0b36314a09cc1392b6204d20eac1d51b6e072c0e781c71b7933966728652939b4b3c2fb85cf0daa27343294e178f860cec323836f0002451a706d6c7240505064078849028109ae268826b0a25052608981489bbf2124a204db1a31a3c524afc4cf076a0f4e140924686031054180895f07a507567598db71b6207546ef4dd590b6226a6dacdb5039238320bfd557006605fa1fec80f016e20f41fe91889b6f37547728db71c2d37567598dd49ed318cc2d394309ecf4214b0d8e9e9e9f17142f64c6182a6053c34f416d821e11bc0b683d689e7476427943b1876231824b0c3a309dd11560cf845482db25844ad88f912fe44840b649bb82b6585221ac43513753c8e057835c892b067c26b849490ef129443b43b9885e0ee42894d4f8496353a78ac4bb09dd3c3621384970a253c268c1830a9377053c13689ba9987189c332497ba6da153a343c6872a6a330a03ec07d01810876332818c8293105c4bd40b5816a052410e4eed822a04445354ee7ab7e3a0271ecfff1ee23c847fb90031c7a397a75aca9115360a9455841b783120d5cb2681b71dda3e6c0d88f4e990f207c1528c869d530b740474ea785de103a577caef29a538463d982ef0f7136de0e481cf1b6d2766023833d0151274e30a858901361aa44e994610f1e1e3405e89d90d05383e2c4965f0b6537ce25d82d708364dd26f7c74f0fa21eca2f0c5e1250d37ae3f192689bcf1f8c43d877e9b8f084c9fa4daf909e1e026a6c36f206520fe06c85b8845f08bc41f4097812e539269accb7228134ce02494ce877b22641de4caf934e4b9c00d914c877b54ec62a83bc9107220c44a930f0e02178cb748cae9a4f1624b084d19ab2633d20c9c6c10325340e9a087e31a05345e14180948c57515c8b0457b95ca177c2f291ff00f6015c2bd862b27e2202a68ad4cf23d651ba685c05723fe14bc37486f90bbe493c07d86649a07523ca034a978b9e2a5a680d12d0e8a25ac008913e99e7039c7944ceda49e54fa674d05b2901336e3f28aaa999f1bdc89d4ccba99e44bc89f4cc78c5218ac957852d0bca331a664c3332a6d331e2b78579249e1c5436980290a95331692785df24c24caa661ceff03823ab24e8c88f13a133069e3842b2aa62bba65fc4070806091a65ec11507ad32ee3228d509973583409b448f80c2179c2474cb78c5215ec2b78534996b07d4a8b4cb1874615d401a80af152211dc22e8b1f15fe4f0c8ac4caf86a6371a57bc41915ed32b643d8887165d32ae4418895165d329e2b4876a994b07941a5916c8d1f1a3ca644c9d8bbe14b264dc4d1048d3266925917b11d1325e25d80b6992b48fc4d094290ca132461a780b0990b185461b4c838c66069a585c5cf1615320619d913513e627f4896890d227e0004a674c7f8c2a4bfa63ec6a329d131ee0f1862d226650941234c778d060d9444e87b898eb0cd482e42fb866a0bf417d4c738d4227d2346d40326350486090925a8c731724346863898e3015c8ff945b0a5e171c9574c6d9c2a45847ee4c6b8836591a261c84f0985318621782e30659317605f918698b7277c6e84c59942633ca62bccf30432188407b81998332244262ac57926c24e52629c7d50f71313e31f946a98971c5cb3f42fb8f86) (q (ReplayFast.packedGroup 6 0x26824bcc38f12f22bdc14c810929762c7c1ce82fd169a15743bc80af14d316b45214a55883e22fc1c785250a4621848b38693101a20c45c18bc515ee32f48da8109157e2a2413c89c1163e0e741cb8b4d09da2db23cec8bf08ae1e745cc84d919311e7622c8fb32d9e2e0a22ec8bf180a2f9420f8841145645cc510895b143e25c4292851f0a462fbc2948bc50f3a2e0c41a916710162e6442388ab115a268422e96e5157d268625c844309e2063c125825504ba2bb4b0b8a888f3b107c45f838f15a22d343ce897915ee0a940848b1f134213c425d84b916da13b45cc49a1849609744e08a888f3b27ac20f802b0ada115c275846f08b22afc5cc886109da4a345b68aed01820e5c58f872b17ee0b7475490fd15120dbc13c8e56826704cc5d891e92da6406a099cba3175a5b84434880f220a2e942948d95173a287c510895b13ae1e745c38db71b7a04ca3cec9eb174a14a45ce880f14aa1efc29285150a4621848b384d9106a2dcc20c8a69166213b45ad961112f20a943708b03075621cc3fb872b12a6212c5d389a105ba1e7487e51059746203c43485250a4620e4510895b13ae4ba4430916709b21a4c4188b73173a10643228c3515464414b08c457089d44161c789790fee0a6419a875b1662124488252e99762203c5c392e902665b3c7d94133909e447c54e8b9d0c761924943813315454ba65c3884f16e640ccb088b73170e149428f9033197625e45ce829925d136f641a851f0a4636f4b72c1330be536de5b98b872066213c4bc86e10f0113b6430917b09da0edc6db56e18a421fc43f7906f0aa241dab6fc02300561fc43f187ef0e62058c0788247029e02527cec5250a4621848b38693106a356a447c55120dd12862ab85530fde3e7224fc0230942127c447850b2dbb02c452156db915e1c82b6ac3c30aee024c140924701e203cc0b183570f055b4e4158b14ada31cfc1c18719070d5b3e3bc9614950f147c2918831150d356eb668bc09ab335642a88d5aad9b14a45f656c98a5229ea9bfc2bf26fd5b1e417880a973711b459642b797262e6c15b8b56ad875b0c5bf4e5597e239545c74b7795524b2c5bb56c3970a149429082b711422d4c3c4879122162df2b5ccb9b08b62d42b5bc4bf09722e6ab59cb4916a22cd45658b39083e052ab4dc5250a3e1ddc38256758a4a148c4459674acf32e7c3388bb2aa7f54fc5915675901659ce2ba803510b621f40d58a8eacbf04ac416851f0a46197c2fa5269a4d22ab2a5ac79b296a300a3cdc7950f362fcab2ec4d1029e4542a9fd53f0cea2b1ab25c51f0bde59dc5e2553f8cd619c4a9f8b08ac8f2d7c4718b5aac4b19ac33a867115da54fc5e949a18c7e2682b11c7ef2139586e28f8523106a17b2b0ccbc50ec62efab0ac2c323a147562bb851f0a461d6c3bf86f323aa1fdab08c75b0f0158363e78a090eb61e24b5e88baac0315dc29285230ada495c4054815902a0912af8c491171d5206a408c00abd730045bf8471175550a6a148b1e9f1f40cc7c755d197de2dec2388ba4ab672c7c3b18b16ab632c5c5bf8c031756105440d8849097e13bc4c0897f12ba275c1ea8873054a1d6c8df8beaab3b56743b18bed144a2deaacecb7f144a2ff2ac9cb4708f62dfaac2cb29144a2d22abdc7c72b0955e632e8ae6a3a3149428f91d08d2714942918692aabb45ec819d457206555662ba8035272e06ac8518a8f0ece2a52aabca0b0f9155562d887c8aaa71494290905e94eb2b6c9248a74aaa315d4291856d0a421824306815b0d35091620c82452781552e7d08b28aa7f148c290815b0c2154ee2ba8035035a09ac0d555378cca17b2a99c425107954b6212841d1759544640d880f1701543e32290ecaa0b1e6ca23522b85c648aaa7fcbad08822e5273cc51f0a4239e42a88e7a8883213c25c845f088113d620f84f51302288c41d880f10222fba935c5230a4249aaa6cc51f0a423f347e585511f9146265f78ba517da56245bd5179a2f22d348c48b46a2f345e43b3876517dd534e04391849937053c64d54c98ce62f52a5ac79317f152065e78bfd18062b9c4078a6f1092132c33d95eb143d51d6515917312c1515e238845f16e1355e5ca8d571701258620d84b908be2582a18c4bf2d6950a657d84711605505e2928521097e5ac4b5a878922162fda9c0c4c92d650a8614c82a094ef205c53b4d81849636020a1c04b028546ce12596189bcf134c9c04825904a46ca263c7531bcd064e0f98192816b131c05a4cbd904232f255ec269157931761a69554876f0edc62e51b5882e46d2666c4751999130e2cc96cc88d711ac26154078b365b0a9fac3b32a21225e04288968d1f172434753d983664f620cdc09d03350c463e083109b0302cc6c04143867a050a8a9c03f22a508f6125823c8c3f164430f5259808249624d4c51913510e461c88b68a2d745ac5888afb05522bd2993d327176d4fae16b82d916c54f9e10c8f108c47147c01185212132188c60995172d7949e628f85230266196c93c53db8a3e148c41385f4a31f00d42ba81ab17be2dfc5c98ab9177e463c57353c98aea00d40d59397121e06f454a5397a72e2a542358b2ca72f11fc2348a9ea7270a1c13e8aaca3ab18ec2fa439196922e0401b802316360b1c1c891d4a70315dc2ba84cd0b994df628f852314194dee29e90d0a6eb) (ReplayFast.packedGroup 6 0x292c4b587230b5e2acc3f7853b21850a7ea8887bf17c22aec5c0825b0c92104c14f824d09e22ba425d83b716d10a7e209898112fe25744eb8cbd021b121443a87f710960c42085c45d0222544409996e1071e1494291810d02162f845c08413053e2e54430916709b220c45f683ff05be0e4c220898112fa25742428ad1054a1b845a48b1b0fee1244276872b0c764a345b48bf522122ba47548a8487ff13644308133097a0ffa220c4f104aa0ffe22a8ae8853f104c25c884f053e2fb416f839310e62a7453286e10c762d2424280af12b2256c4b8897f0886353c2784393882628dc51d895d22e61214278862305320a941258a8529762c6a16fc413021204ac5498a8512b625fc311429f8972149428f85231062202c4d08299090a256c47d897f1476188c54e8a850c7604ac2fa410b88ba0444a888133083e20f4086845d0222544409985250a3e148c5108a2b12b6275c8b9810b1062459c4058847134221d414c863b090a17d45bc8b71025612e43118a6a821728ac8b98a2113ae289c4f48133083e04342e7845d0222544445f96e1131e27dc0858b7b05be21cc3fc884f0dca2dc414f916b16520e4c5a9920d27ea295456742df8c7628ac8b98a1f12e221ac37087692b0a02bc14f8b710972110c05b8623031e092c8eb8a6a853f218424884ed251a2d4c4018ace821718fc51089d712b6287c4b8841f071e12141eb82990216468c960898b053e1d6c19a8b3f088202bcaf88362853f296445f85770a2a1484439884b109e25ac5c78a2f0f0a2cfc8b583930e562d845f491a10a765934713410b9442256c20f83d7090a013c4eb8a1f13d622fc28a852110f22b44370829f10e61fec425884f05be28bc5298aff0e562e441ff853d0a7615045c589ab254623dc0858a6c87ff28ac8b98a1f071227ac29094dd07fe2bcc2fe8a6d25462e2a16fc6db053e1b84027838f0f7e15dc290878522d61cac5a088f529ba1c2c16f87ef0c8e058c74648f5949a1454290853d0a76150459c89a311ea4a8c0858a66945f12443f190a293ef275c4ad81af0a422f5c5bc8ad1090a2cf437080af10e6213c4268b8d07f2124470985512c45263e4eb895b2a2222fc3df88750fee2a74423884b06224624242876916e2561424884ed251a2d4c5678b791007095464b4311a79e263caa3410d88ba0444a888133117e5b842928523062214a40868837264e5b3468f91670c8a21044018a46821b5b84099845d02220c440868a3712ba288c2a1943d27822a1413c87e3071e1cc43f78b1b073a2d240578a428a872e0420f8840821b04cc22e81112dc20c442a185290aea22fc33095110a4a148c29088750fee211c3ad880b021a1fbc37d8ff90aa23fba2a1c6450baa2f8457b8b78821b1c8ca8887310fde04345bc8afb0c8a0e741cb8a9d16522d4c2768b70821b15d445f86610f7e104c0868be1163619141ce83971aa22d245b484ed1729043614c81af071e14544208af7143e044c2ea810d13d6354443a87f70ff2212c42683352a8e28bc4f989f7125a247c95c8b5516822bd452682d900fe25ac2a1870e96ab02bc1b18a4303b63732188d511117e0e3c011802b17822dd420f883d1442256c4eb848506221f8c39887ef160e0e7459a80af148659a413c809493431f8cb5e4311aa22149429188371772202c370884710e5044622e8133062204444d09327176e2f0420f880f107a287c515897122e61104523886116a92edeb668813083e20f450f8a21145625c44eb91730882447c523884716ab1234946934114ab0954a1d4a47971214a45c749a18a3e148c3cec8352dc9188ea968a4682230c4422e8133117e15d4332811117c22aec7ce8b952d9a2fb412d864909722f0440b8a9d12f228ec54291732a5a13c2088c575026622fc332831108ba107c407883b144228a451589d713c245cc4d08623106a044421046238a4a148c8b3880b108e1e72088c023006a148409b830d0c463bfc53c8111176d2686407841f0aea19942928523085625e4210824d26820c340a7826d10ea211c84f91cd030d188e12d8649219615443574421954e14a4558431188ba04cc45f85750a461c8c34988471156218418886650842107c407879d2202188c4208a2113ae447c43a8649154e25e609892868c47203c20f80350aea06ac4238bd9171a2ab45e484b90a7a20ec05b8a1f049625c48e786228f3b1e745c68a79155a12e45aa479d901e107c4208a2113ae21d43248a9f14be12e412e80b6884300d42ba81ab17c22aec5ca825b0c9212e42108a852a5a13c44be897129fd10865fa8abb0a4614848808bd10a7a188c869826d0ce62ba2188c1330d262184423883308ba5b84188879d025247dc21084a316360e745a4479d972a12e45f088330a3e148c542952d04ba13c44bf89d7223e5b945e043118d26211c41985250a3e008c0158521083e203c188883d1442275c439875b0e0a0b043f783e7812a2792188c1af0d2622a443088ad1156211c0b0827902520c4451b8a2310810c4640786d5079615d428a80350a4221cc43a83e70fde5b7c4f181ad1e0a3be475b83111d59117609988bf2dc230145f2841f1082287c5138a21145625c44ce895b22e611743918bf70f3a29545cc84b909e2092c12d825504ba2afc5768a8909be49ac5e9853d12f22e0c34988471156)))) (q (q (ReplayFast.packedGroup 6 0xecc5b3410b816a042c600813317c904461df83d3004600ac13d410b816a23bc269856d0b6e02dc011802b02162f845ef8419278228844ad829f054a0efc1e98a79022211f4556939303850446197881b07961b54290909d07ae05242a88111058a02bc70942a597be15dc3c18b3d0ece11ec851429fa78228844ad841910360f2c22b83d7022212742448b3d171a1d9c6d7411182120444934410b816e206c05a88ef0ada16dc1e5829f17fa10645018a2112b6275c08584570a12142c1ea83d705320424152849d1572044491a42a58aee1494011878307ca290c41880b1177e122465d8b92821702d414f8bfd016e10645018a2911f223bc1e585770a42042c2a88557054a1e0c5a39593214645f45128d7d162e0cd4194905c854b155c05a84d30ada16dc011802b0a420efc1e98a8328962b9c13983b907cd0a7e05a81338b6215b42db903e822315d4154410b816a23bc269856d0b6e02dc011802b213a11f42329199077e0f4c085827b153d042e2b680b50b6e427447785250a3e148c290886122ce114441886eb21ba46a4437949a816f02d42bb85250a4615b4085811109a6233c2db80b716fe54445bc8b810b6220e45138a211452282c4eb89e10266427414f878316521d9c23487cf16e20cc48b386fb1ff50a7e011802b077e0f4c5358191153609ee13e81c3815e0ee48b841918c9209643574133826612742438a9b16e2192413d41338a16142422b8b7f0aee008c3c18b2914861d9c05888730912213c5b840b78ada02d408888cf0b6e15dc0118693115202dc21388330ada16dc011802b0a420fb416092a7081a016c1f34111821602d40c881c316e61a4c43088a9170e0a7c0888fb302650a7e29082a483870644085829f1702042c0c881c3053f02d4290869311520a7c152c21f257d0a7e3498861016a0444099847508be2cb210fc40508524a9a0e1c10b032202d410f955d03860afc1dd917b16e2213c69481a2843f2dfc2bb87830bfe2ca20c8c0b5021623bc0c88b73016a2dfc5c09511083e20ec51591731442275c4db8a271416287c4f584570a4a148c0e1872716fa087c3fc884f16e2459c41886fb16ea0a7c3fb864b1536124459483a109de1f3c1fd85510e1d0a7e5ba884f16e21fec3b3886b165217741dd849102122a6c77682832975087e22b85250a3e068c3ad876716520afc1dd870510622dd4a208f231535070e5c08b7f0a4a148457d873f074644340868b528323115c05a85770d26211c43088ad115204cc08884a32c2a1d6c62e873f24ce06445ad81a316d106460e18bad17562e1c5d38aa3101e13044398d1b146e06444f78ad70e2249ac5cf41c383462ff45fa839b0f2640720d1c80f083e1b9c41d41338d2622a42928521221a554c0998bab17fa2d9c58b8397021904ce34988a92aa61484292910d10c204cc5ad8b6916ae2be4a3a939082671a4c454955302660e6c1cc8b0282671484292869311521c841699553115622b443088470a3e04cc5d68b03101e4e4421182eb0346289c2ab829914165832099c10d172a2c6c20d8961223a26044c18b49128e282cb0a83090eb6155c3e7410d901e107c6d8883a821702d42928521180230145c1869302162ec445688a9083e043422b8133221a554c5b68b1f07363c548c68a628267115c602841f180215dc5fb81112c2a1d6c62e873f24ce2db41cd87931e2a25343e5410d821a044495f84290e7d044641985770a4a0f94160873e821b1a4c4548bb110c22e6460085250a424434390955316da10141cd92bf07923ecc82e410b8d2621845cc8833016a300460285250a42109c085845707da4afc14c82c1169a2c7c39f8467073e443455f8b6d22fe4f845e2410b816a30042bb80230ada233c5f285b70b62427405bc5090a16125c24c87832db902d646688cb0266117405b847108be02d45c08f9d172902d622e8133016e11c422f8477021611d4b7084eb09ca139c22b88bf0f7e0434a2b8b290a86218426c9115251a13b450f818f159e2d4c4f58933072e02d4a14872b16fa0b7408890fd0e625742088c7890c8e087c45d410d901e147c29181111076287c1c4879d0219044628f869310c226841618b2c821b203c2918521264e291c430928d26820434294864503862a2c335860917950436430928d222a0e3c015856d166a02bc2768b5d01820e5c5839581057a441c0ec87e901dd042e292852315362a7c43091670d2620d421040b788ba04cc45f96e10f7e0444a88810b053e107c05b8aad16f2043418682a52a9e15d44ad89d7090a0f5c43986e102122f5c154c83105750a96186841f0a4a148c423884f10162e344188bd71076562457b82a91456072459e917309e213b425d8b5e821b107c9e08bc31442256c4eb810c816f04ccb70845d0222042c14f841f0aea22fc33295110f7e14542908841143e288451489eb13ae27841528a511536096c32480b7192e1abc43a83fb16a615442d787f910962134906870f12da435a152c1332dc21174088810b053e107c4208a2b22e628844ad8575117e1994a88838f090a0f5c14c8109054a19243228aa7057620c45588eb515a21b8454a8781109e2a7c2768a990976325c311824b2976297a152c8411442275ca8888bf0f7e149428a85230a4221d43fb88471096213440583112a8e173c61a89f3106e) (ReplayFast.packedGroup 6 0x147c2908bb91dca28a447c810f0f72464c3a083b5085e127c4af8513048a092caa890b5084a05c45e5410f8e82554c39b410d8e6e356c9b6880f016a4d74424929f11ca239c3a0842f0786554c3c4919316ca115c0868bb90ec621cc51b8a31144647249b583f5287d04369b6880f10923b9450f8a212392275ca1f88731bbe132c8bc84212b164d0205bd5b3162102d60af80b7021e356c05a929f021a1494291802b0ada14843a08737221a554c3c4813301824d0446788a92036107c25e934f073613d4405824b04a220341228a09012616b416f80f0848b5b2453941918506024c0784133816a02dc3a087372aa61e242908525221a057c0878d5b253e043429188cf1152406c20f81330b5a202c406883b1412289c1cd8a0b16da2d843b187c88267057c13a815f021e02dc2bb80b5021a1dfc2ba827b059e04cc5219179015e199a0afc0b7021e02d494f810d0aea148c015856d006a14842db82eb0cc24c9c39b85b111de554c17384d3085e5b54457840f0c1231c40af82731f45043e05b8577016a04343bf856d04e216dc1678271021a02d4292852305d602dc39b95531152202c40688ef09a615b42db96d522f2043c1228beb17da29ec5eb95330b6228a44f08191156212740884245821e02dc05a810d22f209c4292852305d61cdcaa988a9101620d447784d30ada16dc37087632b3a2dfc22b847d02222ae2087c0b7016a04348bc82710a4a148c17587372aa622a44058835101a23bc269856d0b6e5b546028bef15122e0c3708245144a043c22b8111157d0bae05b80b50e8109c605a80b70a4a148413d8271081222c4390873685bf02dc2bb80b5021a1dfc2908741077645e416f85530aa2365a16fcd910aae431a13dc0b70aee02d4086877f0a3e148413d8741077645e47f0427b816e02d4194874084e302dc0868577016a1dfc138851f0a420b7c4f28fe10e820c8413d8f2322f10b7e05b80b504e20cac3a042dd97de2e945f68a7b1562107c23b825707f909c613880b5016e04342e785770efe149401580350a4209ec0b189e52b7e1d0439b809106460c5c0498721115e2b240af8209059e0b742a893cb14c23fda16ec52121823fb4abd906e859f147c290949a84f7233c05b8577016a04343bf85750a4a147c0118523005615b401a85210d861af435b961b0bda22942f788bb101a04249a187410e6e1c640498389086a4434aee8299034e03040748cb5222e0aa4819827b21450aa66028245170509ee437959c84e3233c35085cf0a3e148413f92791fbe196c45285ef02661adc56488bb035e043405b80b5113a00dc011802b006a14843a0873701221c640af820904e20cb4aee95df059e185419780af07f2193c4e389b50d021a0c29c8e2084e315dc3bf857501b203341918241033e58b41b0917919f6428a099c0b7016a149429089e50d8a1d0439b83172db50436460810d016e02d429285230ada16dc09991e911164a7c99385b1213a11648bd8a468267215408980b716f614a48f48b748227149429196c6821b02dc8f488c3203502deb6980b6821720ac292851f07460e8458d937f169102de2928523016e0f2c08588cf04f604340898bc11062459c54384ae8227043413d8457016e147c2918af702260424a718bc4822702d405b810b119e09ec22b810d02261064292851f2782289457b8a2114560a6408489d722e604cc1388705055220c45df4271a78228ac8b98a2113ae2bdc0848a250532149428f852102661c144188b5d221a1cfc1d982e305ba29cc3d88ad9034702fc8d841338a4a148c3ad86f323aa068c8b3884f1711044e292851f17622e7441893c1144a2bdc51082990212275c8ea8704821b09ec22b80b5016e042c467882104e204345d68bab27822bdc51085d5022a275c54e87f715462e1c3b384911661043605a80b70216233c13d82711042115c209811317fa4f04510895b13ae12141eb91b5197a0a6408485d515062ae454e87f705062e4c2488b4723160cd458b810d026652ea089c0b7082602d408588cf04f609c42e7845705d60e4c520810d27822bdc25e84b914421754089811513ae1fdc3b382df0aea0ffc1db84910cce2a641d69016876f2d5c1db8ad287ff2c9c1db8aca8727104c410845707262a141ff898112fe25744eb83d7197a175455d8a9d0fee2e5424881c287ff0aa42778b69097a2ba41dbc68b26890e4e2098821079650f4089895b137213cc6ab897f0c9609441548abb15d22da43458abc85d702d405b810b119e09ec13885250a420e3c1cd83a307420af45a48b691636443417182bf17ea0e2454282eb22de50f21c4c0932a290bae2e78457004600d42908cb9150a044c3d88ae924d62f4429e8ef0857b208422b93c115ee288408485d5022604544eb8a9d057a0b7416fca6714be124453642dd8506270215ecaf51522124457f427188ae30046028bb11dca2bdc5158109022604548b98a89157e0a0c138838f0746270458f427188322ec422b83cb148227fc25e8b9915da12449e6827085530e6c78a427b816e042c46786d5055230145d8827b08b245ec5cc42a9919e0aa45d6847120450aee28f85232b350aa61e586d52aba09ee290827b213a1af4152c521212e427c2a98d7f15ee03648d18e14853f427413dc551212d070e5fe876716910526a4c928a8267)) (q (ReplayFast.packedGroup 6 0x154c6bc4031806200ac01a826f287104360b18a4301e2545c1a883230219043e011802b1486345cb34410d894e50e204bc0230a4600ac290809501c247dc0bb860d012237242a8955b212d024629095631b92437c70f407785be025c0b880e3019a039408680b50a3e008c291802b0ada00d429082710b6e1adc8ec85ef0bda2b244738741021e2864049919301224d0c5b2807703c2090216fc0970ada49ca154c36f00924d1a0b8c0970ada05c489182718fde025a0b8c0970fde05c42b680970b6e043405a85770a3e148c29086c323b217bc2f6961b11ce1dfc3a08737021e04244068fe1085e0b9c8c9832d0a260a6422b959d055105c62b680970b6e043405a91d904e2239a04bc10d012e20b42928523101621f48ec4141975a2e1c5b98fb115ed04fe33895d8812f04fc05a810d0aea15b4290814111ca23a43df83c70fc61f640b1809702e24a8c16ec695053f326c13dc2592bb109ae20a8c8684b309645f394c915e1096612c8adf0ce22b6a12cc6750cf62f220c8cbf1179619ec570417185ca02d40a088e911ca0f1c09f87bf0fb21f8c0b1809704b215d4291856d0a4205c4191840b09a213f434d90a121464174a4c835b0c22335459e40978aea15b401a852104e6142c13e869b034e428482e909d0cca154473c909921363d141b7809682e302d40a088e911ca0f1c3f1842f021a15d428f8023006a290c28981710cca02c478681350bdd05c628f81fb03ea17ba0a0c0b50aee15b40a088e304e21dfc3a0810f02c646943dc4141821a02d40a0813f0a4a148447387e30fb21fc40b18259010e05c49be8191059e1cf41858721081a0b4c2028187021209ac13d8bed175a2e045b486e1072e0c0213dcaf717062dec5a986e1100109ae58d8af715f505c605a810d0282239c3f88259010e1f8c3ec87bf027e0b9417a83230282290c0b1851f0046148c01a8521059e56fc0b886b30bde17b49a181f5053d05c601185210d8a57644f1865b01620cbc16e86e129b20a2c7b8836f1b8d04fe05a810d0aea148c2b6852108ae05c413588e705be0b941e28259027e1f8c3ec83230656058c9fa93352bf2102c26a91b92b5240ccaec824d98122f4c33d8aec827f02d413588e702e20b7c172872b049a043409f83c504b21a8422b85210fc60c8c1958163266a574416795bf0dc25364145836f04f62db2175d0eb0aa2436a172c023005614841f342df816a09ac473824d0d4205c40868525006e008c290937d2ba227943f187d90fe228f404982cf2b7e0b3439e86dd0dc20c2c39094d9081a10140c38109055209ec1b7828babb63ff213dd64708e22d4a135c24d02e2115c2bb88e30efe09c40b1826b05ca03c2138c8e323c909ae011802b02c603c404a842f0a26464c087424d82e2115c05a810d0aea008c015856d11ca23a41e38259049a45fc1388095085e144c13584cf099a1a6c060953b235e02bc32e8fa1159d09c61e9812b08164442126c0b502e2239447483c704b2115c0868575006e008c332824d04e225e404983d3059a13349cb87e306b509c62ba866511ca23a41e3851f004600ac01a8095085e144c6f393430bdd096607980f10fc65932126c0b511ca23a41e3817108ae008c0158521180a2fbc6048be5157e2044b128839143e47244918b99099a491c2898a89085e096404a84a11ab105c605a810d0aea0504474827d0cca044e28f85210225050628f852104fe1b04089c5ef1d662792086c51f0a42356c086817126da044c12582710b6a238c141827f203642d41228421083e11dc1fe4113816a4d7408681710fe24db46ad80230056044c3f787e302c6290c078824d2036238c9938d95143e28848e489d705164d04268814108ae491c8cd8512828314a44248a7702822cd40578420849b14a440788490aea00d420f84bf1076287c5108a2b2392275c8b9930d14fe19ac59a80af084211dc12684f12682095c120824524c606aa089c10d0fde04343f18d5b016a4d74086811302e21fc49b6880f1092058c41c8a1f23920b7c39e830b269e511c05a81711ab64db4407810d26ba044c3f8883902c603c450f91c905be09ec16742df90921cac5f49505070e4d3a13dc0b502e2356c9b6880f1072289c4a48a1f2392021c52c935d1092044c08685250046148c015852116221cf404a842306161c840b0934f081a0b4c20484c90f3e0ddc18488a327ae19ac33c86770c2229d20b8c10d11ae09c43f8817084e34c9c05a935d0a461484138860904f619c45e58529176909ee29095d901c6577a138c5750ada0946aa8869482e3043446c88d7022602d40998cad02bf4c9c434935d0aea14542b695510d2a057c7d78f8b1f5a3e447d583390b2219c43368a57284d057e80d80370046097412d8255048a10849a092cb092a10d452382cd06b63ec48b58fdc82671494291888a82271f64086c0b526ba356c2bb856d253e0434099901b083e12fc08787890f72057c294936b143e28848e4895b1142211c4298113148e2dd455a8ad11669057e25f841f17723b9450f91c9114239544238ab502262cfc5bd83a108da2902099c10f253e356c08680b511b604cc6ca8a2112b6289c5058529264e15b42db85770f121ee48c995550e820ed43b286e1093e2cd44af8877022209145ba83d9084104ce6ad810d016a236c2b685b70aee) (q (ReplayFast.packedGroup 6 0x2d429285230a42070c15281a31066474439f82991016211c16f88e70792216c885878905ca108c15f9173129658ac17383fb17662d44b5c8c6a85cf108cb1583fb13d90b966038bad16922e54b5b845b1142472c63542df80ee0a940d18833071e149429180b50386202c42391d105321cfc2bb8023005615b401a8521076a1ee4390840d05a6016c04a82df17f6301c5b48a850f2a4e0404485511b250b7e211962b12960afe5158840854b02d403b81c3022215dc29285230ada06dc57a8b1b16462c5c419873f10160a944738b1f076a1d9c3dc8a1715f10a964238b17071e216c57f82a511b60ed45868af90b624e02152c4c515ea0e3c292852107922c0c885841f08b61e2422984ee8387149428f83c311ce20ac18e8704836f147c01b802315ea0b1c58d8afb2b5a2c7c23d82de834704440188077016a15dc292851f006e008c015856d0a420bd416387052d7a1cfcad6880d11ce239414383b509fe1ee4390844f081a0b4c0db81a3012a279406f86bd03aa081c9e48abe836f148429282f500ee147c088803700460b1c39f80b50ada15dcad688e7076a1ee439082d3081a1c14418880d006a04ec0d1c38f221e021c07282cf230a070a088c0770a4a147c29181111056202c43e88a500ee044441585250a3e1df405a81a311da06dc15285210e0a0afc39f856d0aee0eb43dc872108121014169840d0a460e3c405885b10fa211c1a382992c2a00c4011802b05ca1adc4f28095030e04241738b1b15fe2c0c6a98afa85cf0adc5d68b9d27c22d6a15bd6b708360c0c4a189472392260415b89ff2d850b9629085230c220e3c4768575004600d436280e501a6062c123813b214e052c15981d52d6e3f541ba42a58a42039c07089e4836f02d40d188ed00ee1494088882b0a3e1df438282bf006215dc291856d0a4206dc205840910164a9c43e87b909b60d7c15e9657054a1b0c06a89e4857b15d4291856d0a4256a2152c077022202d441585250a46202c43e81a311da0a9436242b385662c1a152c0b500ee04443be96150a4a20ac28f8705057e068c0db856d0aee148420492a70f72136c291840b0c22052c01a85751016216c0d6803106be0e0443e86d501b205c4abc810b19620e8c1528afa82972eb45ce8b9f1766052c56b41b7816a068c03b81111056149428f877d0e0a0afc39f80310aee008c015856d036e025451e82bd2da21ee215ec8ed050628f42928523006a1484390840d101621f442d835f015e03648a891190d890ace58d8b0916462b1c0a5ccdf02950a8e1cc83a316b50a865838b9d072e2d720dbc521036e279408880771056149428f877d0e0a0afc29185210e7e1c84405885b006a15d4018835f015e06acb26887d016a068c476961500461adc36196a102e2229409c82412af2090428f85211fc219743e18a8d05463c120dbc0b500ee04443be882b006215dc2b687b9036e59341af41b78a4a147c38282bf2da1068e03b8525022220ac28f877d0e0a0afc01880b50aee15b429088db077e16dc0b181a3254e1ee48c996d083470efc011802b0a4210241e983e6822300c403b80b511ce239414383bf02220ee415f8bdd06b5044601880b511ce23941df8133050e01dc2bb80230ada00d4290873f022a4a9c3dc91931e1a06dc09d8111034609c62bb85750a4a148c2268867101646a437d835a834715d401a81a3034d044608886bd137d06de1df81330aee15d42928523006a20c44058867089a0e0c05f8a87034d04ce202840916c904562bb85250ada14844af92470f72574a018c077016a15dc2ba813311ce239401881b7090e219c14382bf0a1213f478681150a4646a208ac49d0a4a147c08a8704836f0bd4473850911ca115c2bb856d0f0606dc406883310621bec39387b305420acc1388bbf1802300c5bf8b6715ee52d4264948a84e3115c15e8bf717f22df41388b40857b15dc2b687b30f060af46048b6d169a1e441ca901c857b15b42bb87b305ca1e4487b8767166a0af459442e58ada15dc3d98b6f16a252d43b3839521210ace9158a3d07610a862b685770f661e0c2908c05180e2ff45fa81c310921e4443982eb147216b4aab41c3838630120dbc5770f0614942b6852107ca0a6416083230e4e56143d982a1144a30146038bfd17ea070c0db42a18ada15dc3d9852117062e145bf8b7d0ece06de3c890db0aa63682018c0b50266239c28484fd11ca0a1c03b85770aea14942918031093a3c342438867101604564068831036e008c01a813d0aea199c6028abb17022f0408a933e836f121c24e81b716ea2e0c5b88a9b1dca192c17841b7893a008c01a813d0aea199c24381ab08ae147c57b93c10832287c510897112b6275c1508cbd1dda06dc5c48bc52cba11ac15142a1953e2a9c55f85d5153900c605a813311ce142428284fd08ae01dc2bb85250046148c159873f006247441f2880d10620a8424480b10b722cd45a48b29152a045457b42a18a460acc47285770a4a15b429082a1081a1c843dc8383147a058cb2680bf0d6e16e430495df16a22ce433d8aca854314842078ea705a60e4416f842314de289c4a482e505ce0c1c18082a1168e0e6459342a1a30e0a84a418b7086032d448be8b8485cf154c17e8fec85cb534c13742df963e2c8c57a8afb162e09c642487670f0109be2908171a0de) (ReplayFast.packedGroup 6 0x42c51e8829085a0fb49b7811114861fc4167817700b60c6c1c785250a46202c42380370d5a0f2436a872506f2024435088c7012e050409f8b4716a22d0459881a3286105062908c0918022ec45fb94170f22576a09fc47f2045025e55f8a950ece2ae2048c031090200ac03b810b147a20a421683ed26de290c01b86ad0e4a04443f89531059e05dc02d831b0a4a148c4058575006a14844759167115606ac12095d9012e02445468c6715462ab41a1825515410446a98803110521494291880b079615d42b6852110aa234cb3a869515862ddc09f8aac821700c429285231052202c2168577021604441f683f7058221ec3c24111806215dc65587850e5e1e0a085c077006214942918829101615dc2ba851f004600ac2b68521021632ac92b848b06a6219c2dd88c7118a22ac45686650efe1ccc04a9531141a57640bb8243022204ce5548aad0ce62a32088cd2d061a0a42086cb09160e2a44586857d049e2b1a085c5250a4620a4405842d257e131a03bc031004602c403b935706ae55aa03bc023016200c48f585250a4620a440585770aea147c015803500ee025409b84f710ee122c43388c72a6d01de01180b12c2a00c48f580d70aea15b404981770262016c21082cf2a62406c03b936d0cce02d494f88dd118a4c9c34a830d19ba096c7d240b58ec62c445dc83a30c96420203bc421006214942918829101615d401a88d1111621f442d88d3253e06ac99385b1022900c6011802b00ee00c43f8810b0eee1cc43f7810d2c2a044404a80b525965b72086c10d022202d6018807702161fbc39888d7016a008c0158521012a09b4aa8911904f5044601887ef26a9043601880770fe2042c3bb882b0e625a6c01b8023058e1fbc0b187d911ae236405a85750ada00d4521810d015e4f0c1c39159022213841288148822b3d6c84e41118062042c3f788d70221043e0f28c12821700c403b873100ee045408580310ef2585419786d5016a008c01580350a421fbc3ec89e502c60b3c04a9531026623a4350810f050602bc0a0814f02921acc15d813d030e1014201838b034606de290814b20ee43742ea82a0834714844fa95da8297578c77c4149806201dc2ba80352dbe4edc1204141815e058cb0a85750a4a147c291856d006a1a7c0d386c50cce20c42f9870502120a6432e8ae9102a2b3a099d5310aea15b429088e305020b7208ac7f10061042e0188077016a15d4011802b0ada1484085811511d216d44f287310fc6025451e810f2a620a0c23c80b10d8a07d4660869e822b042c01888e30a1613f43f78111816a15d42b695510d2a00c403b85212bb25b7c12c410b806202d42ba856d0a420444a98811511c60f4c34a84d104b2042a08ac1112a6200c403b80b50aea008c2b6852111d216d414189e50e621f8c0878a3d059e02c454381150d3e1b140fb95cb02960accb59839d20ba00dc01182c70296536419f96b2822b008c0588283006e053c08a86b3026608fc698820109b6135c16381090292050482e8d1d2a9504ce0a78023016200dc0ef819f030e101421591b1058e052482e90332c950456a9786c4822300c403b80b5004600ac290811111d216d44f287310129044601880b50aea15b429088e32aa21a54085825904e6134405a85750ada00c447195510d2a5b7c03b410b8fde5762018c077016a15dc29280230a4600ac2b68521006204440d1810b0e7e070c47388e50f060a1c09981150e4202543dc91932dc609bc5b286b70d7a101c21382bb0c1206dc15280bf04ed0a96152839f29010a965a88b4d16722b2c0b98b348387042c0d18111006201dc011802b0a4220ac0e18b9728720afc4f282a52d250afe085873f0a4a148415f910b0f120bbc03b882b0a46008c08881c3101650e442d8847034600c405a8575005615b401a85ad0b6e1adc36188db05ca025406680d9085647e45a583832ce606acabc84b715222b0c17396b085cb1484291856d0b6e1adc30488db0d86042c39f82bf05de01dc41585250222070c405887d10b62e5c0d18031016a15d401a95df02e20b948d882eb035a55e2175c2e715ea0e8466842e787463e6a172c575006a593405f81ad214e2a3c5488aa307462ae215fc10b00ee20ac2928111038650e42bb8b970e7e068c01880b50a3e15b429087b90e42087c206840907de0a942db88db057e05c49458fe105bf0ce481142bf8ada16dc46d86c30d6e14942918023101621f4a1c961b10b60a642ba802b006a021c04a80cd01b247e41239673035655e45488abb154e0a8c4098f08854b008c015852113ca02540bd91f92db9070e085851f195a56b2085c0770a4a147c08582bf021600c403b82df0656503c0498577016a068c0888575004600d447388e50f06070c1528287147a20c420584d1099a04ec0d682bd2af20b9435e82cf0cba2b2c3b38aec85cb008c10086c50162556441f8b4c85bf042c03b81a3006202d49e982a50a4a147c15fc82b195a1c12152c8e711ca10bc5b2410b834604440188077016a148414c86fb0dee0c8c160832103860a9447682bf04de5b8c35e82bb2bba375417282df02162ff2172cb9d0baa050216fc2df144a11645cd42df96fe0e8459442bf8d862792152c56d11b616dc0b196690f4e03c20e1c8e711ca379c5b241a3822215dc0d18cad0f05068e1c7811100ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20941c39503025228340fd81e5278e19740db8ae70b622b7a03bc0310a422794011802b006e148cb6082cf012e0254a9885251086202c02d85770aea219c03b88dd22f22094246950280ef15d42b685210d2a01dcaec819f04b1042e290803113ca008c01580370a465b041678097012a1494421880b108a016c2ba8035117a234c42d8077035a077c9e340978a4600c4b6085251086202c2bb856d0e5a1ccc194873522f2235445e88d3111621f43d991d902bd00de018852113ca016c011802b015e00dc04b810b012a4484194900f02c5042e08880310a42149429188431016016c0578037012e15dc2ba810b0922219c45595d9115a22a44628845005615b401a8115035a0304453813f2b7e31747ac82cf237e08645768ae70ec62b8208ad3c7029e04ac8a382428223148429180310a4a210c405805b015e00dc04b85770aea042c248886711561824aec88a9118a231c251849d08ae27944228023005600d41d68a4301de403c05f8095277e06b40c3813f021204ac83b810d022204545d18b9f0ce62b5a08ac3a308362dfc5df8bdf0c8a26e2088cb0d161219cc563410d98022ec41d18b1e8217016c057803706b200c401b956b00b602bc04b83bf20463e3c01880372ad6148429285231086202c02d80af012e0efc085900f071e2794065802300560254a9884c70daa1f8c3ad832f108e06bc8b38aaf022a446435086c52bb209340868110827f1544aed95631ea2518c7cf4111abd656c2086c63b0a425764adf851f021a375c162881910e228e450587cf0aa23dea086c1610a42084c5608ad7159e01cc23890968217016c057803706c1025e2928523195a222c1b0403780b602bc19780310a42149429188431016211c4f28575006e008c015856d05320c8c04a9531012228f41678a43071e1fc41df83ad068a286ca8182cd0daa1c9404b88bd11a6216c43e965f0d2a4424853931f2bb2091c25b810b2a7e59e49f582b682172f7c5ec8be703465ad204bc52100622794191805b015e149429188431016024452183ad005600dc0118095068a540c166872505e61b542b68a1b077e1fc41c78a3d2b7e0b3c0b08299065e21140d785770aea025c0bb840f115a219c08a8aaf08961a8415e81a32bb23d649918f7c812f02bc19785210a3e42d42ba85250a4600d42f993c72212376433091670d42068c84e95eb28520c144a2894b12b6283c3e694b516da2d6c2428b5281231bdc263405b806215d42928523006a016c41188bd11a6202c656885b035601de2ba856d0a422794aa88a3d012d016e03b85770aea14843f187830efe0cbc36a80910cce173c162805b2ac638aa02dc0310aea024433288c70aee148442185250a46202c43380770fc61dfc392856d1bde4fbc47089e5004600ac807809523f605dc084863b108a1d6c02d803701ae030c1c382f3081e135c225865d15da2a3456b8acf08265212048c521006215dc03b87e30efe1c9436a8783065e2794011802b201e0254a988843108a016c2ba85250a3e148c01a85ed027a061c9e3840b081a069c405810b01ae030c1ab85132b7e0e0c138844d118e22ac8c7810d2bb20a8c44780908217148408590df1c42432c4c98ef0821715dc2b6818924ae075203bc05b006215d429285230a42211442182cf13ca28f403b811101ae1fc4890880b0216459c08a88e102821b1409f86670aa2558c2e78f9f212e0d0c0e582c52bd61d8c55f41418aea147c011856d006a1acc63088a523c104fe29095bf13ca00c436295d923f605dcaf78575006a069c7ac8dc904322a3208ad5310aea15b42908695053e23aa088c0770062016c29089e5147a56fc1678843108a15d4292851f0046148c015856d006a202c08588610222427483b81150cca554434a88a52bb204f412c9289278e23ac39a8094822b15dc2b688dd11c257ac3e18115074613aca148fa70e5a1eca08acbb116e611f45514111806215d429085510b123e7c84b906f0f8e13acac890cb0cca23744708baa82171484adf805b006215dc2ba851f004600d40d58867118e231445588a90cca576412088a5027a463c04887c12bb5024684e8f59022a30ea03bc5210062016c4f28a3d059e15d4011856d006a01dc52180b106a246fc04881ab095e2324470810a8123115c01888430aee15d429285230ada14848b384871016495c223809111ba042eaa880978d2a57641208258812315dc2b68a5d0a4200c44f2884300b6147c0118523005615b401a8a1b0122025409a872d0be6406c9ae934f08420914776879b04ae3aea048c5210a3e42d44f28525012654c439d8721081a0b4c11f91192bb2064437095b30516536413587c316fd01de22b803100b614844f28a3d2b7e147c85a82cf10861494291856d01ae1fc41948509224212d4257880b2a620eb41a2960122ce111c50d91bf0e761c8420682d3047e4464aec81910dc256cc7b8826b04262b3a02dc52113ca1494291805b1116016c03b810b148628f428f8523059e14243f891210652283404884212c2a025a048c5750cce00c429285231052202c2bb856d24ae115c4238189235646fc9b6901b253e45e43b1848b16222e3c5dc8961130e510202dc077021628f40188829085a00ac1f6848126de05dc098805b02220244b0a842126da406c23b9022812301dc01884810056) (ReplayFast.packedGroup 6 0x4c82148c5e50df252b2145c6f907e50a1e19a800a84fb286499b427b823a003489f42778fc64c6a138c0230e9e45043e88cb7263509be1a5847883871f9c6b48713038509aea088fac84b706ec62b4259869e5022128c62725f1093e1979644849b0d64a114247a9e63c42122c1d712cd070e011874f0b52028469a929c836f21ec98e41ab8596008414988351015068e3d784dc833f20d421483f0833712944b141919b0a032c740418b923e55a20c4c2190b2607049b14173a102037c71a417190624a020afcb6b29f647fc572872722ae5a320acc61b1465052e0fb941d013e18b408f4149ac521c542b54145879e55a475c4141808614aa09ac5cf1e71047e01180ff00b24e2c0d39425048e32fc0a78159268647f409a411b823e001408d413fa7fe4b5a08ad24d113248da088c099189e51c2086c10d03663d02086d1f11e2102de28588ee816b12741ac4091806e3f2402dc3391fb100de19f8c7480171d14005876c806b35341b64031839a4592015c21313a5008e8c0851f0a4600dc0a0803100b604fc35e91c3028215dc011802b00621cb42b68037027e231c3d9805b0d7a1adc36180350efe28f4290814b253e4d743c890d121ea3ebc8788ea10a7a150456e402b804615dc01a803702821dfc28f85230ada1484018805b027e1cb446386b70d7a210c3d98fe10c1217b40a5929f26da4d743c8876326ea4342011c141006e008c2bb80350efe4132011c0370282008c08a80b7028204fc01a8111174a00ac0a08beb0746008c08a8521006e00c4291949f17962fbc0488161108a15b4141805b24e6062c07280cd0d6e3e2c840908320de39dc05a853f2759024601181150a4200dc0188523293e210c01a814f165e04345f78bcb15c22ee404888c702e64d72048c03517722f2c01b8bef0aea2f5c04886610ce6543a08ac0370062210c2ba851f0a4617b42f9812b02921992086c037028202de29496188047050401b81110062210c29185210046182459788ab11d61adc02d402b828200d401b80b6804700d40a0803722f20444018884300562ec458f810d15122fbc5e9841b0dc205140118303129223cc2928523097e12e49b08c08804705040888037021a2c7c16b802316d900ae01a8141006e00c4421851f0a4615b408a802b0ec6016c93985ed253d00ae01a8141006e45e40888ba517d62c445e583a3028a057c5b08023875a008c0158521012a05c20afc1110062210c0a0803517d62c445d283a3165e15b429083651436057c3ca8bf1118e04fa0afd0d10aa637ca0a5c035177614a45f44141806e1fbc02d4035806a1cbc0184035806a15b415d92730281052635e805a806b00dc2bb85230ada14840a080310e4a1ccc09f88c70d6e1ecc304814b006a2f4c5fb8c01029230220a5c5770ada1ecc2908b1716462c2458981498f224dea01ac577028200c4392856d022204fc46387b30d861adc93988430b5a052c597884702be00d45ce8bbb178e0524a184035887a148c2908609022206245fc8ba7179a12fc1d196b102e62b8c01a879516c500d60888ba7004600d49a28abd14fa04dc55982572b31062629185210c1204440c48b9f17aa0e8ca1841898a2a148429e90d11f3e432c86687910b221e2c32586410baa296c561896b03363bc44818f5128ba077c710415f8a46148430485770ada1ecc5df8c03179e2fcc29e817321a2432c57394b50c962d9c55e8ab8829715dc0188037027e231c42185750b9905265df83a31739050601b805a827f00dc2b685b700b504ce45591a8822b2a0c3b18a7a82230444470803082270c647814111806e15b4018805b11be16da01bc0370061042e6ce80979f5a059c7814037806e234c2b688d10b6d01de06e8e34806f025c29089e50062008c015810b012a10dc01b80d510462cbc42d85750a3e00d4399887f10fa01dc1919337114a06ac3438420821700dc01885750a4615b429088d304da05e434d860d04f5025e018922900b501de01b827f04d2016c01885750ada148445e869b2aa209ea02dc0370062008c291802b00b64d5404380e101aa01dc13c8269012a210c1918733201e1cd4167917906c6115c8f99341203611cc12240918aea15b4455869480ef01dc9aa8037006215d4011802b01220254191956b0b76064c75940918062016c03b88290a4a148c405803726aa03842ba851f0ada14840bd826d0506024c50695310b7647ec2408697012257641678259118a459c25882c308424db480d80b5253d01de01b805b26aa035401885750a4a148c2b680350a4201dc0bd826d050654c48fd81a710861a5caec825922ce12bc0de813280ef008c0159355012a00c401a813523f64f6c290873308423bb40a5405b806e15d401180350a420a1c140827d0cca142c02d813513ca09f40188287233a15d401a8273034e19948c180d50e6606f4210405b806e142c13e8281006210cc011803510520fbc0898136806f016c01885750a4a008c291802b0ada1484422884313ca202c01b96c1147a0b3c04b80952a62042c06b87f1022201dc46a88d31116216c43e83c90d2a4d1485341118a4a148c40588c9162a22a445683c922f20e34412840d1171042e290803113ca008c01580370a465b041678097012a28f429288431016211402d851f1486042c03b88c71192231445588a922f2)) (q (ReplayFast.packedGroup 6 0x3a6c74f87c729c9006600380190436032412c8308843709646d440bb85ea0e8ca848094800f0fdc1df83f5205e4d2482691ff000e40543e38583067647fc37486d500ae14bc7df9161008e242c4818d1513f644b4350876d27961d0c104904b0c4e16941748697116a05c2003d0150daa01cc3c4858306761f1c7df9161008e242c4818d1512aa250489680bb27960d9c1b5800704350feea04950d11320d621fbd04907ee0fd41df83fb20c64d2484280730b063f3ca178903225a265405d93cb06ca082484183ef8b4a1f644578a1b0f6a0fbc1ffc70725a61a7a1fdc3f707ea0efc83186a30c2a01cc04d93491f9e4214023942f06820fec0c489031212349c76f8f3f225a162c4e5875d2bea19348e98f7e87f71a8c30a8583008a074ca2894e925fe453448143f787ee0fd41df902f26920fec82643fda9d23b1a1fdc58306761f1c5d08f7f07f60d948988911120a5144a1780ab1d8a40040e08b011e410fee2c1833b0f8e2e847bf87d91f7e4584481912d2796082482592e124a50fde1fa83bf205e4d2482686a30b0634540238fbe85d301cc896899501760ba49e541358daa04d21fac2591bf50fbe31792af23fd0efe2d68259016603b210dc99500e614643378673043630dc1df854487db18b497543e78672407a02dc03700b50f9630a86a32a0e53921ecc0db1efd0f2e0648e6c878b20cca5643bf8e8e1c321dbc0d51efd0a4e039829287170d2c0fa916c84b3029412c80d5071109c62d28270870318c415b43758b4e58fa178c6f71bd5096600c82591bf50aee2d69526851b030c73a42718c621d5c15b4259a45a0eca126c86f194e0e020e1c1671b7505163a787d103860b5c126948f05e100666fd82bb1efe00642a8838b028a0efc12c827100e61d6c1ba904b2bea5a3c48887c7125e17dc90292cf0bca177c06b805d1dbe1ba493092af165622a443e924f1e7e219c146951e86eb017403983b72bea5a3c48885550f8e247449e85f7240a4b3c6bc86d51a96173c137804b06ea408a1dbc5551b350e560b381c7079e3d841c8c1e7181909c603990b92d1e15543e3839484b301cc800968f0aaa1f1c1c84145871615447bf83b704e20f1404f8f7f04b243ccafa829112222474497893d0aaa367490291ff259e3c0c36a86e90b9e177c595924f101649847b182b701ae42140a290a301f611244548b24878b02cc85c90bb0d4e084cafa8915127215546c2805101ae598c831909524be55dc0e38f4d02963baa138cfe7200609662d6827104b24d2407843b78aa20edc2aa83c504e24d246a143b7a17609c4740438b8aa249c48174019857618ec7bf83cb0aa2413c1df838b003215546b980d720290e561db8d8487173f9c1eb838b0f820e541ab832f100a3f721ebc5551ac90f4e1978479006d0a9e740963920c50a36224835a80331d143e080730136146419a836f22960d5c3239687051a244415386d90dbe0a748ed89a90032571442885be8797413415d83bf1efe15441e985550796035ca088d8487970f5c9a483ca87af3f9c6c280512cc6418c84a87c506de452c9f9952287a70f4c1eb80d7282236221ebc5ad217a4d2405980f087a70f4ca0890bc87a7021c1e5c0b3078f16b407843c59d3e030c6ce43c3a40a40ba1dfc39307110e8637a8dea873f58e46a14393818639b21c8cd650717035c7e74305813e189c2d382b685770c146fd8f7f0712412482683b307423efc1c991ff259e0e7c15d8ca520290aee8ff92cf073e1b5406b86a9006e41744fa83910716420c80e874305750e7e2e786d500e602cc3548583071e59843e3946f066a5a3c4d791db163a1db40d781c90e8645b404f835b073e0aec984811f1dad0e7e1cc8ed8872747fc36a80d707260e7c79f4393873e01cc35485832cc21f1ca3783352d1e26bc4d691db225a1db4898874306ca3cec1c98f3687430ecc826904907120e847bf858323fe030c96783bf0786173c36a86a90f8e5644a378335135e2c740e48e470732399a1dfd2cf0b9e160c1df83c381ae39921dfc6a928de26bc91f95671c990ee643786a92a3226bc91f91db258d0ede06b90628767154481743b1818639a21d0c0c31cb10e7e3549641258a4e94ab343998bc646ec95743958f8e589c00543938fb2494a0a2c04b06620512009c0131d710e46437805d259e14c42e786d51e1e4bea1c6cca501e10e2eafa93a529a90e262aa8d72870321bc917437981fe0ddea1282bc86eb0cfc0a2c1c702890d46957835086af452c1b792d086a352b4b5f92cc869f58e46a2434789220f22195c01f27c50c6606b8e34861b059c77f430ba3524c4a182c551060a0c249a48551060a37d2184c5551a750c161828307a69240ba182c55526b63612180c7130ea10bce04e93f885e322643bf42eb86a6220c3c242e984120d9496a4023804633b2173c02325e50b8601182e082bb008c0ae42e58046312216ec02327b90536011814c85af008c8a042d380464d7a167c0232b9d0b3601185348597008c99442c780464cb2161c0230f59048e01181228583008c42c42bf80460ba215ec02327110aee011913c856f008c2bf4039804600e2159c7450f8202640238341285e486448189052d161632152d3491f590a8e319960b19050a861a486f7298e4a8414fd4232785093601187d1228232dc12642939426) (q (ReplayFast.packedGroup 6 0x94a48802e8313059c0349670805f02fc01780bf004a05169ad8429292d02feadc8025017e051404f92b30b421d3c92a87d10485051605f95b9004a027c95986350c6e1d3c3e891a9028902fe05f8025013e4acc0408188817f009404f92b30c6a18dc3a787d12352508c3bf809f256602bc3e9874f017d0216042842484871c5c0c482ed0849069690986a319b906262d087171bde153c42f8638828b1dfc0a28887297d05162d0871d0da60a5421240bf8efa221c2d094bf143a1c74369924b0f6e00cc05f81a4804b009481f402f885211fc6c5402588fe10a401780251b1500be017845d004b06242d0837f004a269a017c1890e9e090c3e88145005e0b3c1fd90b4859f10a43e8874f187a42d4a8686f5281a115484b8e87042a3bc462b8f50805f10a40c482430aae1f443a790cd059e0074017902b2a1a1bd444988810a660c04a004243831211fc12182d701d90dfe3a782b7291e0e7a16bc1450311090e61e82430aae4954b4483652c3e489c481912d2c4239a2121c5a10fae24ac1bf82d7019e481c9ef84df0486056ca514491abee51220c4c1891f7d0b5e3eb85a105ad06260c4904885af0dfc16b92070d224f7a0c4c18908fe35ca0c4cdfb092a11ac24b86a30c2a49541b285a10e2e37bc44e804709221f44b4485850aae3de473480692422062448889151e5a24144ea945113b202a43418ecf203e0cbc10495fb25b1124630a86a30b0a504c48189b509224b9a24bc46b0b42155cb4487171bde22bc85c4495864a11aa248c5f90cf9123e3548ddc891b01a4018448b808a3b02244d443206d121e49b8935125e44b4a3344858b12084c353867e88ff510c23544798666349a213c053084d11d602986d1084d108e21191fe817702ec1d2446984264e721eecfbb08d237da0edc1db00a605ec9cc95ff238203fc9a1822504420f74a9c871f081d11ce1988df086b30d643c3446d826e491417a832a88d710a481b4469867a4082233c6a30c2a49dca7244658852430222fd07319f23b7222ec4291bed062e2c285891d1505d602f83e303da05d4a3d4143879e318c0a1818b120d0fb60ee83ec83b301540bd91c103b24e641128c5e88ab18b4298852d003e197c9e14453808e01147614293852643fc002931088a30354715444784264f9a221c77f152e1982220c6d5262505760ae860e887b03fc0ec9336886b174c2ec89e68867590ca098f108853001c81f4427814603fc01c4425ad061eda211c0a327560ada210c5d51b75107e1a1902488330444a6d4405a2860062031c0a301fe018c1a283e3080a55f43789444881b07046aa43b386a61032003c3b3161e001a206c6f713a110168dd941b29c10bae98785eb0bc64cec38082ea87ff07340e590aa84a305ec12843f782f64bb21fac5e927290fbe2f3848f24990efe5958dc2873f1f4cb0243898c3656920d4c1db089206a21c0c01f27d10d3e3a9838085670cbc64a419983324f2a003c00707e90a9e0c09168800f15440038fbe8323351c9a48ec6800f0644153902f000e36046b98073000e360402393650712160c0e693630412084ca098903225a44c41b282b326924132159c0472826240c4ca85830d520734a2487bf05660e7c6aa8d9b1b3e18cc1a7439f808e504c4818995209e0fbc8254389808e36041c48d8100e6160c0548d991216240c9a489fb225a26548779131279657d41b2820921da0fbc87896272b85001e00383f71efd0e261a08d7506cf4d24829434f8b4a22bc1ff87b4854f0e240034191880a3dfc003819106820a9c6c0902f209a54049a48d60854f001c0c88341054e16b41b38555069d0d9e1c780871ecd06462028f7f000e06441538d81081a40ba153c38f0b5a0a9c9a4839e8323011c7bf80a9120644b40c883891b0257d49e5820906ce0efc4c48d9a877f1f74898836500ae47fc29786f90bbe4abc93083bf0b4a22d43dc43bfabea412a1b3c0470152240c89693cb041257d49b28d8100e6064448289af121627ec28c8537077e367c6ce8d5529b644cc35083671a950efe8ff86d5077e47fc02b852f0bbe4abc37486f906521fc4359887d115658d434c850d09fe4a8ca3b43bfa1e6570c87a43898712032c736439f8aaa0e7a0c8c0470152241c48f8903225a242c4fd863b0132146485d819100e64d94afa93cb1e9a42e4104913313123bac85e81c5077d06462aa8190881b4d246b9440587ee001a08dc3cf03a2046a1fbc5552b790d9e02380a9120a26bc483891f0132240c48589fb121a18ec51a95c529b6184c434866f0cca06bc1df425184a226240f7960f0456183212cd0f10d4643d2003c55104b20d9c0038e0a87af5184a3c400786ce001c843836707ae15546bc43d787ae0d9c7e7804707ee0d049a4908487ef02a448589fb269247fc493908487af0d9c83143bfa8e2570cae2884d0db21b7c1df862524410d9e1b3902e877f16f42ed436b90f6239a1b3c3f51f7e0d9c1999161121627ec1c4934923fe1b5489a904c86cf001c8274309ac761dfa174c6a9039a512200cc86f242a485a003d0150032001c81782e90712015c2d480a10a5e0c2429842e985d215542c18d7301924d247bf904d06661f1c5d0904885d316a405082e907ae015c8ff852f06131be43748cc485d3160c1eb80c926923dfc7ff8ba92005001e0038e6c8437) (ReplayFast.packedGroup 6 0x525468a890b12061a8c4aa8a05225a058ca218e9b05b243c20ecc1211bea14ec81f904b02420764818833b01321f1c2c286a30c2a53945d094e90c5634544d78f6f1d7e00244828d8d269a02ac7f48fd90382076c78d41d9a0620cec3e385850d4653945d094e9135e241405581c10a7a03bc76781d91e5914f60648f788a7759a40908df5209640fc09090b70b0a1a8c68a803d1add115622a83808a73164c24645259c4e3fcc77a924f0a49141634e85cf06461bf400390d51c4e1a8c30a94651dea05ec90f937724f60f8c1978505214514d600390ce8a4b064c02381432145148e3538fac894f1614351862b1f890486090904c891b00f424643fd87fa401a090d03f02420f5a14dc4eb04c9048614d8121209640fc06191ff01aa1b5458794430b0a148ca3789ad225a14847b584a71f0d148e3e386a71cae3ebc1438f708a4339b496b904e853740fc14d83d7800e40da001c00300120f5a28fc1671da1144e003849d8d46432a14dc12100ba0a6c2fb86e909390a6e090829b161e07c4289916c8a2b11dc2388c8c8a2713341ad4455947e19e4889429b88aa2c3c090903f209617dc96786d50b9e131c3e3829b0a26119c0d7916d065e27d482745138f8e39bc40e800b20a9115625b812085371a8c82441219bf61154090903f0f8e412c2c2833b000e144c28a8f7f0d4e524c5d0862b1a2a26bc7f78005008a24bc14d8ec11f2a3c7228ac45501de127c0904513ad22048222ad04b207e115409044f3800e388222acdfb0f8e16140038455161e13cc3158fba89e7001c02b86a10d463fb4865804723fe481429786d510623bc42e785df028613cc84b450d86761614a3789af120a02ac68a804509fa05ec003934d03823cbc976902089fb001c76844558f8e1614064969108aa18ac68a8045288613f428692051cc212fc804450d8b0a345400487c70c56026430a8d8d1f8d13f672284bf1d91115602b87c706765a4403d8007010e149c35086a3209248148ff852f0df2139c2ef815108aa0d8c279d1f31a1511566878cf50ab6267c9e043838d4e3772090c12101e508b601e8d1484471c1c1c14121a07e412c58781211bf5086ea5191e7240d0486003833b0242088c6c58d6522c2242c48189fb140a086a111c33b0132001c3e385850a1a18aca378d151ac6359c4d780090c2a51846c687431ad60c9492d8d4106ca5652090c33b000e48c4485890313f62814090903704371f1c27e84cd06c62d1407683250b46528c2798cc722ba4cac111874308a904862c2803d1a2a1a8c3509231121625544fd833b000e1f1c8658fff05fa0e9c1b2822d0242086a116c3252c52481c878871b045a08a4a35886924b914363518d9884371614918803d120a345412c89af097e086a0d1c8ef034623b2122c1d7048903f6307840701f914160eb83f8848b53ac12240b78d82224405b44ff9fee050c77c44fd86ba2d0a27cc213139113de30a81cd0d4a0fe224ec49d01e113d60e394a689e7168c0508cc7265658a438a8707010244d4b4a86d506ca327498394e7277913c639b905f0e81050e0e8814289cf139cb468ae522ae153439291fe89db3a4416c90e289cf1ccc8ff44db8132397474c84db22c1138619d8df882a305440cf809489bb22b447644db8b224cba26cc335067637a226bd1571e71135600395d9216113366638192899745743d244c78e2e1684b3e92e6898b17dc96794a30dd213060c6817080fb182c203840b04524efc03e44bf9c2e0bd41b7833b19021b5439d870706da280450389051232293a25dc7c7066a1b8400544b986de0db225bc5a30102152c38a8b0f00ba15aa253c33513e91296a21908e8947242c502895512063a0c1cf90be8943001c866449f80ae47fc374849d961e15aa16cc33b0f861d141b785951902385c89f8a3f2296444ca9287a305b2537c03784cb13e11266889849792320b9a24accc72c5e168cb2d4479ad5652f4b1744739fea38a4315907488cb1bfc3bf44618b2a4e8222fc04929890b560249495289e0cbc0d787871f260b5222ecc55056d116e06b8e3a88ab563c7b2444f800e40aa21ac04f079e03dc21a811c885b0cdc2164431804a413a216d145292910a60238478884b2844913405b871e016a086c0a50219087e216821e87ff06cc99141578c4e055a0b6c25702d90fee1ff8f9686d7167c1b543bd867a11ca0c5c58303150e7e3e184f88707161489b438181363402170c63b086105b620b816c83f307e41de422f8eb608ba03cc07905c105be20b816e85cf026c51a42dd81460b72124c2e704910dfe17187b48643075c97f42038406118a164c38128f90096012846a853f41b4703845f20e10096012837f0fa216843a78717233e37bc37b92550dde230445e88c30e720a7c19082c90c0a25ea1bfc7d10e9e009437b877e8377372c0dd8dba859b4644166436b8c0e52da046c08d0d4e4222180c01f2add05f602f80a301fe2a940be42ed846a440a16bc36b263a239a167c17b204d0b3670883830f710a7e47788a926390a566498c6908b632820a2d023017f02fc67b8ccd1a421184692413d853e1e1a05fc4e31a3a33da017c0ff00be5a7c09e4025805e1194012809f0b420dfc0129491017d00be23f802f0852362c0128145005f009404f802f0b424acc31482cd073d090e432844e805f)))) (q (q (ReplayFast.packedGroup 6 0xf5c03d859f0d96409c90e8a190c0e0c5c396920b0a1e22cc26e91748aeb001c7278f4b1eaa3c7425d8f568adb167c0bd828904565a5a2adcff903823c7a0dbc7150e36143c0db8a80805b1aec7528227005a56da2abc05509a51556481912d121628144aa82d921911546064853fa13a075c19d853f01550946029825088ef0dbc3e183371222245c8ed895528d611dc1d4453f8a7e411a2a7ceab1dfa3bbc7258efb0c3614640ed45438a7e02aa2a0d685252914fe481912d121627ec94a8e972296431a10ac0d5042914f600390ca8a77001c868421580664d246fd80c90066085429d86c1111a48cc68181ef0a7a419cb3d8f3d16763b6a29ecd03035e420c360888d2466513c4818e7721fe3cfa29dd03f042a40bc82580330a2e1b044468d03246606bc0f9944f120614f47298e7d2b1e0cdc3a1853a8a7b513c48190ff1e6514ee98d948f088514867828ea126663d92112c5891d45085610a9014844305ec029853a842b0854825421f800e433474e90f509a6409c1b787c52a16400210ad03f0066009410f8215217a1f14110421580a605ec2c28007216e42b485e86a309a61f1410a42218b0a3bac63e90b6843f40fc01980250a4205ec0298007043e134c81b421f82f6014c02480070a7a1f1410f84911d36432c7ff8baf05ea409a10fc17b00a653b4aff82250442376c813821f28ed14f60bd8053000e3a8486890f1200a409c8b083171206581c7b2853ba9da57fc11282211a0d148629087c52092161435194e91da51486782958d21e112462c286a30c56124228ac6d50285137e74c8f5d21ce581c87444cb9b0e02aa253c9f5094e119a258c5930d4a1854a6a84b1138e1d14b4c44b184261854a6a81cf138e273c89689b52d3224ec9b3820f017a1a0c3a4826300e2511c264923a894f0cbcb5743f7911e418a153c1cd0d4e16145d0944907ca1d8400140338066405207ec0071c0d01e60f6817b01460fdc07f80fd1e164d4403c92ab22b60a9a237d443210d11a62b7819287d73e2c6bc81671dbd0ede003906e825b04b4a4a431fa886422a180c7072c5109f64aa8a05225a0b6213ac1e90c5a14ea019c033099509a619d93f684473a0425f90bc842b18ac7dc41d9a95e240c9a94033806641320ddc6a708d104fe353813e806740fc019954282433edc7504033a096058c81f87c70066001c1db9493135a44b481b94430a41024e22380b88067290c81f904b02c607640908033012606ec0b182151b524bd42e785170676012416286d51dce0c8ca21873b04463a8210ad2f50b9e36a419d82c50dc2397a049c033207e058c04981bb8aae350a049c033207e058c0ec81bb02c636a436080550f8e0cec02480a9000e242c4fd8e871cfa510c2698ea102f609e4ad18093050251ac10a8515194506ee6d48de5009202a4003890b13f63a1c72f8fb7016f510c7504033acd200cc81f81d9024206ec97a80b7104e4bd400390370492129c2f9424980aa05ec26941bb806640fc825824904ea09a402a87c709e6134c13c826d1b96385410c81bb188909a602a817b04d109d6003833b009202a44818275288612fc82742759ea252bc84b4249806640fc82581d9145a0924049c17b03ba1b04ad1826d0126516c1af830084931614124805504d3134c27942498d82077431694f700aa1f1c02480a91216240c4aa912d04d208241128249017109a60ee945b0512483c1954249863e019c04a4033a07e412c0b181d9024259a413a803303e61b04448850b11d60d7488b84b080670d8c3e38de50d82342413e8cd723de09a4136827318de308c67e803307d611bc50a8cf4806747bc5a18053266e00cc8ae82491a0a137c3388d1284fb001c04d8585043219bc7908f5127ae510c7b2427584ea535c0ee862d29ee4bd4448850b016e209cb04827d0b760d749e6427d80a605ec07f9351241251da13ac1dd0c5a53dc3e383631bca14f466b8275044a09cc13683631bca1f1c67e8c6f000e14fc7ee8fed08de01ec02980ff04f911be23b846f1a2233d444483f28a7f37943e3836318de001c3708d0d291a1c143648ddb10121cfc305956b0a9a33d423790968a7b0824a2d86c11a1219cc8ae8d048a7744cca12924925d9121e2c98621036a121a269c323204d121e243956c86231d1418844a78c52064a0ecc12103b242ec0ec90ef03b20484a54816303b23a7c253904b09a61a8c0ec853528863eb487b813f827e52aa253c4d303b2528406a904b09a6076409084a70a6a01ec02a86a3064602540bd8283050217bc0898d2b1a5e0e8c67344a783b2412c26981212936510c71c90f70f8a129a269d0e103b30764265c121205d076681f904b02c6134c0ec96e31cde1f1c0038f812072524ca2189ad20aa44b496b41d989a640fc0ec80d50995134e81f9543207e412c3e386150d46076428b80d507ae510c3628bdb1b1a413a265c5571b31125e2a3947f0995091648880bc845b23bc26988e483b3048482581d9207e091424b853b0b0a001c8578d830d4608b2122d03f03b204848258497048a14ee0038e1a848b1f1c2c2833b000e42bc351861529ca2e84a74862b1a2a09144d78f7f1dd23f9401d9093120a05ec1f195ff015607047a54497a07e412c0ec84f30b0a0124003849d1a29076e24b914a83b337ec0ec853b207e412c2c2833b0092) (ReplayFast.packedGroup 6 0x2a42c3890b120634544fd8110826f05ac08ed03f009204dc125811d05320154191846b2886134c0b0827904da0a042f781bd08ae07040e991a30baa198c61f8c9f18a2105440f83d522de50ea0e0cf03036e3c120dec2511d5e428c089833706be31920dbc33b04fa02a208ed03f0b1200143df8137023a510c0db850b037a53a48d194510d421a8c36a85ef0382167c365921d0c06181c394871b0e2a222c47488ab1166202c20783df106d070687a827d21e506f6a218ec51e0652e478241b780923864a4a8903120e44b448f81bd03a617540e0859f04a2169480181b7214507062ea81d3292a241c48f8903225a012469386a32142101487d81b7201506f61288f02823b1efc0248007010e56d4a4a8d271216240c48389090d421a8c4fd8955140a24b448f89cb0fb208840e985d509aa089c0de811d0aea07049bc8ea4823b17540e980490239089e2ea81d3000e56d4a4a8907123e240c8968049080a3fcc0db90da837b06f48514221800e3b0477b94b91de9087e8979112836f0f3c13d4137826e412209cc2591d1104de11381ed02f6014c81f8005027213cc03d82cf0e5648742a6859f238a45740978136827300143f1822703da05ec029903f075e06dc1f1832302721bec16441b7800a1efc024817b00a606dc167872b062e48742cf821f044212420dbc0070a6a06dc7f643af8fb200120dbd5b5036d096600390d7012a3fba113c0050fc605ec029903f000a001c1f290cb2886134c1678e190e5643bc90e85810b3e089c02494951a2a242c12c843d075d089e1138daa887b1b8412c827d1cc10f960bd8053207e00143df846d00f6510c26982cf14323864395843d243a15342cf915d266e06bc2878e1507ca38e2287c0490922087a1f2c86f080a0f9471b446da07e001c00287bf212e14d400384bf09e610160eb886f269a11b420244bfa486428c19d8e1288db14a48ca443ba6863d3c09b44218b3e4872167c053059d09f6485827d12051066481912d121628144aa84ed21c1105e26c83331ff50fde2ea8ed287970cdc8a280aa82d705ac81f439f88a645840538ff903a63b0a159c2b312210d8e8b0855a84931c1c90e42279bda12ec71f421587c60b220dbd495120e253c485894100a64f3c2e7846c800b0354002416b800e3a1a002c46b000a085403d859f0d7648742a486070c0606da0abc5cf0a2902561b787c522c2452448182f5225a0254033913e800b4054002903f042a05ac11381570a69089e81f816b000a085411384f302af055c2cf937100f6152430383632439089e10a903f000a05ac1e583d70b3e48743838249044e09a21b1c71b1bb60604b464249a8863b64b138c80844f242c5029443044712e4827411d8c3603dc97b92bb0ca6046408e8cd9082e25d4492944a837b0cec003909b073e51aa0b5d03f042a05ac0de85350d7601ec2cf90ef0c4e4dc411186ca837b085481f816b037a38740648e350c4e13cc2cf93711b5213cc03d859f0d96510c2a586071c761c6c6ed84bb03023d2481341bda07e08540b580c9037a0f5c313859f26e201ec35d85490447152c30386030e361c54287925d040b4a94a8941bd8a7a510c74d84bf21e105ae826816b0a16085435d903f07ae167c365921d0c0e180c38d87151a7105ae10a86bb0c7600142f7903f0f8e09242cf816b1c3a06f431982272cca530ca2c93710d362174303921d1bb61c6c38a850f0302103c92e880b108a20bc21d41bd8c7608140de8421195105ae31d87c701920cec0b5822304a30cec3e38517292a242c4818909120a27ec4e589af08323c1485281d30baa0062124c007212e388419c87c70c76485c0b587452bb615f20e0c2272b6d05ae9618205037a4942002c215000a05ac8d69081207e085400281c102f61aec28581ed051208c41158251076d07060029085000a085481f8b012db2382c003905d10de4034055890b13f657140cac46f20dd05ae0029085000a40fc70583f720c605ec029846f09a652e47e74005a07e08540b58195000a001c0bd86bb03da142c1448231045646b41289038800b05ec35d81ed0a160a24118822b000a094429a400582f61aec0f6850b051208c411582091602032412880071c42001c19d8004832b40fc0b58215032a070412486bb0a1605ec0f6828906c6001cab18e1a8493092435d850b02f607b41448363846208ac128c59f2d2d092600380c9049256fc73f4249867605ec35d81ed0a160a2410480070b12514c50290cb04a22244475889d147e576c8594195842a05ac81f8195038305ec35d81ed0a160a24118856d0a69065610a817b0d7605ac0f6850b051208c481f81950ada13ca0cac21502f61aec0b581ed0a160a24118856d067640fc0bd82150d7605ac0f6850b051208240038b01019200167a881c1032a00140068e870b124d8a09ac7c710de4d340eb9217121624242b489fb1396194c09a95a682d7085435d817b207e092c2bb82491c2a014c084866b21460cec3e38007010e05ac2bf8362849315dc81f82150b0638e400390cf04920cdc00390cf06c6167c35d817b021219ac125808702d61f142d2d21d0e2e43da2c1c215207e1f1c19c85770d7605ec084866b0496021c1af816a85b30b6486b416b9a1205ac611457f89a6425a2bed2170e8a42f22bbc63b207e085435d817b00a6)) (q (ReplayFast.packedGroup 6 0x64e1eb904d0fce58bc57e86f5069a006c98196672671062e8278183800e56e481b417f804a41320bdc063086505e62fb86e9259e027c97384c704e205c20abc7450c36161ca6d8d8d135e26b428e851b247e0674328916310da21ac4bb41558c2a5a6209cc7450f82485a09bc03d0f824dcc811402f87c60d4ca7081e1005e317cb5d94bf088a225425941359f6e4774889402f87c600ba096c3e302fe57b4a12931502aa103a08ecc7919dd03f63e1929506de27f44ab928281ab1f6401940c98b3e487403d8474812b1f0c1ab4005800a044408e8157005a02541db8005022204740ab802d20ee02568ff86e900ae14bc2ef80fd01922c3c90281f3269203543df80950316001c09a84f30c5604b47f941358d42342a096c62b0916345207ec1f301f647b204ad03501aa37e40648e6b26922c3c06a8227240a114c0548903225a4f2c10480570a5e177c8ff86e90df2493c40581a91e6208648214079a49e064a016c02d02ae03542798451005b01e4016901280f300b40ab83b6805b055c1eb802d02ae4302016c0790192055c0889349023a035400280fd06461bf404a904103821f64016854f08324b2207ec1112692026403c80c9023a03540028227025a03f4096839f120644b48a583af208d04b603c811d03da05ec08880570a161aec144822b0462376ca3b832b26a103f674b8e931c961f6401692c91d323944846890280f3055c06a903f09e640fc08e80790646044437e80950d3a173c0ab80d5042a001408880c902ae40fc0c5811d00f20c8c37e80950f7e001c07e81351d1253a472440fd800a04449a4815700f21bf408e8323012a40fc3ec800701fa3bcc022813681fb40fc0038157207640fc03c811102ae4d2406a81830a0902560f6812c80f3055c06a8079012a03f404a81112692035403c8157075e001406487bf000e089204ac1112692055c06a80050f7e015c06483af13c601e41db8007012a05ec0bc8513219902560ed80950271076e00381350c56396a04ac0070a6a076c86c80951fe1076e003849d02d611ca03cc157075e0444064934901aa01e47048e311c3e38b47178da71c66146430a81da80f304449a483af0192055c04c807920da41f47e6907920fe41ec3a280470682162ca39407982224d241d7815704d201e4748839f1206126c481912d121628144aa84ed21d509a68638feb1d0a15548b0407982224d2408e83af02ae146403c8e951d2e3a4c30a84da80f30354113807904d2240c1b180aa84d344b48a584de844b38947118da51c4e05ac7144215800e0a7a0bcc00702f218ac7f741838a2614320bcc0070c5653a4760411d8192055c08e83b720ee047608e8157822200140a1968d02f204bc39191fe825f01ec2a6812f15c900660eb83370156242c48489fb139600620a1c73123fd047608880050f7e4d241d78157023a050c06a8b0f240a47fc70c86d50306001c7468e491d1e36940e888848287001408883af02ae047413441358a263a7208ed34900ae1efc003811d01aa2c3c90291ff097e14bc36a86f90dd2173c2928143190204d484d4143800e002c714413599023bdc0a18ff4823b4d2406a8007097e14d484b80071c42001c09a813721ae047400080ab08ee44fa0abc11100ae427410a82251d260354587920523fe369c2978e5d08a6055c725422581aa04449a482151d2e0ebc2a88da6842b427410a811100ae14bc2e78b0f23fe1b5406a82251c5508561d78111269203549028215218e430c29f8e1e842b044490280d5075e4d2484e82151c6638b42a08e30842b427410a826d21ca43ac0eb854284db085484e853f21ce452c13e8477015509a60c180d5269236a40038e8d026a3a22112c45309fd060e0038e7a8033075cad392e30031060613e8268828701140a14139800e04e2088d01501920442090c5850449044623f8387207e048402a811101aa001419183d709a6225c1678179050609e4140826d0e521c8c0c08183112211a497a88e90d9622cc8ab4183ab46060c010426d80f648742a6812f256109660038488842b0cdc94d41c189c24112096c17b04290486090812d01aa37d2096c0c9024239a400287e3000a11ac090811101aa0964a2190bb1c0a0d740e0812c84b340b4090c0c9024203546fd4121800a1f8c23f903f009211ac08880d5000a1efc2dc835d015207040908e591f8e09f47e241c18d8207cc23492f50a162244365921d0b8633fc25a87290e2a20d48b388e8822f0f3c0e88116825b03540968db90152242c50281c10b3e487438381ef897242f20e0c903225a242c50289fb0b1242f41c095c5147e444c33c84a2825b0b3c12c872b0841048602480a9121627ec360812d02423a7a096c0490152241c48f8903125a44b4485895513f6021c693812d29720dbc5d79113227e428c216952505ea0bdc006806f09ca0b3c20081c111f20f3c0e8944b022d04b6024863b049643dc85286e12a8e04b43a38749035e07740f78f650a42070421a89dd0d55096603d805302f607bc50c82cf266e1cac8ae854c84a30cec162422789b2105c718411181aa0442110c4bb1fd906f600390ae82230324088416b8b12539430a838113590446088902e826f4354a67811d920644b44858a0512aa0b6486a4111a09237ec00287e3207e012428b811d026e510c74f8ea10676) (q (ReplayFast.packedGroup 6 0x16aa09bc74527a2570a083c33f27f503c631681e308ba48da075c47d0561036e182805d0102028490285f7259e58a4a5186e90bbe1b440b886070072215c05f8106819f168c050862702b64caa00ec01d2029031602e8afd013e167c313932b240a17dc96786e901e21d640f886b510ae087200ecd73026e0074067844f01b6001c0628e8681b7076429e80db1efe01741378007030a03ac0f3942b030613f40b38fed09ea425a0ecd2050a79033eadc801d018a033a0c1c3f30bca0f12067c01d026e033c817853d0306001c743800703b259ac86741d981b63dfc075800700ba07dc648903c8307001c743800721a2036c7bf805d04de1f04902818501d6079ca8f83c109fa059cb24902281d713f400389db1ea1033e00e8137205e033c82480eb28223a7a075c0db01d648140c2805d04de036ca08922d0522428c04b83f31e06400c4ed81c7079e0e447b140eb81b609aa067c0eb0306017413780db245a0a4490283f3030a0f640ec805d04de408c06790051e0a079c0b384f483b317dc36a829100ba09bc91683f30e8a1f040ec90231cbe3a7419f938483b31f04034968f21423c0480089db0729060e075818321e23a6ca7794db135a44b45a790ec8307036c7d440eb8b3e017404f922d0bee4b3c36a83d9209209bcb6586270bbe4cac957885710ba02fc81180cf01d60cfc7df40eb8496167c4fa86a1296248e4303823f08120512067cf651e0a276c75040bf83ce4fba00ec183205e04dc00e80bf0a7a13cc0678f7f01d64ab4003950107ba489c483891f0dea5404a0680071fda3bc484b816702360e8413b85cf03b103ae7bf853b000e16b411e90ce817f007409b904901d602fa0ecc7750a59056ea01911a817f168c0508b0f240a331c24a962929464cac38a81d90eb2201c3ff82c110c6182c203815b07e2481c1da83ad095a02fc85141d98b460284663932b2c521c5438d94a3092a181c3ac82c1028b1fc4359914f150103ae82480eb2c521c542d180a1198e4caca519205161e1d6c3ac88070ffe0b04431860b080e056c1f89207076a0eb4256814481d71d6c06785a30142331c99596290e2a1c6ca519205161e181c301875905822174075904f0eb616b411e8c5b244e24144d794db0d423da466181fd0fe23522075ce3b0b5a08f46ee40b992162814180836c803b0f5c09b81d901724124313859f003a413205cce6d1bf62c3c2d680eb209e1f043a2859f049601a42c4803d1f7e30e41a0890b120608c490c8d27140a44b436a80b90a62140400d939a803b2bf4b17801d2cb507661eb813703b2089a118cd3d244d07667368dfb2092412c0ec823100d248147828e0d1f5d08c603487c12d1e3dfa0ecc231099a04841198b0f240a1efc3608511254a0fcc2d89023200a3c140ec83cf03a2322c7b2423380d200f490290231e0a0d0c0ec8cc703a2349c7b293630d420774a1094f70ce6177c30587f1196508c626687c10e8a00f436090230686076490c886924663cca113d04d209216b411380ea84571c0c39d42278fd61bd43468d6c844b0e0c71b421599d21992100c44715a907b629190f2834b45743058635034d06763548f8a826f04dc80a41938b5a1efc019413da25a04f209bc1371ae504f6109813d02a905661058158831702643e085871b1a0024a24413da36e522209bd02f031604dc062902f031604dc1eb813d0b5a04dc0678193047a3dfa09ec13d0b5a08f406790230272377209ec0cf0c76067409e81a5041207b471c8fad1e0605647b141eda946056cb14871b2c5e1f9c0d485c3064e08ec30541dba56a37ea0d2c13d019e061431d820703aa168c04080a1182e481cb1b837b076a0eb422694a30b9606a485181a508c6181c240831505960a2a0d4d62f0dea32243a0413d819e061431d820703aa168ca51813d046e08d4347915d057904f6b14871b2946168c0408c17240e0ed41d6813d034a5134303917b264a49fc11941a58b5a06943628097182104f657e86f5003e04f20cec06115fa413209bce6d026e027c1eb87890b5a06a43e085f7259e1be437485cf033a036c1a5838d071645b40d784670eb618ec0c685f103b61d642e28b5883b73eac6c78f60833b06a406d92cf0b9e17dc37c86d5161e1d6c31d82150b3e07b41138f11033a08040c6889b044906762fb86e9259e027c0ce82c103b5089e3e085870d52363ca8c89af247e4bec79541db8bee1b547888225035e076a112c7c100ba18ec058832f078253c4acb8bfe83db17dc37492cf0eb61e240f693af2cc908563e087450c760694a6d89f5135e0cbc8ed916d0ed606bc4378467214107b62fb86d500ba077c07f80b1065e27d40d293090b3e0dda0edc7c10eb601a431d85ad1e22186c7c88e3d2b2e0cfc4e641d7a9b649d497d41a9a6b641320cec5e306a104de2d680eb033a06a409b8dfa8383178c9c341a99bf606741eb81d70c7606a40e08fc3255a415a0d4c1a9255a41320ebc2990c7606a482581c18a221fc435d904d0b3e2bf400d85490a96181c301871b08f22a020d4c6a30c2a4134b1796ab0b9e06a467c94f507f106a60e981d71d9906762d680eb03260f5c6fd8b0f1cda3efc034803d0f821d142838587068230e46939219121a1a8435186490c8a18fc434936305ce0824825859f0fe223bc55b8bbd108647cc2e285c30d2d) (ReplayFast.packedGroup 6 0x3b206dc01d0102006471d409d8652167c90e87150e3601ec2a486030c0e100c854884506261d041b092af111622ac6234019824a02740868019202e036c197834102623f0206dc019021a02740929017003a020406d94db135e2414a1780ab1f825b5c0b8c131068a408a092c09d003a02046fe409d82e20274092801d010204343ad80a9065e04c44ef40a98132036ca6d89af135a24148ed80ab015257143218d7a81b71f042c380da82e31f0404e81250b0e007403d859f243a04340e686a92c7a0ba45d0818b008e0cbc30d813102af1b4478b84271d790276092801d010204343ad819d065e04c462d810d024a0674197809d0263007403d80810b5a0c6c9b786fd024f01ec2cf85490c06015c79c81ab004204c40c6409d8b0e1d143e0801d0b3e48743838081018a536c4d88a050f421e8c264812729b626bc91f82e11b8602741c48156824f00742cf921d0da2067419787070e8a1f042c38081018a536c4d88a050f460d944d791db247e049403d85490c06181c3ad80570146109c01c81271e721b54393824d2bca243a093c32f0eb600742e794bd02a205c44878509024d067600e8081018a05e6b1389f4824f12b40d084b4824b00740409573021b1d6c00e85ad01960434019c1270065043600c810d0b0e0492086c01d019600640bc90170f821d1400e96290e0e032c061807b033a536c4d889ad140a1e8c1b293b106ea08240e0810d238e3ca20e0cdd319d637120bcc019024b00740659086803304941c785ad01de00641c7875b0b5a050e019812b803a4b3c2fb807b02861c8c90f91570a99049e00e9629294601ec395872309ae487a092c01d018600643e381250ac2158c2c38e4321f23e1c19d86a901d9049600e80c30032049419d801d0032030c09287c7024e41447c086a70c565a447e041278f8e2e847c387451f061a8c0018d14824b37f4b1487070f8e3784a3789b1135a28144da8e030e8a1e8c10d8dfe8033489400c40ed803a015ca9481cd28d9006600e80810b3e487438387c700f6006419d8dfd1ba2380ca8c87451362281425c87a31b460d949d88375041233ac6e14019803a02043e3838f0b5a036c00c80ee81b703148248ba11efd03162478dfc803319ac3e3946f135e26c4482923f140a03149fb80ab00323e0476a91b328be53cc79a4019a7ee1f1c00e805700322e8496d8f77048e3ac2062c01d0102167c90e870700f637f46e88e030e8a27d43d186d506ca3ce41ba80b98b9e559c6e1408180f6167c2a48603243a027c2fb92cf10621c9c2f8921f0256048c15c916c80f326c44d68a05225a115200ec01d1ae501b619c8126803b02e46fd823507ae0314aa1801d00da0e3c3ad922d0bee1ba437c808101da07c48b6807906b502069678081098e0204062922d01b617dc36a9543003a01b43e3904f024a3a6c1438ffe824b4b3c2e785f70daa01b4aa1801d0f8e1a8c25340dbaa86007403687c720b23f0c19a82fd2a3a39c2062c235010212dc1eb4081810202e46fd4081846a020404f83d70b3e017429782910a621ba466283d70102036caa1801d071e16b406240db961e036a040c081245a08d2040c3d7010205e411a408181020704aa1801d00da1f1c11e8125066a0bf411d41c1838201741eb85310df21ba436a852f0102167c04f806d0eb606a40f5916d065e413caa1801d00da44d44f982851cd9070604080ec835306342f887590b8a0ada093d591039e27e2040c08104690496aa18fe681030f5c040809f0b3e550c00e806d071e1d6c02e84c502f214bc5878531038215242a586e9255e1c6c39287230c620b0414b82b70072218c42e8127024a45b41ad84af2b42481c4dd88e481db550c00e838f078d02e605283d72a8600741c785ad01da08d458780b903b608d4a519629064a01b4aa1801d246224144d787c70eb60e3c2d681a921ea0d94a729207006643c43918c9d0c1608a407940b983b658a4383806d2a8600749188905135e242c50289fb0f8e1d6c1c785ad0b0e1d1405c946b29561e841b288690d422274903803301e609cc1f041db864a01b4aa1801d071e16b43d48365209e02e605c923080db01b41eb407d85d24122036cd73209a08d49ad85ad2a8600741c780ed209a08d49ad806d046a58bca5185c30b5a550c00e838f004a03cc2d1807c80db08d49ad806c819f08c47c3406d846a4ab411a806d0b5a550c00e838f0f520d9401280cf035338ecaeb9004819f550c00e82350b5a0e3c3d480cf004a1efcb55962929460bbc0d493d3070901b606785ad2a8600741c787a906ca1f140368dfd2bae3f02036c5ad2a8600741c780f32a8600743e285ad071e1ea403689af120a16b4aa1801d071e1ea41b28025047e31b40ed8269065e5aacb1484ab243509a64d88955135e241491383a705fa378a0edc1af03b508fe4d88955135e24141c7934d1bc60bf41de83a680db18ec2d180a1069e16b40128081071e52ac350962929460bbc301838500da5ab497884cf0a5a3224a5e88e8847b550c85e423baa3a39a210dc365043508d6aa1902e82935074a8f85ca81b7036c02e814884671c5c2d092e728fe182a118c1671da5087ea52820b043d089e44c87e7251e152210ed57104bd07f66dd85d51c6907662d6843083af5b042e19200830718b40f1837882e31aa40eb415ba8aa))))) (q (q (q (ReplayFast.packedGroup 6 0x384016811100b6413a07dc33506723f8a02dc5ad00b6548407d8163202a0f5c2cf82df1cda00740a68f7e81f7000c00e80c31d02016c09181250b3e000c07d8143024d03eea9083e680b71f0400e809f0c4e016c40281fb065e030c0909015025e01ec2cf8139056e48742a487070d9e180c09580fb0cce173c1888e5e825f0074061812e8243001c00181250242167c0938e810287053400e405b8b5a016c0b1812f0b3e405409c8e6d003a050c01b814d849204aa0a1c7c10e8a0074028921d0e0e04ac9d1832f0672547c78c41399cae12ec7b8413183ce1992097c5ad111e56fc003822080b7000c00e81230b3e030c90e8707024a016c0938e8102571f042c3836f0972281c5028957123226c41d4911304aa51ba093c0031f31049600190628247001c090c0032159044601680e114d2036a086c31b0196140c1ed872321522642080c31507820082077c003000e424a070c01d000616b4070811081db102c4b940db8006387205fc0051ee902c6002952681530014077409d8b5a00740028f82810300147bf4003803a096400140338896219a016c01d01ae37ea001d04f000e036c0168003206d002e1e98fcb06723f6a001cb0f003a000c57285ad000a00cc077800b00f6481402b8151013a428c1ad80b10cbe196c040819303da04ac6848d2308f634da04ec01d00062b948ff85ad000a00cc07785df0dd203ec0a18081813e15ec902807b00ae167c90e8549056e1b4415a80bf0b9500ce8ff857b240a01ec02b80a10b46528cb14849f056e181c36887270e360ad4b4685cb030e4a4c1ba400b800600748ff86d5006602040618e6d0f824054a4c800a8103007440281fb065e31cc6854033803a47fc57285df00f616b400292af0daa15ec902805701de02842d194a32c52127c15b86d1045e217415a89f50b961a847b4402da06e007406b80e1005a3e1400e8b0f23fe1b546e88d3f1ed500b601687c1209900b6587802d209a00748ff86d51a7e3efa016c01d06525a340018b0f01c2035c2bd9205019638e401686a1044a0dac0c387f1013900b600e83292d1a0584572920500ae01ec587815123fe177c95786d50b9e1d144fa94db135e476c48e876b10d20cbc019802d121e0cfc6f140339b66378c6e1804b164100b60f484490965000e00183d68033035c00e4003803a4d24001802d0b5a00cc0018019005a16b405440038032000c06d90ef01b600640018fad0032000c06d90f70032000c016801d0102036c0768587003a015c08686fd0646134c093832f020104362c385b902032e843e2908481db036c00c801d0102000c700402d805a036e9a4801c805b00b400c800320a50316a6880b98b9e2b92016c01d269200b400c80031f0900b600e9349003a00b403d8329243e47fcb48801900ae16b405c8a1902ee1b14273812f0e36103c39186f90dd2453c11681a309ba0f240cd941b255e226c254810081730064001801d019600b409080b92d2203143df807b0652487c02b85ad0d8a139c39f871b021a03b42b980da821b47fc37c85f115c903b600e807b0a9218148a795d5030d036e3df86d1029a57a417240c58d520ba402383fc8173007406b8e3b003a035c00c8dd1005a007406b80191bc2032c090800326920074065807b1c8236b409e8213126a26b4a72802b0022005419492bd243e373c0b091ff04c259c40e78dbf15ca0e64851402da09e00b400c800306ce0072016c019003a00b40019319209900b6016801900060a9400e402d803a01ec2cf921d0b0e00b405c801d01960064001963d05d2011c8ff801d010e1bd40c880c91cc6383c792402d803a035c00c8ddd0032007406b80c50b3e000c016801d00f6167c90e80b98032000c05c8727243e1efc2a486030c0e035c06586f50df21c6c9578725229e22ac04e88e7030e21fc6ea80c921460d844b18202817347fc00e402d8b0e00742d989af247e3804b278ae5084602e200cc01d0b5a03840164003821a00643ad85ad000602a60a180ee8007000c82a8003003a035c00c810d00f616b4054936f02c247fc36a8dfd1f021f043a290510d4e524c9c289af083e2414737920307fe3b540318f34815302a4001801d23fe1b5469f8fc08153000c18c801c8007043400c800301525a4400e40a981523e1c00e807b0652487c0b086a9039a5784a9489091272098482c82131ce502a622d801c8007043400c81210152036c076817101da04e43e0874529b653a44d789051eee3e0c758800302f503b609c87c1039a0a9c354963d0316428430d8f3700c63b5a06dc01d0032043406b8dd11bc2536c09189ac8153007406b801901b603b43ad89df015103b63e082a701da0d047e140db803204943ad801d0262036c0b8c6a31f0504c606b8c5a824b043400c81210f8254644d6801d01ae048e6ff813d1b45036e0bc801c803300648788123003a020408685ad01de00647d7810d02620cbc06d8019068a0fec055890913961aa4086869d0b9e4bec0b84123803a020408685ad01de00647d7810d003a006406d95e12a5203b43df890912721aa40e6859f243a1b4403d85490c06181c3ad8329243e058413384e3024a5a5c0c68ae5087e048a0c6c7410daa4abc64788b710d2239a092c01d00f60ca490f859f0a92181c040809d030d03b6a948905135e1aa42d985610ac6) (ReplayFast.packedGroup 6 0xdc0039037003a01ec02485890002223400c904b0d4e5aa469394491e660cbc0e280a3266203c4769406d9e0e007202dc01d065201ec000859f0d96152c30386030e2a453c20788450e8204cc16b403781c23dfa000c001209900d610987bc8033167c2a5837d0a910006088801d0b5a571c0008e6c80170dbc88982550751000600080b3014a00742d680a900320f5c0008111006a56ac00e944300f63dfc05280b30b5a4dbc0bb80490b12413c3e082e92092002c82596a918f63cca005c01d00f6167c365854b0c061c6c38a800a806b00041eb8019022202cc01a801d2bce01ec05285ad2b564dbc0b0904b03763b4a01ac01d2bce510c03d80a5016616b4ad5936f0636167c365854b02a6061c201810d085610e481181010686072c36a9545209d006600e83d700020444a218fbf2972413a005d14f0fe21acc1028144800b000c7f34001803a37ec1c9801d000200b401a81931bf6002c00c800507ae510c8274005800a04fc828806d1c1e4284a1b8f36800b00742d68005013a05ac7d440198016000401a802d032600746fd80512a42006404080370d4e084ca4989b31276016ca2184d32052058414d405b8d4e084c00380b30b5a007400290212aea121c768814b1e5d00de003801d2076510c82c40199bf60004a90800b0b1200d4016819306de048409f90a1067213ac941952b12a6255410591db13625714a3788690d4203bc79b400b8b12000401a802d032616b400e80051bf60244003801900b602342d989af247e00dc03c800b28860c7c258912b20ba32d477040378b1216b400e8005011a16cc4d680372031016e003802d003a016c237802d202101e6252907280b700b46fd80012a42417400c85170122026c0598035032616b400e800500a2420c3538213292636344d986211276002c26981611e5209840a581c71d95002e01683b6800300d401681930b5a00740028dfb0002002c05f81712b8e016ca4989af23b601e405b80351bf600b40c98001001605c400e85ad000a02fc00395c700b6524c4d791db00f203547474079803a16b4ae38078817f00740618e568017000401685ad003a37ec00595c71cc901e67db8e5e80b700742d680351bf600040b895c71ce1002e001828d0039000601a802d0326007404381250016020435382132d1e524c003800f000226bc4d689b323b624f44c6912d136a24eca4480bf027e016c03c8335025d01e6003807880b704940168035032602041099493135a44b4a4480070166016a05fc081292626b4003801d032a00de09e90168017002c09280b3006a00b40c9801d1bf6021c402832f000e048435382132d1e524c0078001135e26b44d991db127a263489689b51276522401b805b032a04bc03cc01d1f8e510c7dd405b800600746a69443205500de10994890d4e02cc0018789027e27d4ac38d4c801704942c48035005a064c6fd801d010e016c0058537288603ac01b86a704265a3c2d9800f000226bc4d689b323b624f44c6912d136a24eca448079025603ec097900900da3f8a03cc5890d4e16cc4d791db135a1d1409f813d20ba041c7e840378b5a00740028faf0b12026c2d6801d000a00dc03c816b29b602fc7b940378a2e16b400e80051eda3e3437080370c2a04da075c01d0016510c29b80351bf600b40c9812500b6162405985ad000a021c07586a704265a3c2d9800f000226bc4d689b323b624f44c6912d136a24eca448127025603ec096812f8dc2551c15882af279e15a41cb848502de0992096cfe32ada55d4793814b1d9104ae7eb905d0dc200dc158877308fa11c41314127806a00b40c9858901d6049435385b3135e476c6fd805b0e8a04fc82e81071f6903ae00e800b288600b42d680051f5e007401a8dfb005a064c092805b016616b40028139012102fe04d81350cde4f5a048c01d005a02fa005c035005a064c09285890b5a00740028f7f0d4e16cc003800b012203542d6801d000a3dfc86b909b00da41d2048c9ad0b5a00740028f7f000e162403c813d20e1002e2d6801d005a00147bf8125042600d40c985890d4e16cc4d9893b135e24f48ed968f0002003c0038dfb00b60144005809101aa3fd484d90750dc2497c0758772812316b400e80051efe001c353858900f227d43708fca80b7000c048805b0b12049c35385b30166000c00e9443042626b48968d4d291103be316813080b7162405985ad003a0014028809f00063dfc353821301de16cc003805b13664184095893b2aee55d492f8f4b1dd206bc316811f2a3d049601a802d003a04940979443025904be01a84a0825b43d484184bb2001036e0f0812c8033006406d4125800642e200cc0030032418a036c6a90f8e01b202dc6a9039e27e41dc4035805a16b402d803502c60074090812302860f5c03d859f2886152c3838e6d0f8e1624a8c89b1140a088a091c02d202904860168080817f16b405f4035803a049409785ad003a00140908035029a048c03d859f2886152c383815102e3000c1d8801c82a3000c2c4946f136228140f7414d8b5a02a400e40358b5a007400281210006001c830807b0b3e510c2a5906b0e0e536c4d88a050069050e02d9048810316b4040801c825f030c06d41278b5a007400281268257000c0de4125800642da090c0032445016e02d825900390446001902e80b7)) (q (ReplayFast.packedGroup 6 0x5bea57931082d75a943f080e882bf028c31682b682af02f44814153821a1d3c98084a90efd05263f4888d0d7a19940a4940482a31d3c012859b013e0adc0868659015e50d20a6c0250b3604343a794090dea032ca19950d077652ca0a5d2fd004905263328669291a17142f94145aac200920a1d6a50fda03a209fc5931b26123486b413da1b2534486b41158c5a028c15b83f5022900be01786d081df52f423285f0817b164c086912d136a02f43418365113a03ba09cc74f021a46a49cf4129839a04a2076d3c50351025607681df012a13ea05ad29722be02d209bc59b0cae4b3a099c133195d04c62cd862d03c603fc4949425057a112435e81308267166c625405da59e178c02e85310dd21be43ed859b0266498444588a9059a1ecc39288e6826b1d5c3aa941b0a6504ce03085312d3a14ba098c62d01461784b36412f863a4d62094d177015503d607a81a7035a0a8c1a341038c7607346da409581fe077c02c810308765274924812880e31f0c3a2836f0b2a13ac19c8095250654ac4a98951042608448ed912d138a1dbc89a913f024228fc36b80710c0248f4387409d8672307a02bc05716d6027400e40bb839a13ac19b83cb2a52242c4848955127202ea096c59905b904ae1c38c288253077c07f81a704864e32093c7f5130904960e28ac0803b14bc00e853082471afc2db41218e8a47d2017c2eb005d040e0ef81028127164c049411f810e0faa08ec1730015046e06c802481df03bc9ef41178c6a5302088cc530049043ea038024821b1f5401241078bca3312081c0a3023d03ee8d4913a81e30824899844680270cf4631890b120e250448f811b1616004c023811681df166c0124005815237ec12580eb003200140f3862d01f6006406f8fbf202a35cc118804081af13ac19883a4800b03ac00c8005240a3efc06b80ef159a03c4080c2fb209903c66aa820b01e103be06b836f283a0cbc06f81f70b2a092c077806905fa24c4020951b122e1efc4aa96a5074a1974120825704ba1af462140ef86de507419787891afe03bc6aa40d781be4052002c019020200140fd80df1da6035c0838d7281af35e479f80f703624da462c85cf252e420a002c0df000a352c77180d71dbd00160818005020f059c020400582060dbc3c48d7f1aaa13ac1988004820735e479f902324b20c3c23041019e423b146b2820b08c2059c07b93690362244448a8c590b9e247449789392002454c0cb825f252e1164ac140fba83a052c9c594250d62330c2498ce081e335bc09a8d7681df13ac002c38700090106020806905fa23fa002c4570496082c0da800515de0472076c14b0b32060a075c0d900310386081911281af0dbc17e893109d60cc49f240cba69203a2061c5970a9659fc00d852e817f1fccb5240b78d7a584a05ac6b1198502a60488f7e813b47fc0af94fb0d621c8cb5140919bf6023606e8018810348cca1088930be6171c1f6400180025ac203ec001141101e600090e080eb00042ae406f80021562036c0010abd016e0008ef880a30004798404f8002410a01cc001208d00de00090c2806700047de402d81b23772015c0dd1bf500860008d70803b4f142604019800240fa005c00121b9001e0008fa2800738ac000c5ad0002009482780070222012401b858700321f141749049000e00dc0888049001658cc353801d000601d42c3800107ae58a400c87c52926512431589af038a2414a4a832f05e2055a00cc003003a032c80a400b87ae412c00080030b460074b1487150142528c30182c70c0e1c6c0658007014a002c00e832300021f8c4218b96801700043f1888d0d665b0454080b527dd001e001953d0039000e736801d00060c8c00086f7006e092c02a800726ae0d5401083d709a610ac09492cb030e507c0a986ca800f00dc003824b0575001e01b824b003a000c02a80b30b5a0004012831b01ae0d24016927d0dee531cb0e87e7260649ec3bd92a128461d049b7884511a6235496593fd07920a8481180ed057e4c949da955f29de0a52002d30b19a5000e03680030f8a405400181110a2e001c01b80050056412a002c0052091001e00187bf006e00140168111003a00042c48329000e40dc824807b0b3e5174365854b1206181c30187150e3644b4496914f00b643144598f3305ae18cc11c88430e4a1a6c115933b11a600ca002c00500061f1480a4005801600140008003006e001c2c4801d0222145c02483d70b6201ec7df904b2d523ccc01c8019204500e6109809b039627649b18903121201bc038912d136a24e405e8f1306e61e3c3ca84e90d0900661a681d7044d002e00187c50245001600187c5202a00741eb807b0031000e036804f006e162401c805100060124174800500164202002c0510b1200dc001804905d200e47ff400380a200e402780370b12000c002804700160ba483240518072013c01b8589000200747df901506de37ec02890491c1e54644d889552a463ccc08790228073013c01b80391f7e4054005c42922c20ccc485890312aa44b40054039806e00e403c813f209501e602790148073000400e86271bf6027c02883d700f6167c36582b70a96180c99d86d1112600e40a480af27dd01b60ec8000809f044401b858900f201b4027807d005901b601b807900da1624088804905d23ffa03cc111005a) (q (ReplayFast.packedGroup 6 0x24604f805d014a02cc06a80191f7e35cc073804700d202447bf40d581ca0062057d08129a2420a04fcb0f000d027629c965320950246048816b209502460038593042638349b18ed303660fbc799405d812200646fd809d01be03646b9901520923dfc00380b30986412c27c818920460174769409d813e001c09b926c810b4814824402b9f5a3674879853921dd00967d690f32d523d8a003c007004a00640158085014a009405995b902e102160128007010a0064015c02b02ed02160428019031a027405796530166009493686a1000e04cc32e81f51e66412c81184871efd02be003802503be49b409992e70d12506204ec18d010a0e3c0cd4025a05e40dc01280ae812756ac80a4025804a00de0718018806b039c00c40258032594c06a8019016604440128fad1f323eac7cf80490b2601cc01a865d006e557c9b14037821a164c024809326c62444aad8905131a3e4444c82d4806b1d3c7cc859b000e028c09882b70c2618dc31a8fa9009204343a7810f0d4246a409c877f1f2221a419040258222035405980250cba02749e58911120a00dcaaf944f006900de059865d279624444828007006e42ec85c8f4d0366093c1494037a94a513ca4a8f632ab60cbc08681f91e8d009608880d50032166c0038131006e42b486790cd219604340124037814600642cd80350092048c3a7810d056e184c31b8635021e1a8401b830b08bd00de8769069065e03ea01ad0bb217242dc01b8034824701cc2c790f3006243ba088cf7f0166044432e80d50246027604e90ac82474f2c4888905205e046ea528f3282233dfc003801902620354088833b0246046c109904a824700642cd90ad219a432c3ef80248237132c9e581cd12224cf485b4111800e006409880d50b36412408890ad219a41bc3f080248223163c039902f209601240184095a5fa413202cc05901b20252042c085202903de0a2904c81ab40dc8178dfb00320364057c5531ae5021600c804d81be37ea012c517004900de08690ba806b1a940e680730b1e146404d82130c2a4d9c15984ca805b51747bf4025aafe26d48968c850e860642003d02f000e052c769802d000e00dc02685ef006a0094027c59b030500d60348087004a166c3a78185006a3eac8768167015e175453882b6806b383401a8fa8809b00b401b8069000e00942cd810d0e9e057ca9a944f120644b449681230166197404985651ec100de0168007006e05ec012810d0e9e02cc2a98e2102f2021201bc02d00d2001c012859b0e9e0134027809f056e00dc057c0250e9e154c0b98077a19a0624865404f80ee3772026c007004a01340ce815102910136012859b0e9e057c08694fd2046037c71b825b1b9500b6003814b005a001c012804d01c6352a026c02d000e013c0268eb71e0202bc77f40bd8c2a1a940ab40af8d4a084c30a815728b9013e01680071a96046c6dd402d800e00b401280e31ae500d630a85d528ca1a84087402d800e052c00380250b360434016804d006a02bc02795991f563ea47cf86152cde2aaa027c025021a166c05780a50e9e480c0e289031212272c02790ed219a17548d18aab0daa1a84184404f936a44b4012859b021a1d3c02781911556432a01ac10d0e9e35746cd8d9904261a940e48615017a00d2057c0d91c6e377471a818b1c41027686696a91ea101360a28006805b001c026802d004a166c04e8fab1f521854b6286a12865027603980250b3604343a78e0d240643b448191a3225a1b5489894330efe0d944608110805b01cc0168d5d1b36061c6cc402d804a00b4039802501b201de71b81fd274e38d2026c0730b1e0134012859b0e9e02cc0af865d00ee54d49b14077816600942cd874f02be19749e58911125e01dc04f811b056e35746aa861301ed01de71b83bf1bb9013e89686a1004a166c3a7821327da02f41b2861302220adc051919717c500d62ea898b138e4b042208654800f40bc003904c80571ae493640218aa640da003c0192ca63b4c0108035014a00ac00380870166013c03b968101d101de8d186d50baa094c04395df025e4002027c02b033243b201ac02b000e00d406e8e36806b00840cc80070056065c87685d5010e17bc8418e371f5606140b381c926d2303c7b081e5015e0274850402b80561d7c0cc90488057001c01580210332001c01a81891efd00de0b985531f3d00d603b8035040224444978fa916563d7a01ac5530fb6166c2db86a100d202cc7d490cb02ce1c5c4d3823325ce2b04a3f80270b9206bc9dc81a4800f016c00395ab01a9001e02781990042154c01a92e70016291400340359efe00dc0b38034833b021c0cdc0b301d10666ab08018832f037c71b4021804235ca07bc0f70362082c0cc402180423b4a0c8c59304261a9430a8c7727d900860c88021032b038c7bf4021804240dc0c681912ca601cc0c9ce0d20950646010846a831b063400c41878baa4e9a010cd73205e008407185a10042061cb298f7f2096062c7694187aac24122010c191030e0084058c0a50161064600c8d73031b03646fd418b95d64b7a0c3d5cd0031060e3f486c30b6d05ee06e802482f3039c01240c38e2e030a083c0a32842057c3aa810682ef49b44d3801b0e2e166c141827f092d05ce3ed859b0e2e151c3d9947f262d02162cd8717010a269a0b8d44301d1) (ReplayFast.packedGroup 6 0x8e00e859509061094011902301260064212832f004a1f940fc40258b2a120c0d780b30aa600ac01290cf18f6165c041402b8f1204bc4888905084a0d047bf8fbf016609d408d4023835e00743c480b308ae0d0c19e81bf03963dfc011807900a200cc0ad8114804733cc35f80ff26950076827801d021a013c040401d800e0174009801d1e064814015401d8166001c052814c8027004c022804d00d2064a009c01d0046029405980e9002600642cb8126809b35cc00ec01328860064009859724e6011400980190212413c00e8057205d00768249203121a240c28b801d002600645b585f9010e14dc8d1807513322674026806d20060b9c36b86dd00a901b62ea85170b2a026c36d86e300aa25ac3a689e701f2170202ac6170c322692026d1a30baa480c0e289091396004c00c8cdb0d425b1432a86170c32205c7df86db1349007602a801300322dac084804d000e558400e404da09e004c00c8109004601b40268b6b0c0e155c19187e52be62e5a036c01901ca40540c0904c809b01149018903225a00640728047a02a4b5c8254013802601160118f7e802700640578045002601cc026404580d2004e0c98013015e02fc00c4013a092011c33580130b2a0444057838f020a071402294131206241c486912d132a240448f820f206e01cc898837106e601b40b3808b00ee185c30c807f0cc610544b788f3138625242fd83030a8a0f449dd407f8c32185c0b385d70c7a49bc20d896f13861ff42fd87090a8901de1b983710b2a01cc28c809b13561d343a587970a8a01dc2e885d7227101de0228663023203ec20a80f910360b42036c0452826240c896913106e24f2c03b8169011e265c036407780ee173c5728d7280ef19ac0229413120626542ca8073013614648969131041e242449c8907123e243400c8599038a198c08c80f900ee03ec4d5884b10361d2c3cb89e7137a151203bd12d22620dcc1b889950b2a01cc28c820f0cd615a430c80770a8a17e42fd946913861a844b7841304cd01de384806d132e25941e688fc809b03946c5404780260114023804d2826240c86689b5225a1654053404da196011e0098073008e38348764047808a01cc2ca80312095004e0888045009a004c023858f00e601dc878803121e901de0118045014a02cc02e814d0245011e009804d022202bc00c80230172039404f8077008d004e0268111015e004c868805d219e432c16981591ea1004e009802300ba0294059814d2099004e00c804521e2043ca098903120e240448f8107225a44c41b28045038a163c0399363041218cc28c80190136059c04582f50fe62c3c802801300fe03d4852404d815e006405f80d5015e0714011804d024a43646c985930426120a092c023009a01cc70690f481ab03540574111820a40ba05cd0d9027a02e409f410fa1e205647b240af815e017482680070046029405980ca821b017482640afa09e02bc80a4105820a40dc2a980192b9a4052083c0e51b3d041605780b78a4e02d6003904e815f480c481912d229640da053c6a50c2a084c0aa91e327d9028e01c808180ba05fa011c023003100de66590148047008c824803728a2240c89680e72d0202040519086810300dca288903225a0202051c06902490206498904e804700dc35f80a7004602d408280af041204bc4888905010204447b14081806e008c05380b5020a02bc104812f1222241435f80a32a920204956902303a2043405640818d7e028caa481090101028e35f9233284220b431680a3006e029c05a8105010e042405b85f3100e20243668fe0816f008c05a80a7020a02bc01b8209025e24444828b0f2006318c05b90a2820b1afc2cd8007021e041c7b140af816a008c05386bf006e01a405781051ec60444481912d227e33ca088d535015a0cbc088944f1e8e3d340f98899042904466788c631e9a4ab479041058d7e042491981dd28425534a2d882d260a216c00f810522ba17cc29881110dda43ca088c85b1882074408895492099044637690a2815f3d9487b90f52a920774aa6945b214a4c148ae80ae816b008c35f80370212017405a9233284220b40738111120644b4097820928b604142f9945b003e14c408286bf2466553442d9421105a1ba4405412fa4822b542ca90f4822348c480a40b580ba008c053803700d201140888ccb19e5008e053803700d2011408480e700463cfc05a8f6300ba332c7b240b58b321afca1940238b321afc31380a324660774a1094592cb202d4a7b882d0bbe46e400f802700464fc429840a7808a06e40538037120644b40978131026701748274131806e240c896812f0d7e4134087904e825f01a489f8216824b44fc80a4111a1ea5a9c7b240fb83a6339201bc0371ae502f67a9914a815f0744620404780ba00ac6b28d9b1aba36640238213017a504a026c04d013e01740bf80e50b3602bc3a78c3d02be408caad80fb021a02b4481912d0402412a086c33d1f7d03ee6b28d9b1aaa3584023816e815f0174879805d1b3a01a47d6817f000e49b490286a102160494781404d80ba01340bf409f80ba001c96e904c812302bc7c5405d80325a0402e8091014a02cc7bf80e900ba027c7df8091202a4584481912d0032510c81b807326ce130c82540918032024404ec0e71efd024602e80d51ae60244824809d0031)))) (q (q (ReplayFast.packedGroup 6 0xe600c80d3001900d61f4933a800b00d40024037801a00d6068801880670064018c59d001900be04381848057006400ec0c70019004602582fd02ce4f540084015a3be53e2009c7d918dd00160028e80802300fc019400d800a39b2005c33b006d002644685710ade4a3c1978442800f1fbc4228740800b003400e80050016013400e800d000a00bc003805d21e2002484f80311b3201a449882fb12263ffc4808cb52a2e50dc77f81af1ebe00fc0b3820b13b64da404580e1216e14a41ce802a80130014017800700ba0034878836f0f861654005801d250625448969211002900160598009002602a400e803500220014a908007205e01c48114035801202cc5878004800f00e40038035053200240598005209d00e607b8007800e007401c800d002b03646cc4007a09a00740038045006a003402380151dfe059c0278041210100560228049169e245c4aa8047209a007401a800d00122b3408e909f06de0052027c01d01be00e2024c00d009243b2026c0df2101012604a8038808f00348784045808a007406e8038808b00347d44039806a00340058081007202cc14c8009000900d601a801d209a01140069048808b0d541784035a00601140a28034808b00347ff4035801a00240598fff000a4012019c167023100360068013a09e00740868007a6b6001a006c00d0023405400c80df00390036008800d002604047df401585fa035a009c01d00260062008c019003a0044009c0d91ae50046008836f005e0074498804105fa245c0b3895501ae3b4c566902280233efc006c0351e66007400c80df202a007400c80df001a32d45878007008a00bc00e801900260dbc2ca835500221d0c6674013961e02d2006c019003a0364587863b0bde001c01a801d0032037c017824b01660614019800d1e9a3ab479f8d550f76059c1b7812a801b00cc017801d0032037c1058013001a01a4afe80151af1004e01780330b2a2c3c52480131dd500ce5878007006a00bc0198f051b3e416c7b24035806a2c3c817403580320074017824b0166149c01a8012808b00bc826904f204603f480a40138a4e18ec2f78007003a006406f802f049602cc06c904f070e3b4c80a8d73030a0dbc0094035a86e037c0968058806303ac00e402f9efe023400e402ba75224c2012c6d5235205042e78116803b00246fd4015a252444a008c01d0022005495e401d84160bcc122401382ce175461440098032004c76980351e6600ac0188009003a039c017803d00d2166401285951efe07349b182090d6e46f201ac02b0062039c0c7802f007a009401a9642805700ac8244031805e00f401580250012007400990491da640544988911120a5054b218f7f16023cca015c0091ae6002400e85990056004c01e8031122224140228ed3202a594408a90232c623cca022c02b0012007405280b301ce050a018c009003a16640158025002624c47699015022a039c018402b808a40540048019005602fc00e4045804a1654004801306de413419d89211a9641340128c810daa00ac94880250b2a0dbc19d8921071e00246c280451a6500de055912728d500ae00c802b01ce00ac004801d0026011c01b8d4b1b3a35e40228b01067610340554037808e00240158025003a004c01e80371e06421458089312caa3d8a01bc03d00d200dc0124047804a00246cc90ef1f124202022c025001209f46bc402b80120294059802b01d100d6481912d00633ccc2308f7e805f00246b9402b801200742cc8126804b002400e80a32ca6413a004c01901ca006480a80090a4e001c82780250012065410f802b1f7e0ccc8b082a9120644b479990370192011a015c009032a087c1b7802500a600ac018807b29f6165c7998427022a336c01790490d4202ec81140318012087c7999037017a0aa40e6832f05b6412431680da8057002405b8009202a413402481b6801300ac0518009005600cc9a480308067001c85e4031826643dcb2990f280574054183902f23fe1b54640904c8013004c33580b10012418c76f8ae5240a173c0718090801302c4004902f0056038c05280b31f5e01740658fac805740bc8ff86d50012320415280e301610026004803100ba001c9a4802a8063004c85e8f0515ca48142e794d121e100ae00990bb018a00aa004c3072a824b5c48b8a0512aa24448ed890506de084c2c980132a5200ac3e18c81299e51ac9418a3f0242002440b889f0d8e2cdc24c402b9e0642ec011d20521dd00766b98023005600748269227120644b4034904b26ce00f46658019013a4052011d04b004600941e18023205e00740158025007a01a40188033209a332c1a1902300c64052019d5c9209900ae01180252d5640ba011c0131da6008c015904b006300f4018402b8056008c00e859501fe00cc498836f12222484482833305b641247df802d02ea3c2c2a9817d206d00ce80a802b8056412a018d049234e3cca015c03500460074824803d00d216540188f7e8047412c0098ed3003a008c2ca836f12420ccc01e806919960e3c0158f33209a0b6c0598fbf2a92006435f8274805724c4488859506de24844c6803d00d2332c1c7821f1efe4134197803d05b601a428b92ef0e86357c36a95bb0a55008e01182090432084c01580f1226633cc028402b8026016cb018ede8047008c012c0131da5) (ReplayFast.packedGroup 6 0x1042758ed3049601040168907123e24040e685d51b82004485083b32001005e0028031003a00fc02d801709d6018200bc0050002427c2a983b32196005c004807e80db1fbc35b86071501019600290f080af00148244023800a40c2007cc2d0112338a005c7450015002638a8080800b008c00280130056003a002c00900ae001402cc0010031015e02b807a80a3053ca164009808e0024022c0190063000481740098012006200fc02b0006007c19d8040803f01b4aa08003808a000a00bc08700c9004e6b980590031003e04380728003007c02c8d73008a00f400794131206026400080130dea2c3c36a80170ac600c48018053011900c600986f5209a007c02c8d7300261b540228001001e33240b38333007a504c48580170ac227ec0e68031299a1efc2db86a107f2173c9428ed2802f007c02c8d73008a000400986f50df21b54018808f1992059c8268ed300a6005c94285e3209e184c9308050811f2c3c7df408da00a130c03b90010b163fb200bc00f008a000419980130daa01646b982fd224a005c00f8cc902ce00f4a0989091396242c4aa8903039a02644b58ed3250a173c327865304ba4b92006c21d001900e601c811e80ab01540ae408580720d62041c0392ced0206b14800c80ff15ac006407da946003203dc00d0072058a03cd207001901de192800c80eb00e416d4073807203ca038c0c1001901b601c908480d700e4841405180aa0ada01dc2370019003e007801d1c6a008e006859d24e5003e00986f5001e008c00780130dea2c3c801805900261bd400f824b021635cc01e80010daa0bf4199922712162c64483400f80022c3c00f80591ae6004c36a800f010a55841868cc91ffd003e02c8d7300261b540008053001e4814878400f800201646b980130daa014c587801f0496033c6649004800300e4006801d00262c3c00f80590b3a49cc3f7926509861a8401d8071210200e4006824b030a35cc08f810300d600f4a09926f121224e41308209097a003c03685cf0a5e006c0608039210600e402a803d282624244e589030132040c125811f0dea0da4435807300a20d742dc8c0b184607fc00093090586309a039c0390c2a163483740518072421a007c00d007249bc01e9413121224e413084bd0412272c48189b509c61b5495b86f90dd2149c192962929461c942fc915d001e18541b4820d10d2239c44e93050cfa57042c88f42801f00e401e9413120e240448589411fa6423c1a0800f00a20be41564071801a00e4261859d24e6007400f80591ae64a142e780611c1601b601c80692105018601c9080807700e400986f52109007e02b8f7e8027003406880c7002647fc2ce85310a5a006c030801f0182130c93292730fde532c35093c5294613c442188d30412173c6b9803b0f0e0cbc7bf8dfb00de04a4824401f801a1674939800d007214c4030852d161e004c8ff93c5098601b42da807122160bbca51801f1912101c196874080e300e439d873705c62114196406d801a130c29880610a5a2c3c00991ff0b3a50cc0368827007501b60068039278a01b4a51910b00e21cf2036c03900d901ae01c8e0a807701540764013802649b200fc00d0a5a4554a514013801a031c582800d01a2004c00f865b0a59007e01c800d23fe061400981af2ca6081c0ff87df08ae054c5878531018614b41ae801f003600ec56482ed00d61d0439d800711c2234c2dd8719279a45a2035c0390b9e06146b982f5033e01ac01c85b906ba37ec056890700e6247c4808c1b184a022c9c78af680e73dfc037c30d02ce13dc78040498a3e3e7a009c52d0092004c03081348027003401c80490e9e1af43ef86c32ca647fc6b9859d030a2c3c298835d0b72007c00d80130e8201bc47085bb11a612d40ea40138072067c009806b8e5a10dc463837f0659004e006803927a61d3c2dc835d030a15e43c48d730e6e1eac38c80c1065a01ac208842f057a115c009811f184a30840398c22802706140098c1d18460e6c60c40139ae6025c6b98013255201d418681cd038501d66ee8eb703a63ea2009c0131a3233d46868cfd0dbe05b2039c81100f9012600686bd0fbe1b0c02485c50a62018407794bd0be220d4413803923fe14c403080730216061494c87df0e6e1d041ae85b90e320cb421784b503aa302a039c0390a62018494c87df23fe1cdc3a0835d0b721c64196842f096a0754a434071a7a6499a037cc4d0112302a036d3bf22a9002e006833b289e242449c890b12aa27ec48185170132164489a87c30016187c4b586d70dba087430e84eb166501ae203938280d300f400a40639c42433401e86a518fd012e00686370095017660a8c2f04aa30aa02dc00d019a35ca02cc0cd0019015e068800c80ab028400640538676246a004c6bd0fd200242db4051807a504c4848939120e2404485894113f6240c0e683410132014c007808b05fe13bc4c0897d12fe266c4b4805504c2051c028886b0c324bfa028c0992826240c4cd81cd00a20d0404c85670c2e23c4147829d13ce21b464740558e8a01bc2c686190c2e18fc3b886df127d003e007805505fe104c155405580d613ba029c41d02ca4eca028c58d00dd013e3508033286501363cc878d2291012e3a980498142167415b40478032011600680c71bf50106006801901a6405201fc0371efd)) (q (ReplayFast.packedGroup 4 0x640008041005a242c4aa83a506ca242449c80790412013cad78f7e8017154c022400180020062004c005219500060208001205e00fc2759023000a412400e80030022005c0178fbf006252544848939120624b428b809909c6002c8269037209e0024acf904a8017002c02d801d000600f401f8077002a594c866401587c6017c35280150b9e53849ec8f50805f0044017403180ea007c017c3b31f7d005e2a9805a802300c402d8553206e01dc827801d00060ccca4a890b13f600447db904c8013020438d807d0012180c445806c80230014824801d0006016c66d86a125fa01f42fc807705fa413c19994951206145c82589b50c2a02645628591009a19f2005c005003a016c000803f0496138c2f7802f00161adc769823100060714008805d181e00ec0ff4011800a00fc018800b00b63b4c2a986b70fde000427180830baa13ac84f90cb001201f404086030c0e1c6c69c400b800a00fc02d80010bde00c43f7801d0006004400b8083022608c42a983f7000a3bfc87690cb038a01dc00590f0802f001401f824b002e00e404b833b00dd005e01f824b005e30c400b8005007e43bc77f8061067609443b181c509d6307c6198c0f0952427a00bc043007e51740e68015120e3b4c0358901123e04641d193d4802300c402d803f002e) (q (ReplayFast.packedGroup 3 0x600587c301021c6c03e80152462014c48586d512aa005c00d82f506ca001c03c805128161344000400f8aa60042005c00b008d0006000800e800f001c00c400d80020032002c00500c1006e00083a8802f00041d540158fde0062008c0590045002e02b80371efe0114826800b002a004400c80010112013c937401580820ccc0184011800200cc00c8037008200b4483894f00223e7c0e6890b12aa0e941b287e9121224e4480803d014a00541048071004e006c01480670116058402492fd219a018c02a8069041a21a42e78f510276012cab28117004a1dfc01a8084802b000400c80371f3e073402782628023) (ReplayFast.packedGroup 2 0x4c02280210082002c0028077005600dc001833b00023eba002c00b000a24dc4829231008d0016002800b0eb6007a002c007000a002c0239231039a242c4aa801701120032003c00b0f8601dc8274005800a001c0078008800f002c3ad801f00ee00ac01b800300ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35579 : (runProg 6 (evenMask 217) (s35579,get4 s35579 0) p35579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h85 h102 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s35579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z2932 121),(R (R Z7547 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z720,Z3820,Z720,Z720⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4716,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2196 u59 59),(R (R Z6968 u21 21) u85 85),(R Z2196 u59 59),(R Z2196 u59 59)⟩⟩,⟨⟨(R u65 Z127 65),Z3192,(R (R Z7667 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u72 Z820 72),Z4107,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1525,Z5112,Z1525,Z1525⟩,⟨Z2405,(R (R Z7130 u44 44) u108 108),Z2405,Z2405⟩⟩,⟨⟨(R u65 Z441 65),Z3353,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1010,Z4270,Z1010,Z1010⟩,⟨(R u128 Z1642 128),Z5474,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2586,(R (R Z7273 u44 44) u108 108),Z2586,Z2586⟩⟩,⟨⟨Z608,Z3616,Z608,Z608⟩,⟨Z1194,Z4460,Z1194,Z1194⟩,⟨Z1958,Z6833,Z1958,Z1958⟩,⟨(R Z2802 u102 102),(R (R Z7417 u21 21) u85 85),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z2956 57),(R (R Z7579 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z751,Z3859,Z751,Z751⟩,⟨(R u27 Z1402 27),Z4960,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2291 37),(R (R Z7002 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3233 u59 59) u64 64),(R (R Z7713 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨Z894,Z4146,Z894,Z894⟩,⟨Z1542,Z5141,Z1542,Z1542⟩,⟨Z2435,(R (R Z7156 u44 44) u108 108),Z2435,Z2435⟩⟩,⟨⟨Z488,Z3417,Z488,Z488⟩,⟨(R u116 Z1030 116),Z4310,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5606,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2646 u123 123),(R (R Z7313 u44 44) u108 108),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z650,Z3661,Z650,Z650⟩,⟨Z1216,Z4526,Z1216,Z1216⟩,⟨(R u101 Z1996 101),Z6881,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2827,Z7455,Z2827,Z2827⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R (R Z7606 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z772,Z3882,Z772,Z772⟩,⟨(R (R Z1469 u21 21) u25 25),Z5065,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2335,Z7028,Z2335,Z2335⟩⟩,⟨⟨Z352,(R u128 Z3293 128),(R (R Z7769 u44 44) u108 108),Z352⟩,⟨Z924,Z4186,Z924,Z924⟩,⟨(R u27 Z1564 27),Z5178,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u128 Z2477 128),Z7206,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u27 Z518 27),Z3495,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1114,Z4352,Z1114,Z1114⟩,⟨(R u36 Z1775 36),Z6734,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z7337,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨Z680,Z3722,Z680,Z680⟩,⟨(R u72 Z1243 72),Z4612,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2086,Z6917,Z2086,Z2086⟩,⟨Z2862,(R (R Z7495 u21 21) u85 85),Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z3144 121),Z7643,(R u65 Z70 65)⟩,⟨(R Z799 u8 8),Z4054,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1505,Z5090,Z1505,Z1505⟩,⟨(R Z2376 u102 102),Z7089,(R Z2376 u102 102),(R Z2376 u102 102)⟩⟩,⟨⟨(R u72 Z396 72),(R u128 Z3309 128),(R (R Z7800 u44 44) u108 108),(R u72 Z396 72)⟩,⟨(R u91 Z964 91),Z4232,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1603,Z5365,Z1603,Z1603⟩,⟨Z2560,Z7236,Z2560,Z2560⟩⟩,⟨⟨Z565,Z3569,Z565,Z565⟩,⟨(R Z1146 u85 85),Z4400,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1879 37),(R (R Z6793 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2762,(R (R Z7378 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨Z703,Z3762,Z703,Z703⟩,⟨Z1347,Z4664,Z1347,Z1347⟩,⟨Z2150,Z6941,Z2150,Z2150⟩,⟨Z2895,Z7519,Z2895,Z2895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2942 121),Z7555,(R u1 Z7 1)⟩,⟨Z724,Z3828,Z724,Z724⟩,⟨(R u91 Z1387 91),Z4732,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2217 u108 108) u123 123),Z6974,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩⟩,⟨⟨(R u36 Z161 36),(R u128 Z3196 128),Z7673,(R u36 Z161 36)⟩,⟨Z826,Z4116,Z826,Z826⟩,⟨Z1529,Z5116,Z1529,Z1529⟩,⟨Z2415,Z7139,Z2415,Z2415⟩⟩,⟨⟨Z459,Z3376,Z459,Z459⟩,⟨(R Z1014 u52 52),Z4284,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1647 128),Z5490,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2606,(R (R Z7294 u21 21) u85 85),Z2606,Z2606⟩⟩,⟨⟨(R Z615 u108 108),Z3620,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1198 u85 85),Z4480,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1962 37),Z6846,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2806,Z7426,Z2806,Z2806⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z2976 121),(R (R Z7586 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z755,Z3863,Z755,Z755⟩,⟨(R u91 Z1422 91),Z4970,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2307 101),Z7007,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R u128 Z3239 128),Z7720,(R (R Z270 u8 8) u38 38)⟩,⟨Z901,Z4160,Z901,Z901⟩,⟨Z1546,Z5161,Z1546,Z1546⟩,⟨Z2450,Z7178,Z2450,Z2450⟩⟩,⟨⟨Z497,Z3437,Z497,Z497⟩,⟨(R u116 Z1034 116),Z4320,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u36 Z1726 36),Z5678,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 Z2678 116),(R (R Z7320 u21 21) u85 85),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z668,Z3668,Z668,Z668⟩,⟨(R Z1225 u8 8),Z4538,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2000 101),(R (R Z6894 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2841,(R (R Z7468 u44 44) u108 108),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 Z3106 57),(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),(R u1 Z42 1)⟩,⟨Z776,Z3886,Z776,Z776⟩,⟨Z1483,Z5071,Z1483,Z1483⟩,⟨Z2345,Z7044,Z2345,Z2345⟩⟩,⟨⟨(R u72 Z384 72),(R u128 Z3297 128),Z7774,(R u72 Z384 72)⟩,⟨Z931,Z4194,Z931,Z931⟩,⟨(R u27 Z1571 27),Z5187,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),Z7213,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u27 Z529 27),Z3512,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1134,Z4360,Z1134,Z1134⟩,⟨(R Z1813 u100 100),(R (R Z6751 u21 21) u85 85),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u37 Z2708 37),Z7347,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z684,Z3743,Z684,Z684⟩,⟨Z1249,Z4624,Z1249,Z1249⟩,⟨(R u121 Z2102 121),Z6924,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7502,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3158,Z7649,(R u1 Z89 1)⟩,⟨(R u72 Z805 72),Z4066,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1509,Z5095,Z1509,Z1509⟩,⟨(R Z2381 u102 102),(R (R Z7097 u21 21) u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩⟩,⟨⟨(R u72 Z400 72),(R u128 Z3313 128),Z7810,(R u72 Z400 72)⟩,⟨(R u91 Z973 91),Z4244,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1618,Z5388,Z1618,Z1618⟩,⟨(R u116 Z2570 116),Z7248,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z577,Z3575,Z577,Z577⟩,⟨Z1155,Z4412,Z1155,Z1155⟩,⟨(R u37 Z1885 37),Z6801,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2771,Z7386,Z2771,Z2771⟩⟩,⟨⟨Z707,Z3780,Z707,Z707⟩,⟨Z1353,Z4676,Z1353,Z1353⟩,⟨Z2162,Z6951,Z2162,Z2162⟩,⟨(R u128 Z2899 128),Z7529,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2948 57),(R (R Z7569 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z732,Z3833,Z732,Z732⟩,⟨Z1394,Z4914,Z1394,Z1394⟩,⟨(R Z2222 u123 123),Z6979,(R Z2222 u123 123),(R Z2222 u123 123)⟩⟩,⟨⟨(R u72 Z178 72),(R u128 Z3200 128),Z7685,(R u72 Z178 72)⟩,⟨(R u65 Z859 65),Z4128,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1534,Z5129,Z1534,Z1534⟩,⟨Z2424,(R (R Z7145 u44 44) u108 108),Z2424,Z2424⟩⟩,⟨⟨Z472,Z3384,Z472,Z472⟩,⟨(R u116 Z1019 116),Z4292,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u128 Z1652 128),Z5504,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R (R Z2619 u52 52) u59 59),(R (R Z7300 u44 44) u108 108),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨Z621,Z3637,Z621,Z621⟩,⟨Z1202,Z4496,Z1202,Z1202⟩,⟨(R u37 Z1972 37),Z6853,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2811,(R (R Z7437 u44 44) u108 108),Z2811,Z2811⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z2980 121),(R (R Z7591 u21 21) u85 85),(R u65 Z30 65)⟩,⟨Z760,Z3873,Z760,Z760⟩,⟨(R u91 Z1426 91),Z5025,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2316 101),Z7013,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩,⟨⟨(R Z298 u102 102),(R u128 Z3246 128),Z7736,(R Z298 u102 102)⟩,⟨Z908,Z4168,Z908,Z908⟩,⟨Z1550,Z5165,Z1550,Z1550⟩,⟨Z2463,(R (R Z7189 u21 21) u85 85),Z2463,Z2463⟩⟩,⟨⟨Z501,Z3446,Z501,Z501⟩,⟨Z1106,Z4328,Z1106,Z1106⟩,⟨(R (R Z1761 u100 100) u102 102),Z5800,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 Z2686 116),(R (R Z7324 u21 21) u85 85),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z672,Z3694,Z672,Z672⟩,⟨Z1232,Z4548,Z1232,Z1232⟩,⟨(R u36 Z2028 36),Z6902,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z2852,Z7476,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u57 Z3117 57),(R (R Z7618 u21 21) u85 85),(R u65 Z62 65)⟩,⟨Z783,Z3922,Z783,Z783⟩,⟨(R Z1496 u89 89),Z5079,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R Z2353 u38 38),Z7060,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩,⟨⟨(R u72 Z388 72),(R u128 Z3301 128),(R (R Z7780 u44 44) u108 108),(R u72 Z388 72)⟩,⟨Z935,Z4206,Z935,Z935⟩,⟨(R u91 Z1585 91),Z5197,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),(R (R Z7218 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u91 Z546 91),Z3545,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1138,Z4368,Z1138,Z1138⟩,⟨(R u36 Z1819 36),Z6769,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u101 Z2732 101),(R (R Z7363 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z688,Z3750,Z688,Z688⟩,⟨Z1327,Z4640,Z1327,Z1327⟩,⟨Z2124,(R (R Z6933 u21 21) u85 85),Z2124,Z2124⟩,⟨(R u116 Z2886 116),Z7506,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3179 u64 64),Z7654,(R u1 Z100 1)⟩,⟨Z810,Z4086,Z810,Z810⟩,⟨Z1513,Z5099,Z1513,Z1513⟩,⟨Z2388,(R (R Z7102 u21 21) u85 85),Z2388,Z2388⟩⟩,⟨⟨(R u72 Z404 72),Z3317,(R (R Z7821 u44 44) u108 108),(R u72 Z404 72)⟩,⟨(R u91 Z982 91),Z4252,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1629 u64 64),Z5431,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2577,(R (R Z7258 u44 44) u108 108),Z2577,Z2577⟩⟩,⟨⟨(R Z590 u44 44),Z3589,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1167,Z4424,Z1167,Z1167⟩,⟨(R u101 Z1896 101),(R (R Z6810 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2778 u38 38),(R (R Z7404 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z712,Z3789,Z712,Z712⟩,⟨(R Z1357 u89 89),Z4692,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R Z2166 u108 108),(R (R Z6959 u21 21) u85 85),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7534,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z2952 57),(R (R Z7573 u21 21) u85 85),(R u1 Z18 1)⟩,⟨Z739,Z3840,Z739,Z739⟩,⟨(R u27 Z1398 27),Z4952,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2284 37),Z6989,(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3204,Z7699,(R u37 (R u1 Z201 1) 37)⟩,⟨Z883,Z4136,Z883,Z883⟩,⟨Z1538,Z5135,Z1538,Z1538⟩,⟨Z2431,Z7150,Z2431,Z2431⟩⟩,⟨⟨Z481,Z3390,Z481,Z481⟩,⟨Z1026,Z4302,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5570,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2627 116),Z7309,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z640,Z3653,Z640,Z640⟩,⟨Z1208,Z4508,Z1208,Z1208⟩,⟨(R u101 Z1986 101),(R (R Z6863 u44 44) u108 108),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2821,(R (R Z7446 u44 44) u108 108),Z2821,Z2821⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),(R (R Z7599 u21 21) u85 85),(R u65 Z34 65)⟩,⟨Z766,Z3877,Z766,Z766⟩,⟨(R u91 Z1430 91),Z5059,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2325,(R (R Z7019 u44 44) u108 108),Z2325,Z2325⟩⟩,⟨⟨(R Z322 u8 8),Z3257,(R (R Z7749 u44 44) u108 108),(R Z322 u8 8)⟩,⟨Z916,Z4176,Z916,Z916⟩,⟨(R u27 Z1554 27),Z5174,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2470,Z7196,Z2470,Z2470⟩⟩,⟨⟨Z508,Z3472,Z508,Z508⟩,⟨Z1110,Z4340,Z1110,Z1110⟩,⟨(R u36 Z1770 36),(R (R Z6718 u21 21) u85 85),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 Z2695 116),(R (R Z7329 u21 21) u85 85),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z676,Z3713,Z676,Z676⟩,⟨Z1238,Z4600,Z1238,Z1238⟩,⟨Z2064,Z6907,Z2064,Z2064⟩,⟨Z2856,(R (R Z7491 u21 21) u85 85),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z3137 121),(R (R Z7625 u21 21) u85 85),(R u65 Z66 65)⟩,⟨Z790,Z3950,Z790,Z790⟩,⟨Z1501,Z5086,Z1501,Z1501⟩,⟨Z2365,(R (R Z7082 u21 21) u85 85),Z2365,Z2365⟩⟩,⟨⟨(R u72 Z392 72),(R u128 Z3305 128),Z7789,(R u72 Z392 72)⟩,⟨(R u27 Z945 27),Z4220,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1592 91),Z5221,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2548,(R (R Z7225 u21 21) u85 85),Z2548,Z2548⟩⟩,⟨⟨(R u91 Z555 91),Z3563,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1142 u85 85),Z4378,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6784,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R Z2748 u85 85),(R (R Z7370 u44 44) u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z698,Z3757,Z698,Z698⟩,⟨(R Z1331 u25 25),Z4656,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2137,Z6937,Z2137,Z2137⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7512,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3184 u64 64),Z7661,(R u65 Z117 65)⟩,⟨(R u72 Z814 72),Z4096,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1517,Z5104,Z1517,Z1517⟩,⟨Z2398,Z7118,Z2398,Z2398⟩⟩,⟨⟨(R u1 Z415 1),Z3337,Z7835,(R u1 Z415 1)⟩,⟨Z992,Z4260,Z992,Z992⟩,⟨Z1634,Z5443,Z1634,Z1634⟩,⟨(R u116 Z2581 116),(R (R Z7265 u44 44) u108 108),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z596,Z3603,Z596,Z596⟩,⟨Z1181,Z4444,Z1181,Z1181⟩,⟨(R u101 Z1901 101),(R (R Z6822 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2792,(R (R Z7413 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨Z716,Z3814,Z716,Z716⟩,⟨(R u27 Z1365 27),Z4708,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2170,(R (R Z6963 u21 21) u85 85),Z2170,Z2170⟩,⟨(R u57 Z2923 57),Z7540,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z2933 121),(R (R Z7549 u44 44) u108 108),(R u1 Z4 1)⟩,⟨Z721,Z3823,Z721,Z721⟩,⟨(R u91 Z1379 91),Z4720,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,(R (R Z6969 u21 21) u85 85),Z2207,Z2207⟩⟩,⟨⟨(R u65 Z129 65),Z3193,(R (R Z7668 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u72 Z821 72),Z4108,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1526,Z5113,Z1526,Z1526⟩,⟨Z2406,Z7132,Z2406,Z2406⟩⟩,⟨⟨(R u65 Z443 65),Z3372,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1011 u52 52),Z4272,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1643,Z5479,Z1643,Z1643⟩,⟨Z2587,(R (R Z7275 u44 44) u108 108),Z2587,Z2587⟩⟩,⟨⟨Z612,Z3617,Z612,Z612⟩,⟨(R Z1195 u85 85),Z4464,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1959 37),Z6839,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2803 u102 102),(R (R Z7418 u21 21) u85 85),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z2973 121),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u65 Z23 65)⟩,⟨Z752,Z3860,Z752,Z752⟩,⟨(R u27 Z1403 27),Z4962,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2294 37),Z7003,(R u37 Z2294 37),(R u37 Z2294 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z3234 u59 59) u64 64),(R (R Z7715 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z896,Z4148,Z896,Z896⟩,⟨Z1543,Z5144,Z1543,Z1543⟩,⟨Z2437,Z7165,Z2437,Z2437⟩⟩,⟨⟨Z489,Z3432,Z489,Z489⟩,⟨(R u116 Z1031 116),Z4312,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5634,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2674 116),Z7314,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z660,Z3663,Z660,Z660⟩,⟨Z1219,Z4528,Z1219,Z1219⟩,⟨(R u101 Z1997 101),(R (R Z6888 u21 21) u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2829,(R (R Z7461 u44 44) u108 108),Z2829,Z2829⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R u116 Z3089 116) 128),(R (R Z7607 u21 21) u85 85),(R u1 Z39 1)⟩,⟨Z773,Z3883,Z773,Z773⟩,⟨(R Z1470 u25 25),Z5066,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2339,Z7029,Z2339,Z2339⟩⟩,⟨⟨(R u72 Z380 72),(R u128 Z3294 128),Z7770,(R u72 Z380 72)⟩,⟨Z927,Z4188,Z927,Z927⟩,⟨(R u27 Z1565 27),Z5179,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u128 Z2481 128),Z7207,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u27 Z520 27),Z3508,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1115,Z4354,Z1115,Z1115⟩,⟨Z1784,(R (R Z6741 u44 44) u108 108),Z1784,Z1784⟩,⟨Z2700,Z7341,Z2700,Z2700⟩⟩,⟨⟨Z681,Z3724,Z681,Z681⟩,⟨(R u72 Z1244 72),Z4614,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u121 Z2093 121),(R (R Z6919 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2863,(R (R Z7496 u21 21) u85 85),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z3149 121),(R (R Z7645 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R Z801 u8 8),Z4058,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1506,Z5091,Z1506,Z1506⟩,⟨(R Z2377 u102 102),Z7092,(R Z2377 u102 102),(R Z2377 u102 102)⟩⟩,⟨⟨(R u72 Z397 72),(R u128 Z3310 128),(R (R Z7801 u44 44) u108 108),(R u72 Z397 72)⟩,⟨(R u91 Z967 91),Z4236,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1606,Z5369,Z1606,Z1606⟩,⟨Z2561,(R (R Z7241 u44 44) u108 108),Z2561,Z2561⟩⟩,⟨⟨Z566,Z3570,Z566,Z566⟩,⟨Z1147,Z4404,Z1147,Z1147⟩,⟨(R u37 Z1880 37),Z6797,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2764,(R (R Z7380 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z704,Z3763,Z704,Z704⟩,⟨Z1350,Z4666,Z1350,Z1350⟩,⟨Z2152,(R (R Z6946 u21 21) u85 85),Z2152,Z2152⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7520,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7558,(R u1 Z8 1)⟩,⟨Z726,Z3829,Z726,Z726⟩,⟨(R u91 Z1388 91),Z4906,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z6975 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩⟩,⟨⟨(R Z162 u8 8),(R u128 Z3197 128),Z7676,(R Z162 u8 8)⟩,⟨Z830,Z4122,Z830,Z830⟩,⟨Z1531,Z5120,Z1531,Z1531⟩,⟨Z2418,Z7140,Z2418,Z2418⟩⟩,⟨⟨Z462,Z3378,Z462,Z462⟩,⟨(R Z1015 u52 52),Z4286,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u128 Z1648 128),Z5492,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R (R Z2615 u52 52) u59 59),Z7296,(R (R Z2615 u52 52) u59 59),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨(R Z616 u108 108),Z3632,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1199,Z4484,Z1199,Z1199⟩,⟨(R u37 Z1969 37),(R (R Z6849 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2807,(R (R Z7427 u44 44) u108 108),Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z2977 121),(R (R Z7588 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z757,Z3864,Z757,Z757⟩,⟨(R u91 Z1423 91),Z5003,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2310 101),(R (R Z7009 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R u128 Z3240 128),Z7721,(R (R Z271 u8 8) u38 38)⟩,⟨Z904,Z4162,Z904,Z904⟩,⟨Z1547,Z5162,Z1547,Z1547⟩,⟨(R (R Z2458 u44 44) u64 64),Z7180,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨Z498,Z3439,Z498,Z498⟩,⟨(R u116 Z1035 116),Z4322,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1737 u38 38),Z5718,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2680 116),(R (R Z7321 u21 21) u85 85),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z669,Z3670,Z669,Z669⟩,⟨(R Z1227 u8 8),Z4540,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2009,Z6895,Z2009,Z2009⟩,⟨Z2845,(R (R Z7469 u44 44) u108 108),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z3110 57),(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),(R u1 Z43 1)⟩,⟨Z777,Z3902,Z777,Z777⟩,⟨Z1489,Z5072,Z1489,Z1489⟩,⟨Z2348,Z7045,Z2348,Z2348⟩⟩,⟨⟨(R u72 Z385 72),(R u128 Z3298 128),(R (R Z7776 u44 44) u108 108),(R u72 Z385 72)⟩,⟨Z932,Z4196,Z932,Z932⟩,⟨(R u27 Z1572 27),Z5188,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2519 121),(R (R Z7215 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u27 Z531 27),Z3515,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1135,Z4362,Z1135,Z1135⟩,⟨(R Z1814 u100 100),(R (R Z6757 u44 44) u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u37 Z2712 37),Z7353,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z685,Z3746,Z685,Z685⟩,⟨Z1307,Z4628,Z1307,Z1307⟩,⟨(R u121 Z2106 121),(R (R Z6925 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7503,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3166,Z7650,(R u1 Z90 1)⟩,⟨Z806,Z4072,Z806,Z806⟩,⟨Z1510,Z5096,Z1510,Z1510⟩,⟨Z2382,(R (R Z7099 u21 21) u85 85),Z2382,Z2382⟩⟩,⟨⟨(R u72 Z401 72),(R u128 Z3314 128),Z7815,(R u72 Z401 72)⟩,⟨(R u91 Z977 91),Z4246,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1620,Z5399,Z1620,Z1620⟩,⟨(R u116 Z2571 116),(R (R Z7250 u44 44) u108 108),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R Z587 u44 44),Z3577,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1156,Z4414,Z1156,Z1156⟩,⟨(R (R u37 Z1888 37) u38 38),Z6804,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z7398 u21 21) u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z708,Z3784,Z708,Z708⟩,⟨(R Z1354 u89 89),Z4680,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2163,(R (R Z6952 u44 44) u108 108),Z2163,Z2163⟩,⟨(R u128 Z2900 128),Z7531,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2949 57),(R (R Z7570 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z733,Z3835,Z733,Z733⟩,⟨(R u27 Z1395 27),Z4917,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z6983,Z2276,Z2276⟩⟩,⟨⟨(R u72 Z184 72),Z3201,Z7688,(R u72 Z184 72)⟩,⟨(R u65 Z866 65),Z4130,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1535,Z5131,Z1535,Z1535⟩,⟨Z2427,Z7146,Z2427,Z2427⟩⟩,⟨⟨Z475,Z3385,Z475,Z475⟩,⟨Z1021,Z4296,Z1021,Z1021⟩,⟨Z1653,Z5505,Z1653,Z1653⟩,⟨(R u116 Z2621 116),Z7301,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z630,Z3641,Z630,Z630⟩,⟨Z1203,Z4500,Z1203,Z1203⟩,⟨(R u37 Z1973 37),Z6854,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2813,Z7438,Z2813,Z2813⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z2981 121),(R (R Z7595 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z761,Z3874,Z761,Z761⟩,⟨(R u91 Z1427 91),Z5027,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2317 101),Z7014,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩,⟨⟨Z300,(R u128 Z3247 128),Z7739,Z300⟩,⟨Z909,Z4172,Z909,Z909⟩,⟨Z1551,Z5168,Z1551,Z1551⟩,⟨(R u128 Z2464 128),Z7191,(R u128 Z2464 128),(R u128 Z2464 128)⟩⟩,⟨⟨Z504,Z3460,Z504,Z504⟩,⟨Z1107,Z4334,Z1107,Z1107⟩,⟨(R Z1762 u100 100),Z5805,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2688 116),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z673,Z3696,Z673,Z673⟩,⟨(R u72 Z1233 72),Z4552,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6904 u21 21) u85 85),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2853,Z7477,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z3118 57),(R (R Z7620 u21 21) u85 85),(R u65 Z63 65)⟩,⟨Z784,Z3926,Z784,Z784⟩,⟨(R (R Z1498 u85 85) u89 89),Z5081,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R Z2354 u38 38),(R (R Z7061 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩,⟨⟨(R u72 Z389 72),(R u128 Z3302 128),Z7782,(R u72 Z389 72)⟩,⟨Z936,Z4208,Z936,Z936⟩,⟨(R u91 Z1586 91),Z5208,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2537,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),Z2537,Z2537⟩⟩,⟨⟨(R u91 Z548 91),Z3546,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1139,Z4372,Z1139,Z1139⟩,⟨(R u36 Z1822 36),Z6770,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u101 Z2734 101),Z7364,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z689,Z3752,Z689,Z689⟩,⟨(R Z1328 u25 25),Z4644,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2126,Z6934,Z2126,Z2126⟩,⟨(R u128 Z2887 128),Z7507,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3180 u64 64),Z7655,(R u1 Z101 1)⟩,⟨(R u72 Z811 72),Z4088,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1514,Z5100,Z1514,Z1514⟩,⟨Z2389,(R (R Z7105 u21 21) u85 85),Z2389,Z2389⟩⟩,⟨⟨(R u72 Z405 72),Z3319,(R (R Z7824 u44 44) u108 108),(R u72 Z405 72)⟩,⟨Z985,Z4254,Z985,Z985⟩,⟨(R Z1630 u64 64),Z5432,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2578 116),Z7259,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R Z591 u44 44),Z3591,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1168,Z4428,Z1168,Z1168⟩,⟨(R u101 Z1897 101),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2779 u38 38),Z7405,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z713,Z3810,Z713,Z713⟩,⟨(R Z1358 u89 89),Z4696,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R Z2167 u108 108),(R (R Z6960 u21 21) u85 85),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u116 Z2904 116),Z7536,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z2953 57),(R (R Z7575 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z742,Z3841,Z742,Z742⟩,⟨(R u27 Z1399 27),Z4953,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2285 37),Z6992,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3209,Z7703,(R u37 (R u1 Z207 1) 37)⟩,⟨Z885,Z4140,Z885,Z885⟩,⟨Z1539,Z5136,Z1539,Z1539⟩,⟨Z2432,(R (R Z7152 u44 44) u108 108),Z2432,Z2432⟩⟩,⟨⟨Z482,Z3412,Z482,Z482⟩,⟨Z1027,Z4304,Z1027,Z1027⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5587,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2630 116),Z7310,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z642,Z3654,Z642,Z642⟩,⟨Z1210,Z4512,Z1210,Z1210⟩,⟨(R u101 Z1987 101),(R (R Z6864 u44 44) u108 108),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2824,Z7447,Z2824,Z2824⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3074 u52 52) u59 59) u64 64),(R (R Z7600 u21 21) u85 85),Z35⟩,⟨Z768,Z3879,Z768,Z768⟩,⟨Z1446,Z5060,Z1446,Z1446⟩,⟨Z2329,(R (R Z7020 u44 44) u108 108),Z2329,Z2329⟩⟩,⟨⟨(R Z323 u8 8),(R Z3263 u123 123),(R (R Z7751 u44 44) u108 108),(R Z323 u8 8)⟩,⟨Z918,Z4180,Z918,Z918⟩,⟨(R u27 Z1558 27),Z5175,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u128 Z2471 128),Z7200,(R u128 Z2471 128),(R u128 Z2471 128)⟩⟩,⟨⟨Z509,Z3475,Z509,Z509⟩,⟨Z1111,Z4342,Z1111,Z1111⟩,⟨(R u36 Z1771 36),(R (R Z6724 u44 44) u108 108),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R (R Z7330 u21 21) u85 85),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z677,Z3716,Z677,Z677⟩,⟨(R u72 Z1239 72),Z4604,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u57 Z2067 57),(R (R Z6910 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2857,(R (R Z7492 u21 21) u85 85),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z3138 121),(R (R Z7630 u21 21) u85 85),(R u65 Z67 65)⟩,⟨Z793,Z3970,Z793,Z793⟩,⟨Z1502,Z5087,Z1502,Z1502⟩,⟨Z2368,Z7086,Z2368,Z2368⟩⟩,⟨⟨(R u72 Z393 72),(R u128 Z3306 128),Z7794,(R u72 Z393 72)⟩,⟨(R u27 Z947 27),Z4224,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1596 91),Z5278,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2551,Z7228,Z2551,Z2551⟩⟩,⟨⟨(R u91 Z557 91),Z3564,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1143 u85 85),Z4380,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6785,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2753,Z7371,Z2753,Z2753⟩⟩,⟨⟨Z700,Z3758,Z700,Z700⟩,⟨Z1344,Z4657,Z1344,Z1344⟩,⟨(R Z2138 u44 44),Z6938,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u116 Z2891 116),Z7513,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u128 Z3186 128),Z7662,(R u65 Z118 65)⟩,⟨Z815,Z4100,Z815,Z815⟩,⟨Z1518,Z5106,Z1518,Z1518⟩,⟨Z2401,Z7119,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z417 1),Z3339,Z7846,(R u1 Z417 1)⟩,⟨Z1000,Z4264,Z1000,Z1000⟩,⟨Z1635,Z5452,Z1635,Z1635⟩,⟨(R u116 Z2582 116),Z7269,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z602,Z3613,Z602,Z602⟩,⟨Z1182,Z4448,Z1182,Z1182⟩,⟨(R u101 Z1902 101),Z6829,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2794,(R (R Z7414 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨Z717,Z3816,Z717,Z717⟩,⟨(R u27 Z1371 27),Z4710,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z2924 57),Z7543,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2939 121),(R (R Z7550 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z722,Z3824,Z722,Z722⟩,⟨(R u91 Z1380 91),Z4724,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2211,Z6972,Z2211,Z2211⟩⟩,⟨⟨(R u65 Z130 65),Z3194,(R (R Z7670 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z822,Z4112,Z822,Z822⟩,⟨Z1527,Z5114,Z1527,Z1527⟩,⟨Z2407,Z7137,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z450 65),Z3373,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1012 u52 52),Z4278,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u128 Z1645 128),Z5484,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2592,(R (R Z7276 u44 44) u108 108),Z2592,Z2592⟩⟩,⟨⟨(R Z613 u108 108),Z3618,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1196 u85 85),Z4468,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1960 37),(R (R Z6841 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2804 u102 102),(R (R Z7420 u21 21) u85 85),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u121 Z2974 121),(R (R Z7582 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z753,Z3861,Z753,Z753⟩,⟨(R u27 Z1404 27),Z4963,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2299,Z7004,Z2299,Z2299⟩⟩,⟨⟨Z247,(R (R Z3236 u59 59) u64 64),(R (R Z7716 u44 44) u108 108),Z247⟩,⟨Z898,Z4154,Z898,Z898⟩,⟨Z1544,Z5158,Z1544,Z1544⟩,⟨Z2439,Z7173,Z2439,Z2439⟩⟩,⟨⟨Z492,Z3434,Z492,Z492⟩,⟨Z1032,Z4314,Z1032,Z1032⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5661,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2675 116),Z7317,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z665,Z3665,Z665,Z665⟩,⟨(R Z1222 u8 8),Z4532,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1998 101),Z6892,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2830,Z7462,Z2830,Z2830⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R u116 Z3096 116) 128),(R (R Z7609 u21 21) u85 85),(R u1 Z40 1)⟩,⟨Z774,Z3884,Z774,Z774⟩,⟨Z1476,Z5069,Z1476,Z1476⟩,⟨Z2341,Z7039,Z2341,Z2341⟩⟩,⟨⟨(R u72 Z382 72),(R u128 Z3295 128),Z7771,(R u72 Z382 72)⟩,⟨Z929,Z4190,Z929,Z929⟩,⟨(R u27 Z1566 27),Z5181,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2483 u108 108),(R (R Z7208 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R u27 Z522 27),Z3509,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1132,Z4355,Z1132,Z1132⟩,⟨Z1791,Z6745,Z1791,Z1791⟩,⟨(R u37 Z2703 37),Z7344,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z682,Z3739,Z682,Z682⟩,⟨(R u72 Z1246 72),Z4616,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u121 Z2096 121),Z6920,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2869,(R (R Z7498 u21 21) u85 85),Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z87,(R u121 Z3150 121),Z7646,Z87⟩,⟨(R Z802 u8 8),Z4062,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1507,Z5093,Z1507,Z1507⟩,⟨(R Z2379 u102 102),(R (R Z7095 u21 21) u85 85),(R Z2379 u102 102),(R Z2379 u102 102)⟩⟩,⟨⟨(R u72 Z398 72),(R u128 Z3311 128),Z7805,(R u72 Z398 72)⟩,⟨(R u91 Z970 91),Z4238,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1608,Z5372,Z1608,Z1608⟩,⟨(R Z2563 u52 52),Z7242,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z570,Z3572,Z570,Z570⟩,⟨Z1148,Z4406,Z1148,Z1148⟩,⟨(R u37 Z1881 37),(R (R Z6799 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2766,(R (R Z7381 u44 44) u108 108),Z2766,Z2766⟩⟩,⟨⟨Z705,Z3764,Z705,Z705⟩,⟨Z1351,Z4668,Z1351,Z1351⟩,⟨Z2160,Z6948,Z2160,Z2160⟩,⟨(R u116 Z2897 116),Z7522,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2946,(R (R Z7567 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z728,Z3830,Z728,Z728⟩,⟨(R u91 Z1390 91),Z4908,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2220 u108 108) u123 123),Z6976,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩⟩,⟨⟨(R u72 Z172 72),(R u128 Z3198 128),Z7679,(R u72 Z172 72)⟩,⟨(R u1 Z833 1),Z4124,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1532,Z5123,Z1532,Z1532⟩,⟨Z2420,Z7142,Z2420,Z2420⟩⟩,⟨⟨Z469,Z3380,Z469,Z469⟩,⟨Z1016,Z4288,Z1016,Z1016⟩,⟨(R u128 Z1650 128),Z5495,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R (R Z2616 u52 52) u59 59),Z7297,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R Z617 u108 108),Z3633,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1200 u85 85),Z4488,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1970 37),Z6850,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2808,Z7428,Z2808,Z2808⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z2978 121),(R (R Z7589 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z758,Z3866,Z758,Z758⟩,⟨(R u91 Z1424 91),Z5008,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2311 101),Z7010,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨(R Z272 u38 38),(R u128 Z3241 128),(R (R Z7734 u44 44) u108 108),(R Z272 u38 38)⟩,⟨Z905,Z4164,Z905,Z905⟩,⟨Z1548,Z5163,Z1548,Z1548⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z7181 u44 44) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨Z499,Z3441,Z499,Z499⟩,⟨Z1036,Z4324,Z1036,Z1036⟩,⟨(R (R Z1759 u100 100) u102 102),Z5796,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 Z2682 116),(R (R Z7322 u21 21) u85 85),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z670,Z3689,Z670,Z670⟩,⟨(R u72 Z1230 72),Z4544,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2011,Z6898,Z2011,Z2011⟩,⟨Z2847,(R (R Z7471 u44 44) u108 108),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z3111 57),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R u1 Z44 1)⟩,⟨Z780,Z3914,Z780,Z780⟩,⟨(R (R Z1494 u85 85) u89 89),Z5073,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R Z2350 u38 38),(R (R Z7055 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩,⟨⟨(R u72 Z386 72),(R u128 Z3299 128),(R (R Z7777 u44 44) u108 108),(R u72 Z386 72)⟩,⟨Z933,Z4198,Z933,Z933⟩,⟨(R u91 Z1580 91),Z5189,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2523 121),(R (R Z7216 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u91 Z541 91),Z3536,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1136,Z4364,Z1136,Z1136⟩,⟨(R Z1815 u100 100),Z6764,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u37 Z2714 37),(R (R Z7355 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z686,Z3747,Z686,Z686⟩,⟨Z1323,Z4632,Z1323,Z1323⟩,⟨Z2112,Z6926,Z2112,Z2112⟩,⟨(R (R Z2884 u52 52) u64 64),Z7504,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3175,Z7652,(R u1 Z91 1)⟩,⟨(R u72 Z808 72),Z4076,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1511,Z5097,Z1511,Z1511⟩,⟨Z2385,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z2385,Z2385⟩⟩,⟨⟨(R u72 Z402 72),(R u128 Z3315 128),(R (R Z7818 u44 44) u108 108),(R u72 Z402 72)⟩,⟨(R u91 Z979 91),Z4248,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1627,Z5401,Z1627,Z1627⟩,⟨Z2573,Z7251,Z2573,Z2573⟩⟩,⟨⟨(R Z588 u44 44),Z3578,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1157,Z4416,Z1157,Z1157⟩,⟨(R u101 Z1894 101),(R (R Z6807 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2776 u38 38),Z7399,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z709,Z3786,Z709,Z709⟩,⟨(R Z1355 u89 89),Z4684,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2164 u108 108),Z6953,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2901,(R (R Z7532 u44 44) u108 108),Z2901,Z2901⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2950 57),(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),(R u1 Z16 1)⟩,⟨Z735,Z3837,Z735,Z735⟩,⟨(R u27 Z1396 27),Z4928,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2278 37),(R (R Z6985 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩,⟨⟨(R Z191 u100 100),Z3202,(R (R Z7690 u44 44) u108 108),(R Z191 u100 100)⟩,⟨(R u65 Z872 65),Z4132,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1536,Z5132,Z1536,Z1536⟩,⟨Z2429,Z7147,Z2429,Z2429⟩⟩,⟨⟨Z478,Z3386,Z478,Z478⟩,⟨(R u116 Z1022 116),Z4298,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1659,Z5552,Z1659,Z1659⟩,⟨(R u116 Z2623 116),Z7304,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z634,Z3642,Z634,Z634⟩,⟨Z1205,Z4504,Z1205,Z1205⟩,⟨(R u37 Z1974 37),(R (R Z6856 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2815,Z7439,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2982 121),(R (R Z7597 u21 21) u85 85),(R u65 Z32 65)⟩,⟨Z764,Z3875,Z764,Z764⟩,⟨(R u91 Z1428 91),Z5057,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2320 101),(R (R Z7016 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩,⟨⟨Z317,Z3251,(R (R Z7741 u44 44) u108 108),Z317⟩,⟨Z911,Z4174,Z911,Z911⟩,⟨Z1552,Z5171,Z1552,Z1552⟩,⟨Z2465,Z7192,Z2465,Z2465⟩⟩,⟨⟨Z506,Z3469,Z506,Z506⟩,⟨Z1108,Z4336,Z1108,Z1108⟩,⟨(R Z1763 u102 102),Z5841,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2691 116),(R (R Z7326 u21 21) u85 85),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z674,Z3706,Z674,Z674⟩,⟨(R u72 Z1235 72),Z4592,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u72 Z2057 72),Z6905,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2854,(R (R Z7489 u21 21) u85 85),Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z3132 121),(R (R Z7621 u21 21) u85 85),(R u65 Z64 65)⟩,⟨Z787,Z3930,Z787,Z787⟩,⟨(R (R Z1499 u85 85) u89 89),Z5082,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2355 u38 38),Z7071,(R Z2355 u38 38),(R Z2355 u38 38)⟩⟩,⟨⟨(R u72 Z390 72),(R u128 Z3303 128),Z7784,(R u72 Z390 72)⟩,⟨(R u27 Z938 27),Z4210,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1590 91),Z5214,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2541,(R (R Z7221 u21 21) u85 85),Z2541,Z2541⟩⟩,⟨⟨(R u91 Z550 91),Z3550,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1140,Z4374,Z1140,Z1140⟩,⟨(R u36 Z1825 36),(R (R Z6772 u44 44) u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u101 Z2738 101),Z7367,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z690,Z3754,Z690,Z690⟩,⟨(R Z1329 u25 25),Z4648,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2135,Z6935,Z2135,Z2135⟩,⟨Z2888,Z7509,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3181 u64 64),Z7658,(R u65 Z115 65)⟩,⟨(R u72 Z812 72),Z4092,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1515,Z5101,Z1515,Z1515⟩,⟨Z2392,Z7108,Z2392,Z2392⟩⟩,⟨⟨Z406,Z3321,(R (R Z7825 u44 44) u108 108),Z406⟩,⟨Z989,Z4256,Z989,Z989⟩,⟨(R Z1631 u64 64),Z5439,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2579 116),Z7262,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z592,Z3593,Z592,Z592⟩,⟨(R Z1170 u21 21),Z4436,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1898 101),(R (R Z6812 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2786,(R (R Z7411 u21 21) u85 85),Z2786,Z2786⟩⟩,⟨⟨Z714,Z3811,Z714,Z714⟩,⟨(R u27 Z1363 27),Z4700,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2168,(R (R Z6961 u21 21) u85 85),Z2168,Z2168⟩,⟨(R u128 Z2905 128),Z7537,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z2954 57),(R (R Z7576 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z745,Z3854,Z745,Z745⟩,⟨(R u27 Z1400 27),Z4955,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2287 37),(R (R Z6994 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3211,(R (R Z7705 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z887,Z4142,Z887,Z887⟩,⟨Z1540,Z5137,Z1540,Z1540⟩,⟨Z2433,(R (R Z7153 u44 44) u108 108),Z2433,Z2433⟩⟩,⟨⟨Z484,Z3413,Z484,Z484⟩,⟨(R u116 Z1028 116),Z4306,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5596,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2632,Z7311,Z2632,Z2632⟩⟩,⟨⟨Z643,Z3656,Z643,Z643⟩,⟨Z1212,Z4520,Z1212,Z1212⟩,⟨(R u101 Z1988 101),(R (R Z6866 u44 44) u108 108),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2825,Z7453,Z2825,Z2825⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3075 u44 44) u59 59) u64 64),(R (R Z7602 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z770,Z3880,Z770,Z770⟩,⟨Z1447,Z5061,Z1447,Z1447⟩,⟨Z2330,Z7022,Z2330,Z2330⟩⟩,⟨⟨(R Z324 u8 8),(R u128 Z3291 128),(R (R Z7752 u44 44) u108 108),(R Z324 u8 8)⟩,⟨Z920,Z4182,Z920,Z920⟩,⟨(R u27 Z1559 27),Z5176,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u128 Z2475 128),(R (R Z7202 u21 21) u85 85),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z510,Z3489,Z510,Z510⟩,⟨Z1112,Z4344,Z1112,Z1112⟩,⟨(R u36 Z1773 36),Z6725,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z7333,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z678,Z3718,Z678,Z678⟩,⟨Z1240,Z4607,Z1240,Z1240⟩,⟨(R u57 Z2070 57),Z6911,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2858,(R (R Z7493 u21 21) u85 85),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z3142 121),(R (R Z7636 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z796,Z4050,Z796,Z796⟩,⟨Z1503,Z5088,Z1503,Z1503⟩,⟨Z2371,Z7087,Z2371,Z2371⟩⟩,⟨⟨(R u72 Z394 72),(R u128 Z3307 128),(R (R Z7797 u44 44) u108 108),(R u72 Z394 72)⟩,⟨(R u27 Z954 27),Z4226,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1597 91),Z5283,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2558,Z7229,Z2558,Z2558⟩⟩,⟨⟨(R u91 Z558 91),Z3566,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1144 u85 85),Z4388,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z6786 u44 44) u108 108),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2755,Z7375,Z2755,Z2755⟩⟩,⟨⟨Z701,Z3759,Z701,Z701⟩,⟨Z1345,Z4658,Z1345,Z1345⟩,⟨(R Z2140 u44 44),(R (R Z6939 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u116 Z2892 116),(R (R Z7515 u44 44) u108 108),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3187 128),Z7664,(R u65 Z125 65)⟩,⟨(R u72 Z817 72),Z4104,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1519,Z5108,Z1519,Z1519⟩,⟨Z2403,(R (R Z7121 u44 44) u108 108),Z2403,Z2403⟩⟩,⟨⟨(R u65 Z434 65),Z3341,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1001,Z4266,Z1001,Z1001⟩,⟨(R u128 Z1636 128),Z5460,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u116 Z2583 116),Z7270,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z603,Z3614,Z603,Z603⟩,⟨Z1183,Z4452,Z1183,Z1183⟩,⟨(R u101 Z1903 101),Z6830,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2797,(R (R Z7415 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z718,Z3817,Z718,Z718⟩,⟨(R u27 Z1372 27),Z4712,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z6965 u21 21) u85 85),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7544,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2940 121),Z7554,(R u1 Z6 1)⟩,⟨Z723,Z3825,Z723,Z723⟩,⟨(R u91 Z1381 91),Z4728,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2214,Z6973,Z2214,Z2214⟩⟩,⟨⟨Z141,(R u128 Z3195 128),(R (R Z7671 u44 44) u108 108),Z141⟩,⟨(R u72 Z823 72),Z4114,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1528,Z5115,Z1528,Z1528⟩,⟨Z2414,(R (R Z7138 u44 44) u108 108),Z2414,Z2414⟩⟩,⟨⟨(R Z455 u89 89),Z3375,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R Z1013 u52 52),Z4280,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1646,Z5487,Z1646,Z1646⟩,⟨Z2594,Z7280,Z2594,Z2594⟩⟩,⟨⟨(R Z614 u108 108),Z3619,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1197 u85 85),Z4472,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1961 37),Z6842,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2805 u102 102),(R (R Z7421 u21 21) u85 85),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z2975 121),(R (R Z7585 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z754,Z3862,Z754,Z754⟩,⟨(R u91 Z1421 91),Z4965,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2304 101),Z7006,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z3237 u59 59),Z7718,(R (R Z269 u8 8) u38 38)⟩,⟨Z899,Z4156,Z899,Z899⟩,⟨Z1545,Z5159,Z1545,Z1545⟩,⟨Z2444,Z7177,Z2444,Z2444⟩⟩,⟨⟨Z495,Z3436,Z495,Z495⟩,⟨(R u116 Z1033 116),Z4316,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1712,Z5673,Z1712,Z1712⟩,⟨(R u116 Z2677 116),Z7318,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z666,Z3666,Z666,Z666⟩,⟨(R Z1224 u8 8),Z4536,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z1999 101),Z6893,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2839,Z7466,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3105,(R (R Z7610 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z775,Z3885,Z775,Z775⟩,⟨Z1477,Z5070,Z1477,Z1477⟩,⟨Z2342,(R (R Z7040 u21 21) u85 85),Z2342,Z2342⟩⟩,⟨⟨(R u72 Z383 72),(R u128 Z3296 128),Z7773,(R u72 Z383 72)⟩,⟨Z930,Z4192,Z930,Z930⟩,⟨(R u27 Z1570 27),Z5182,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2490 57),Z7212,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u27 Z524 27),Z3510,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1133,Z4356,Z1133,Z1133⟩,⟨(R Z1812 u100 100),Z6750,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u37 Z2706 37),(R (R Z7346 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z683,Z3742,Z683,Z683⟩,⟨(R u72 Z1247 72),Z4620,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u121 Z2100 121),Z6921,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2875,(R (R Z7499 u21 21) u85 85),Z2875,Z2875⟩⟩⟩,⟨⟨⟨Z88,Z3155,Z7647,Z88⟩,⟨(R Z803 u8 8),Z4064,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1508,Z5094,Z1508,Z1508⟩,⟨(R Z2380 u102 102),(R (R Z7096 u21 21) u85 85),(R Z2380 u102 102),(R Z2380 u102 102)⟩⟩,⟨⟨(R u72 Z399 72),(R u128 Z3312 128),Z7806,(R u72 Z399 72)⟩,⟨(R u91 Z971 91),Z4240,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1617,Z5383,Z1617,Z1617⟩,⟨(R u116 Z2568 116),Z7245,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z576,Z3574,Z576,Z576⟩,⟨Z1154,Z4408,Z1154,Z1154⟩,⟨(R u37 Z1882 37),Z6800,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2768,Z7385,Z2768,Z2768⟩⟩,⟨⟨Z706,Z3776,Z706,Z706⟩,⟨Z1352,Z4672,Z1352,Z1352⟩,⟨Z2161,Z6949,Z2161,Z2161⟩,⟨(R u116 Z2898 116),(R (R Z7524 u44 44) u108 108),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2947 57),(R (R Z7568 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z729,Z3832,Z729,Z729⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4912,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R (R Z2221 u108 108) u123 123),Z6977,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩⟩,⟨⟨Z175,(R u128 Z3199 128),Z7680,Z175⟩,⟨(R u1 Z840 1),Z4126,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1533,Z5127,Z1533,Z1533⟩,⟨Z2421,Z7143,Z2421,Z2421⟩⟩,⟨⟨Z471,Z3382,Z471,Z471⟩,⟨Z1018,Z4290,Z1018,Z1018⟩,⟨(R u128 Z1651 128),Z5503,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R (R Z2618 u52 52) u59 59),Z7299,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨Z618,Z3635,Z618,Z618⟩,⟨Z1201,Z4492,Z1201,Z1201⟩,⟨(R u37 Z1971 37),Z6851,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2810,Z7429,Z2810,Z2810⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z2979 121),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u65 Z29 65)⟩,⟨Z759,Z3868,Z759,Z759⟩,⟨(R u91 Z1425 91),Z5022,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2313 101),Z7011,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩,⟨⟨(R u72 Z287 72),(R u128 Z3245 128),Z7735,(R u72 Z287 72)⟩,⟨Z906,Z4166,Z906,Z906⟩,⟨Z1549,Z5164,Z1549,Z1549⟩,⟨(R (R Z2461 u44 44) u64 64),Z7182,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩⟩,⟨⟨Z500,Z3443,Z500,Z500⟩,⟨Z1095,Z4326,Z1095,Z1095⟩,⟨(R (R Z1760 u100 100) u102 102),Z5798,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u116 Z2684 116),(R (R Z7323 u21 21) u85 85),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z671,Z3690,Z671,Z671⟩,⟨Z1231,Z4546,Z1231,Z1231⟩,⟨(R u36 Z2016 36),Z6901,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2850,(R (R Z7472 u44 44) u108 108),Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z3112 57),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R u1 Z45 1)⟩,⟨Z781,Z3915,Z781,Z781⟩,⟨(R (R Z1495 u85 85) u89 89),Z5076,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R Z2351 u38 38),Z7059,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩,⟨⟨(R u72 Z387 72),(R u128 Z3300 128),(R (R Z7779 u44 44) u108 108),(R u72 Z387 72)⟩,⟨Z934,Z4204,Z934,Z934⟩,⟨(R u91 Z1584 91),Z5191,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),(R (R Z7217 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u91 Z544 91),Z3540,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1137,Z4366,Z1137,Z1137⟩,⟨Z1817,Z6765,Z1817,Z1817⟩,⟨(R u101 Z2729 101),Z7356,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z687,Z3749,Z687,Z687⟩,⟨Z1324,Z4636,Z1324,Z1324⟩,⟨Z2117,Z6929,Z2117,Z2117⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R Z7505 u44 44) u108 108),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3178,(R (R Z7653 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z809,Z4078,Z809,Z809⟩,⟨Z1512,Z5098,Z1512,Z1512⟩,⟨Z2386,(R (R Z7101 u21 21) u85 85),Z2386,Z2386⟩⟩,⟨⟨(R u72 Z403 72),(R u128 Z3316 128),(R (R Z7820 u44 44) u108 108),(R u72 Z403 72)⟩,⟨(R u91 Z980 91),Z4250,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1628 u64 64),Z5420,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2574,Z7257,Z2574,Z2574⟩⟩,⟨⟨(R Z589 u44 44),Z3579,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1158,Z4420,Z1158,Z1158⟩,⟨(R u101 Z1895 101),(R (R Z6808 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2777 u38 38),Z7401,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z710,Z3787,Z710,Z710⟩,⟨(R Z1356 u89 89),Z4688,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2165 u108 108),Z6956,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7533,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2951 57),(R (R Z7572 u21 21) u85 85),(R u1 Z17 1)⟩,⟨Z738,Z3839,Z738,Z738⟩,⟨(R u27 Z1397 27),Z4933,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2281 37),Z6986,(R u37 Z2281 37),(R u37 Z2281 37)⟩⟩,⟨⟨Z194,Z3203,(R (R Z7698 u44 44) u108 108),Z194⟩,⟨(R (R Z878 u85 85) u89 89),Z4134,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1537,Z5134,Z1537,Z1537⟩,⟨Z2430,Z7149,Z2430,Z2430⟩⟩,⟨⟨Z480,Z3388,Z480,Z480⟩,⟨(R u116 Z1025 116),Z4300,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5557,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2626 116),(R (R Z7307 u21 21) u85 85),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z639,Z3652,Z639,Z639⟩,⟨Z1206,Z4506,Z1206,Z1206⟩,⟨(R u101 Z1985 101),Z6860,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2819,Z7442,Z2819,Z2819⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2998,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),(R u65 Z33 65)⟩,⟨Z765,Z3876,Z765,Z765⟩,⟨(R u91 Z1429 91),Z5058,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2322 101),(R (R Z7017 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3253,(R (R Z7748 u44 44) u108 108),(R Z321 u8 8)⟩,⟨Z914,Z4175,Z914,Z914⟩,⟨Z1553,Z5172,Z1553,Z1553⟩,⟨(R u128 Z2469 128),(R (R Z7195 u44 44) u108 108),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z507,Z3470,Z507,Z507⟩,⟨Z1109,Z4338,Z1109,Z1109⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨(R u116 (R Z2694 u100 100) 116),(R (R Z7327 u21 21) u85 85),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z675,Z3708,Z675,Z675⟩,⟨(R u72 Z1237 72),Z4596,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R Z2058 u100 100) u102 102),Z6906,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨Z2855,(R (R Z7490 u21 21) u85 85),Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z3136 121),(R (R Z7624 u21 21) u85 85),(R u65 Z65 65)⟩,⟨Z789,Z3942,Z789,Z789⟩,⟨Z1500,Z5085,Z1500,Z1500⟩,⟨Z2356,(R (R Z7075 u44 44) u108 108),Z2356,Z2356⟩⟩,⟨⟨(R u72 Z391 72),(R u128 Z3304 128),Z7785,(R u72 Z391 72)⟩,⟨(R u27 Z941 27),Z4212,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1591 91),Z5218,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2547,(R (R Z7222 u21 21) u85 85),Z2547,Z2547⟩⟩,⟨⟨(R u91 Z554 91),Z3551,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1141,Z4376,Z1141,Z1141⟩,⟨(R u36 Z1831 36),Z6773,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u101 Z2740 101),Z7368,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z691,Z3756,Z691,Z691⟩,⟨(R Z1330 u25 25),Z4652,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2136,Z6936,Z2136,Z2136⟩,⟨Z2889,Z7510,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3182 u64 64),(R (R Z7660 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z813,Z4094,Z813,Z813⟩,⟨Z1516,Z5103,Z1516,Z1516⟩,⟨Z2394,(R (R Z7111 u44 44) u108 108),Z2394,Z2394⟩⟩,⟨⟨(R u1 Z411 1),Z3327,(R (R Z7830 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z990,Z4258,Z990,Z990⟩,⟨(R Z1632 u64 64),Z5441,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2580 116),Z7263,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z593,Z3596,Z593,Z593⟩,⟨Z1173,Z4440,Z1173,Z1173⟩,⟨(R u101 Z1899 101),(R (R Z6815 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2790,(R (R Z7412 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨Z715,Z3813,Z715,Z715⟩,⟨(R u27 Z1364 27),Z4704,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2169 u108 108),(R (R Z6962 u21 21) u85 85),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2915 57),(R (R Z7539 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2955 57),(R (R Z7578 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z748,Z3858,Z748,Z748⟩,⟨(R u27 Z1401 27),Z4957,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2290 37),Z7001,(R u37 Z2290 37),(R u37 Z2290 37)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3225,(R (R Z7712 u44 44) u108 108),(R u101 (R u65 Z227 65) 101)⟩,⟨Z892,Z4144,Z892,Z892⟩,⟨Z1541,Z5139,Z1541,Z1541⟩,⟨Z2434,(R (R Z7155 u44 44) u108 108),Z2434,Z2434⟩⟩,⟨⟨Z485,Z3415,Z485,Z485⟩,⟨Z1029,Z4308,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5602,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2639,Z7312,Z2639,Z2639⟩⟩,⟨⟨Z647,Z3658,Z647,Z647⟩,⟨Z1214,Z4524,Z1214,Z1214⟩,⟨(R u101 Z1995 101),(R (R Z6867 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2826,(R (R Z7454 u44 44) u108 108),Z2826,Z2826⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u1 Z37 1)⟩,⟨Z771,Z3881,Z771,Z771⟩,⟨Z1450,Z5064,Z1450,Z1450⟩,⟨Z2332,Z7025,Z2332,Z2332⟩⟩,⟨⟨(R u72 Z334 72),(R u128 Z3292 128),Z7761,(R u72 Z334 72)⟩,⟨Z922,Z4184,Z922,Z922⟩,⟨(R u27 Z1560 27),Z5177,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2476,Z7205,Z2476,Z2476⟩⟩,⟨⟨Z511,Z3491,Z511,Z511⟩,⟨Z1113,Z4348,Z1113,Z1113⟩,⟨(R u36 Z1774 36),Z6726,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R (R Z7336 u44 44) u108 108),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨Z679,Z3719,Z679,Z679⟩,⟨(R u72 Z1241 72),Z4608,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u57 Z2083 57),Z6914,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2859,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z3143 121),Z7640,(R u65 Z69 65)⟩,⟨(R Z798 u8 8),Z4052,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1504,Z5089,Z1504,Z1504⟩,⟨Z2374,(R (R Z7088 u44 44) u108 108),Z2374,Z2374⟩⟩,⟨⟨(R u72 Z395 72),(R u128 Z3308 128),(R (R Z7798 u44 44) u108 108),(R u72 Z395 72)⟩,⟨(R u27 Z956 27),Z4228,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u91 Z1598 91),Z5341,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2559,(R (R Z7231 u44 44) u108 108),Z2559,Z2559⟩⟩,⟨⟨Z560,Z3568,Z560,Z560⟩,⟨(R Z1145 u85 85),Z4396,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6787,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2758,(R (R Z7377 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨Z702,Z3760,Z702,Z702⟩,⟨Z1346,Z4660,Z1346,Z1346⟩,⟨Z2148,Z6940,Z2148,Z2148⟩,⟨(R u128 Z2893 128),Z7516,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z3188 128),Z7665,(R u65 Z126 65)⟩,⟨(R u72 Z818 72),Z4106,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1520,Z5109,Z1520,Z1520⟩,⟨Z2404,Z7128,Z2404,Z2404⟩⟩,⟨⟨(R u65 Z437 65),Z3351,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1003,Z4268,Z1003,Z1003⟩,⟨(R u128 Z1641 128),Z5462,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2584,(R (R Z7272 u44 44) u108 108),Z2584,Z2584⟩⟩,⟨⟨Z605,Z3615,Z605,Z605⟩,⟨Z1184,Z4456,Z1184,Z1184⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z6832 u44 44) u108 108),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2800 u102 102),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z719,Z3818,Z719,Z719⟩,⟨(R u27 Z1374 27),Z4715,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z6966 u21 21) u85 85),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u121 Z2931 121),(R (R Z7546 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35579 ok35579)
