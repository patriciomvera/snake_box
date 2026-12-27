import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s42318 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 8781532972581023940640) (lf 57349)) (node (lf 125905424130181) (lf 131954281373760) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241696) (lf 9371783745845017919518) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 7231763265011608305676) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261243017) (lf 3342667) (lf 8707709976285125509168) (lf 110512261243017)) (node (lf 130304812916909) (lf 105563585773596) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 1080973873275011116) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057627309) (lf 8117504218126684389388) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12416458905) (lf 3539327) (lf 12416458905) (lf 12416458905)) (node (lf 134702859460773) (lf 109963645616186) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 9371954905720602493000) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 8781532962685419290638) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 963857191004717086) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977629) (lf 6862945485923151052828) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725987057693) (lf 9445372551661757775880) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 129757136912476) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1138823) (lf 3195163) (lf 8117360116132747804708) (lf 1138823)) (node (lf 11342766215) (lf 963886877818667092) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 7084387486198430908456) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099004218327990436) (lf 140746884644876) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1206988891270258698) (lf 3178845) (lf 8781641078763290329156) (lf 1206988891270258698)) (node (lf 61026184060943) (lf 117658348077086) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794187) (lf 1080966176827719726) (lf 1794187) (lf 1794187)) (node (lf 13503516619794991923246) (lf 120955809267726) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 120409073868947) (lf 14228217940) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515577) (lf 139650862661696) (lf 1515577) (lf 1515577)) (node (lf 1098999269653364932) (lf 1135039061720793172) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114361) (lf 129752707727386) (lf 16712114361) (lf 16712114361))) (node (node (lf 53330676293661) (lf 1026913083346157608) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021021) (lf 9297933718055750565916) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811344076) (lf 8117261021547782684680) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023841401) (lf 8781388854094412939290) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13221568645) (lf 3309873) (lf 9445795905419894161444) (lf 13221568645)) (node (lf 3288670217) (lf 131956428505155) (lf 3288670217) (lf 3288670217)) (node (lf 11953940559313576148996) (lf 9298113868637915480104) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8120770601) (lf 9445453618654073847820) (lf 8120770601) (lf 8120770601))) (node (node (lf 927837190347636870) (lf 3260781) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1071961176664227982) (lf 126455112319016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436465167) (lf 1135039059573309492) (lf 5436465167) (lf 5436465167)) (node (lf 132507192107185) (lf 8117288046444081840142) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51131384569869) (lf 864774700667502616) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526425) (lf 16107880534) (lf 12953526425) (lf 12953526425)) (node (lf 15101239497) (lf 1117024664285020260) (lf 15101239497) (lf 15101239497)) (node (lf 9372081034554964132026) (lf 107763145932836) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 864779649745649816) (lf 963865987097739310) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808193998979228) (lf 8265006121918684200988) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 96766150443016) (lf 1843297) (lf 1843297)) (node (lf 141304358969537) (lf 8781532969282489057306) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 120959433146436) (lf 11208351879)) (node (lf 1417261) (lf 1135043454868357240) (lf 1417261) (lf 1417261)) (node (lf 117661570236550) (lf 9372080988917983051816) (lf 117661570236550) (lf 117661570236550)) (node (lf 68726792429613) (lf 130851279847436) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671546515) (lf 3408249) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766697) (lf 139649520484396) (lf 106114751766697) (lf 106114751766697)) (node (lf 123709085573321) (lf 9150593972437638709312) (lf 123709085573321) (lf 123709085573321)) (node (lf 1666398940121808978) (lf 120955809267726) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 990895282651873420) (lf 864776899690758172) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 137451705696443) (lf 138553901154406) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 6936606350433440595976) (lf 1794139) (lf 1794139)) (node (lf 141304224768189) (lf 114361021104176) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 55528894341157) (lf 864793392365174842) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 1080987066340999196) (lf 12819325087) (lf 12819325087)) (node (lf 141302345474209) (lf 7674728314962298044424) (lf 141302345474209) (lf 141302345474209)) (node (lf 9482761497348356702400) (lf 103364830920736) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 548869) (lf 3162383) (lf 9445723845626832846880) (lf 548869)) (node (lf 6641602578041397330052) (lf 954873081494143048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421857) (lf 9150539910550412492830) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778560549) (lf 9445372553860781031436) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793297612932) (lf 3260753) (lf 8781532981377116962864) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 123155772080156) (lf 130303739076749) (lf 130303739076749)) (node (lf 876623) (lf 8412724198492798189612) (lf 876623) (lf 876623)) (node (lf 139104127393965) (lf 8707854071681992327180) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 32437673631771) (lf 10201686040) (lf 32437673631771) (lf 32437673631771)) (node (lf 134152768102564) (lf 16107651130) (lf 134152768102564) (lf 134152768102564)) (node (lf 51132995625029) (lf 9298185943824139583560) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114389) (lf 8781641049076476379150) (lf 16712114389) (lf 16712114389))) (node (node (lf 855771900802187414) (lf 1116979578335592478) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723839311901) (lf 8412471988117571960860) (lf 68723839311901) (lf 68723839311901)) (node (lf 12839492374438441861148) (lf 1114120) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089087) (lf 140753327095916) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3277089) (lf 8117414159328276348964) (lf 1335435)) (node (lf 11745419399) (lf 131955623551060) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 8265006128515753967656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007335) (lf 6493947545257412608012) (lf 15504007335) (lf 15504007335))) (node (node (lf 774704907278172292) (lf 3342685) (lf 8781641085360360095824) (lf 774704907278172292)) (node (lf 97318524477583) (lf 136350046027806) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832771277) (lf 1080987067548958766) (lf 14832771277) (lf 14832771277)) (node (lf 140203907735783) (lf 6051225688587089690638) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8043618171440365453450) (lf 15033172035) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639541) (lf 16107765832) (lf 8120639541) (lf 8120639541)) (node (lf 1761431) (lf 9150612004428334268512) (lf 1761431) (lf 1761431)) (node (lf 8523849851) (lf 1310752) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756967207516225560) (lf 1144006673658003496) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557073053) (lf 8264952078723155656732) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298154428528259072156) (lf 6493974564656153624584) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023808577) (lf 114359544709146) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 882795696314450053) (lf 3522869) (lf 114361021104176) (lf 882795696314450053)) (node (lf 92919941079177) (lf 1144037459983581280) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276964864197) (lf 9298167911833444024360) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925227) (lf 7231862344203410636812) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 3211631) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 139649252048936) (lf 35737416622121) (lf 35737416622121)) (node (lf 1712335) (lf 8412670162993851039802) (lf 1712335) (lf 1712335)) (node (lf 141303419347153) (lf 6493992582353198022670) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 121506840682651) (lf 1008889888743620632) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622809) (lf 125359358771296) (lf 16711622809) (lf 16711622809)) (node (lf 14295834777) (lf 9372081021903331885156) (lf 14295834777) (lf 14295834777)) (node (lf 70926889492573) (lf 130852890460196) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1008911880453079192) (lf 131953073414190) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592287) (lf 9371810766343270563868) (lf 4362592287) (lf 4362592287)) (node (lf 8657838161) (lf 120955406614536) (lf 8657838161) (lf 8657838161)) (node (lf 141304224751841) (lf 9445669799132769419290) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1122313) (lf 3522881) (lf 120960238452816) (lf 1122313)) (node (lf 33538393350157) (lf 94568200896536) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 1080962878158569516) (lf 1646665) (lf 1646665)) (node (lf 13429788191944845590572) (lf 8117360102938608271372) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429642887) (lf 3506553) (lf 14429642887) (lf 14429642887)) (node (lf 864788446912544936) (lf 123156980039726) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8855446076609906966728) (lf 9298185939426093072448) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056419) (lf 6936768483318561112078) (lf 2056419) (lf 2056419))) (node (node (lf 2214846491) (lf 1026906486276390940) (lf 2214846491) (lf 2214846491)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (node (lf 745499) (lf 9445363544462503018504) (lf 745499) (lf 745499)) (node (lf 141304224719085) (lf 107764756545596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274414894044227608580) (lf 1008908580441292858) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325151) (lf 9150611967044938924060) (lf 17114325151) (lf 17114325151)) (node (lf 141302345375905) (lf 8117504215927661133832) (lf 141302345375905) (lf 141302345375905)) (node (lf 3318163) (lf 129753110380576) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3293455) (lf 114360215797796) (lf 548871)) (node (lf 8412526040113556504708) (lf 1026930675532202056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744801) (lf 1135039058096914462) (lf 141300197744801) (lf 141300197744801)) (node (lf 125909316706469) (lf 1146892) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 122891) (lf 3391829) (lf 8781641067768174051376) (lf 122891)) (node (lf 1062946280693858444) (lf 138548935098396) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695949) (lf 9371954890327439704108) (lf 1695949) (lf 1695949)) (node (lf 9298240007368015970476) (lf 84671925010446) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 102815008792731) (lf 11274838056) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103722518) (lf 109964048269376) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1531287650685304900) (lf 1135039060915486792) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549813) (lf 87971265249306) (lf 16980549813) (lf 16980549813))) (node (node (lf 1318945) (lf 783718703467708456) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 6641602571436743295004) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890977949) (lf 114358336749576) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304358887615) (lf 7231844337501482516506) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 872488965) (lf 3309861) (lf 8117450188125295378468) (lf 872488965)) (node (lf 1384489) (lf 1026938372113596502) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 9298023796645367906344) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913040457) (lf 8781343810401557757964) (lf 6913040457) (lf 6913040457))) (node (node (lf 7527046286980775231620) (lf 3318163) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221903) (lf 98967321215016) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480325) (lf 1080966177230372916) (lf 15906480325) (lf 15906480325)) (node (lf 131407411994799) (lf 7231817309306648477710) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 33537319477275) (lf 1966219) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825541145) (lf 123159530176596) (lf 3825541145) (lf 3825541145)) (node (lf 16711868629) (lf 1117024664016584800) (lf 16711868629) (lf 16711868629)) (node (lf 16980599019) (lf 114359947362336) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954589) (lf 1008900883859898412) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 7379535384781250838556) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510272543) (lf 8707583853505326350344) (lf 6510272543) (lf 6510272543)) (node (lf 70926889394241) (lf 6936768489915630878746) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 140749300564016) (lf 2617319431)) (node (lf 101716168319113) (lf 1135032459752079460) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026937276964839556) (lf 9150611973642008690728) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13355992209000642732130) (lf 8781388846397831544844) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 1369129474381430824) (lf 109962706092076) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1695887) (lf 9298185936127558189114) (lf 1695887) (lf 1695887)) (node (lf 1153054011731837136) (lf 8117306060842591354894) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 103914654638221) (lf 1134990678310223896) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414197357364871227) (lf 138553498501216) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16711950489) (lf 1144050660901109880) (lf 16711950489) (lf 16711950489)) (node (lf 68726792364093) (lf 1605700) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15235063971) (lf 900818890849321012) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 9150485866255372320796) (lf 8523341883) (lf 8523341883)) (node (lf 53332555735073) (lf 7231916385199915925512) (lf 53332555735073) (lf 53332555735073)) (node (lf 141303956250817) (lf 90170691190816) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9740205152082650513412) (lf 3227973) (lf 129757136912476) (lf 9740205152082650513412)) (node (lf 59927477723173) (lf 16107372568) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416009) (lf 9297996777246626889772) (lf 5436416009) (lf 5436416009)) (node (lf 132507057873069) (lf 8117414146134136815628) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1261038683667218440) (lf 3391869) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1080969475564880040) (lf 102266661453876) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1080987069898670280) (lf 9298276011418640646208) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007157) (lf 8707655914397899292686) (lf 2007157) (lf 2007157))) (node (node (lf 2080595983) (lf 1134992877333479452) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311931) (lf 1080987066072563736) (lf 68723839311931) (lf 68723839311931)) (node (lf 14698569883) (lf 6051171642093026263048) (lf 14698569883) (lf 14698569883)) (node (lf 141304224653501) (lf 120959433146436) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517413499043) (lf 1144016569262653498) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221944865) (lf 1135039057962696732) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772459235) (lf 9445795890026731372552) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 7674638256163890004000) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 140748495257636) (lf 1106053)) (node (lf 6912548903) (lf 131954817695811) (lf 6912548903) (lf 6912548903)) (node (lf 106115557105825) (lf 8264916056523206393896) (lf 106115557105825) (lf 106115557105825)) (node (lf 134705543946405) (lf 114358605185036) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1269899) (lf 3408215) (lf 8781641074365243818044) (lf 1269899)) (node (lf 1433647) (lf 95668115193886) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 1144046258291195948) (lf 1794255) (lf 1794255)) (node (lf 69826438324327) (lf 96766553096206) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 120409073885339) (lf 12483387450) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564839) (lf 126456722931776) (lf 1564839) (lf 1564839)) (node (lf 14832804037) (lf 1080989269122383956) (lf 14832804037) (lf 14832804037)) (node (lf 9298276040562678857908) (lf 103364428267546) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 53328528793625) (lf 900812293779554344) (lf 53328528793625) (lf 53328528793625)) (node (lf 139101174472891) (lf 7822194192156302082076) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218709) (lf 140746616209416) (lf 139103322218709) (lf 139103322218709)) (node (lf 140754603163838) (lf 6493992588950267789338) (lf 140754603163838) (lf 140754603163838)))) (node (node (node (lf 4630618117) (lf 3440943) (lf 9445669804630327558180) (lf 4630618117)) (node (lf 3288670245) (lf 1144031962425442390) (lf 3288670245) (lf 3288670245)) (node (lf 1613893) (lf 1080973873006575656) (lf 1613893) (lf 1613893)) (node (lf 6912811049) (lf 6493974566855176880140) (lf 6912811049) (lf 6912811049))) (node (node (lf 9961593105863866925062) (lf 3441003) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1071961176731410598) (lf 116559507521576) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15906480269) (lf 9371810779537410097204) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762365821102) (lf 87970459942926) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51131384569883) (lf 17046790270) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416622761) (lf 138552693194836) (lf 12416622761) (lf 12416622761)) (node (lf 15101255833) (lf 9372063005305799114848) (lf 15101255833) (lf 15101255833)) (node (lf 17114816731) (lf 140748226822176) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677893785) (lf 1135001673426501676) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298023808194401697964) (lf 1080966175619760156) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 12913288357932333449294) (lf 6936714436824497684488) (lf 12913288357932333449294) (lf 12913288357932333449294)) (node (lf 141304359002361) (lf 8117414153830718210074) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10134560903) (lf 3440955) (lf 129754989428796) (lf 10134560903)) (node (lf 792726454291169416) (lf 136355549110392) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14430052487) (lf 1135039058768003112) (lf 14430052487) (lf 14430052487)) (node (lf 16040943843) (lf 107761535320076) (lf 16040943843) (lf 16040943843))) (node (node (lf 10268893331) (lf 3506547) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849709) (lf 125355869110316) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513262256791076936) (lf 1144046259230720058) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1153054011597390000) (lf 96766553096206) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 846764701413228684) (lf 774704907143184412) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138001528627387) (lf 136354743648356) (lf 138001528627387) (lf 138001528627387)) (node (lf 1117015867253227672) (lf 5903588682303826657288) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 114852565098911132447113276) (lf 1949806) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 55528088969251) (lf 1035926879670681652) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 9298113862040845713436) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 8781442887394336833544) (lf 17248821469) (lf 17248821469)) (node (lf 9482770506747171700928) (lf 8117306070738196004896) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 110511187370119) (lf 3162443) (lf 140753327095916) (lf 110511187370119)) (node (lf 103915728511141) (lf 94568469331996) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712329) (lf 1080969475228434476) (lf 1712329) (lf 1712329)) (node (lf 132507057823949) (lf 8117450174931155845132) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10805780631) (lf 3359103) (lf 10805780631) (lf 10805780631)) (node (lf 1387172460931514421) (lf 16107601972) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14430150867) (lf 1080980472223924296) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 8781496933888400261134) (lf 8389566565) (lf 8389566565))) (node (node (lf 88521357615247) (lf 837756401438113822) (lf 88521357615247) (lf 88521357615247)) (node (lf 33539064438813) (lf 8264852999531353325596) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057755) (lf 7231763262812585050120) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 120960238452816) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 95119098552453) (lf 963875882702389312) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862534689) (lf 1080956280149180446) (lf 70922862534689) (lf 70922862534689)) (node (lf 1053968771944571042) (lf 6051171644292049518604) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3227913) (lf 8117414157129253093408) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90117) (lf 3260685) (lf 9445615759235775758368) (lf 90117)) (node (lf 99517413499013) (lf 1116998270033264704) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288176160) (lf 8265006123018195828766) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315693637) (lf 8117206980551277395980) (lf 7315693637) (lf 7315693637))) (node (node (lf 756688309476966532) (lf 3178833) (lf 7674728336952530599984) (lf 756688309476966532)) (node (lf 130304007577741) (lf 109961632350236) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490495625) (lf 1080980470344876076) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590605) (lf 8707800028486463782924) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12416393353) (lf 3178881) (lf 12416393353) (lf 12416393353)) (node (lf 103366442524836) (lf 116560715481146) (lf 103366442524836) (lf 103366442524836)) (node (lf 14698569875) (lf 8486529204579442917448) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 9445615749340171108366) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014032031887) (lf 1008893187278503966) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 7379454319987958022172) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718556701) (lf 84671522357256) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 130856648556636) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1204359) (lf 3490077) (lf 8707655926492527198244) (lf 1204359)) (node (lf 15503532199) (lf 1008922874092453972) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695649) (lf 7822257249148155150376) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099008066820014244) (lf 5903651734897633214476) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 9887652997285959254020) (lf 3195229) (lf 9445723865418042146884) (lf 9887652997285959254020)) (node (lf 61026049777679) (lf 123155906297886) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925259) (lf 1080969475362652206) (lf 1925259) (lf 1925259)) (node (lf 13503584176538449985582) (lf 129751902421006) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6862900449933387776138) (lf 14362435670) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362543157) (lf 117661166649416) (lf 4362543157) (lf 4362543157)) (node (lf 1761367) (lf 1144046260975550548) (lf 1761367) (lf 1761367)) (node (lf 17249018041) (lf 130852219371546) (lf 17249018041) (lf 17249018041))) (node (node (lf 53330676293657) (lf 1035920282600914984) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138605) (lf 1080959578549895196) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265136760400524181660) (lf 9445426594857286320136) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023841377) (lf 96767358402586) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 9445804912619148918820) (lf 11074117765)) (node (lf 3825541129) (lf 1117015862219309152) (lf 3825541129) (lf 3825541129)) (node (lf 11953940565910645915652) (lf 8412724196293774934056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843396968488) (lf 90169349013516) (lf 1621361843396968488) (lf 1621361843396968488))) (node (node (lf 927837191354310794) (lf 3309933) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1450033) (lf 16107503656) (lf 1450033) (lf 1450033)) (node (lf 909391) (lf 1144046258828066868) (lf 909391) (lf 909391)) (node (lf 141303419363537) (lf 8781370833098833657870) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10478164998020239958042) (lf 900803497686532120) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16711688377) (lf 136353804124246) (lf 16711688377) (lf 16711688377)) (node (lf 16711950549) (lf 1144046262049292388) (lf 16711950549) (lf 16711950549)) (node (lf 2072701) (lf 114360215797796) (lf 2072701) (lf 2072701))) (node (node (lf 1008894837821505688) (lf 1008901983371526190) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1564735) (lf 8412580074508629049372) (lf 1564735) (lf 1564735)) (node (lf 6510321745) (lf 103363220307976) (lf 6510321745) (lf 6510321745)) (node (lf 141304358904001) (lf 9445615755937240875034) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1171591) (lf 3375425) (lf 129755526299716) (lf 1171591)) (node (lf 33538393350181) (lf 1144050654123114616) (lf 33538393350181) (lf 33538393350181)) (node (lf 126457663258758) (lf 6862999537914772619308) (lf 126457663258758) (lf 126457663258758)) (node (lf 1639378441399517284) (lf 140746884644876) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14429642899) (lf 3424633) (lf 14429642899) (lf 14429642899)) (node (lf 132503030833321) (lf 102266258800686) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579145) (lf 9298167925027583557696) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056437) (lf 129751902421006) (lf 2056437) (lf 2056437))) (node (node (lf 990895282853224588) (lf 900805696709787676) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1126004373065261210) (lf 16644964472) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 761947) (lf 7231754255613330292744) (lf 761947) (lf 761947)) (node (lf 139105067180253) (lf 120958090969136) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88253503491431971867082756) (lf 900822189384204346) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 9150593952646429409308) (lf 17114325179) (lf 17114325179)) (node (lf 17248821457) (lf 8117450172732132589576) (lf 17248821457) (lf 17248821457)) (node (lf 3195139) (lf 107762877497376) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 90119) (lf 3211535) (lf 96768029491236) (lf 90119)) (node (lf 8412526040113757855906) (lf 963880280748900424) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744829) (lf 1080987066475216926) (lf 141300197744829) (lf 141300197744829)) (node (lf 59930162274341) (lf 84671790792716) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 900812294652502150) (lf 3293521) (lf 8117504237917893689392) (lf 900812294652502150)) (node (lf 130304812884109) (lf 125354795368476) (lf 130304812884109) (lf 130304812884109)) (node (lf 745539) (lf 1080987067414741036) (lf 745539) (lf 745539)) (node (lf 9298240007368016167116) (lf 8781641047976964751372) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 85232590831888008332066826) (lf 10470121500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134153036538020) (lf 136351925076026) (lf 134153036538020) (lf 134153036538020)) (node (lf 64327672045637) (lf 1080990367828721736) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114357) (lf 9445723835731228196878) (lf 16712114357) (lf 16712114357))) (node (node (lf 855771900802187406) (lf 1134993976845107230) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 33538661785629) (lf 1080956280014962716) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492372788973043740) (lf 96766150443016) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658083951) (lf 140753461313646) (lf 8658083951) (lf 8658083951)))) (node (node (node (lf 1335443) (lf 3326241) (lf 8707709969688055742500) (lf 1335443)) (node (lf 15503581351) (lf 1135023663659057236) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 8412580081105698816040) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911015) (lf 6936669403027247153164) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095354028164) (lf 3162463) (lf 9445723872015111913552) (lf 918820095354028164)) (node (lf 131403519221927) (lf 138549069316126) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906513101) (lf 1135039059170656302) (lf 15906513101) (lf 15906513101)) (node (lf 132507192058063) (lf 84671925010446) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 8043618172539877081226) (lf 15301959780) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543145) (lf 136352864600136) (lf 4362543145) (lf 4362543145)) (node (lf 14430134423) (lf 9298185957018279116896) (lf 14430134423) (lf 14430134423)) (node (lf 8389615675) (lf 96767761055776) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756967207516209176) (lf 810742500255236140) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472877) (lf 1080962877084827676) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976408625308) (lf 6936696422425988169736) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023611969) (lf 120956614574106) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3359031) (lf 120958090969136) (lf 1105927)) (node (lf 97318121824393) (lf 1144037459110920259) (lf 97318121824393) (lf 97318121824393)) (node (lf 954875284611965060) (lf 9371954888128416448552) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7449976939) (lf 7674584201973245181964) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 3285391) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 98967589650476) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040730831) (lf 1080980471284400186) (lf 16040730831) (lf 16040730831)) (node (lf 141303419347121) (lf 6936714440123032567822) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 103914386186381) (lf 1026904287253135384) (lf 103914386186381) (lf 103914386186381)) (node (lf 9150449853405299277976) (lf 126458870415456) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711852185) (lf 1117024664419237990) (lf 16711852185) (lf 16711852185)) (node (lf 70926889492541) (lf 140748495257636) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1008911880453062808) (lf 1135002772938129454) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523358271) (lf 8265042150715703230492) (lf 8523358271) (lf 8523358271)) (node (lf 6510223393) (lf 129751499767816) (lf 6510223393) (lf 6510223393)) (node (lf 141304224751809) (lf 8707854079378573721626) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 129756331606096) (lf 40134926082057)) (node (lf 59927477755949) (lf 95667712540696) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436416069) (lf 9297969755648862617644) (lf 5436416069) (lf 5436416069)) (node (lf 1639378441399468076) (lf 8707655913298387664908) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320616) (lf 16107552814) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1008921229322191048) (lf 1117024661869101120) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056403) (lf 7231916388498450808846) (lf 2056403) (lf 2056403))) (node (node (lf 18144022421519) (lf 1035913685531148316) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 139654620758136) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853203) (lf 78074452492296) (lf 14832853203) (lf 14832853203)) (node (lf 141304224719069) (lf 120958896275516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 95119098552483) (lf 1035930178205564986) (lf 95119098552483) (lf 95119098552483)) (node (lf 9371810785588751483038) (lf 9298185919634883772444) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1153045214430625952) (lf 9445669789237164769288) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3416479) (lf 130852622024736) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 3326223) (lf 120957285662756) (lf 286739)) (node (lf 8412526040113757855876) (lf 1035937874786959432) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171377) (lf 1144046257351671838) (lf 106115557171377) (lf 106115557171377)) (node (lf 134706081079493) (lf 96766418878476) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 221195) (lf 3424597) (lf 8117450201319434911804) (lf 221195)) (node (lf 1062952877965025420) (lf 139648446742556) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794253) (lf 9150611975841031946284) (lf 1794253) (lf 1794253)) (node (lf 9298226494919463764140) (lf 87970459942926) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 120407194837147) (lf 11543863340) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 116561118134336) (lf 1564857) (lf 1564857)) (node (lf 14832804051) (lf 1144046260170244168) (lf 14832804051) (lf 14832804051)) (node (lf 16443547861) (lf 90170288537626) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022470681) (lf 810740301231980584) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187765) (lf 6862963500321660567580) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053766869) (lf 120955406614536) (lf 139103053766869) (lf 139103053766869)) (node (lf 140204578824383) (lf 8117288053041151606810) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483101701) (lf 3457321) (lf 8707745998485074772004) (lf 2483101701)) (node (lf 22542605918217) (lf 1035945571368353878) (lf 22542605918217) (lf 22542605918217)) (node (lf 565315) (lf 9371810772940340330536) (lf 565315) (lf 565315)) (node (lf 6913040425) (lf 9445426597056309575692) (lf 6913040425) (lf 6913040425))) (node (node (lf 1171471) (lf 3342687) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 102265856147496) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758931085) (lf 9297996781644673400884) (lf 13758931085) (lf 13758931085)) (node (lf 140203773452463) (lf 7674539167076483022862) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129505521691) (lf 1966147) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639529) (lf 125358553464916) (lf 8120639529) (lf 8120639529)) (node (lf 14430150809) (lf 1135039062526099552) (lf 14430150809) (lf 14430150809)) (node (lf 16980599003) (lf 120957017227296) (lf 16980599003) (lf 16980599003))) (node (node (lf 106113677910169) (lf 1026915282369413164) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971869) (lf 7822257242551085383708) (lf 139100905971869) (lf 139100905971869)) (node (lf 8523620383) (lf 8781370829800298774536) (lf 8523620383) (lf 8523620383)) (node (lf 70926620958785) (lf 7231916395095520575514) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1543626759) (lf 3522871) (lf 107764756545596) (lf 1543626759)) (node (lf 101716705222793) (lf 1144039659006836836) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430101705) (lf 1080990365681238056) (lf 14430101705) (lf 14430101705)) (node (lf 16040960235) (lf 9445471633052583362572) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3359091) (lf 2080579607) (lf 2080579607)) (node (lf 1369129474381414440) (lf 116559775957036) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16040714383) (lf 1080990366889197626) (lf 16040714383) (lf 16040714383)) (node (lf 1153054011731837104) (lf 8707601871202370748430) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 121506840682637) (lf 1143997877564981272) (lf 121506840682637) (lf 121506840682637)) (node (lf 11585104751533025091610) (lf 139653010145376) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711753881) (lf 1144052859924365436) (lf 16711753881) (lf 16711753881)) (node (lf 114852675792889672658419772) (lf 1704016) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15235080355) (lf 963869285632622644) (lf 15235080355) (lf 15235080355)) (node (lf 4228243487) (lf 9298059818845317169180) (lf 4228243487) (lf 4228243487)) (node (lf 70925010313249) (lf 7674638242969750470664) (lf 70925010313249) (lf 70925010313249)) (node (lf 141303956119745) (lf 6493992592248802672672) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 9740205152083657170950) (lf 3260741) (lf 130856648556636) (lf 9740205152083657170950)) (node (lf 59926403915789) (lf 138548666662936) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399365) (lf 9371783753541599313964) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639781) (lf 8707709956493916209164) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10330428900450345598984) (lf 3416479) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1080969475564863656) (lf 105565196386356) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1080987069898653896) (lf 9372062987713613070400) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8389599349) (lf 8781442890692871716878) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080563215) (lf 1144000076588236828) (lf 2080563215) (lf 2080563215)) (node (lf 33539064504365) (lf 1144046256949018648) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846119067) (lf 78074452492296) (lf 16846119067) (lf 16846119067)) (node (lf 141304224522429) (lf 129755526299716) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125905692565667) (lf 900825487919087680) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567473) (lf 1144046257217454108) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772475619) (lf 9445804897225986129928) (lf 15772475619) (lf 15772475619)) (node (lf 3383707) (lf 8117360113933724549152) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 6936768495413189017636) (lf 1138821)) (node (lf 6912598055) (lf 1135017066589290568) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728433) (lf 7084360464600666636328) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099008066820260036) (lf 120955675049996) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1155085) (lf 3424599) (lf 8117504248913009967172) (lf 1155085)) (node (lf 26941189316623) (lf 102265185058846) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925327) (lf 9298276000423524368428) (lf 1925327) (lf 1925327)) (node (lf 69826438324271) (lf 103363622961166) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 102815008776339) (lf 12886040640) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564823) (lf 16107700288) (lf 1564823) (lf 1564823)) (node (lf 16443482325) (lf 9298185950421209350228) (lf 16443482325) (lf 16443482325)) (node (lf 2039929) (lf 107762474844186) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293663) (lf 954855489308098600) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399665309) (lf 8264916049926136627228) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103322218701) (lf 6051225685288554807304) (lf 139103322218701) (lf 139103322218701)) (node (lf 140754603065534) (lf 6936714446720102334490) (lf 140754603065534) (lf 140754603065534)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 8707854084876131860516) (lf 4630814725)) (node (lf 31338833158153) (lf 1026943869671735392) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042054213) (lf 9150485872852442087464) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121000009) (lf 6936696424625011425292) (lf 8121000009) (lf 8121000009))) (node (node (lf 9961593105864873598986) (lf 3178861) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1071953480082833550) (lf 117659019165736) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1695823) (lf 1080973873811882036) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 6493974567954688507918) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 33537319477261) (lf 756688309610414104) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622745) (lf 139652204838996) (lf 12416622745) (lf 12416622745)) (node (lf 16711868617) (lf 9372081019704308629600) (lf 16711868617) (lf 16711868617)) (node (lf 17114816699) (lf 1343524) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863938201) (lf 1144008872681259052) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 9297996768450533867548) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 12913153246644708950046) (lf 7231862342004387381256) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 141304359002337) (lf 8781496940485470027802) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11208302727) (lf 3473723) (lf 130854501072956) (lf 11208302727)) (node (lf 828755251310133384) (lf 138554572365948) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503794311) (lf 1144046258022760488) (lf 15503794311) (lf 15503794311)) (node (lf 16846282987) (lf 114358605185036) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671562903) (lf 3539315) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783081) (lf 16107536428) (lf 106114751783081) (lf 106114751783081)) (node (lf 184723389923400) (lf 1080973874617188416) (lf 184723389923400) (lf 184723389923400)) (node (lf 1007733) (lf 103363622961166) (lf 1007733) (lf 1007733))) (node (node (lf 990879889489084556) (lf 783712106397941788) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 138001394393243) (lf 138553766936676) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117010369560772760) (lf 6051162634893771505672) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852675792886373586534460) (lf 2097280) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29140078370853) (lf 131953476067380) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 8265105201110486532124) (lf 12953575583) (lf 12953575583)) (node (lf 15101304993) (lf 7231970428395444469768) (lf 15101304993) (lf 15101304993)) (node (lf 9482770506747171569856) (lf 8707601881097975398432) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 92919001325701) (lf 3195211) (lf 140753461313646) (lf 92919001325701)) (node (lf 97318390243469) (lf 95667980976156) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399305) (lf 9150449846254446313516) (lf 14027399305) (lf 14027399305)) (node (lf 132507057823917) (lf 8707745985290935238668) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893321) (lf 3383707) (lf 10268893321) (lf 10268893321)) (node (lf 1387172460663054372) (lf 138550545711156) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 14698586323) (lf 9298113886230101524552) (lf 14698586323) (lf 14698586323)) (node (lf 8389566549) (lf 7674728318260832927758) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014166282395) (lf 864777999202385950) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860077) (lf 1080950782456741916) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398294557) (lf 8117206978352254140424) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104127525053) (lf 129756331606096) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 125905692598437) (lf 1008911878976176192) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862469153) (lf 7895981169550786134046) (lf 70922862469153) (lf 70922862469153)) (node (lf 1876069) (lf 78074720927756) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 7674728328156437577760) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 9445669802431304302624) (lf 155653)) (node (lf 125906229502117) (lf 1135012668542779456) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228420168508112928) (lf 1080969474288910366) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7315693605) (lf 8707502790911056789516) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803497552822404) (lf 3211601) (lf 8117450194722365145136) (lf 900803497552822404)) (node (lf 103915460010125) (lf 116558702215196) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027399305) (lf 8265105209906579554348) (lf 14027399305) (lf 14027399305)) (node (lf 139104127590573) (lf 8781587004781436207116) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 828750302635278472) (lf 3277185) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1098981675520925860) (lf 123157785346106) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 981902380739747986) (lf 1080989268317077576) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16980582645) (lf 8117504219226196017166) (lf 16980582645) (lf 16980582645))) (node (node (lf 7010483411371519295630) (lf 1026907585788018718) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221912093) (lf 7822176177757792567324) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492374438441861204) (lf 87970057289736) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9335178535360133824700) (lf 140752253354076) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335431) (lf 3178785) (lf 8781442902787499622436) (lf 1335431)) (node (lf 11745419427) (lf 1026937272601968724) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 1080966176425066536) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 6051225687487578062860) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3277149) (lf 9445795923012080205892) (lf 95118293049477)) (node (lf 61027123585039) (lf 125354929586206) (lf 61027123585039) (lf 61027123585039)) (node (lf 1053962173398220938) (lf 1080973873409228846) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 13503584176538181550126) (lf 130851414065166) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 8043492070650799079562) (lf 15033171979) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825639465) (lf 123158724870216) (lf 3825639465) (lf 3825639465)) (node (lf 188022327492630) (lf 1080987070233313366) (lf 188022327492630) (lf 188022327492630)) (node (lf 140754200461496) (lf 140747824168986) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10625756950164884652056) (lf 131952670761000) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138589) (lf 6862999529118679597084) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976811344028) (lf 6051252706886319079432) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023841345) (lf 103364428267546) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 103365904662576) (lf 13221601413)) (node (lf 89462576903014139050622984) (lf 1135030260728823904) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 125908377215173) (lf 1080987067146305576) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621351947657871400) (lf 6493992581253686394892) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 7600842271574514024582) (lf 3342701) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189365801) (lf 136350717116456) (lf 26941189365801) (lf 26941189365801)) (node (lf 647183) (lf 1080969476167958586) (lf 647183) (lf 647183)) (node (lf 141303419363505) (lf 9445453619753585475598) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88521223397517) (lf 954846693215076376) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 138552827412566) (lf 12416524441) (lf 12416524441)) (node (lf 15101239449) (lf 9298276031209849946212) (lf 15101239449) (lf 15101239449)) (node (lf 70926889607261) (lf 120957285662756) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 8265006124671624773784) (lf 1026916381881040942) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592315) (lf 1080969474154692636) (lf 4362592315) (lf 4362592315)) (node (lf 8657838173) (lf 107761266884616) (lf 8657838173) (lf 8657838173)) (node (lf 141304358772929) (lf 8117504225823265783834) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1237127) (lf 3408193) (lf 130855037943876) (lf 1237127)) (node (lf 26941055082509) (lf 1144052853146370172) (lf 26941055082509) (lf 26941055082509)) (node (lf 126458200129670) (lf 7084360466799689891884) (lf 126458200129670) (lf 126458200129670)) (node (lf 1639370194860933164) (lf 7231916387398939181068) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10671546503) (lf 3449251) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607917) (lf 105564793733166) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353741) (lf 9371954901322555981888) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007267) (lf 130851414065166) (lf 2007267) (lf 2007267))) (node (node (lf 1302559) (lf 954848892238331932) (lf 1302559) (lf 1302559)) (node (lf 137451571470490) (lf 16913399932) (lf 137451571470490) (lf 137451571470490)) (node (lf 6241869851) (lf 8117197971152999383048) (lf 6241869851) (lf 6241869851)) (node (lf 139105067180221) (lf 129754184122416) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88255274414894044227608610) (lf 954865384912748602) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819226783) (lf 9371954881531346681884) (lf 12819226783) (lf 12819226783)) (node (lf 15101206689) (lf 8781532959386884407304) (lf 15101206689) (lf 15101206689)) (node (lf 3227907) (lf 114359947362336) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155655) (lf 3244303) (lf 103365099356196) (lf 155655)) (node (lf 8412490009117514285188) (lf 1008916277022687304) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691323553) (lf 9371954882630858309662) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497681093) (lf 87970325725196) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 900812294652502148) (lf 3342673) (lf 8781587024572645507120) (lf 900812294652502148)) (node (lf 846773498580074636) (lf 16107405340) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 876635) (lf 9150593961442522431532) (lf 876635) (lf 876635)) (node (lf 9298240007368016167084) (lf 9445723834631716569100) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 85232590957988797898440714) (lf 10604339230) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516153) (lf 138550948364346) (lf 516153) (lf 516153)) (node (lf 12544308438262509879364) (lf 9150620998433449492552) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549861) (lf 8781713106670514438158) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771900802154638) (lf 1144001176099864606) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570810925) (lf 9150341751067296202780) (lf 68723570810925) (lf 68723570810925)) (node (lf 12839492374438441811996) (lf 103363220307976) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 14093889002893577404478) (lf 87971265249306) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 729663413244969092) (lf 3195173) (lf 8781496945983028166692) (lf 729663413244969092)) (node (lf 15503515783) (lf 1144030862913814612) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 1080969474959999016) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130857387704486) (lf 7231817308207136849932) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 918828891447050372) (lf 3211615) (lf 9445804936808404729936) (lf 918828891447050372)) (node (lf 105015240155279) (lf 139648580960286) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432077) (lf 1144046258425413678) (lf 14027432077) (lf 14027432077)) (node (lf 132507192058031) (lf 6493947546356924235790) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286173) (lf 15436177510) (lf 1286173) (lf 1286173)) (node (lf 4362543129) (lf 138551887888456) (lf 4362543129) (lf 4362543129)) (node (lf 15101255893) (lf 9371972933313251541088) (lf 15101255893) (lf 15101255893)) (node (lf 8523833403) (lf 103364830920736) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357631641) (lf 837764098019508268) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472861) (lf 9297969746852769595420) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510305311) (lf 7231844327605877866504) (lf 6510305311) (lf 6510305311)) (node (lf 70926889590881) (lf 129752707727386) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 129754184122416) (lf 1006706695)) (node (lf 101716705222821) (lf 1035953267949748324) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026932878649892996) (lf 8486529186987256873000) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449960547) (lf 8117306059743079727116) (lf 7449960547) (lf 7449960547))) (node (node (lf 14161240211) (lf 3309935) (lf 14161240211) (lf 14161240211)) (node (lf 1369121227842879528) (lf 102266124582956) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14027448463) (lf 9150539925943575281722) (lf 14027448463) (lf 14027448463)) (node (lf 132507057660081) (lf 7231862345302922264590) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 121506572230797) (lf 1035911486507892760) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 16107962464) (lf 1531963) (lf 1531963)) (node (lf 16711950537) (lf 1135039062928752742) (lf 16711950537) (lf 16711950537)) (node (lf 70926889361469) (lf 1441840) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6644080675) (lf 837768496066019380) (lf 6644080675) (lf 6644080675)) (node (lf 4228341807) (lf 8412616103305648078876) (lf 4228341807) (lf 4228341807)) (node (lf 8657838113) (lf 130851011411976) (lf 8657838113) (lf 8657838113)) (node (lf 141304224686305) (lf 8781641055673546145818) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 9740061028098481635332) (lf 3178821) (lf 130855843250256) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 105563317338136) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 7084387488397454164012) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873125) (lf 8781442889593360089100) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 1080961229026328744) (lf 136351119769646) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1080978823360118984) (lf 1135039060378615872) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859795) (lf 7674638246268285353998) (lf 1859795) (lf 1859795))) (node (node (lf 2214846479) (lf 131951865454620) (lf 2214846479) (lf 2214846479)) (node (lf 35738222026797) (lf 139654889193596) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846135515) (lf 5682236760618164142088) (lf 16846135515) (lf 16846135515)) (node (lf 141304224719037) (lf 130854501072956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99517145063587) (lf 131953878720570) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 1080990364875931676) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 8781641045777941495816) (lf 1859683) (lf 1859683)) (node (lf 3449251) (lf 140748226822176) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 3391763) (lf 129753378816036) (lf 548883)) (node (lf 1368103) (lf 131954817695755) (lf 1368103) (lf 1368103)) (node (lf 106115557171361) (lf 9372080983420424912926) (lf 106115557171361) (lf 106115557171361)) (node (lf 134706081079461) (lf 103363488743436) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1155211) (lf 3490133) (lf 8781532987974186729532) (lf 1155211)) (node (lf 1062952877763625100) (lf 92369580261406) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925325) (lf 1117024660526923820) (lf 1925325) (lf 1925325)) (node (lf 9298240007367613317292) (lf 90169483231246) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 102814874558611) (lf 11678081070) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515687) (lf 123158187999296) (lf 1515687) (lf 1515687)) (node (lf 14295916741) (lf 8412724220483030745172) (lf 14295916741) (lf 14295916741)) (node (lf 16443547829) (lf 1261594) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342749213) (lf 837761898996252712) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557187757) (lf 7084324429206577840156) (lf 106115557187757) (lf 106115557187757)) (node (lf 121510733455517) (lf 129751499767816) (lf 121510733455517) (lf 121510733455517)) (node (lf 140754603163886) (lf 8707583863400931000346) (lf 140754603163886) (lf 140754603163886)))) (node (node (node (lf 4630585349) (lf 3440941) (lf 8781532974780047196196) (lf 4630585349)) (node (lf 2751782921) (lf 131955757768790) (lf 2751782921) (lf 2751782921)) (node (lf 680003) (lf 8412616109902717845544) (lf 680003) (lf 680003)) (node (lf 8121016393) (lf 6051252709085342334988) (lf 8121016393) (lf 8121016393))) (node (node (lf 9961448981879698046982) (lf 3514795) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458745999) (lf 105564391079976) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906611405) (lf 1080969475765305396) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762366017742) (lf 8707556835206096961550) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 33537051025421) (lf 16644137080) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639513) (lf 16107864148) (lf 8120639513) (lf 8120639513)) (node (lf 15101255881) (lf 1144046261780856928) (lf 15101255881) (lf 15101255881)) (node (lf 16980598971) (lf 129753110380576) (lf 16980598971) (lf 16980598971))) (node (node (lf 123705863954585) (lf 1035922481624170540) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905906333) (lf 8264979100320919928860) (lf 139100905906333) (lf 139100905906333)) (node (lf 8523571231) (lf 9445453616455050592264) (lf 8523571231) (lf 8523571231)) (node (lf 14167680482238421467232) (lf 8117360110635189665818) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 114361826410556) (lf 2617368583)) (node (lf 6789194545579406164104) (lf 1144039658134208579) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15503843529) (lf 9150620980841263448104) (lf 15503843529) (lf 15503843529)) (node (lf 15906726115) (lf 96766418878476) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838675991) (lf 3391859) (lf 5838675991) (lf 5838675991)) (node (lf 97318524526761) (lf 117659287601196) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 1117024661466447930) (lf 1712209) (lf 1712209)) (node (lf 1085498367919390896) (lf 8781388847497343172622) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 121508719763613) (lf 711654512359882780) (lf 121508719763613) (lf 121508719763613)) (node (lf 1414197357230645274) (lf 126459138850916) (lf 1414197357230645274) (lf 1414197357230645274)) (node (lf 1117015867253227720) (lf 5239505895649074839560) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 114852675792889672658288700) (lf 1802332) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 124255955353763) (lf 1008905281906409524) (lf 124255955353763) (lf 124255955353763)) (node (lf 8523341855) (lf 8412670146501176623132) (lf 8523341855) (lf 8523341855)) (node (lf 70925010214945) (lf 8117360100739585015816) (lf 70925010214945) (lf 70925010214945)) (node (lf 141303419248833) (lf 6936714450018637217824) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9740205152083657170948) (lf 3293509) (lf 140752253354076) (lf 9740205152083657170948)) (node (lf 59927477723149) (lf 86871887822876) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646789) (lf 8265006130714777223212) (lf 1646789) (lf 1646789)) (node (lf 130307900350637) (lf 8781496932788888633356) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1261038684137005064) (lf 3441021) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1482805) (lf 109963242962996) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 9372081002112122585152) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 7231970431693979353102) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228112399) (lf 756691608145297438) (lf 4228112399) (lf 4228112399)) (node (lf 33539064504349) (lf 6198817663272125448220) (lf 33539064504349) (lf 33539064504349)) (node (lf 1126020867820241050) (lf 6493893499862860808200) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139104664527069) (lf 130855037943876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125906229436579) (lf 900825483422752832) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567457) (lf 9372062967922403770396) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504007331) (lf 78074720927756) (lf 15504007331) (lf 15504007331)) (node (lf 3178761) (lf 8781442900588476366880) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 7231916400593078714404) (lf 1204357)) (node (lf 11342766243) (lf 1135017065582231619) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728417) (lf 8412526037910170271784) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008066820260004) (lf 129751768203276) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1206980094170578948) (lf 3490135) (lf 9445669822222513602628) (lf 1206980094170578948)) (node (lf 34637904994319) (lf 105563719991326) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695883) (lf 9372062976718496792620) (lf 1695883) (lf 1695883)) (node (lf 69826438291503) (lf 107761669537806) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120407194820755) (lf 13422911560) (lf 120407194820755) (lf 120407194820755)) (node (lf 1368215) (lf 136352327729216) (lf 1368215) (lf 1368215)) (node (lf 16443416773) (lf 1080990368634028116) (lf 16443416773) (lf 16443416773)) (node (lf 1693423836756607032) (lf 114359544709146) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 35736342732825) (lf 963862688562855976) (lf 35736342732825) (lf 35736342732825)) (node (lf 139100906021045) (lf 8412490002516081475612) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103322218653) (lf 84671522357256) (lf 139103322218653) (lf 139103322218653)) (node (lf 140204511707326) (lf 7231862351899992031258) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 8781641061171104284708) (lf 9463472261)) (node (lf 2751766537) (lf 1035951068926492768) (lf 2751766537) (lf 2751766537)) (node (lf 11953940565910847266882) (lf 8265096200508301541416) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8120999977) (lf 8117288045344570212364) (lf 8120999977) (lf 8120999977))) (node (node (lf 783713206178758790) (lf 3195245) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176731410574) (lf 123156577386536) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 663631) (lf 1080987067951611956) (lf 663631) (lf 663631)) (node (lf 141303419363565) (lf 6936696425724523053070) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 51129505521677) (lf 774702708119928856) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622837) (lf 123159664394326) (lf 16711622837) (lf 16711622837)) (node (lf 14430052505) (lf 1080990369707769956) (lf 14430052505) (lf 14430052505)) (node (lf 16846250171) (lf 96768029491236) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454621) (lf 810743599766863918) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401632412) (lf 7379562406379015110684) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 12913288357932333383710) (lf 8117306057544056471560) (lf 12913288357932333383710) (lf 12913288357932333383710)) (node (lf 141304359002305) (lf 7674728324857902694426) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1122439) (lf 3506491) (lf 140750105870396) (lf 1122439)) (node (lf 828759099802173576) (lf 139654083887115) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15503908999) (lf 9298275998224501112872) (lf 15503908999) (lf 15503908999)) (node (lf 1941613) (lf 120955675049996) (lf 1941613) (lf 1941613))) (node (node (lf 10268893319) (lf 3252619) (lf 10268893319) (lf 10268893319)) (node (lf 132503030849705) (lf 136350985551916) (lf 132503030849705) (lf 132503030849705)) (node (lf 184724396580942) (lf 8412724209487914467392) (lf 184724396580942) (lf 184724396580942)) (node (lf 958547) (lf 107761669537806) (lf 958547) (lf 958547))) (node (node (lf 990895282853224602) (lf 810733704162213916) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 138001528610971) (lf 139653278580836) (lf 138001528610971) (lf 138001528610971)) (node (lf 1117015867253129368) (lf 76974940848136) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224768237) (lf 103365904662576) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 55528357437477) (lf 1135006071473012788) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 9371909845535072895004) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474257) (lf 8117414143935113560072) (lf 141302345474257) (lf 141302345474257)) (node (lf 9482770506746634698944) (lf 9445471644047699640352) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 110511187370117) (lf 3260747) (lf 7231970450385677025328) (lf 110511187370117)) (node (lf 130304007577765) (lf 98966515908636) (lf 130304007577765) (lf 130304007577765)) (node (lf 1646729) (lf 9298023798844391161900) (lf 1646729) (lf 1646729)) (node (lf 139104396091597) (lf 8781532961585907662860) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 101715631349897) (lf 3408255) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447589) (lf 139650057355316) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 8412724213885960978504) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 8117450176030667472910) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357582479) (lf 900806796221415454) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860061) (lf 9371657643955939688476) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 8707502788712033533960) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 130855843250256) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99517145063557) (lf 1026926277485690944) (lf 99517145063557) (lf 99517145063557)) (node (lf 96716463925156082222497824) (lf 8264916051025648255006) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6778806341) (lf 6493893502061884063756) (lf 6778806341) (lf 6778806341)) (node (lf 3178765) (lf 8117450185926272122912) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3326221) (lf 8707854082677108604960) (lf 286725)) (node (lf 125906229436549) (lf 1144019867797536832) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421873) (lf 1080980469405351966) (lf 106115691421873) (lf 106115691421873)) (node (lf 7852564549) (lf 8781289767206029213708) (lf 7852564549) (lf 7852564549))) (node (node (lf 900812293645844612) (lf 3244369) (lf 8707746005082144538672) (lf 900812293645844612)) (node (lf 130304812884133) (lf 117658213859356) (lf 130304812884133) (lf 130304812884133)) (node (lf 745551) (lf 9371909854331165917228) (lf 745551) (lf 745551)) (node (lf 130307497500845) (lf 9445669791436188024844) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269787) (lf 3309953) (lf 1269787) (lf 1269787)) (node (lf 134153036562613) (lf 125356808634426) (lf 134153036562613) (lf 134153036562613)) (node (lf 1744981) (lf 9150611991234194735176) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 9445669792535699652622) (lf 16712114405) (lf 16712114405))) (node (node (lf 720663361889681550) (lf 1035914785042776094) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723839311917) (lf 8264898035527627112476) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839366271999406669852) (lf 90169080578056) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872510601273245884) (lf 130857722298476) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1204363) (lf 3211553) (lf 7231970443788607258660) (lf 1204363)) (node (lf 15503515811) (lf 1035944471856726100) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 9297996775047603634216) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040911075) (lf 84671790792716) (lf 16040911075) (lf 16040911075))) (node (node (lf 112711552966797) (lf 3293533) (lf 9445804930211334963268) (lf 112711552966797)) (node (lf 11142328850567662002214) (lf 16107421726) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14027432133) (lf 1080980470479093806) (lf 14027432133) (lf 14027432133)) (node (lf 132507192090855) (lf 140747018862606) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 8043618172539944263818) (lf 15033524320) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3825639449) (lf 125357748158536) (lf 3825639449) (lf 3825639449)) (node (lf 1761491) (lf 1144046261109768278) (lf 1761491) (lf 1761491)) (node (lf 2056315) (lf 90170691190816) (lf 2056315) (lf 2056315))) (node (node (lf 10625756967207516225564) (lf 1134999474403246120) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472885) (lf 7084360458003596869660) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811278492) (lf 87970057289736) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023808609) (lf 107762474844186) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13221798021) (lf 3506485) (lf 107763951239216) (lf 13221798021)) (node (lf 97318121824421) (lf 1144037459110920203) (lf 97318121824421) (lf 97318121824421)) (node (lf 125908377247941) (lf 9150593959243499175976) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621361843396739112) (lf 6936714439023520940044) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 1234031379621265427) (lf 3162479) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 35737416622125) (lf 138549740404776) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731087) (lf 9298023806540972556346) (lf 7449731087) (lf 7449731087)) (node (lf 132507191877809) (lf 90169483231246) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 103914654638235) (lf 963853892469833752) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622825) (lf 139652339056726) (lf 16711622825) (lf 16711622825)) (node (lf 16711852233) (lf 9372063007504822370404) (lf 16711852233) (lf 16711852233)) (node (lf 68727732019293) (lf 129753378816036) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1008911880453079196) (lf 1035923581135798318) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592303) (lf 9150449837458353291292) (lf 4362592303) (lf 4362592303)) (node (lf 6510321697) (lf 114358336749576) (lf 6510321697) (lf 6510321697)) (node (lf 141304224751857) (lf 8781587012478017601562) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1368199) (lf 3440961) (lf 140750642741316) (lf 1368199)) (node (lf 59926672416805) (lf 85772107743256) (lf 59926672416805) (lf 59926672416805)) (node (lf 126458200178822) (lf 8264952087519248678956) (lf 126458200178822) (lf 126458200178822)) (node (lf 1639378441399517228) (lf 7674638245168773726220) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14429708439) (lf 3473785) (lf 14429708439) (lf 14429708439)) (node (lf 132504104607913) (lf 109962840309806) (lf 132504104607913) (lf 132504104607913)) (node (lf 132506252353737) (lf 1080989267780206656) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007251) (lf 140747018862606) (lf 2007251) (lf 2007251))) (node (node (lf 18144022454287) (lf 1008892087766876188) (lf 18144022454287) (lf 18144022454287)) (node (lf 137451705688218) (lf 17047617662) (lf 137451705688218) (lf 137451705688218)) (node (lf 745555) (lf 8781280757807751200776) (lf 745555) (lf 745555)) (node (lf 139105067049149) (lf 130853695766576) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88255274378863047984037892) (lf 963872584167505978) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 1080989265364287516) (lf 17114325167) (lf 17114325167)) (node (lf 17248821409) (lf 9445615746041636225032) (lf 17248821409) (lf 17248821409)) (node (lf 3252619) (lf 120957017227296) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286727) (lf 3260687) (lf 107763145932836) (lf 286727)) (node (lf 8412526037914533249156) (lf 1008916274136809539) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744817) (lf 1117024659587399710) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681061) (lf 90169349013516) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 106507) (lf 3375445) (lf 8707854091473201627184) (lf 106507)) (node (lf 1062952877965025444) (lf 136349911810076) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12175328519692063621130) (lf 9298167914032467279916) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8855504637150434525356) (lf 9445804899425009385484) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87421711769747) (lf 11275427880) (lf 87421711769747) (lf 87421711769747)) (node (lf 516119) (lf 139650460008506) (lf 516119) (lf 516119)) (node (lf 1531287651155091538) (lf 1117024662405972040) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16980549845) (lf 9445804900524521013262) (lf 16980549845) (lf 16980549845))) (node (node (lf 855771350710796430) (lf 774711504212951080) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570810909) (lf 9297915703657241051164) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218715) (lf 107761266884616) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304358985967) (lf 6936696432321592819738) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1089541) (lf 3227941) (lf 7674728330355460833316) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1008923973604081750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 9150449844055423057960) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121016421) (lf 8117261023746805940236) (lf 8121016421) (lf 8121016421))) (node (node (lf 918828892453707914) (lf 3277151) (lf 9445804943405474496604) (lf 918828892453707914)) (node (lf 131404458762415) (lf 94569274638376) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738501) (lf 7084387492795500675124) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735727) (lf 6936669404126758780942) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143888236557) (lf 1966091) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120705081) (lf 139651399532616) (lf 8120705081) (lf 8120705081)) (node (lf 14430150857) (lf 1080990369439334496) (lf 14430150857) (lf 14430150857)) (node (lf 17114833147) (lf 107762877497376) (lf 17114833147) (lf 17114833147))) (node (node (lf 106113677910173) (lf 864785695783780396) (lf 106113677910173) (lf 106113677910173)) (node (lf 103915996946589) (lf 7084387479601361141788) (lf 103915996946589) (lf 103915996946589)) (node (lf 8523620439) (lf 8117288043145546956808) (lf 8523620439) (lf 8523620439)) (node (lf 70926889590849) (lf 140747824168986) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 130853695766576) (lf 1543577607)) (node (lf 97318121808009) (lf 131956697292900) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026937276696404100) (lf 1080989266169593896) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8255299691) (lf 8707601870102859120652) (lf 8255299691) (lf 8255299691))) (node (node (lf 115459056910483) (lf 3342703) (lf 115459056910483) (lf 115459056910483)) (node (lf 1369129474381430828) (lf 105564659515436) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1958095) (lf 1080987068354265146) (lf 1958095) (lf 1958095)) (node (lf 141303419117745) (lf 7674584203072756809742) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 121508719730843) (lf 131951597019160) (lf 121508719730843) (lf 121508719730843)) (node (lf 1414164371881811994) (lf 136354475212896) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 15101141145) (lf 1135043461646352504) (lf 15101141145) (lf 15101141145)) (node (lf 68727329366109) (lf 1540156) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11208532131) (lf 864790093830291508) (lf 11208532131) (lf 11208532131)) (node (lf 4228341791) (lf 1080973872201269276) (lf 4228341791) (lf 4228341791)) (node (lf 70925010313297) (lf 140746616209416) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224555201) (lf 9445723842328297963546) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9740205143286557491204) (lf 3195205) (lf 140751448047696) (lf 9740205143286557491204)) (node (lf 33538124849165) (lf 109961363914776) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899512329) (lf 1080966176693501996) (lf 4899512329) (lf 4899512329)) (node (lf 139104396091627) (lf 7231970430594467725324) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1261038684137005078) (lf 3375485) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1080969475564880044) (lf 139649654702126) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080987069898670284) (lf 1144046259633373248) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 137455329886418) (lf 8117360104038119899150) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 2080595991) (lf 1116978478823964700) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026781) (lf 1080956279746527256) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853147) (lf 5903597689503081414664) (lf 14832853147) (lf 14832853147)) (node (lf 141304224653533) (lf 114362363281476) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125905424130211) (lf 1135009370007896122) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862583841) (lf 1117024659453181980) (lf 70922862583841) (lf 70922862583841)) (node (lf 15504023779) (lf 9445723832432693313544) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 7231916398394055458848) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375385) (lf 130852890460196) (lf 77978150488493595035746308)) (node (lf 3154452519) (lf 131954818244680) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728441) (lf 7379472340983537303592) (lf 141300197728441) (lf 141300197728441)) (node (lf 130307497435301) (lf 107761535320076) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1171595) (lf 3359063) (lf 9445615774628938547260) (lf 1171595)) (node (lf 8707709976289488437388) (lf 94568603549726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679499) (lf 1135039059036438572) (lf 1679499) (lf 1679499)) (node (lf 1957999) (lf 1163278) (lf 1957999) (lf 1957999))) (node (node (lf 120407060603027) (lf 12080734260) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515671) (lf 125357211287616) (lf 1515671) (lf 1515671)) (node (lf 121510330785989) (lf 1080987070099095636) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443416757) (lf 96767358402586) (lf 16443416757) (lf 16443416757))) (node (node (lf 35736342749209) (lf 864783496760524840) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557187741) (lf 7379472334386467536924) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053766813) (lf 130851011411976) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153061709118554302) (lf 90170288537626) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 9445615761434799013924) (lf 2483134469)) (node (lf 26940786647049) (lf 1135024763170685014) (lf 26940786647049) (lf 26940786647049)) (node (lf 811075) (lf 8486403086197690269736) (lf 811075) (lf 811075)) (node (lf 8121016361) (lf 87970325725196) (lf 8121016361) (lf 8121016361))) (node (node (lf 9961593097067773902854) (lf 3309929) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 855780697969049742) (lf 109962437656616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832738445) (lf 9298023803242437673012) (lf 14832738445) (lf 14832738445)) (node (lf 8855513644349823500462) (lf 6051252710184853962766) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 51129237069837) (lf 16912572540) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526453) (lf 136353669906516) (lf 12953526453) (lf 12953526453)) (node (lf 16711950551) (lf 9298276029010826690656) (lf 16711950551) (lf 16711950551)) (node (lf 17114816747) (lf 130852622024736) (lf 17114816747) (lf 17114816747))) (node (node (lf 123708011454623) (lf 131952939196460) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084401006900703232156) (lf 8412553052910864777244) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8523538463) (lf 90169080578056) (lf 8523538463) (lf 8523538463)) (node (lf 14167680482238421270592) (lf 7231970438291049119770) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 9597689991) (lf 3391803) (lf 120958896275516) (lf 9597689991)) (node (lf 828759099802173604) (lf 1135033559263707238) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15503909065) (lf 1117024660258488360) (lf 15503909065) (lf 15503909065)) (node (lf 16846266603) (lf 103363488743436) (lf 16846266603) (lf 16846266603))) (node (node (lf 5838725143) (lf 3424627) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783085) (lf 123156845821996) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513262256791076936) (lf 1135039059975962682) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1153054011731607728) (lf 9445471634152094990350) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 121508719730829) (lf 756690508633669660) (lf 121508719730829) (lf 121508719730829)) (node (lf 105016045559963) (lf 16107995236) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008923978503880856) (lf 76974940848136) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 114852675792889672121417788) (lf 1933420) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351717) (lf 1026919680415924276) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 1080980469271134236) (lf 12953575611) (lf 12953575611)) (node (lf 15101305041) (lf 8707655911099364409352) (lf 15101305041) (lf 15101305041)) (node (lf 9482770506747171700960) (lf 7231862355198526914592) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 92919001325703) (lf 3342661) (lf 130857722298476) (lf 92919001325703)) (node (lf 11068532865974057410596) (lf 92369446043676) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 13490495625) (lf 8412580083304722071596) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091621) (lf 7674728317161321299980) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 88520954929289) (lf 3539325) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363716799950966136868) (lf 123157382692916) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5704933395) (lf 8412670170690432434248) (lf 5704933395) (lf 5704933395)) (node (lf 8121131061) (lf 8117414147233648443406) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357615255) (lf 810734803673841694) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860085) (lf 7895918118056491204636) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810525) (lf 6936615357632695353352) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 140750642741316) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413531813) (lf 954868683447631936) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862534705) (lf 7822176178857304195102) (lf 70922862534705) (lf 70922862534705)) (node (lf 15772442787) (lf 5903597691702104670220) (lf 15772442787) (lf 15772442787)) (node (lf 3211529) (lf 7231970441589584003104) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 7674638258362913259556) (lf 1335429)) (node (lf 11745435815) (lf 1144024265844047944) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 1080962877890134056) (lf 106115288670369) (lf 106115288670369)) (node (lf 1062975421309026468) (lf 130851279847436) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1206988890263601156) (lf 3539287) (lf 8707854102468317904964) (lf 1206988890263601156)) (node (lf 61027123601455) (lf 109961766567966) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925339) (lf 9372080991117006307372) (lf 1925339) (lf 1925339)) (node (lf 13503584176538450182222) (lf 114358739402766) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 120409073901723) (lf 13422362691) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954029718) (lf 138551351017536) (lf 104465954029718) (lf 104465954029718)) (node (lf 134705007206597) (lf 1117024663211278420) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249018101) (lf 120956614574106) (lf 17249018101) (lf 17249018101))) (node (node (lf 53328528777241) (lf 1008898684836642856) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021037) (lf 1080958479038251036) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053717661) (lf 7231817306008113594376) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105473) (lf 8117306067439661121562) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3260721) (lf 9445723847825856102436) (lf 11074084997)) (node (lf 3825606697) (lf 131956428857440) (lf 3825606697) (lf 3825606697)) (node (lf 11953868501719538221060) (lf 1080980470076440616) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6778593321) (lf 8781370831999322030092) (lf 6778593321) (lf 6778593321))) (node (node (lf 927828394254614662) (lf 3244397) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8781505959783715618958) (lf 125355600674856) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747535) (lf 1117024661063794740) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107217) (lf 7231844330904412749838) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 51131384602653) (lf 810731505138958360) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526441) (lf 125358687682646) (lf 12953526441) (lf 12953526441)) (node (lf 16711868569) (lf 9150621013826612281444) (lf 16711868569) (lf 16711868569)) (node (lf 16846119099) (lf 103365099356196) (lf 16846119099) (lf 16846119099))) (node (node (lf 123708011454617) (lf 954858787842981934) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298010295745849426076) (lf 7822284264148849655836) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12913288357932064948254) (lf 8781388844198808289288) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 141304358969569) (lf 8117450182627737239578) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 114362363281476) (lf 10134610055)) (node (lf 828759099802157192) (lf 139654083993726) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 126458200178888) (lf 9372062974519473537064) (lf 126458200178888) (lf 126458200178888)) (node (lf 68726792478765) (lf 129751768203276) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429659287) (lf 3375481) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607919) (lf 138550008840236) (lf 132504104607919) (lf 132504104607919)) (node (lf 184724396580936) (lf 1080987068756918336) (lf 184724396580936) (lf 184724396580936)) (node (lf 1007699) (lf 114358739402766) (lf 1007699) (lf 1007699))) (node (node (lf 8117414157133615939724) (lf 837755301926486044) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 104466222637210) (lf 16108011622) (lf 104466222637210) (lf 104466222637210)) (node (lf 1117015867118911640) (lf 6493884492663606050824) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304224768221) (lf 107763951239216) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 55528894308389) (lf 1144013270727770164) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 8412724189696705167388) (lf 12819325103) (lf 12819325103)) (node (lf 123709890896033) (lf 8781496930589865377800) (lf 123709890896033) (lf 123709890896033)) (node (lf 9482770504547611443392) (lf 96767761055776) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 110512261111941) (lf 3293515) (lf 8117414165925346115632) (lf 110512261111941)) (node (lf 103915728511117) (lf 102265050841116) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 9371810775139363586092) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091565) (lf 9445615748240659480588) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10805780617) (lf 3441023) (lf 10805780617) (lf 10805780617)) (node (lf 134702591025317) (lf 105565599039546) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698602707) (lf 1080987069293789256) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 8707745986390446866446) (lf 7852564565) (lf 7852564565))) (node (node (lf 105014166282383) (lf 954849991749959710) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977645) (lf 6346436651858344083484) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555767837) (lf 8781289765007005958152) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 140751448047696) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125906229469349) (lf 1035933476740448320) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 9371720695450234617886) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6778806309) (lf 6936615359831718608908) (lf 6778806309) (lf 6778806309)) (node (lf 3195149) (lf 8707745996286051516448) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p42318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14dc187c54d08c10af615e87250fda0c3c19e834906860c84189890f1286151c29d8a2113a627e44a38a2f0e06279c3d887ab03460dac51b8a3514720be439788450f2e1fac3578865137d250e15e87250fda0d241a18313121e008400d8089128614c44fc8a2f14161ec43d58a37146a28e439787970d5218e451949438e4a0d2418b83130132025c4a1894901a6063c4c149438e4a0d241a183170626262c392834906860c5c1898099012e250c4a080d3031e25ea4a1c725062e0c4c3d589c3069245cc31c89429387026404b80d322ca063c4c6498b8942125c04c80972286168406989c11386063c4c549c38f6215f44e189f2938328ac3d889f6928b27743d889ce857b243c383870b057a274c4eb853b0c7e274215ec0290e16006c383820f0e121c1448784a1092e00844a2853b0a6e14fc04485a1057a2704512863f141127064e081df12962944508857d138701ac6c949c19382252c31f894293833d146c3857d00d6286a4decf450b9e3d0a4a2c7070e0a1b8c4878a31146e251451787b10f4627e451a8a3907ba18cc3cb86a9146525163838a3103be00a4385801b041e00842a8854d128e0224505806b1b0d1fb6487831306420d0c1a489bd128a151c2988543141627e44a389e7145e01ac1e2836b0f621eac0d18a35146e28e4079872f10361e5c3f686af10ce26fe4e489c0928b243c4de834906860c8418980991386251451089f70a7614dc5048a2300d61ec43d581a3145228ac51680f30e5e206c1b387970fda27943578867078a0dac4df89c985920ff24dec33d06920d0c1908313013224fc4e789d30a7614dc4e889d500d61ec43d581a313b627744ef80f30e5e205c1b387970fe62734357884b078a26f410b831093870d0c18a8313121e025c4e489c313f2279c8b7821713820b043568a349387243c4e4801b067a1c841a18497005214ec22589c313e618fc50089fd0bde278e310861b0cf608224e1c01b00420d2429d80890a6e243c4e489e322e61c0c1908317062a0c4c04c809713861ba4316818f14261ec44f6872f0d52296a509ca0d143e260a4f6c7b10f56207439a8a649393278c1a483170626026404b818f1425270e189809906ce14dc48789e322e61c0c1908315012e272440e89e922de28fc10b89c30d5a0b0240ec7ab034627c4077836b103a0be43f7884693930c4c04c8367121e1e5c35486b313da272410b916ea2e70d241a18313128225344a385371292450c3d5894f12a61cbc8b8c6a90f2d278e10c917122de278c4f3c3130132279c1b3873b0e6a28e43d28a369427008400d894d1466261c29d80891426287e035915893c70c4c04c853b0a6e18e450689e30f560d9c39d8a1ea2e30d0c4fc853b0c7227ca8b7c70306420f141b5916d8622212c3f9884305f1436e077831121b6205a8b5c81b11ca219a8b4c7050e49459e1ee91658e5e1e628b1c13d1e21457604c8973131a26ec8ae89f0a2c30eb40af515f921645340db91591219457608483791f49456e38a8308a2b3026404b8d6b02e2360a8abc3e70f360aac18f42bd892e006c2268949144628ec4ea8a0d0876077c15e515581d60c7a8a9cf11027a382a8a8d14f1c1a04cc70d514f826e04bc799514d813202546c18d85025e355a8a5c7b1147d45263f7881ca28f1cec37749b3936607740ed89d6936726cc0ef89aaa28b27f40ee89aea28725244a887b1128145068438749210944fe04a913da01641341398e54a27709d482250c18e764302530c7b114c144e6035891c912f23ec44b42bd80d636ea15dc2bb06320af289bc1cf045d44d62b78124a26705ec0bb831e8f0f1e1c3718782a2631cd41b248638dd21872311c31121b6218a30fc2270bea18b2218c61f0dca188a216c431062610b2617cc3318521e9c617512f86260c6412d512d99d6353c3d28d50a2571f14894c3dd0f31449e1a2825ca24b010c863440f8842103c18f48b7a1ee180c322c8750c8a1fa63f488b6a247025414484b9008602b2890c8bf10e32374438511f867e097488ec319085142e602290b8a237025402284b3015944665318a430f56280a88bc6031a81445619f83450391444e13d80aca2230384861425984b20c5412f510f894200b2886c0970181442e31a86411345442611591078bde18b2882c9990c6e284a881c9b50c6e263a880c03704ca43fe04f90fd859a20f63ff88ed107943ee04b80bf0182021c04280e707ca0d1486150f9895a02542648063005a13ac05584f3017e038408783e503620622863c095218d43de2198603006a11023f3c09f10021f9c4388440a1eb180c33250f3900643c646588a4a1df10cc305803b088143b6019823d00e143ae32984a4a1d31b342774831916220c2873c6bf0ca61a3a872c2a1017120be01b882f013f023c04f40b9812202e2871c087010a43861a28256a1bf0d0421750dd8622210c86dc8fb109543661278086a1af12ac35f90d5899613b2869c3e9218b1cbc86250d18ffa433e4758808a19b03dc18f50cb91d6207a864c8c311622012863c4ad015920be0f3880111ba20ba279c4cd018113c6278849109e543163dd8798a187088c18f434f86da0d3a860c3e306cd42fe1f1873b06c542f626980c4a17707bc100802ca17312cc22650b79a9618cc62b50b5844618b2859c06508cd42c60f581f90059) (q (ReplayFast.packedGroup 6 0xa400d820913a626cc4e6900c903b026440e49cd8132167c8988a3912ba0de44e649b384c2076c4d989db2286277a4d6c2610052006c104899f13d227540ed898f86e63cfa49fc099140a167c89881c5131e27ec49f87a9147e292439783e90efe1b043cb498f8f4e1ecc503899714021cbc3bf86770c7a27f249fc99f13f627a4165836d1eb9239e49f8926906720cc46888e6927f128424b87ad0f4e278c517893f025a169c4c7891313570b94498498f813244c4014801b12961cbc3bf89b9131e26b44db89ab04120dd433b89b31e7d26e604a802900360a34342820e9297025452f89b9137524fe49f894a945f0cdc18349e3946e278a4a5c0951296167c4b68959137319fc149494b812a00a400d89b914b60a34149867b041d24fe4a7859f13720b9452d493d8942125c04c8095127e05642d39131129628bc5188a37085a24f486e894f92da0b944ac493d927a0b944a74a31813202540ac89d512ce27a41ba8a311c2a452e0978f18945f0264898809502b2025c1838313062e0cdc0c28a371292259c4f489fb130606741b78a2e946f1e9c3d98a07135e2804397867f0efd252e04c8497094202540ac85a72262025c014801b04c2252c1858307041a0c4c18b8337030a28dc3d387b3140e28048a1c72f14a319dc3bf4a37813225244b389e913f6260c1c2819d145f04247c7494b84c2026424b84a1012a05642d391310052006c104894b133e29444ea494b84c200a400d8209013202540ac87a70f6628bc4a58a371282258486ec19f1461252e39787631296277a51bc42d013244c404a81590efe28dc528c1db1e7e28e61c5837312bd28de4ed89df0d820f743cb4a31813202547068f11026a3cb2517c099012a056449d89571326067c1c58f2c927f282c2cf87670ef624fc49d899f145e255a49fc93f145228c44a489b112ce0eac4fd819d1e5128c619987a70f6628b41d58959127a28be0cf8f28945b0da404c8097139e26bc503894112c21bdc1cf819f13c20be4788884502121fac4bd881907d2061406880ee94530e9c1d88a1f935e1ecc4d8493f894600a4130893f074e0e7450f89fb0f5228fc52486ef14520c2418987970d5210c42fc4a298052006c10685ef144b18dc51e4a1f84c200a400d87b3128227844b0819f0dde287c184820d0bde288631b89fe943f026404b8313062e06144bd8a1b82123e3249fc2610052006c104893f142718f42188a3a927f02544a5893f12ba067c508cfd11fd209cc71b494b83b618f421889691296067c7934a0b8942125c2d38a0513ba0e944e949dd933e1eb44d349c393aa1eb44ee48e193862382502c9e3148a1ebc4fd49e38f5a1ecc50249d38c6e18f44f187ad147628fc4e98a3c93c7296c52889d314ad062e1ed8184830f061c18d818a93a717bc4f149d1813202544e889d293c700a400d89e294131ffc413c8ed104d27e638686770c3627de374877c861f0fa418749f39e3204dc7b549e78e221e024ebc7f110d1274e04c809512a527468a8915292a7454478f49458942125c04c809502b605641d985a081e70ff48b580f29037239440d481d87ae0d7a187c099012e0af6073818e834724d424e8021057a148c0d1854708c1068e17a81a3057a243c18789d5103a1c1c39283130686273c4a287ab22ca277a40ec2f513aa148c01384a10a0a128c01489d7103a1c941898343139e25143d589db13be1cbc37787970d5217e240ec6e30e0a25144ee87a313b6277c1ee87970d5218cc4ec430f8a461274010830e85eb1c2c19e872483470af4291849d00420c3c48782bd103a1c9437887070e0a1c2401482f50036083c4a981a30dc6274452887a32252294a4e8c497094216840ef85c51e89254e24b84a10b42006c2288325144628ec52284f503be0bec7a28f4110861d142fe88d283470c944a981a3147629140ef838305ee21143f588190c7e28342a9914301aa03bc07883ef128d068e4a983250f6229440ef81a32286154c31f8a1a834703540d182fb138327b40774953892e12842d089f713f627f450281df0afa3d1240ec90f057a0c4c1a18721069227442a6854713a620744fb89fb12821c0c06a895313c22704503916513ee27ec25084970b4228142be8f5493830f444a3495381320d9c39a873b140a1e8c503481d8a46009c25085050626254c06a881d14461c0c4f386e9138227a439a9147148a1e9452449c18e0627024f3c09906ce27a44e0c3c5128d234e3f988d30dc1207618983250a4602640d187ab13e627041b3881d145228b435489e6903b035438187991039270606a89c109ea03bc2928817912e205a4e0c9c10e5e28b24f9c49d0042119a4f2c4a1092e27924a9d14312a625224e9c2bd0a46127401089d308cd254e3d5916512a527960aa85a293a727442a3854d0e420d0c48782f5057a279423e89d293db270c40c49e58052006c2f784750c42186c10486850cf6296c8a58a0093a7148c01384a10a0a006c17a8317062600a410789d313ca279c31386a90dde1cbc8a58a5a93cf0c5418987970dd218b24f2c099012e063c4f287ab22b2260a4f2d1591319274e4fe81df1b0d274615e852313931274010846090cb21944e1c8f3108926fe18b83130132025c0c7498b8e761e624a3c325047a08d486e82fa92871fcc4258310857b127401082bd0fdb) (ReplayFast.packedGroup 6 0x16644e8421b90ae0c3c04c8095133616643f7815f043524b6487830f10ae068c010801b010606dc32089210a8245644be48578432068c48d88518f5224e2425c19312791fbe1d6821b93a2255a10cc1a3061e0864498872f04361e5435485db0fde1c3442589a30c5e2682425c70d13591fbe3f784a3094200a4013877d0cee17e437785050a6a2474487863f12551fbe2a0891d121e18e4496421b9096260439788510b3a1e643ca83e30d52215c3f7821b127a065c0c98960927b026449dc0971d2622760b88f1090af026449d8997132a25d44ab8197143521463978795093a008435485eb09ce118a425c72f2255086618781a313260f7442b895b0aee176c4c0879b126226a4354893d0de6086449d87ef8c6e253210cc21912ea086e31b8986843308644ca863713d508660698335079e08644c889a304360c4442887ef113a442c4cc85410a6a266c4ce87f389ea149210cc33513561fcc42583110432085c4e349ab911e190431b91050a8214d45138a33134f13d428749938346260e49b87af123524f64d3863714ad215e49e89131262215c4d4891490af0c3c0d188571211248e3208a1690af0f744ad8335121e24dc48c821706f61cac1e6835110ae1fac42683110c82035448e85351245260604c8097030d256e04c873b06cd24f6484893d061e068c49883a307520e541b483dd13520b944878981085e26fc4ad895f93a225724adc3350dee27444ad895f12aa085c1e680d322d9260600d802707ba008420a81b70f36020c117831f121a03ac8ac8535227124f61ee893d066e26ac214493f81aa034c4c0493d92621e0e04a82e505260254014801b05ca19ec107828c861f249c49f81a30f4e0c3c3c1893d132626ec1d5894a91cf19fc3c3478383461eb449b9167061f068c3d987a7127e239c38d8a05135e28044cb8a070cfe0ccc39787830efa0ed4514870f0ab228b418781c4927f068c49f89b7130626e650387b31491260e0d1893f140a239c38d8983133e28fc320863d1372283451d8559088a27e2433c86711c7239447149838346281439787b3140225ae4cb86370c7a27fc4fe89518d5217bc31683190f2d24fe47381a3130624fc4d989c50f5a25ac1d2895112e125ae4c789b31352272c1ee89dd0666260c1b489c312d61bdc0ed897105ee18dc1cb884314ae27bc3f986a9079a21543cb872706a127160d1893f13ba239c4c1871b138a190431e89b9141a28ec2ac8713088a274a4e2c9b3074a25444b349b98c8218dc5068457147926ce4c98a490f4229124c9c7ad0f4e29924a8c98f13ba026404a89270f5a25440cf89a91396264c20c8fe71f1a04dc71b49a9812e0b7c4e2499381320254162904b1f4604dc72a422f8052008435486af045d263e51f87ad14b525ae4ee82610052006c104898f138524fe0d188e713060984014801b075a0e9c104893f12d625b44c987a7131e27524c9c98f13bd25b64b387a712e525ae1ee872f0f2e264c4c7863712da1aa44b5499393b61aa431b89d8931f076c04c80951e8a3c4c09b8e0e927f068c4cf87a713520f74397893e9307098404c80950052006c40e89270f5a1e9c4bd8983134e26544d487870e5e19dc3c08161041a2684388895713260de40f0898e9307098449387ad0f4e25ec40e898313de27c41ee89b89307098449387ad0f4e25ec4c189b307ba26e449b498f813202544c749b98f0e1cbc33b87970d5218dc31e8a4c9367098404c80950052006c4b98a6506f21e1c33b820d14a607744c7d0291f3604dc7234983812a02640b0497b8946125c52f8a5b0f0e1cbc34789498e1a1e024a2c42907b6260c0848fa49283249c3d38938927b1e9c52f82e51375239e0d1871b11ce156424b84a10b42168c04c8095127a25040ac8945122602544d582930eea28bc4dc4945936e2514524830f0391251604a802900361ecc4f189af0e221c343ba820f052925061d683b5143d24f60d1871b11ce156424b84a10b42168c04c80950052006c130893d02b225141d683a10ef608244db89490f66273c4cb8941140e076c1878f27033225ea4a4c2610052006c104871b0ab2157c4cf8a23129229244f489d513f6284c37a830f03b60f1424189831b6e251e0698946927b24f43d38926927b125c25085a113ca24f449348e9a29223a249ec09922620984014801b0f6624f4371872f1352281c4f88a2f041226cc4c789de927b026489882610052006c4f087751442280433b820d061624f2510c09922620984014801b145e08245108995132626941b98a36944328bc04c913113663cfc48b83731231278604c91310efe1c4438682610052006c10489ad132a264c4d08373139b078479f49ad8c7a24aa49ec2610052006c104899713c2273c8a2898e91cf068c28985190a3624f4473815514161d9c3bd89ad038a26dc4e687b3132e280450383e90f2e1aa451049cd834626dc4cf8a4907d228fc3cb86a9144926de3d387a913f526b60d1802900360e9c1d58419081208244d689b10f4e26dc4dd87970d52440a4d6c1a3135a1e9c509899e935b44fc49f82c51359271635782ba935b025c31b863d086229344e28a53149e1aa415d493f8f3226a2473c0290036239c130893f145e082440e89ad0f5a1e9c51889a7132626944d489cd0e5e1dfc51bcf3f0cee07844d04a3184c2))) (q (ReplayFast.packedGroup 6 0x87c11184290d761d948954195831624c40f0819509ce24720cac0f51262078410d81db0132025c0c385eb0b3a065210dc21b0bd5076e04b8099030e24f4486418b932a24c40f080f5092e026404b801b08d2112c0c585db0bae16740c3821b032a076c4cf890c83b707840c5859d0132176c04b818701ea24c42eb821b032a25344ca89350036125c234844b03b625944b0843b0f5225a44b986770e5e212436c8431128a0b8c422c1ff076d06560ca890a84370b9c216877b0db106560ca890c83b7026404b81870036125c234844b043625fc21d89850cee10c436c824f1e6211c40ed48198132025c04a8e2302e237da0c5c0f5129a062c49a47eb826e3c6a0c5c0f5126207843f58335065e0ca440c891b03160b9c21683a712bd206648d81bf12111fae23489951262078407a80210036266c29c89a11332062c19f82e712ea25540c881b7010a248448b890d0dea034c07788190fd62114496911e92ab026404b842f13a20f6c4aa82191e5126664ca801b092e11a42258931133227e44ce4999932a24c43d4899908d2127401083d50d52118a4d0c1e1133614e4484497b894600a4388897b0ef9267e04c80971d7e05c47c8499d8c7627f24cdc4691391266600d849708d2112c4fc863b14a5265e163891483471cbc0d183d4932b0784296849d0042264e2a0846090a3246c428893491230f64448499193a2242a4c7c54f0a7211824bbc31b020925767978e17025e3c6a3f9c0d70fe5256e4e082f89123087c16d82b683c30784498430f8042006c12fc0ff0109078618780f50052006c448833f05ce0eac1d381e10da61b5c33b82111312097a0f0c30f11220e9c1d580f505ce0cfc4ae80290036256c3bd86770d7e084412b822312ee245c49581e10c5e26d24bbc01b005208444de897692b70c3c44880f505ce0cfc251849d0db2256c204898904ba087c11191650d75262624e8497130f1214275495b81ea224417386d9061e0e9c1d683ab067e2534251849d092e00a400d842f06320f741ec825704ba256c35d8211090a1c342f7861b089614644e8497d81fe07124bdc6ef0cee17e2448c89112b925de51d862f147925b628986ee92d71c3433b877c92bb257407a496787b610ba4aec94d1269256e4b6896e92a31bac3c0430f81ea0c3c19c87ee861f03d4187894d868e45a2425c3e70d6d0c3e07a884b129e0cfc1878a59128e0f7421482e11299253e51f8a590f6628024a6c74301ea128c250849d092e28fc52c87a70f66251c4bd8a010e5e168c19f83dd0f2e10a421582db03721adc4a5c55f08ae15624a2c70d14a1215e18c831304b9212e42580f510ae24d4448c9270f66246a42bc33f07ba0b9c214484b861e03d4014801b0efe0cfc173842d08520c6442581b90abe447c12b84850db219dc33f821090971dfc25084970b46224442b87868eff212c88c430f81ea026404a802900361c3c187859f0f021e1c0af872f128a1dfc425833f128e19dc33f82e7042210a418c8256928f28fc3d38a5e928b250407a477f9486298c88c81af0efd0c3e38780f5061e24d44a0c3470e49224619f8a4314c62964173842907b61dfe2d98988861f1c3c18780f50efe1e043c3872f10ad1dfe07a870f061e0cfc04c91310efe1cbc3b1896d112225044f48375147e0b9c4a24941867e02543d38a5f05ce10a414983db22b91dfe387830f01ea1dfc894885792da215c448c9d50f4e277a42bc099226200a400d88570f4e297c4f882e70cee19fc1ba894b042227345294857813244c4014801b13d20dd442b430f861e27543d989ce861f212c397877f013244c4014801b061e27a44fd836b10af28fc33b867f042228ec4e689b0861f0264898802900361ecc4f18a0104c228e433b89fd04222732117c3750afe3daa0d1c6c10ef903d607a830f034608bc425872f10ae267c51f86370c7a28f44a88a3a90af068c3d9822f061e03d44258a010e5e25aa425c9b7137108be07a830f0346459c4a040f5861e03d40d18a05131e26cc4258857045e2242496c36905f108be1ee834113a203e43cd822f063d248e23a844a9123259c3d6897090af212c0d1830f140a03d404c80950372056a425c1a3061e28144d983dd01ea0d0425084970b4e168428c851b0372282c215484987c6256a3f8c7f110910c3e07a854f061e068a1eac72f0f290c3e187890e832b065448d430f8c82247210dc93d0132025c10cc16d02d23a420edc099012a45346c18d570bb604dc6c940f5843224e40d180f50f4224da07ac909061e215c10c81a301ea25d40ed81b7122e1bdc4878939121a0f544a341db90ae0c3c0c58099012e242c0c3884b1219062e2ce81bd129903d6187885703460cd40ed80f5130e026404b80f101a2034c10d818b12a9086e04c80970042006c8a68089030e14d449f40f5832203d20edc1a310ae0c3c010801b10321fac42288910436076c0de808322bd076e37a8335130e25d449686f5066a26940ed89230aee14d428784f5146924b604c8097030e24b44ae884b12ed24b617c8369103a1e0c51c891283b7257c4e8895705f20bec1b481db129e10b210dc857061e24b410d897d130f16744a6497d8042006c4b28083229925d61d383370fdf1c44183421b925a086c0d18857061e16643f7894d813202548b047ef8a821fbc32089628fdf) (q (ReplayFast.packedGroup 6 0x26409550f788de43da05ec097017942f604b90bc818b025c062412581320492057c095015d02c604a80b08153025405440bf812e02fa279c09709e502b604a80ac8157025405540c189a603028a9c4cd13c145463e3894c91f70f2447d40f58f3e03d28a6c5070b4522be46588aea29311f4042514590de1fda28fc047095e147c30c845093f7176c4fd5143899e1292451c56d1145450623e85db01fe022c0e1913f84a6092c89949fb895e27ea89cc4910932168a895c2a9226d4466154831e919b22c4466510b895e146422851058f161a8a881c6050cd543fe02084af0a324376241844a8fcf00e4139860b0fcd41fe02c907ea12f103415782f0a0ff016c18f49db812a12dc4ed4fb98bf619aa41cc311109e239441c82a69f6311047c9d1210cc93d7604a84b702a600f405547fb90c21fea046c2732019022e045801901193cc62578519008e112a788c4a90bba13ba109c7510b11082e109801f0415030604b806105660302774c181063d228e2b586ee82bf057c53c4853862221ac429482191da2082413c1ab104e228a715c4a70895388e7118e3b1c5604cc7384e239c4604bc09e8fb89c473fe409b8f8e9baf09b472b4c5d848201ca532c7f70fff23b43ff4a6383f60962530c0470899297e8498749212d229645288cb10e5296e19f81ca94af1ce43cc4a538062090404f883d05a5207e018881e94a3317462487a718c1293e3c882b50d712896512810486c70f841b14a4d949a04ec098813f1c5d293652681410272388a526ce3d026a3e4a524c4ad09dd290e5908b150f4e2c7251fc74b0ea23c2a51ec0ff039128ee08081c89473071c0e18341085128ce00c8a32946f13e437748d591aa1b8251ac025041928ce0128208946304c478e4a2d8072180c3f34a299636139c5884a278b0e28864f78884917b22f4476888480eb12bc510407380ea00040394a258636109a434d0f50c0621a2510c5a10a3e145c32d489b91ca226a50fc21f0571286e1a4831e90572184415465b894a196632d86590ddd27ae23889ea8187025c0614a1787e2069a461c0391186027a509c04109061132461c8051162230c87a4a0d81321292505c4a90bbe13aa503c6e50dd21e12502c4a90bbe261a501c73506c128061a0842693ff17142c449fd8a0e162a403c861100d27ee28c85a293e3015c8864829919620a240dc81b107127be47688a293d7090403849e9812e277400c80be93bf02544ef49e5827e16224f1c47109bd278604b89df80ae02fa4eec4b7012e276e0a980aa93b300c404f49d589be274e16989d19082222a322c6450881207e04e87fd0ffe23ac476881f0fee042c0068070939f05540e549cd892e124405f49cb806201c23b6c06308c11d863b0876d0ddd272602e847708c5271e11c9100938b26e404f49c384f20ba24e0c9ab114d26ee2088423063d26e68648666936f1d0c1f687da936b00c412090fe93671c8c3f04841916221020f0c03903c126c6013801d097202c24d7c17d02fe0c7a4d6c5d109bd26ae45888c2935312cc05849a5808e113a4c5c3e31315268e0208483089d26861a3825c933f0cec183499d8d8613ba4cdc7d90a861f72404c80911d61fd24a2c945140a29845214999862e0c4c0c748819102123a4c6c86f1109262601c897f813e13644aac80710c22232490c5db0b4d21261f0835e903b255440e9051126e25fc0de81b7121a176c48580991ec6160c4908849123204247d14849909224e43d08543126925fe49b897f103a41444aa84a1092e249c4ca87a3068624e41ee84291312169c4858581209526260aa8985a092173c825497f892e12744c284eb08d225fc49b881d20a22554014801b012e03d44c4847f04620cfc12c911f131a24d42a3872505ea2794383821104c20a1c8a080391332266c026809f100201c43fcc8dd0ff1266e77787491de126666eb87491ba9265649a898d8f5a249a4c2c5e512a925fe04a8e54903b255420e881d0946125c04a8937123225fc4ca81af121a26641bb837b122e244c1468293040a1a2c3e88935131a26124ccc90d083a026404b8fb102e23ba24cac927126e128424b85a7121616041be907e931b025c0b88ed8930b24dc04c80951f620ddc1bd891712260a340fb8205135a243a4bfc81d123202640de81b7121624341be81091f6125ee15b822b0d6925e628385a092ab25547ef497391da22f2079c79f01e525a6384894092c30f743e1842e92bf04241a948fb878a0f2c4bc8849131923e647d88f890cb21941ff495592aa243404c809702d205b47564955832226024a2ca05140524fe2b48171021524f618d842e923b06f4216490983b6027a437c8ed10dd21a6890844090ab432c3fe41e1813a10fc0edc80710c221da0d1c8ab11d6220a0cac86910d623da0c5c8fb10a903ce0c5891d01ea07844988995032a076c2ed8191129a1284013854f0a6a141449e885105c60b0c014801b0e5e434c1ea86a903461e64360897b0e1a0f0c3c3821106d244bc034890912360cb449f80f2927b265401384a103c214d4282893101ea06542f285db0052006c36b86d90cee19fc49e872f0d521e644bd83130632084412b493d832a078449880f503b62534428492d8626095a10dc3e5056d076e2f284a3093a00a400d833f05ce25d436b86d90cee19fc10882570632) (ReplayFast.packedGroup 6 0xfa43ce52d18b9e135a967c50524014a7e2ec929ea59b19243a186908af315e4331486b808621aa965c49f0d1d4b260a492c78ade168a1ffc86707fd4b16289851b24054b0e960895525454b0601892bf827a027295ec7e309b14aee0a99214a57315bc09452b7820203e418f52b5a31e1fd2247c48f256743c42c252018d2a1a3c3989200a56325d410552af884a0bca956d18f11054aae409888ca553205444152a79106433c51d52a582ce02da951c5d109b11f8e3fd888c802f005c063c0c70fc54a8621281caa53f1dbc2d0529d92aa027294dc0312533199494bd0c9013d4a564aa809ea52724fc15889af083e09341745291a19e20ea947c4c502da02ea434c43310d14a3632986b8a4f31c5493c528b888221d443b88310ff6079c0078070a51308c417652878ff601c2942c5ef0ddd4a0e4d5884ca50323f43c6527f90de43da93ec52908c149ee2e0855ea4f30814182527793be0f944f852758b76148c230465b899e196a939c2a10175489e0949227024925e63a18978a4e311f4937c4d100ba118c46a8460a1cb131c872526d896e0534055526b863a0ae2924d249226949a6865810aa4cf21f445052658e760f8c3cb5263850602b2930c06724bf18b422f525d8ae615c492dc60d0c261bba92cd1a9245a204c4544923919a20422fac5191245089e11385f503a9495e325866481f7040c07d831ea4ab1c3430e52538986205288cc0bf22324432928d2070145493e15982b5063d44661f29118a49b00fc02b90d8a353171c8d4524b85324432924c183094a04a439e8360a48f1fdc922c7ff21f5490e0fa802ca48317642d0523f8a520c7a91ec2b5018548ee26980bea44b12c49124ee983063ba243dc89510f548e690184a4a46f0094107523582ca02da919c829101d48c601f8084a45f019c18f522d898a05b405b522b87c20d82914c0b721a20272913c3e11405489630b91b0a447013403752218072180c90fd207013948762e28584a43700f4055521989720a2402180b0a42f194c8a1521589720a0c057521384ca027a908c4c502e202ea907c1ed0059483626980c1135e2782527c4d3149d482e07f9112a41300e41328609013e481e0ed8440a40b202c3ff809ea407195c900c6550ddd47de25a91f6a3ff08241068615060d47f645186ef0cae12925c6c63b171947ee42788aca3f312c425251f78d1e1a4c3b786d6a3eb149c28251f3846201c28f6c4b123d947c62a581caa3b313148ec51ef805608328f6c61714c147ae4ec8a65139547a603184d111b6443415489af083e479e08081caa28b00c411e91a3228a272a8eec4b50c2a183c8ee51e582f20312222c4b10c1a184c22288a30b5219cc25251e38ae21bba8f0c4b50d16477e3ba88a30949477645185a70b461d8c4b651db87be280a8d8c65304fa46c28ecc171016d442e02386172215475e26989dea33301048cc51d5890602128e9c7690ddd474625a91cf8ede1a2a8e6c4b108ee185c8ac51cb8c1211028e4c04101fe46628e3c283223547162f387e0a387011c30b8450a38346ac22451bf8fc21f7c397879ca37b0f8c39d879ca3771ee43c051b98922126c34751b782f205828dac0bf00be0c7a8d9c65323631b043475177898e45da8d7c0ff010546b632b86552357145428e86ee821b159408651a98ac6161a866c0fd2199469e403809ca34b14a407551a38c1211bc22041dd83ba11028d0c47d010d467e3878780a33b010c13d80a8a33713f4067519988ee465e02e8084a32b11d485c43638e7e0d8a8c9c31f23230384072802ca31f433c05b518d82f604a45018920a3171c4c29051898e9219aa8c3c0230109461622591838e2618728c0c53308c145fe07f808aa2fb41fc041517b857629ea8bcc4b3008a02aa8bbc04d21c945d621281c0a2e710940e4516f8ac622028b6c4d100c60a64062516b839e00b2480c85f1201459e333848d0b11458630886190ddd275e38385ef0c391b864eb86e0a2bf010402e8477010d444e01f824f010543ee018809c949f0ac48864a3b809a02da516c4cf08c124fe158890789a6030a482c04d017123ce26880c291e3027c00080b891db1cec1f18360912705c444988eb801a02da472c64b05421a8a46ec24b04a60c7a46dc4d100c602fa46cc31f11af107c51d46458866191246ac05721f5078604781e091a309ac6eb48cb886628b245bc46f116d1f9e21987e6916b134c5274893812624fa435c095222510fe219843e888710cc221443d886610f2220c43308810436049810c8217024c08540bb812202ea05ac091016902de04880b6869f0f341a7409d811e0272050c08f0141028e04780a290bf21ac42f487991ca21e2188c8e506212186472889290272184409484f91da213a00bc8ed002d20b6476882c912b22d444a4823916a208a41bc8d1106d231e47988d4818f23cc06348b991e623c2458c8b1120d22ae46589048fcb23743f2481591d6205243fc8eb118d21f647588aa8dc3236c370487b91b21b8243cc8d70dc1194645c8650891f21f4247484f90f6123a426c87f091d205643c848e8623213c18847e3909a0c42063c815018d005e3f180168fcb1f9400b4fb1886611bc30180351f6145760a280ab092604928acc041089926a604a89a8a26b026489a41278132049a091c099024504a604c81288257)))) (q (q (ReplayFast.packedGroup 6 0x9430f8462a8ab132423d945380ba118aa28cb4f0c822af2a27c8b3102602da9fdc4c927f55136238944b8982013426d87e300e15126238944789b61f8c4e55445892202b2a21c05709e5510601e90c6a87f018c279543d854243f405049cf8832273aa1dc15104fe02a2a1cc4b7029a486aa1bc0c902ee0492a1ac339060550ce0a880a8a86304fc50b542f8492073c104542d826e042aa15d0f3014150a612782f2a84f185430786eea84b13444458883119a21f42de85b902ca148c06284670532189435254238362236aa10c5c3283f12f426e52cb897a136a42dc41d08321b5a41bc49325950d3e163834f04ee20dc42d541d8082113aa0dc7510c9626e2a0cc4d300c6189c2315417897e1372a0ac5e5147929862538a60a6a311ac9a8936ea827083410581d106021bbaa08c4b9051602baa07c3f105a55036256886aa7d7121401e84c91a1a4faaa05c5650266042aa04c13f0b8e158c1095407917a1992a02c03508da10fa996c9f124ee4cb2a01c039087d49d62b1887d219e171c916816d009649d2a00c4a90bae13a28a2c46f009a45129ffc4b5093e19bc2d453fd8992175c9fdc47909d54fe6136809ea7ef183430988a30b414fd624482730cc94536096914ca7e343dc30193f0a7e702fc0e4805f00c226ea9f8c8751356198a9f7c5e309e14fb6253847308954fae2568986a7d304f48d3c589234e22a29f3c7710d194f9620993e3849a0bca9a0d34101414a7e25a929ea7c30c9c07753df86521c729eec4ad24354af601892bca45f019491753db8966112a963c14d258d4f6618e825ca7af224c3fe53d58662436a9e9c13511254f460228450a57b013426092bd00dd4f3e95584dc80a301444a153cd897a4efa9e5c88909b14f261ed8189062e10aa5e1c12f261d2efe03184d108c12ef65de8bbf08762f0a9e3c34108554f1654793c3951618f453b53c188ea11229dfc46d09b148de00c923692ef0d044bb842aa77b238417d53bb895e11429dcc4c1276548ae094922b0249468e01d91a2a76f00ac10753b586da2bca9d9c46b09b54ec626084d8a75f05c451d53ad84de028a9d5c4af08914ea65418a8508762a2a9d3cb25166210ec5a453a5899a02fa9d1c4b702a602ba9d0c6f50e394e7e1f4879a9dff3bfc76686031da53bfe30486051dfd4e7625b815701614e6e1118086a73345849ca539795f22c6c1b58b08a72b011c2285393870a0e2c1bc8cae98c7318c9c88b9106d62e529c8cc6306de0dd4632538f84ea4e3a9bbc27d25cd31b602692b500e1318e5c98c63070231b2826c26922764132739d39126ee39ca9c8d391227639529c8d02b1cd54e36638938d1cbe4e3e1379014a71b31c413882751c8531c69c68c7d18d60dac638538da71a31b41bb8c64a71b0dc41c18c62a71709ac133900ca713036c0c7538781ba036401653858ed618729c1c98d09b14e0601c809ea6ff130405c537d8d5a118a9bdc15526f31dcc2d2537784da40aa9bac88309b54dce44184dc9127432c86784c511254dc63ff888509b54dbe301846b08814db635e92e6a43f00e490f536b81c600b2977c62708cd420638b8308a03709d4139901aa05740ac840826f204540ae1348265205539ce9b28e7304c6393a47ec0e1005902d602680b491731ca49778755117223f29b4c4c101753ab69048eaca6cf130426d5351931a136a9a7d351269d4d96136826704d6391a9b1c49f09261af434553618fe223da9afc63717d9334e31b8cd2a6bb062c477535b8072242421f535980664d5e0268070a6ab04d4050535388e2013497452eb88da4baa9a8d35118ae18fc6a053518c8218ec627534f9872341431e8d0ea69b115c2af534b89961b0c27453498c9612fc40a518f809a463c3fe534789be199423485fb089d4d160b285230b7d4d0e01e8084a68343cc2c3533f80ba118299ec563097a213a99dc42501fe072a99cc53108c116ae40087ff10e2221421f84d90a0e17042d2c5a5092616aa99bc3e505714cd625680aaa66704bc13680a0a6271ffc867931301394cc625684eca65f00e495f532d810a021c10f80faa65700f49315329899a13aa993c78b0b794c960ab827f015d233e40388cea6470d1412d49b99372028a990c41905dd4c7e0a49134a63b010423b926e93c3134c4f0531b8bce10740e5531982f202fa98bc17922a54c564aa84dca31b46340925313800202da988c98d087d4c3e01c809ca4c712e4931530d89a627c2985c47d011214fc230469585ea0822346c68d092a1a52984c6ad260f08ac3165305843e095a981c02d044a0c7a980c7310e66129297fc019004a084297ec2b525f705fc06152f9895e129294cc0370c0a4a6297bc4a90bbe13ba97ac72d06a54bce37d85830ea94bc603184d122194bbe394878c9a1b01742308539010923a637a80ef11d21c72683c7a507961002681c4a722b130ee1d9899e87ff1bd43d483ff0e3930de388899e986b340c61d8c370c5e30d2681cd070c7a18dc6814d079a1a18cc68352ed897a135c0d185b887930f24433c7af065e1c744338400a5d743dc7d888710912221c26d52e98982136c95580b8a5cf194c34849ff8ac627fa972c8a30ec61682971c03704e6027a970c00101394b7e36084d30d6d4b762448664a5b712fc26d52d98c0a20ba96bc5c309ad4b5613d80b0a5a7) (q (ReplayFast.packedGroup 6 0x2214a0fc5cb283d560625f9470931b263426f557f8926127c349557da65e55ee3ff9579910a5082abbd315013955d629386eeaae70bf410555718922126c349556f89320492182c715060955b61dc814706cd55ae37186e90c4155a6031956511b54b7e1b383b6a36b26bc8da40e58562134c32992df149e1ae417682ef018603941f4833f2185559e28985a8aacb119cab1c0e7063d55861dc81110781557e3b89164aabb1824a9851058986441247ec057012e237403f88fcaab7107c17955598f162d9aaabc4412a4f263496b541b8912549a0cac7a503294e4e13a941a87ff0cbc1ff48d5807a2352683c3d51a0d23c626088f090ab04dc42a44018f5e10021a7c36d069d4e469c99390a617017498548e9866a23a21e4c6f30791343623e8d0ca53309cc94c52d1897e4b424b2c12d12c94d5613a9354a09b0da4826501b84da406a89dc26d2275023613a808ca5bf0ac496f550b8972542aa71c4a729c54f1e1ed93c6a85f00fca1752ef899e4bba9bdc5e126f54c9625b9324aaab12b405752f587a24bd297ec4d325f93e4e7c98440a89312dca2454b5874e52d29edc04527b54f4625993d0a1030cec8404c3b8e2230eaaa9c49b0d2155462fd9530aa9f2dac59087af16d95536235954baa7e136a515c4b51455552620c82f2aa8f0c1c10555458ade450aaa1c05d2a8311ec86c553f931a1102a84c4c92a1154f69eb930eaa7709842fd8692aa7315bc0a485a6aa6f0fec167553587b20afaa99c77b2a1d54c62358441131a4b6aa97c46b25b554b62b185baaa571a6c2de552990fa16f2a93c5630b861a6ca109525834616f2a91c5c5264d54862f29490aa3f10540e5484b90961ad2a58c03f296154760bd840d038d28162648a04aa3717bc85a55198bb6545e07f89cea807173c26e514da806453498741e188660782a8ac4b310d526a602289a89a07120468155138ada496aa88c4a90bae4ca2a87c56f029e16a2a86c14706ae05ec091550b851602b29fec4a927f9542625586cd09d9436601f90d8aa0f1b1ca655505a2a64cdca21550385424402a80c0fb011153fea3889552909097e02b825ea9fb21bc46454fba86e0c7aa7cc05d229153de2648460a9eb0a3c88d54f3824a126405f54f18c122afa874c4ab21d153be2c784a4a5af12f496b54d3897a534aa76c04d245953ae2b18588a9d3175c277543f91a623bc3aa528784da232a87cc46f04824a1c87b4225895a02b4266847900c650fc87c88db09da118c11283e505b21ab415c54e7829a15bc2568095099a4cd4924c01d24910a261448692a9cb11c459454e38992538623984eca9bf11fc85c54dd801e079a944c2992511536e296845ea9b31b1c86a54d78bf611224fdc56f029227eaa6ad19f0d154f2e2c384bd21e24f2a963c4c524e9470e25891c2a1bb010486e52a7847a11c4019944a8beb12bc2fa52a389824a9c9514363896e4b1a08fc11f06c5534e2e584d8a9a3011428c93daa89f05b426285c70ac6513aa67c4c12545533626280b6a50f4a1c43b54cb8bca13c2929c56324a553263638481094e4352a63c057149d4f1e0d993c6a98b0e7c8ed490187a21cb41a889010f19530e25c80b0a2d7019c8b554c18c4212c430e4447888e186c25a85209a0f1e6c4c583dd0779065639481951a0d3e3e0b88f8ea97f1cac3aa47018e020be2711c099012a29365268e22a97b1c5c4cf54bb80d2096a4bdc8e30e391276251849d012e25ec15d54b98bca13baa5bc3df056d100619786f306e21cac2008195832a1d4aa5ac33729671c4418253df8dee4f7aa58c24f041952be3958352a95b0f9c3cd54ab87be0d9aa54c3df0d71529e260918fa31e43ea351c4c70d45529610a8310a9474aac90848678de6219aa50c7610fb550b61f3916490ab1594a1688550141527e2d4949d8bf6141c2214a598ee6169a4a3c94714b1491e018804d248e01c29bbc6c126ed526e19c871503fe0c22a4cc5fb243d525e1ed842aa92b0cf41835493867a1c2c1824a458946125c13e869094471e6435a496592ca29142c18a22986f1b2c3b8869092e3026404a8159037625c40b04a2b8ef61a424b8c4a1092e0cec0aa8307186e1c5c2d0496592ca15fc2c08a2a92cb25942be8970a2bb249c0164a25868206e451249cd82f205148ae80ab00462732a48c47909e120f6167883d0145523e3838940a91b18ec5a7544fa89e16eaa45c813116552261d4842ca52302ec94882cea90f0fcc3a687b6a90b04f40505483807e0bf41288208a893055ca365213806e484a3b5c4c1009a0904a24475f8ed61d7aa40c7790ddd01460278050a8ff14a4a3ec62b063d51ee131940ea8f345dc1509476a6eb433c9ba53af898a4ebaa3bd291059951d62b485c90b7551b6021946ca8e711c426d54718ba21372a37c043050a02b2a36c285016151ae3f184dea8d31924350475f8ebe1bbaa33c4d100c6236c23081650a4616eaa32c5e509d5518e19d8302a84b018c4459425119a123434f46a38d4602e2a30c05d010d517e2918466944328842c453d5920a085c02680b7006201bc06983d327a94aa615892f082d74aa426b405380a605ac05b52b5a56a01baa2ec2ad256d516e026803109b6221444188870ffe433c3fc90fb016e01bc096816501da0712a2cc34922d128d600c8a348d47204446686a2a8af) (ReplayFast.packedGroup 6 0x5a2e1c18acaab4b1f9c7634579ad163b9432595a50af24d22b45d2db1e115a261398db6ad0f478c09556858bd213c2988d31109b55a0e50188ed0fb95a0613c82f2a72705049c9567fa5a60712b3ec2731d8d59ee263906c816b059414c80b4acf305940e246698c1619a28a6c7ff10de4532b3ac5a112db146c4b645dd895217749a55667825e05a4aed41db807216842d38507025a076ab2bc56f029e169aaeec95521f5575e097929cab9712fc47e54eb8b8e53aa93dc0572c8e4832081d66702064122937c5e70fb948f6b2b8fa891ab0524ae5410391aa00e4b33810320d64fe4400887121ee371a1ccc3d70732280a081d667020611f4a7984390862134446a926f1ef609b4b204103acce040c7f2471b9dd223ca081c8d52cce040c835803927f220144d5826d0c06495c836410391aa599c38d8f7b00724fe44018829100a26ac13684d108fa015c23085390a7e040c07684630c5614a418f95dd11e605941f483db2cf2180c7bf87db0e8619aa38dc8d52cea599c38d8603087210c4136809b21eb0a4456c471b80724fe440088710ffa21f440287e9135609b423e84d100ae118c31284610a4600fc91e80890462180c87a84430c8612247d485070e3649ecaeb56798b9a0fec0d456778c7a2f9ab3ad06b2ccf11acb3350fda1fa4fe2b39c4bf1f25599e46a966711aa4a1c7ab567182aa1692b37c337063d59b629e8466acd720044389600acd322149d956679eca599625e9662ab1711f4ac5566380724d42b30c5d509bd597e1329014a867010ca19565d80c613442319659a5e208ac99b54f3807e097a4e6d4f31399595e261959e91ab23547a956358986567cb1a48d588d623527c9c64b0d4127064e0866a91ab3e4c46a563f8a92072aa79c019003a05e40a294f29f27592c7ab48d591aa38447c98dc111aa58fc708561988622d5a7c9d6572cb258fc7c9963f086627344ee9618acb3372cb1fc03d2c7d50ce1429432acaf595cb2c8d88acaf595c6e54f93808637347c98db6ac33372496b88831b9a58646ce565b84d61d443355659a3ae05f402b92fd01fe00f40418f5d2bf23d5496b888510de43bc79d56579eba595c8eb817d25fa015c07f803d010657e47a35657ac0221c4838888725ad59562b4884f1191594e2e784deaca31d4409c8588ac9f1e6435d564d9cbe592e25e9632ac9352f418387110b49591e01f80fd2b1d591645e866aac870f6421456418c062b62b1fc47d04bd58f61ec82b891ab23547a9563b8e861692413c5c7281204fc41356398faa10b2996c829107d49fe1ee879a91ab4cb446a927eac6f58cc6e049ad910a26b2b1ac86d21ed58ce01a9350ac631294b17c73d06c958b63158466ac5712f49a8527fa4fe4b2ab0ec26b1fc149fe6c4927f2c3a3fa23fbc7f710de468ab14c26b281d58767ab961d1b11589e3a68cecac33024cb0c562587f61e2c3db487b89ea21ec4d35623910a21bcb0056218c96199a8b3c13f22cd587e0158210ab43024cad0561da9a649fe93f8884ac3721a4325906cac3315949a44f938c963e4a935c31b24d5585e43a9615935619aab09d38321dd58463018b56ac1f03240164f938076182c1338f92ac1b153c2a485a0ac17192c82756098bb22d32b03c6030cd5581626d960393a20b32b00c03b239557fe31e8b62abfb2d8c5afc63716bd57ee18c8188abf30944124831eabef036c18f55f582d2579a938c03d24e157ce01d95f18c12568a470c8e127bd57be3258f92abdb08e4322532d89a2384423e932cabd70f7c15c523d89a2015c23e84630c561184294803f247a022412890c31dd257928b6c16522d957a60158208abcf04c450b55e5856a23caaf1c46f1b8d577e2b295deabc30a6497855df8266161aaeec2b5056603eaaedc3fb0b9a069a9bcc14f0bb24de2aecc0c9025548f608180fb1dd248f2aebc1690ad216eaaeac78b19dd574e0a695cb8ade049aacfc0932b3d4cde46d933725e1235626888d4a65b015c01e932c91ab11a4031846108c611ac72d88d52b9557460a58188ab9f0fec1695407a80e507aaa2c4b72a8949be031846308c249bc46a803f0521168eae685a30ef2228aae5c46f2b9557362d385a50a36228aae5c46b1b8d572609d81a6ab8f0fd40d35163a29e458c78f5243840e490a8f7c01d23dd47ce02591f31469452e09d914aab8b43cc05155c388320f02ae0c493093e1a4288cc061223156fe03188db02fa4462adec179024d3f36ade813502823f32adecfbb026e4262addc4b50d1a4ffc34955b982763daaadbcf3302823cb2adac1351b05076e05181db087d56c607f95b0ab5b56b480b55b3855a05fc05e55b180fe022aad7c5c920e956b6137905a81cb1b0407255ab85021dec3465295807223f694a84da80ff4bc415688db09a2015c12988fd00fe118c23080e7218523f612992f1055a0aa446d84d1298e015c937956308ce187c47e55a9850228aa8fec4b523f946a609e91a8ab4f12d4345849f0b41554e2489552ab4b12fc26b55a3aa7e534aad0c4bd2b3f15a440a559d849a55caacdc0bf03024462accca030251565e2e484d8ab2b059446d55938d721e242de5591829205e489a8023017d563e1288082ab1b1dec255814f0ade175c2d3558b807e49baac4c715133d478e2b991e2ab0f17ecac2c44110e2221c96555838ffe))) (q (ReplayFast.packedGroup 6 0x4aa424780b5007221a463b89c3099a324c061817f0bd1324e4348c77138602d4156848f007217a6301844110ee201c051812d20f610942f496850d9e072c2a991be9387270c63bc8691afd25e62ba84a490d3123c130897910d2270c63b907a93875994836486984ea098424780b505520ab4434907b20b6599483684cd138531de21286cf05dd270e4e191b492f302d424789790c9609d401c808f0866236c0bc8603088221b4261959f24a63ebc7d296931f55270e36793e492f3192c01c843311b605e4301844110da54c491e448f816a31dc23495b118ee02d4247846f12f1123e05a89c3099a31dc2348a0b08de123c6e44c7798ee270c05a8c93090a4932649c9c3016a31dca218299262e531c32e8039087210cc2188ce71afe180c220887510ee26ac40380a3025a324c3354ce7811e09cc4348f970c96339a63bc0b5255202d44e184cd007231dc7c595e30c06110443a89ab0cd61d2ca7e874b05520ab482d91b5083209e417e9506abc73e2c6bf54fd89e6030c030905b29fa26baa83c7430e920f040aa9072a9fb09342bc4f8b84ea098463b80b513861334978806305523e2c82d95bf2b3a441c949c47908c53e2e05a92f1053200e43258603088221d4466910499cf130cb2a910498ef31dc6bf8f5899271d2c3cf905b0832339c16c8c9298ef09cc05a92f110d236dc14c864b220a53f487b49c3938611a43cf80b50cba1344978806308c60ac488486d12c21270e4e1966520da31dc6bfc0392d2931deb3280b504c209cc63b80c12526404263bd66504ea415420c827304c21e7c05a865d0da20bbc17982a9055a404412684d12369270e95480b492f34bc41588dcc918709e4ace48bf919a222c96d486984e6405a2bcc419138502d605a84692c36541c43485791f16578c4614869ac36578c05a84690072179427886c712f221a463b96070e92180c237866b117e23144d58871100e110c051857b1b2e023c219864b109a131c6bf560798ee02d4234897910d211bc6e44c77a7fa586a4bcd5e32c0e02d423495e32c361794278865d087210c401c897901fe45fc17182e7039604b405188051356180c63b8c890f6219aa4bcc0b508d2578cb0d85e509e21b1c4bc846f118637b24bcc0390952282c24c96ab025a028c4028801135621c4301844312f219aab03c7492c0d4a5e94b866a99d334ac6a287b319d15aae24c95a50e86581e94b96069aff35fc2478d7aad53131440a448f8986123ab10c7492c4137ae2378deaad4b09e4175561b9ea611ac05a5615ac2a2012af1c0b508d2578ca8395e3016a11bc23485792c3621a46e68d731b9e131c9fe848f1b91586eaf180b508de09cc2bc90171b6e4064b3e84c7140a123c80955e3816a11ac13984692022586caf156a380ba1192247c7490c96023c21985c50ac6494c24788bb0876445a3bcc7670ef2228c37785130a4e44e4282968980461182905d68904e611b480840b5816a232a6a1c24f146a482a05ac2751e9e5a946a18e972d4600e4301844110ee1fec43690cf0832098405a96a7aa863622b51c0390c061104438888726ce3d4aad2c5df0952169a88bc64b0cc5350e2bc95a52d46232a673c66b19ce1d0c3d787a5222e350c17a898b0775324e3a18c772b861ebc17a8c92ad475a8c20c808cad4b04b491056a3ad1e180c139865d087210c4b5190110d8e2d5ab51d21f025a197421c8431164e3d2cb518b1716ae139c5a481cb0f621ecc5ad945916b15a8e32e86d116ad02d60269223139603b411881c1016a0ba295ac04d25695a862b18584ad3f09cc13a8ecaad3b176cb38569989824d9c95580baad2305047c256838932124c27656178e962d92accc01d2b3143be305961721dd29964ec8a6524455a0614c82e8acf71064b40561b80ba43622bcc57908d25a142358f5290d3093c8bf45798af259ec24296848af321a436296830af25a44b0d568390d21b14b3d85792c36098413a968f20aa03fc127842505d2444c01294830bce45cc1f2907eac3700e4b0d9517898223f22bcc8692d0609d476f967b0c061b1401c808f08664dbc43a886d10e226ac4438edb0af21784a8b5683ad0621a2b4ac6032bdd5a0e36280390c0657bc7724869ad0621a4465969184e65a3c8084869ad0659f4b418e9f0072197421c8eff088221dc40380a3025a21c4443887513561094434866b09121d0c26b85c10b02072cb488ee0ad075a0cb478f52ad073b7c212967b049e50a413c82610072180caf7844110ea21dc43889ab100e221c05188690cd6122426b8edb1dca17041be8389212e5a0c66248c38c96230ab3dd6952cca5a643678dc708de1b3c6e380390c06110443b87fb10da433c026806f244203b4096804d0d8a1b3c21285e7038a0594b3d80b6ad335994b4c846908de5a146e3529780724a5ab4dc4cf0fc21f74391879128ff48bc230947f08c55a66b4a8603084a5a6c2f4969d04c25a646c45697ad2e072ab4ec039088221dc40389d91b115a6eb3296950c0600e422088770ff621b48678425119609846e38039009a01c411882eb0532131405c56998c0600e422088770ff621b4867804d00de488403880ed025a08c40e280b505d55a46b4885a4ad2f036c0e35695acca3b7c23c9684ad275a142f4937b0a92273ab42c6cf2d095a462a587e0ad1f00e4b46c4c126a1) (q (ReplayFast.packedGroup 6 0x220ca3856f79106505a9ebd3d701415bd60c68122ade715bc04c94c2acab595444156d5808a17d2b59c09f29d72004438846b2c01530e25a9216a75704bcac190fa91ff1e3447f889b0a494e164aa94d2a53b0c341a852018516530a8b6c4b524021dd434650c9a192495a447c2711c491db6b3684628017002c00893488be704bc7db4511827e5b5225dc5f30a2212ec03f84751aae172ca0f876d0ac6364c2fa802f111d1db603184d108c618943b68523097e222c44188cd10fa59cc8b685ba8be7144425d806309a212fc32e809708ea1db423185230c4a4a742e5941f284a1e2c44588831c42233443e9673053223cc0b285bb2a5a158470d92f9095e146479885d90be64eac9c285a0a53b01fc01894eb111f134423a876d0a52018c231865d0d2e12bc28c8f31111e4eac0769107221217bc30e831911e61c1c38681890abe15bc2e085a9282e04b494e54eb8b96505c44287ff25823d52447c06309a211d423186250eda14a432e8697095e146479893ab220e44242f7861d062a0c6447987070e1a04140c4855f0ade17042d4812d111d234e2fd8662911f505c445888d105623340d2916d2ce5144625d8e19011e01fc6c884390c96130cb798f792d664b042b187fd100620548788437086a46a4a7586fb0e8e234c4478510ade7192c94c8f432de3011c2fa56ef8be618b2b76c3e911e512ee03f96ed2dde363c03f8d5708d612eab77cf512dda12fcb1956ed80fe371c72d905f00df11bc03756b18a4e5ac2b75cee9063e0ab406256e9881e46fab73c0312b955b9639a8780adc712642d448ab91562222b70d33d110a4b5ab6fc27f2235108621087e0ad630334b58564986765922b6ec6cb2db9595e36596218bb21dbc25a95a7258a1a2a968c4b52cad22f696888bd2c41544e2b59512adbb1dbc34656db96ce4e7c55356d98e92445a924c4b7012e49b42b7814d24915b5e13f814b2aa95b563a8858cada71c44185425f8082120c12f56d1826a4eb601b93acabaf575ca0f56cf8baa1372b66d00f04e63962644c5cb2629319e5f38b8b03be2eaa60ccc671832077c64456cb84e6403ab64d05304de403ab63c0371e815b1645e9256aabb00ecaae53b1827a4ec2434c17910d145ce07f85e722e525463738950ad87176c69a56c18b2e1a4ab5fc4250bc2072a4f9c9f3026a050478f56bd8f162d4ab5dc12f1e415ae63bd84b52d7156ee01c87ff10de0274220843f025a56eab5cd50f0a82595a03fc47d00fd5ade2ec876f0fb956e609e95b8ad6b036c0c4507b825604940a3836080ff01fc045907b25e1595e3bd9656a9030e7c09447678ece5202b59c13d1ef156c6ad89054ab6b0e0c5d0538fa62a027a046c08d271d566eacd8ec102763bda685cd0f1a1618dc61c4d8dab6a36329c7d38f20b15ac62898504a8170934123831e91d7059c475940aad5f182481d550988f65422874c5d721d153de02e847b29ed56ee2fd85072b755ab62f290e8ad5704f479456959e9e09bc79d56939b8609bc6db568d85d6581e18a9606a93312d434695c12932169ab2ad0cf2459590625d8f5699271324649561b8502482ab03c3130581578e198804d120a02dc10b90daab8b170c2e48deea26744cc09255b18b924172acec2810d1a1ddc900559b827a050475e556980720504ae295078e9a27faa7ec28127cd53a653286b6a98f127c2d450db81a60f4c86d5499825a52629d8c12f1f954c9e80381371f294b3e41b92ce931b263422053178ef612d4349524da19e241291ec1371f2d4886263856902e24c9a905c77b2b7547a618f8a6505e244ae1ee86b8a0f70aa415680fa98ef04ec74d4a65855629923f3c48509d912ee25d8c770fce11f49264c77897631dcaa1865d087210c425d8c770c0611ec5934d7f8d9e4fba63bc0391ea65a3474b4a65855e0c7a3fdd4cf12aa4cba25dc06f1b1106862648c76833f04a406686ee80df299487b88770ff612ec266806f1afe4884465812d027604bc130819f018613cc00c80250096018402f89cb04620ba410483db2cdd067e1588f5904c243dc43a89ab0c06445c3a18f4f055a0aa415884cd033e2d5c9f291092ad1067e16f83c11e2a0bf4031959a80df299425d90f710ee1fec301865d007210e42188d7f24422d5c59384e71692067c0d0806f162e012c16f84f29f1709cc7e844bba1ee21dc3fd880710da433c01c92211afe4b0474b9223032628ec26384bb1eb21b1c63b8f549aff02d47944ce7827a3d12649c47909d131de25494e894cb59947a949c380c6091c315912a8333027c3ff88850ffa433c2608a65147606649d847e78fce3cea2f4c4c1110a220c44387ff219e1fe487d8a3b0326488a2cfc0db0209123e3c48a430f521eac5a740b5816a4bc42f48469016a56c405a82ad05620aa42f48469091e026c4e1859f099a282c2f284f105b20ab415882a911b6018c231817902fa442418f91e92b3a05822cfc4690cba11ac26888db00c61db4231817d0c5a0c7c95b86e50dd2107c126879d1bd6179c39191e9269a1f6c1a583b30b3e1e124e1c5e908d2123c32e8439086231dcb4286031386179427882d915b131de05a82ad05620aa42f4848f18ee10942f388db02fa0c7c39191bf1926197421c843105b25902649d20b0bd131de6e7846d20dd270e139901890d3051c0e045e9816a) (ReplayFast.packedGroup 6 0x26ac43686630afa10f2be5c1f70eb5087610e802caf931cdc3ca57c78d92324abe2c35b0e8143ae04b84d321d507a63b785a483cb4324050406d806601b2003c1e9000e0792be1d7c1204209046de57c1847208f46ea4eb582da3ad2431c6e310c544be37686e90ae925e621c8fd68bef075437686e90bee25e27ffd12f05e134f669e8c4f0c5e314a69ec63d0c6e34f27ebcfd71fb618247ff4f8f9f1e3af2bdfc4c909493f5e30186051fad5ef6563864116595eee18c831304a95ee60b88c6ca1f3013401a90f893c717444f157b7825a26a2bdac4b121b95ece29197b1898a04f493a5769825e5da2b7bc00126a14d269a496f6aed3224c3fe8bc2ad8b523c2af566b8bf65516b629416a75b59ac9d654b389565512659c08b010e016c07d4c6b89925192632c2b521791fde3fb935687130e246328391071632da632c38918fa0e3c6324389870a0e241c08c6a995f1cac3a98c87a6ba0d4a3adc33929651d5e3ab86db0eb52eee19c831e975b0f6c0db818c880b1ee41ea4403880a0c342014ba5974a0dcc1c6838b17752e965d68ba5072232ca5d6c37b06f22eb2642c38d06f632ba5fec7a918ad2fee5fd8c8517fa16dc6484bfb990e2fec2d78bfe990f16c42d98c86ae7b0db41c3837f196544b6b9e912d2ed233babd7c05d08ee01048cc80870a66546cb515655acaa534abd6d22d2556507ab96c4b12e595eae020847700ba0222bcac241047236e2bb5c13d1ed5479e2f391e6a09b4134bca573d8f125daa671c7a919c55cd61329734aa3b4c94a8e554589965cf29f2c0992a89100613c93e4878b0f1420048e5898e23920e8c60f03a14e461a19390ae8712b4a6c42fb8e060beab63c4b92e855ac62b896b0a9fb00e4b63539b8d9653f240fc22d2735024e049881ea84b130ca1242dd85ba510abd4c73709495e9e23f8f30af4b11bcb2057a3995252b469a534b8bc64d2a4e5c7f9009a090423789caa5c328249874ca58576329293ad275289e1ff497057a188e24b0abcfc17911b55e76260804d255a4efabcdc4c50122433c40a801124595e66269979781824bf48da51e78846479a9a3c87d28cd4d069a088050ffe141c4d58885268d5e5689d9058af271094937541d942650742489180ae932214ba48882af231304b11c46b2c464ecabc7c03b08d618244c6572f853209841664071806608dc03848a5888222942c441d183a2189cb975359846e4d62911c4db0fc6488abc6c47126cd5e2e2609632af1311d48f641dd806a1fe443881dd26ad066601881988c3b1bb430e41e784ce079a4cec4cb13395e1e42582b6af0b1ad44258a56af0714b45df578187f64172bbfc2a1138d5df624d868aaef71b3c23493eea8cb129ca325273898e49caa68c47f29a131762378c5cae9f1ab488452f98952175c2b785190b4211fc224870d1e620264a0092f90cee5d3a8eac04123a95de63a4875120b9461e00e9186acbf09b4b2f577788762b4abbacfb302e23baabb9c239287940ae00e8023010d406e80d902aaee3009400f8086a0770994136903aaedf5cac15c576d87b20f940e4576ba25a5dacbb4c7a92ed15dae3d08cecaed31ebc6a957638f463382671c7a10f4e338abb0c2db067e590a1ffc3cb07fd0b7607f84850bca022c2789763068e157c2ae84f90992282c27584a705ba015c23185210dca4c2216ec5e5090a03fc04584f105ba087cbb082b6aecf09cc136901caecb180c3048e4eaec703fc242808b0bca13c416e821f2ec24c14a7982b6aec30f641f29414aebf266488a5477a8ee02e2982c2dd26095d7625c970aa8cb11fca32575b8b9a1e2c551939f16a546a62fd93168d631ac411596ee915346a409e92591152000440392beaeb317ec9e85757a7a226a434285a8aeab1464b1086130c1a228c94f57538bde118aba8c04122b2112c389974f8be21872ba6c28b27395d2eab5868aae93208486788eaae8f0174231951b010d5d1600c8067220e1132ba1c28b26fb1dc49b650d5a6fa4352ba0ca1323064372b9fc47909d95cf635f84eeae7704dc87d563186ca1cfcb185739829651b2b9bc2f90286208c42353918fa21c9217dc32705f5318e631826904ca409a631d07d04de40725dac1351d212ebe5f98bef0f4e2f825d3cc6327222ebc5d2836d174d2ebe1bf8373175d2ea65da8ba8ae6b09bc82240dd81b6037405f57338f422c7ab98c48f16a52ed61b9838b17695cbe32a85f8a673151c99c519b81c2043c8cd572da4b6284ab95d10d07ca02fab94c03f041a0ce4afc907f2c1d5c9e25a876f26d956fe26895beae4b04dc04e5723826a09a405155998a02038c06752d580864b52a8ec14d0ade12dc2ed89db0b4e5474acc5721896e175c26684eea99b0134a6654b9892652e2b8fc03704e64a6424488fcae3b018c2688462ae37054490c490589822412b38c77b2ce15c663ff888525955c5e0a89410ae2b11b496d92ab22ed4ee604f87ff110a4ee2a75d4eb24255c4e25e88fcae23095c041570f80fe040ab86cb0515ee0ddc5a8570b828a486ab84c67b15855c1e02680b9101a1fe4876c47121d95c1631f9516ae070b34420888b28e5492e92589b491e3221444187ff219e23c22d5c039243e027c09685aaae0311c455b56ff95e62bfc1bb8b1eadfb0e0c1b88cb0adf700c423888fca62722149898882adf3))))) (q (q (q (ReplayFast.packedGroup 6 0x20ac0d58fe0ac5b00fc02e91a09f2b23cc7ca8ea299fb41847f3860308d6172c67e53998b8e170c7f84f959f2a508444192c71e513e567f2882720d5346e1168b9717a206e4a31899f0e2a00fc385842d0faa153c2ec8163269e30f60fb80ac979b15bc2d04b97845a2e5c5e68bdd837e58e25e6d66f07b61f4c3cb8baf951229d42d98a92973b3ff42e5909a92e325c45e64b9997c62f7c31e8b86972f5f7cb3783db024e1264091802306760c1c38a870b297a03342b99463273215bc00e89750fa61e5c116868b187a06fc2088baf015641741498b9d17322f7421d8b970a7a2dda61ec42d131e1f5a3e9d66f07b65f7c0968c3d0fa6048c0938539004612642a784608fa730f40df812d12ca3e5404a8d1b092a1f4c0588019003e45c23e9c7d328c5346e19d822d187a06fc21687d50f9e3e54b16969124f25b8c2ec8d1aadc712e4345562d987a06fc7ca962d2d2304b4a319649808602a2b16c22d2c5a1f4e19d9279045a30f40df842d0faa1f4c0fb854f269d58b632e828e9f4b1244b714f959f2a3e94a63c1311f9704d471b4fa59c4e04ec7c64f959cae3e940978fe09a373f2c82c813f02723e5268acd150afe160468d4d159a2a160c6954fcba0b2401c0988fca9f23414c830813f02723e4261ed4bd12ea2d1c61e53c78a7a16ba628c29318a6415a61ec12d2c923d525a3c12d2fc65f6a556d045028204e47144aa1987a160c62445af98a22d1c55685af15412d1e2d885b3168d4e561ec966ea4770adc91d82b8a2e30cec0169463007e041285bc1b3214b0f6c0c4422987b208a4b374965867625920c2c1b30309388e03384cf2c59352e5f887a117e535263d68bf097a30cec5e84d47825a59244f94d45827604d47c84c27839e08324f9c9f3184e3852685c7d105e92f6624a94c6976729e453f837b15212e665cc8bb306f62f62629cc53161a0de456f4c5387220df45664c5196a62cf42db8aa2986b5a8c23084cf0c3d297e61a8a5f20b130d63a6874b213d2f763c3905d214642945ee8e7e97a709d4831422d867608b45d8c70b060d2e5e5e98bb106f62e5a5fdcc511a1618d43208c52970745ac3164b5f97de4d7c5c5418587b60612116c33b189a08b2419c5050e821bba3cbc3dd2cdd08b641982e528c62e0c8f78a352fbe30d4116833b060e25d43718b5f0f2e18c486c8105037e10340dc8425233a048cb248a8b17f634fc8b88cd09a7f27cc7104cd18f4e1eb46a44bfb9886190467e4b5fa78e06cc20781cf2fb11e5e19d83070dc625d441982e528c62e0c51a97df16be30d4116847d020a153c20681b9084a4adc29e913715162fec315879697f734fc6688bfa9a7f41745ae87a116b520ce5af946317060bb4116820516ad0916199824510661c725afcc3517060b7c62a8b5f158531561ec822b2cdd31466858d4b0c72315a0c2d6f50309313638a8306986b08b44cf871516b12f460dc81049707518c0ff82e716ae08b6a31822d048e2e0c2068bba970708b4a31824f16ff0cec082494793460412116c22d06762e0c23e8104917b09d4829422d928e17ecbef840d036606e445e8493024e08b45bf8b8397a22e0a613c9f31c1604e470d422da8c60cec0f8820305ca34f4b37822d12ca00b25bfd463117a12440d9840d0bf60cec51a80bf184e2dfc3719546984f34f4176822b14ca0b025bfc53d117a138c16f9463084a10342fd8a35037206cc0df97df12ea59bc5bf9136917b06e4a318425036610340df85fb2fbe0cec45e82e505be28d418389750dc659bc89b8bd1170614f423c8b7f8c561e5c61a863d16fe417482a8a510b922e063d08c4a96ff309c5c08b8f06f62dfa613cbfb07220de46134c3596d22ddc5858b4f16d60df43d1905c97a318fc31d8ac497072cac31e8ab692e32e0c31e8bd08c6318c461a48bd837206cc20689470bf6518cbef833b1a7a59bc11581cf045a0bb410188bd093200b40938965860e1b9c06748bda8c617ec69e840d2cde08ac176827d04c206cc9a78469297a4e540dc919d084a06fc19d84ef0c560c1c4ba96490dc61e5c22b8965117a2dda4b2d05d20b2415430185c914be34ca45ec957117a59040a08f70917b22f474486031cf122f670f8e19117a38724abd6911c41251e2fd9463297a0cec00d8029012a125c250897112ae08341728d3d060e25d437185a91c4606fc206842512ca59bc3158797128e4174b488e8c92af25bc31e89568c633134318863f0c763152626cc4d0c6a18e46284c4d989a190469f4d41825e3e6a668c39106f233425dbcd471a8a1e8c6944b9d97d62edc1bd8b9c9a7b34f485b8d40afc7160c2c08b3097bb09d43a88ba097b711ac3fd4b7987ae0d825bbcb7716f22f6c2db8be496f316cc2d88bdc96ef2de45bb85af16f94e9603093a4afc3018415480bcafbf0cec1eb83070dc60d82beed7db151215f454257db95222ce42bf8b50afb30cec18381050e2a52c210ec22104394f5601a84c5248e027440087f90ffa433c9ea514980ba03fc8a454c1a982112a9a1c0ff00ba11f49a145e9806217a2bebc4c1110a51c2beac0012ca95f4e3a489feadef5bdcbd65275898a49d286ac06309924354978544f809a513abe8c81329d94bde26692f6a40b00e4902922caf9f1b2482c57cd8ade5efa903c035240e2762426c16d24e505ae426816b102a) (q (ReplayFast.packedGroup 6 0x1b649a74b618492309a4bdc079074a0e9c2d29081074614cc289854916c21264250856f019e01dc4bd4b6180f20e941d385a50a92144c29990810726169c2488b612d1204a25b0c49100f20e8c067885b12f728d4230485b892e01de01f8077241d1db603c83a3074a0e9cabf876d241612d42a285a68edb216c19d8079074e0e4c1d283a30eda25ec5b0957f2ae21a34094812700460f6c0c6807f085e443435e82b890b701e43b6897b16c2429403c876d0f2e2f7cb37840b080e4f1c42d4bdf80f20e9c1d1868d0faa1db44bd8b610bd61afc25586932dde515259dcbd10611216e03c83a707461a34685897b07260e943b6957f024e504442d8b3b007e2f4403b81ed005a2f56acc80cf09fa15525e8c03f146a021a59dc33b2102095c59d49878956261a5b0c409219925ee3b6807916fe1024b3747d39536254a3b6c07907460cec3e984190eda073ca5881048edb0cec03c83a7074655c43e9868d22320e4c1d294111a16106420d876d06324204905897b003a0064b7a8185020a01f4230853916772e3459d8faa92f701e419d87d3083225ec0824b31897a588a3e9c76d00f20e9c1d1868d074a0e4c19d8d0b0fa62cc45b04bb19abe08f47224b61a41650443468319045a55fc08281b3083a049c59d8b61171b2d1cbee4b619b423f3c7da8241158e2b143d68abc9677254c54d8b0327852cc603c83a707461db4ab89081146a15248c047d38eda01e41d187d32102073c01f820c96073e1409b8e2095372a6c581810915121eb45484b03961a1eb45824a9b95461eb45554953951e2c2c0848aa88fa701e41d183a506320cec83f83a70d1a342c116876d2ae219741c9836901fe10bc4b0879f12a6443462a8a9b184e1f4c18486e70de2033c0838b31168e2c0c3ab8b6116d218dc5634b0391ea23bc471818b16064bd45b58ac913462cea581cb0b1566268c5814b31952229fc54983d1195d2a6e03e863092a70cec03c83a707461a341d2876d063208b468580ff241650441c9897b003a5bd49e28b4712a525ee19d83190eda41fc8d0485b892e128c34947d38632025c981910c8f8712c4228476d80f20e9c1d1868d05ce1db403d81fd04b11db603c83a707461a3418c833b05ce08b43b690810e2e0924082854923da1f0c25a896309fa14823b6c079074e0e8cab8822104461db404084628f8755c43e1868c8edb01e41d383a32ae20884111966d00f20e9c1d1868d06322dfc20e82f503660b9cab883a5067608b41c985550eda1f0e34984eb0ca6216a3b6c49312c6049cacc430d88da4a52116c1bf0faa10ba053cbeb17aa15f45ef4079867652f4bef822d00f20c6421381bf036606e4053897528c6526c0fb81fd01520c34bee97df045a0cec03c8319084e06fc0d981b9014e25d4a4d946303ee07f4054830d297a16943b689650fa625644b186930f85258e24b821c92b3128c10e47d392b208723e1d04d171a39a41358e1c8edb5f7c116833b00f20c6421381b30372029c1118221024e12643b6430da97a16946a38b47024e55fc62840a792ea0cec5d880a7067608b403c8319084e06fcbef8b052fbe08b419d80790632109c0d98a9b0b660cec1168079063210a4bef8b0f0f862c22053c7d3067608b403c8319084e029c214879f0366258c2c186fb06fa1cac41388f511de238c0c5895f061a08b419d80790632109c0d98aa892bf0f3c4af430d93464e84186835302122a524b1cac706760c1c38a8b5b0c7a2da23e9d4bd16720cec11680790632109c0df94bd1662029c19d822d00f20c64214879f084e06ccbef94bd0b021f4c6048ccd079e04241be872b06a6217c47b83070de2209a3e9c0a70b020cec1168079063210a43cf842703665f7ca5e86f30fa60ccc31e8963104e25be4bd88f492c752f419d8c4d1991209e1be94be8fa72fdc61183cf02120df43958c87297d029e19d8bb12b120cec11680790632109c0dc93c480f30cec5d887d3014e259403c8827045a2f4419d8257224e01ec03b808103fe07b44b18be90c7625bc0164be9925600b24b1c96300592f460538079104e1f4cac493c4972f2a1437a8a8e817b015c05e4b8da08a375c82c4b8995222a4c3d08a8e96bb0b1453b48278372056203cc0a712ca025403c84b7104e06e45e89463007e01748b881f10159209e03c84b7104d268e19993a080f31f4cb3783db0f2e08b403c842d037206fc5d749718f5a1e8c5fa463f92e2268c31f8b8c93472fa43208b8880f30cec05389bb02ba2594a318105008601e4054804303ee518203cc043012a01e401681f10151209ea3181ab808602aa053d66f07b61e5c11697df297a029c24a849f024e04ac0dc8c3b17a2007421694632482058c61e902b0a9e4f1a053c7d32cde0f6c1e193950f2e08b4bef94bd172e124c093812b037230ec4cf8bd1085a1bc4385871528c61e7c05381630aee176494f84a90fae0a4c8f780810daa1a5c1498d1b19fa41340d586611cbd06ae5838b5d06f622e2053c1b9003a03b40a684ad0972029c8f7808103560fb482c84911f2a41c20d5c4ad134612441f681ab1a1a346c3a8882704d633f65688add0c762b62413ccfd104d346e5ad8b690c762cb2413d08b104e3fc20d5c3ed095a06aa5cbd4bd172e06e461d8bd128c600fc68d8bcd02c630f4b1641aba0ae41542e19421111a) (ReplayFast.packedGroup 6 0x42dc60849a392de209c3ea80790f3e08b41d388df1346353a4d2c3330e3925be3ea80790a8a0e9c69087d50a8a01e41c98ccb104e1f542a2822d1a3e01e43cf836906661bcc4b794be904f26443ea8545104e30fa4c8d49b00ed209e03c8393074e0da4413498fa5ea041c85b48278f8a1f543cf8c25104e041c08490b717f1209e62d92f50e5a217c47b92f318b102a63e287d500f21e7c0df854507460e941c983a706d217640548b9f190616040838c6f192e3264413935d25e9209e37d882681530cec03c83a300ee456c10383a501512566a60862090c33974286d04b04ca404a116c0770aa601e419d915b045a1434082476d87ba1f04217466190c2385a2c0d163152e386a286c20729361434659422d95aa01e203dc26d209501de03d854b00f6420403c83a3067601dc20c8407020a254cb37407780f61db403c83a3074a0e9c19d822d00ee04142a285490a6606cc20e86610b0220ce5a88aab0b622d122c0c581169252345924661951629e45488a8f151219843d68f8880ef01e41d283a300f6420438b883307260cec4a980ff0a922f444c8807709fa033c29091590926049c1ed8ee90319254e01f8b60845b20cc3b6822d12a630f4825495380f20e8c03d854919f908b603c83a5074601ec84096490459251e56e843b95b218f4557422d90663972053c7ad15ad02062378de880fb254c84f407b80f20e941d1833b08760414569883300f6386c03c83a507460e9c4d2833b08760414599807d00f20e941d3808107b6263c4a38661045a029a4a3c07d067610ec0828079074a0e8c569894700f60e9c4ac498f80f20e941c9898f00fe00740c2408180fa0cec21d810500f20e941d18ad3128e2ccc03d83a7154202041618b3f12b3256470b4b3f8cc21d2459f822d845a34642c18be6967f102c7104081867601e403e807b0876041404083a507462b4c7098407074a0e8c5698393131e237400e81230c7e2a5e70681331c1510ee03c83a5074e06fc5c6843a934f44f41338e42887701e420c8b3300f620cc21d8e5d2866269a21dc079036601ec03e883307460e941c9843b167e39e42278449003a124c5668a79152e04a40848e2e967f2b44bbb8ad8887745e421d4b3390661db403c8b33037e2cfa21dc0a9015e0074249812908752cfe1d283a7171a41c2599c07b0eda01e41d183a50676041470e8ad3807a02a24d3d04b04ce404a4a9c6052061209e41392f30e5231ca430cf71027a3cba37cd3b1264d18ee7c58fe880f70cec4a981bf020a01e41d383a5074621844d28953037e1be403e876d00f6269c5418a8b0c762a3a4d3c13d1e5609b479a49a595be29e42c18ad280f706fc03c807f080e20cc1d28393131e007403d96f522c618fa05ec3db07b202f24c7c40711ba32ca430c953037e1be44198079074a0e4c1d38369131e2a2c5ac8b33160e2d6c379872b0a72453c59f835510b221844d3498f80f20e9c1d1807d0df233f4419876d131e2dfc5b4498f80f20e8c03e86f919fa18ec03c83a7165a198460449538df201f403c83a319fa01e41d283a7171a01f44198c4112a6113c830495380f20e4c3b6883300fa3104838827304da308c37c83a5074e0cec00e8123134a263c7df841b12a62a6c85149a5934a251c20c90209847310437c807d10661db403c83a507260e9c1b4833b0366308c4a3909e984731346118a8a989b198468d4c2396922d645998b0718462d6a620c6f900fa01e41d28393074e0da49d393a912b230243308b5916662c1c611c7ad0de61cac41388f511de238c0c5929d27413026419876d20e12dfe33090708df301e419d86f9020a2b5620e82f4931f427c136908488772b4456c8acd14f22b4c54b843b02123efa37cc07d0101143620582f481030cec385830900f20e8c5e882f5081657e203ec55300fa11f403c841916fd01f62a7853d00fa1e5cb3783db0b5d01f603c83a7074a153c5c68c090a7a20cc3b683a307260da419d8319184601f421780a90f3e02045f58ad915aa2b7c5668ad3131e13d437c872b11ea50fc43085fd0a19020603e807907460cec6138081020930f61369070984701e41d283a30a9e14f40d9841d0b5e388c6834c098a9e20cc03c83a5074e2e34825407d867601f40824b8f8982488a5c2c103210d2a861d283a71719029e68a80a68aff15fc55085810afa2e122bfcc41189215fc5c74bf78f5a1e8c64e4beba0763a241338e4c95432a845c3498f95be2b3456e86f3297d256659c8b5b08762cb2419c07912b215141d383a51f4a20cc011898e96770f6c5d6807f085d25ee2b7856b019d20ce4ac85391065216e2a796a2906701e44ac81bf10660f744bd833b0f8a10bc5f588dd07460cec2a78b3a906701e44bd8959037e15141d383a51f4a1db419d88330e160c0442d4beb80f20c0419d876d12b206fc1d383a50a8a3e944bd870b10b7153c2ec85d710b6101c83f846097d35b34831485b885e1b6418c8257269d20ce03c83a7074a25642a2897b17b20e8c1c9833b1066216c1844bdfacbe44f242dc6e90dda00fca09885b00ee12842d4497b92b206fc5bf4833914620ca4acc76d00f20e941c983a706761694840897b020a144c2a585490366102446a80cf17be07b40fe90c32cde25644b185f92b992f7e20e8419074a0e9c5f495a517bd2fa624c8a0b17bf))) (q (ReplayFast.packedGroup 6 0x2c3632986c12b512bbe13989d895db129c68185ef2e812b6611e8fda95ab14cc2334ac1a70643da55dc0912d51143e1c7850e8b37166ca774aa986861c924f6c3dd14ad23de1f29192912b0f94afb48478dfa0e0c17b42fb85f627b49f048178766279a385c70b29291fc608888488eab1c2c19e830881d303a49b546fba70e016a078c0d509ea149440b80f084430884858450f8df60be442387f1112a23dc28786df0ea92a86be483d50d212a6e23892da952f12fca014a958a0e5d6253dc157282129d62fd818493fb4b1c3fe49b5895a2696264973e9103192c26388809347056c53a493f82f224fa4c8c6252ce5263e2b185c3234d25be86793ae92bf1d0c4fe49438a8e15043f04909abba51ca47ac12b02b51f9e25687e691df0b6497848e588ea5c72054cce9118a02a2471c2b9018523566178a510f4a1ebc3d88d38918b33445db485f88f25c7242dc4732e3920ce5748aed0f4e2bba332c64b0cca22ec46290cf100e4394000809e904f43244ec481f831e07023eac4ad28dd16d615084c728ed02ee236944a801712fc45d887f219e0a8447290e5017616d400547d3983630841bb8c308f2f1ebc82e475989825bea2d8c4a90b611aaeaf089b48c8314849a64635958a2b043178abe8b6312141e7c5d709d50d560a89178866712f42e484dd034616ea116cafb06d62c320c5c805030a26ac283963b0cd5035e2368b8e815333743d78d28814f173c2e98ffa80b7016c19d8077020901e65a78b510f422d4a03bc07700f20cec053943322b5029e03c81b3031602a411680770676456c06b85330a7a10741d28393074e0ccc3e983a707460e4c1d28419083a526c19980a7171a39745c6836906aa3ed40918127019a01ec2b99427211d0d5613683552f7a2da21aac3550f5a2af43208b2486ab2c2c59b872b06aa1bec9ae8758814f2b7c0538adc86672e3483a40d780ee526c03c841d0366062c054822d074a0e4c1d383690c6a2e3483a88330b622d3c55e8b0515462cf419987a115360f3c39580d716a60d4c3cb94a510b116c63d68b430b622aa231ac077293606cc054822d0a9218d43558a950c822aa2355c6ab0b625142355cabb0c822d0a0c5c05b015208b403b8079074a0e4c1d3833b0b4a42040fa8207020a15240d9840911aa2f54917910f031518d65918b250b622a7a02dc0ff00b5062e2d384972485016e23e80770316016c10381ff010d110e9cc8ff2842b411c1368e5880b70cec03c805b081641fa0c2c0391212110a02dc05b00f2062c4c880a900ee0e8c1d28393074e59240c283db07ba085401181230b02169429985ae842b081c8d04185867602f403c83a50746062cb24805b00ee081c4c880a90bf60e4c1d3842f030a5bd4011902b2a8211a42a484830b4a19845c68e1b0072110443888871d424d9c7bc41858b0216942a48cb280b70cec03c818b00ee081c4c880a9074a0e4c10a85330a9202f4043902b030a016c3cb8b7687a329ec5ae8a78848b2f846a48bee842f2f8c5c386411795085619d8079132208b41d2821500f2062c0eb899100d202a411683a3074a0e9c10b40bd80fe02f4217421794f629dc5488b97151e2a2453c82c5042e1eb4122418b80ee0cec8ad40a980ee526c2a2807907460e941d3863507a20d4419d863507a201e41d183a72b8206fc1d280a9020a2b4c0c583930b022cec09343d1867601e41d283a3037e02a431a810515a6062c355858116760f42396cc3f0b0631621e8c54f00ee1c5403c83a50726049c2b88573250a0f42355c33b037e18d403b81050e2a43fc355861a8deb3c540978f288d5701dc2a7822d0bde2fea34ec7a1159118d619d86350a7206fc42d81048c6b01dc0df833b22b614e408282070a9e207c88386ab267d0f461168bfa86a32f64515421582de209a0c5c22d00f20e9453b8a8f0c82153c541416f87b20b7c21740a982de02a43e287d50a8a08b403c8393074e0da41a8821511be062c1e885831aa62a5c66b43d19a46332c39692f512be041c85b8c0686a3353c2c18d1e842b05bc05487c50faa01e4205879f0a8a0e4c1d38369067608541a88c5507a2160c68e854f0c6a33e21e8c7d51a9a153c31a8d1086a30f442c18c591956354c66b90c306a235321e8cc3f194e348c66590c31a3a0d4634e8900842b01e41d385450f3e0ccc2a7871d0dea1bcc3208cfa82df1f143ea80790816106c3cf822d074a0e4c1d3836906762ee45f78bf117e61bcc395816f11be08545d189010d3a2fb486189a51715085603c83a50faa08b45f7807718aa4d7ca4d8b8a82df0f440c588f906a24bd43c68ba3020e1a5c85b82b916f6085410f816f17160ccc4a140a98faa01e41d2839301522ee405487d500f21e7c2a2822d074a0e9c1b488e310be23dc5f78bd717e21bd4a5f48e3815226443ea822d00f20e941d3836917e21cac1a88ba3104f31545af40a980f21e7c1b4882712de268c37d80a90e5652fc47a88ef11c6062c4af87c50faa08b403c83691542303c4c78d5095431e7c4d24351879a0d42054c96f13461bec41380a90faa01e4205879f037e08b403b839306762a8462a966f042a456c08281d700d22b541228cd495ab0b146504aa199a633524d1c7d500f20e4c1d38cd70faa268c0c58a9700f20e9c3e287d51aa52a5e03c83a706d21cb44af92f5020e) (q (ReplayFast.packedGroup 6 0x42149078b9d05d6109485142f797f6119467f904d0a620bdc67c8703197543f600d86730d0643f48a18733284d2196341867719263d4a17bccbb190230e46898cdb064a0b2c3d5837f0796219417b528780320074293850509321182911c5c5234d48765e38460a41f172467f51fb88d626328e8c58f0b3a489a8c9d05d04d241428c0cc9519321e9c6455171803a1c343b1860f284e228c89ec96d23e942fe29d85049c171414a134405a27a11a439782070402010c00d80190c1e185c33986830d0a1c3433b85fb284e10148a18571217e295c4f688a313160fa41f38c650f020edc09682010d0a19dc1758469007e185c7058dc521ce3d7a877c03f0086185c6b190ef1cc9382e01f8043005e17ec90f844110da433c6ab8df5275e382a8a7c03f008635948778e68a17f1dc43b787bd02c242fc5d38f6913e6487c72b44058e5e010c00e840507aa4b4c3ce91bd0ee21dbcb4389c102c227cc5af513d8e5e080430786830cee509c39790fd080a0f543ce89c117f543f600d8019099e118427f9216a1df19dc12082011585439e1208ac2978f1ccc5e349c186321e44316458ba7b642e428385fb1382162a872c26d0b6a0a8400090fc912b0d1444a50d9867e0b9c4b042f9866a1bdc17c50d1850a26a2706d5b71c1942de128803f01165dc419d82089abf42dcbb58d5f1ce142deadb8e3a80b3026402c960ea13f0f6c1ec80c2a1030f6416d842ea09b1f2c55447578eae4d8417b503ba3f616f2287c5830a1d40ae06a82fa9ff7179c17a43b187625f2a7f8c1f728690b8619f82e108513ed6a47868c91c31c1c9c8485d8a321692411d37101410be647082f8828752bc0a1882310b93e5691784669f171c24554495b864e256a744c5c50b863f224adc6f712b539ce19b83a3085138be37e838f2e6d385635a822b0d7137a625886170d1d375eab592d29abf04fc70a4d5184fe51026a6c03704de027a6a3c4b1089534e6a4585bc9a531304ba484dc9a4311fc25393289a3f036c85b4c518ede12d4365827d2cae1a44ae086152406144c94f4bdf84ca3962496c92d208d261ea21821f2a0924b615090648f8f269c5ef8e5e857b179424284f101fe022c15e81c905ce4454a2a91490446348215ec2bd29ed0b761bb8b90857b03fc242808b01ce179427887c71a921b94628892d0992261c27584ad05220b7450586e328aa0af485a90c3286a39cc68f90590d860cfc3c38c7098a3179424284f101fe022c36390b528a90b7624280ff011635244968c51057b039c2f2848501fe022c16e945521860af419f8147039524b618c892c98a31f1c37180ff0bca121407384c9130e13ac256808b09e2352468f8291134e282c3729455216a1aa486194350d860d1c19f8787271a314268fcd2906c1269e5ef89a68fa3010471547c7890a179468f8d471a7214c427887c71abe35343e8872301ce35426afc4a92481354607f85e5039612140458d5102f6430ca2a4d51a7d605826a6c0ff0bca351c24284f11a721f440e587232d0a039c04582dd028e063c18c82571a9300fc8a44d39890a179407f855f09f21324a328d389a8f179424280ff011631ac4a0855f09f234e2628d05d189b31446264d39940a14824b4c55712d21572694c3d707c25052690c03f04ad347e24c849309d53476a51942097e322bc5f84895843e225268dc2870d19271632589c49a3300e49fc4d15aaf6027a685c4c1271d33f66988d330f5e337a67dc5192d3929662f08a5899d311f4313945299cb2d4466ecb4f0f5e2c5266ad31524251f6e3ce87da99a71aa43ed4cd1a62a4fe253ac50714e93336867864b102a00448724ccba36a4adca8f45a3ab9a168c28987669993544cabf4cb38956324a5bdc26516f532be9fc90d121c932ae2f293fa994f099447e4ca18bce1b4264ec5c91f85326e44282612b75325e69c8d3b0f5e3392643c6c125cd320e18b8313031931ee1a283470ab931ce3398683094931561898317036204440c44c5198a231f43d08c7a98a31ea43d28c9a989b327c63f87af19390d463bd8350988315c4a134c3d866e0cfc1074c31891a198a5e0c5630e92487247fc3f10ba22f0247cc46d006a4a2a452c15724151e360a5827f13511b7e348868f0e8617ec45240b1896e02c22d6c8851106213c86785ad016d1b761ed818c8db71b7c46f871d0db61b7447f46df91f2225c3c686df0a49219e1e38866985f0fcc13182ce984b1e2c88286a5091a18942dc85232d45308e2538448984327bc42792cd0b11306e2b18aba98230004956416b886605aa607c9db25ee4e8c604c01905b24432603c74913825f4a5fcc5c30ac64f2a5fad0f117e3222496b4bed8a0e535a5f3c64b253119961368664935b1ffc4d64be58b7a0a643c486b884cf099c8224be3848251325ebc52308bd2f462808466979745acb774bc789fe509a5dbcbb7178e2f243d38bc0976f2edc5fa87ab17c52ede3d487b317c92e8eadd888483bb11b402681dd101a4dfa5c3c47323d92dfe01f808896f70904a3c4b77898a0a843c586a496c35cac0c44b5d8956439a15fc313057d2d666408a6318712d16033862b08c52d0e51384d6967f11ac9434b3b8bf6474259bc56323121d242e292b311812cce3a890ee9647017423e90d89073512c97484db171e08cc11d8883219e02dc1e980d31071) (ReplayFast.packedGroup 6 0x513639f8364a887158c2e18588a87f588c7e854158a06509a71dc27304e238ea9f0c27f27394f7e2e18e3ca7b3172476253cd80661fda9e5c77310b94f1e12c8ac2a7871af4baa48f9847a23e29dec3f305a51f8e3f192d6842705041094839809a13040198838800f19ac003838305a5474e373857493a7594c1f989d2a30b1d748e94b3b8abe28dc2ae45ab8ffe221454d41db8ede12d4a4c826103b616ac24f8b3aa2b346148ac53b182e2131409b9228a7531c5c51753a7813215cc32d4b8389fe140490b8b82946f1c4c51b53a1a9ee515468184812a3614ccbd55399910a278a9cac46b2ca54e463d287a916d14e3e0b6975aa71b4aac426438f871e0e2c56f538386ee0dd4548537196122a341ba8af8a6d713049d99066a6c30ce40ff8304a6bf4204a9a535d94ae5ea43cc534babfe2d5a6dfc2391b7d4cfe253847f2695334e66987e09323018c97884d10532264423353278992129c23984612e8a117a98cc479177d1d4e1c18752a62b10743f0426784e2099a981c13b04ea0282705c13d1c15035e01a80d69823136c6089310908f087c35b47538dfa211c9b08752a5eb052c90052f391221ae2966c21f2bd546ee38886ee8e5f1cbc38291baa4a356b473043af875e06c4a4987e0a1bf06fc86f46f780724942194c6f706514ace82482a11dbd1c7618b93d886530ca49de93de866b0cd438e52af9c7a1d4471d498780fe261a52cc15514b1229614588a4986f0a0461b428989720a2261ac05d18694ab625597c6990b0e1c642529d80721102674c4cf19d14a4e26492928edb0d0c3b6496581b22592826c4cd26311f46382904c890312043e847c58f8a27b25a2c4cf16894a562389374a5171264a5c52338ad6559a915c4af2ead12ee0c884ba888f1c4c22352238252160290ec3d7066e0e4c214520f9ed23c6c09a8e16a3f71d54a36870aa2e300dc685512b8a8e168288ec7050e5e1df21ecc3d9225543be08481931f190bee06982faa1b333e42ed895ca0fb39645e9cbd320a5085610a9062925b24b476e4ff7a1b241f41fd8ff6a1b30fcc1fa8feea1030c5488e48478646211a7fed0d9067e05bc35d4c6398c639bc73282631c911756b648e58814f029c84d85d51ff9382e0b692289a530cfc8404c418ba234a25d4c70d0c351fde11e846f0fed2e560f88203005924f618b893c97232e44ada8b9497371254ba84b5f895e14649e04a1788a648aa432d233142d1a56a4786948f9700d423695568ce7017423e923089c31e4c9464453819a509a202c1772bb10bde33b917105ee13843ae8771080a010c00e84530ce6179c87e46738fbe21942a3853b1c15114e270877105ee45c42028043003619cc34187cf10ca12943e58163035e114c2d747cb85ee006c339868309c21f3c43284a508aa1f2c33b91710ee20804021801d16be489c4f948658cee1a14339861722e20bdc23490ef09c21d743b88207008600bc00e8683093215842779427188221940b091311736397436f85c31c312e6e73b8e791cde170c5d48b9aa29f058454650ef89c21dc48b880430cee43bc87ec70302c62a32877d14f21fa13843b882010c2e1a1433b92af1ed243bc823514fa1fa00fc30b8d8ea1fb17ec17b8469243e45c427087710086007409689f31882489a877c24104d22aba5e3c563244513865e384e10d0619dc6494bc789c2185c5e38f770c2e3dbc17b846921de22146af50ef8cee1a0c30b804322e2385c202803f003619cc3ff89ef0b9234d4877878b1bc6428487d91430fd631063998c40a1df45c400d86170ce61a0c3a189ff0f161fac0a08f751ed2450c3b28c409abf12f4acb4bc785ee17ec0179171178e357c706cf791b0717147bf4d5f88d256125e3cbc71ea60bdc23485fb005e555a5e3c2f708d217ec0179171131a3de2270c2f708d245c401f8201005e006c33986830e1a19dc2fd85c109c22f1c2f58455094a4c042b08781284e15c4b3d8d5f088221dc4388807110e38348778d83026e3de49e68d929b073c749e68d82a1df357c17b84690bf600bc5e39171008611044388887040219dc386868309c217ac00d845526021e04b3d914f1c42594c70c4e0d85ee11a48b8802f0ce61a0c3428677261e1b7c8a74d5f80861a0c339861722e20bdc270801b08aa4c0425294270ae215842e0802f0e8633e46af91a71ee1357e8b882f7178e006c34186770e1a138422a93010f0217ac100967b21dd33e63f58e16978f11e417b47eb8fd63dc2270c2f700360064339868319f213842528bc708cd33e617b91710086006400e85410a6a119c24c85051abe383467c89f29c1b04b417b85410a6a007428281290e6a509a6afc2f70a8214d400e801908ce1264282854d22e217ac100870d0cee2d7c0d88d5f028e5b940954d5f808645c40b08cf98eca509a432c12d13e615c491347039c1a357c09d813f1c350bde3818f53007e00bc30b86770bf60bdca728d8f08d6555a17bc2f70b8245c401f802f0c2e17ec43291fb1bc5219633b94e48e07006c00c86730d065efc264921c85ef43f443282f70cee1c0c23885c319fd2e762358d8e8e07219401f802f0c2e17ec6cb95311b1d0bde4329171080a081c01f8201005e0064307861703ae1a1438686770bf643f417b8de32a6237b217bc47105ee4c1c67f8471097a135461c82412a96)))) (q (q (ReplayFast.packedGroup 6 0x28b42948527230a26f268ac05d304e318c23e8ce9145a14a429391851a2a424c7df90a3026a4dca68acd15006e409c7ce903702824dcac13c4cf00ba194c36080ff08fa022c516816104a614a446e8a65081a1ae41f481c0a30f22248c3983b307a609cc20ceef29d63b42c13d83f08d6609ac1fd7351d9609a4764583d80ba11f4516852901fe00e4360917f11ba10349f9817b04c2070409680a3100221c48e58e94b04f3a54c138e9ab0770174260847d19d228b42948527230a60ec4dec9bd2bda4ee24dec4c100724ee4b9a9193137a3cfc0a09576b077017423e8a2d0a5203fc360917f11ba10349f9817b039209842e0846b13114ee601c93b8b07311ac2609477807251daaf6d735204209a481451879112133c02e91c908fa33a451685230a52149c8c28e9d29fa461c631809f100a210468a90852126428c9de82392061461e26080ff0ca61b048bf918704a62374b648a65081a05ec04f86b903921ff43c483e30b8221f409585610b71222626791c9111211f4a2986251cb2383c01d97911bfa11acaf65185968a1af42f389bb230a5a6aaf6c6092bd9222602e86c1306e60e426786530d8201748a480ff08fa00740458a2d04a6148c2948a6511ba1ae420687890f220f8c1f48a3d038217040b084bd025615842dc88ad115e21bc444846b2c02357c7295839a3923962c1bc2812a924fcc46e847d0a5228b29b9c4c10b92224c9b95835900221c48e55833851a1a32b59c0372d65289e2e18563144e5082c18c03704ca60be2e18d0aa1c311dc8cc915f168a4382c16c16113e6242ac15c041090614546a3582188a660829f9c2af081a0bba8dbc4d301824bf48da93f3236e479a37bd1cf2e4e17ec13086f6ad4322144f796a0b0531bac06758278282607aab6d56d2b8560960a081371d5d608e4cc81c8976b2ed474d5821896a46360a4918cb03f182437b421d843a095aab9c2872ae56076344981ba602279ac0cc4b50ade43aa8c6c56f2319605ec05812aab8f1734ae35815806e3d0a38bc4b506161c5c3ba85a8a3af3d748eb5813851628aa44ec16d1139604609a8f1cb01f08e49de580da1fe417aa83c28d2e4d29d625a877b2a6629d43454fc98282541c7e4560f87f6174c0d354518b8a3a1a90dd4512c1e00f4a7a84b9243643aac05c8ed251960260a89214aec709948084cf3aad66012678cc4d059633c4bb18cf2b00f15d42fb850300595fb6bf6919f2385601689785750dce1882c01d7f30472356ac00c0f301ea298c97357ffa25e12927f8c16314ee3fc453e5787af0e1ada8e9d30123a61e02bfec09924ba12924cec5e313395e56bca9044a61b2b1c55883771565486e269809700ae4c344ef803d24360acc089815d02fa5fee2fb97f9805a5fde28180cea03f407c6e357f58046048a80fc241047a407abf9c24117615fc67328bdf1c914f9e74193e71d0d5fbe13a9056afdb194c1438de8927f3d3474b893f1e294f2e2ec93ca9a37185c68d57eb826e3672bf4c65712d95f9e3b5904482870df40a157e586b21d02bf1c51508955f7e09d8f6cafbb416c0a09072aedf5dbc88657db82823da2becc26920b55f2e55e82cb16295f1e1349056af7b09a409d8822af53040c7715781a9825dde2168b1a9a371dec68d5533896a54ca3a7c287262d18063a786010cc55dc614393e6aed747b42a091c2a39f12d435e91cead43170cb50575b8bf6596ab28c5652ca14ede00e93b6aa0b1af42f38c44a17b134c5ef82cd0532541485e5759a4b61122babd0ff1cb15d562588a12aea3359c03f8e06adcb3a2cb728e7c93c305e44f057498f8e23f2950c5e725414cee2f3933aae8b179c0e553e78d7a4f9a0f4c5d903d130c66188f08994f00dc6534d81a1fe5d546c051d581fe4752ba0d213208d5cfe3d98cb4ae6f0504809532185024c82af1d0cf2bc55c461378edaaaf34cf4abc45858e8627bc2c25709925a02e2b7ac5d1027a55dab72d0ff1acd5b4e4aa92d6ad53172468556a38282541ab48c41d05195a2614b8adaacdf09b447e566d84d6414a6dfc2411b7d597e0a2919c9443158c2e18a212841594e0a29178ac8b4bd47ab563b8206411a779cec92aba3bca5c2cb851de158e6b84911aa1a3054486853f38bce134c06092fd256e4fcaa7ac15124010d561aa94f4ac1f00f425c950b02ba02aa93bc75104d649daaffc07f1d2957ae8919070abbb21042e5888b09bd56d6281910eab4b08e4a3d5597ac663722ac9cd7302063712ab8ca5f21452a561f4928c93cb1acc3ec451193ca2a542884ded806a568a618c07f1bd927963a88c3113c9473e32991ceaacf09849ce8266a983530482883f5208955063d28b66aa3f4b142d0546ba8d601c2a89c685223554160b29592a2cf1d442e89471110a27bc4b9916695a709fc0a58ad2a9df3b4cb879032a9af052c8bc49e58ea22792a60c3f12f0152fe4159430a39711ac8e554b9807211ac47e54af8d820a043b292e6a94b2a44b698a7ca9474c042ba549987d24d72804c5c3201152560659426a91b114c0955479906e489aa3bc6092a95057e526815e91a725cc469546d85424ba2617c5c9185e518e4e884dca5574aac96b52778c0659149d94c219842202a003c6050472001a8ebd43909a649dc02b803d23ae03048918189062e0374b885451a3ae12e487581132435) (q (ReplayFast.packedGroup 6 0x189407f808b046200dc304846b0c8942f6756800d217a57844e350bd80fe4c748234fd58a0e289a756c00d16623ab277dc47d2e393b3e23e8ce90bb6022c4b683470abd3ab698e8e169c9760d490945f39c9660f42f94e4b8be6003402b807f09a6194ca9d90471c96560c9094e4bb032411c11c86531cf2174425e85632842222c441884110fa42f435e8e7f17be573a2f9c00d13c23ca2187d57b242500362f996f3001a0254a61803d099e017423e9453145a5664113910e801b00341878ede93a3003c902430f801a17cc18789d12de6396cbb48fa893a317cc006980c8be717cc01e932b00ba11f47ea45f3801a41a44e8830f001a133c7568e4b1d9e00e42f94ead801a3a7c187800d1d5a04f470c4ead93a2182401d830f099e3ab495f9827243d3ab60068e1893a300344e88ead1edd2746187800d2a7e39dc77d902f2136133c01b85f3a57e27443fe430f801a0c3c7f2400d801a17cc25e96231d2922ce23595f31d9117ce45984c1001a194c2f984b9012a450c2b0805d2766220c43e9228a4bb148c8c3c47d1459274623e92c691670034187883f898250fa41dc47d28a500362f9803d26560c3c006883b2de65d3487f8eb11dea3afc7668eeb04c6172c0b48239281e4cb4af3483b807a4cac25c809500ba3ab475f8ecd1dfa3bac11c883b1d6220fc77a828b275920fe2e8947b107e20a4afa483ba6563bac8c38ef528f604c64e89420801b17cc18796c521fe3f8c32984b9012a450c87f803d2e9a5bcc2b0932b00ba00342348a2d0a463d7c09885cb1fb222cc41595f520a504c692e8fd910fa20ea006c653097202548a190ff007a5d34b7984c10ac2533ca9e816729a622144418821219e4a94006810b0262414aa9ed5dd24b9533e87f932b208d4eb63299143099e33cc3499301111149767ce95a51f6d48a623e8a2d0a463f66260816d0b9616ea756c653097202548a18ead0ca612e404a9143007a133c02e84771d5f28b45a285292ff53ab692e8a128be70c3c7ec96f30be648a4a67953d1d5e2c34235957d1d5a3aa2757d6f32a7a11acabe8ea9275a3abaabec46b025e2f0c90f86f70ffe182444296611dad54f601c8eb71f1a472c43b880724265b4475d8b0d1d79533e91485f3061e37e423586090076568c6fb5229aafa17cc7ec96f3061e54fc75f8ecd1d6200dcaeb4fd5968a438a2f9d2290be63f64b7994cf1fa946a601c88fd2a9609848d454cf896a194ca67846b098260e4c2084c11f3604ec0b6931329a53f5691485f31fb25bcc1878f8d096a194c7ea94cf8ef6318a7ead8391faa04d4a9e52698bb25a6a914c30f1fb25bcc2f981871c6e11ac0b6847d153d17ce1878fd92de6061cabe94cf096a194cbab85f3161a3d0426080372d9e059c097890d245202748a1800d0ffa158493456cf806e3ecc2e5938584ca342a2f9cfd9299e55f4b799757270a11a4b6785f31f3a04bcb6480a0ad9f13043fe88030ffe20a444296cf307604bc449583bade63edc7e1816d0b961af43b785d92b920fb4b4d538589825bccc218ca7270a2c347d997753075610e2608f9d308305b4c1dd4d3025e4c4a9c2d6f3270a17ce01b8d4d0be60272babd0ff1fb155f6bab8fd8a99f3f6418790ff1e5d3f66a678fd9061e60fcc2080392afa60ec7685841861e3f64a67983f307a37e2c1fceb7301e3b02a67cfd92a7e3b727eccfd92d8a533cc1f84c108d657c40b694d319ce4c4aaf8c46b007257c29d6c13b275960fe726983d807660ee304983788d6568aa67d6c51fb2133c23e846b299e4b1c44156c59fb254fc830847d099e5b12c13c7fd08d24b1ac12c22708cd607e01485f6ad8b4b1c441941e9fb30c3c26096c5303e588c7ec581f861e3c9cc0796c4ada75b4c987580f8076601e2359527aa4e472ab62c30f1fc654fe02e847d145a12c486e8533233154ee25897fd142551d66419496a80753045405187807a4bd2187d343061d2226c03857509fe388a187c30f1ea51656828956921150c3e44484b5137a165444496f300ba472423e8ce9145a14a429391851c4a2ed4a7e830f307e028c4028841307e461c2359712a30f3b3477a8eeb301e3c0a712cdf91c02382468ac03b193b1824235953f1abd165644484b5137a1652631c039098211ac9dc953b2a9526f60aa85db19d2168a2cac8892de601748e485952a0e11f45168523137a318c9dc983912a9318ea7e8c63241e027c3fe8d0b112632724dec9bd098211ac26d8885110621bc43e96011c4a51d472949bd98c639fc9078e491cde38b47328893047220ec9de49559e7a09a479f459591120c3e25a84cf00ba194c36080ff0bb611f4674808b145a0c3c8ef95cd0a52149ca6191e1230a1654b62488980ba472444489bd230e345423e8ce9145a14a4293918512aa4826235920892ab3bf47668f032e8212f44aa9402a4133a649048e94a30f2224b549186a8eb05c4a3a56a980721304235954b0c123cea9cac86129714dce711831ea30f22244de805d2392345423e8ce9145a14a4293918529fa461c818908521460994b5451879e8255ecba04d1580ba1b04c1b49bd911247248c389bd1a2a609cc20983f00ba609423e8ce9145a14a429391850072028c3ff888508d6607c9ca8ed69a2b47244449187137a3ac477e8ecd1dea55ecb6849bd80ba3454c13847d19d2) (ReplayFast.packedGroup 6 0x4c72d4445851a396a009c28d001a004c6e3406d88ea201a009c28d054e00dc267801304c209bc82a806d0ca6417c25891b32ffa3ea48348edf009a4ec2036c6c1099e0ac4479928d07d2557c64384b120bd004e153828d255208f401b86c10ca6027c3fe88011006433c3fc90f120be21dc2228469100e004c0b2806d105e4ebc782482f806e027c3fe8b6120aa350476f406d8d82201c1468eb31f8a01345b0806d02c2415407691751f91004e01b809f0ffa433c4ac8f79096200dc04f880321e2158c09b8855002620bc2fd868b12be11224acd4cd1d6521de14682a72552417c360844508d2201c5b081610e062a32403c4b1099e194c04c97fd23f21a2c226844900321c3c231862723c5111601b809f10021fe411e93571d3d0a9e1468e5b054e0b36006828d1b8d0a9e153828d234621dc403921320910a9e14692a9228a3b7a146c28d1c860a340068db7051a0a9cb7984cf001a194c166825912b2279437b826108e212f426d888511061ffc86790fb025a288c85e9317194e09043b5890f156e11147664ca79f324ebc7644a2384d204d47cc49e5896a43ac37b826112aa1dec664900e92b30a9c14682cd08e200c432989590dee0984ac3931692b3255437bc47100625c4a166c4cf096a194c3608b0d0dee27941309727190e46cc3ba87632d92183492d82cd1146145c013801b12b2141422b884b1445279626786530d824aa44ec87fd0ffe433c44289e5194e241414c86b70c4e0b3400d85f4994f11c46af93c31dad279637b92a92de63b349d78f9c8def4aa458686c108e25bcc26784b50ca610e437b8261190e46cc3ba85fb0c424a7490f85ef10da1adc8678299120a3aa409a8eca8def4aa458684712de6276475587ff1d523b2c44281350dee357c76b498f82da04ecae3459387e617244ea42cd899e12d4329921723c2184c451428d859a279401b82a7059a00342c98d79051a11ac4c7877b1b8a329c25e809f0ffe22146ce86bd09ba17246cc4d9d896a194c34586130c1a24c645189312985263eb79898e851b025c267859308d20a9c25a86532832477c875856d2e3a5bcc1468d9d257a1a2a6cec469177e018c51b969d1b0314a42f9428d812e133c2c98469054e12d4329941923be5c746bc828d257a1a426bcc2a72de60b340068b0d2552263eb498037013e1ff46b98d8d112636722c9c2cd001a263c2c94ca784ca37024c7c98f006e0a9cb7982cd001a2c346539693097a1b0458696f3013e25fc3fe85c91af2367c6c08d8d1125367e9e18da29af335e46cf93d31bb5329e58680373072472c6b68d7710ee201cb68498f859a00349548593897a329c6c542cd88e20b3459882a7131e12f4b798033047a164c9e18e2d1abe221c3fc8ece9c5b3824bdc8e328b273804bdc8e2c859b2cc44c782cd054e12d4875856b0ada4aa404b84cf0ca60984bf8925b1992477c2c986272776007c2fc42cd854e12d4875856d0ad648a4006898f16624aa4bf982591cca278473f8d5f11162104af082cc93c31af4561498f854e003490d92a504b211c425e84cf096a194c4c7823d247a278448782612e6a12943bd92a719923baa952c2a7243611c495252bd8d5a4bc2952c4bd096a43ac4c789e1247a0984b9a877b1992411a91ec03311f948a692d8b5ea4374aa42388b0d254e12f4019971111f9481e23890ec9c17130402680311c16170c23693bf257a220caf1944a854f0a9c79d50bdafce3b2a755c04d08da00c4903970523d50a9e00682a71b924a9c85e898f097a278411e8471054e0034755825921da4212755c2a725523b8226cc4bd2a4a13624c7c471097a51da153d0bd001a0a9c4c7830f1b8127f601b9384931f0a9c85e8037099e003432986c113fa170cc038dc5096245c4130868f25ce5ff43a197eb131d27f6153921b001a35ca40dc9fd257d0a9e90d90bd054e4a9c23884bd194e3a62153c471217a486c01b84cf0ca612f42e184d3300e4b5c4bf804d110a09843ff97251dba12c48d997fd1d5503be077881b054d461629385292309486e85e92a925e20a644e38f4ca17b42f472e51c189625ff42b991c0a41b148c2dc52058bd62af285ed0bd001a2794238823d25520964c0790ed1cb1475e03184cf2e3a30e48d4c6ad221943b623a8ab6a17b279423889e525ae221c3fc8033047a3b3e9ab8dfa9d5b1304867887d17ca4da2725c74d1441350609c889296c312c414094af2366496c30686130a2a4a1c4ac49e5801a35724f0c471194d241e0268e0a8fc705c42e1979c802f11b42198033009a02442e192d72f3a2214443817302ea21bc3fc940508824d5c284823b0466076400b44d3a1da11c43f1400d9ea6003403f84d323ae486a269c4d3001a194c48389e508d62784c0c8b611c1e3ca401c84bd0b9655dcbde91a91a812d8604b94c30ada483407e8ece93c3134c00689e513c2383c03f8b61007212f42e1923d2aed278603f89e11c1e3ca423589ad16c312f49ca49e5a63a403a4d6c9ad265d241e03f900a89a7003493884d28c8b00ec304864489a73ab426995f12179134e85e8ead006e392c26945f396c202fa269d0bd1d5a00342f9805700fe134c329847d28a628b45a28529240a3e34235960110ee21c440388872da2357c82290510d7a1dc445a831f0312105c39189e5120d481623e84d328a6))) (q (q (ReplayFast.packedGroup 6 0x4c036844504b2077c00f8321af860a6e11c822e83bf1af432988b50026025425c921700c6133c9b6868f0ed2478c2f7941925de1ad435b853b0f7a200200fc6bd0ca6025425c92170ae2096436f801f2dc6077c8c5857f1b91007e04a84b9242e1b7c32986850ed2007a0efc0950972485c36f86bd0ca622d43cf857104b2018cb71918b03be14d42a792ef23c61c5460f8b8b18b230fc5b783270a1d08bec078dd083bf15c48c586df04b22d14a0c8bbf23c614a438a831f0642307c5c58c590a1e30fa0eec46b1ba102960ae80ae80db004c052882f00d9074e14d8c28828b11d42678eae80db003400984b9088a01b40a280a5008a194c04a9217099e09640ee84cf03a61ce423a86b51c2a28b411380e92ff502960a2806d088a004c04a84b9242e133c05286bd23a633ccabf823d04c217e439640a589a6133c329814500da111400980950972485c0068cf32dc620dc980913123a615d43b484fb06160f1c12c80a503be08f42f38ab315722ac41178abc89a701b42228013012a12e490b84cf001a194c0ae825919e65b8c8e987690616077c11e94f11f210f1e04a84b9242e133c329825919e65b8c98081d303bb019cbc3845b047a5c020a2c013028a20bc00980950972485c0368063008a074c26787390ca638542fb97fb01d211d45df41d3899e22220a2c1d30d7a00342228013012a12e490b806d00c60964267865319e6474c0a2823d03ba4bf49788ac706be1ab4559971d08ce0df429a905d0b922af20eec3c703b9051600984b90ca601b404a921700c633cc26781d30d7a474c349800d088a096426981452f32030453b8317014a5fea0a2c14503b9134e12097c32f2a392c82841d3801a11140e941df94fa2a2c0ef8a7683a70964269406d80da004c0e9882fa23619ec8ca4807affa46520e9c445001a074c397803308da17e432897c1289620ba397d2a71d391cb6130906108e24a9c7818eeb13a63bd2328c46d0066549a0e9c00d088a01b412c86bd002627340e981dc878f051434941dd8bd610b411e8807185253047fb900283a700cc236958708da004c04a84b9242e01b435e89cd0bd61114216800d04b215cc01981452afe279ca9397c103a618246158c1d18860dfcad841d38bd656bc60c414584c217e2036c013088a01b432984b9001a05140e985fb04b219441e38013012a12e490b81d30bf611140368145025a00348f185ef03ba1a1405741dd8972133c32982590d22098447c9787047a388c5a285350a5e07721e3c00d088a004c25c865303a609642fd806d028a0f1c328c70d0e261a4413088f9047a1cb47b843c78026018c0068445012a12e490b84cf0ca6074c12c85fb00da051409691e30bde5064977884b0d6e1ad4297853d0a6a14a49ae853b249e0c2c1a587bd0d22098447c823d03bb15fc7b841d38026111403681450ca6025425c92172dc620dc13081dd03a6478c3b485f9047a11c47b48f711ebe274c7bb41dd8ca6004cb71812d012a12e490b8445001a273400f87690e2217ac2168259047a30b46228c1f070256c20a2c4cf0ca6004c04a84b9242e15cc222800d028a1a3cae085fb0e1a1d0c4a4825923c617bc42586b70d6a0a6439787bd100219441e388f903ba20be77b82631ddd2006031941905664bbc29e8529063e0c2c1a54145888a00340a28a6309a708f4561414589a6004c32980950972485c222800d2dc6074c8f187690e22098412c8c67028a17ac2fc8801100f172c053900290032bdc55e81df169117e630488f883a7133c31385f903a65e1a269c013012a12e490b8445001a194c36f84d30d0a007c388825918cd007e8f186270bf2007c05544d38026025425c92170dbe09843298445001a5b8c53184d32f822e2a269c47109a51b7e08988da89a717ec01992d7110a20b411e94dd09a51116009800d088a485404a84cf0ca61b0425c8283242e5704980868f0dbe601404a84b9242e133c36082832b824c042ba84fb0e891b7e09684b90d1e1584bfe81451b8a1a3c2fd803b0dbe60dc6d746df8b8611ac36f4445802648540968013012a12e490b84cf0ca61b0414195c126021a3c38692a90e861114328857509f633cc3a2c47527b5194632997fd23c617bc35b82990ca21304b8346519dfa11c42ffcbf52885111604a84cf0ca61b0425c8283242e5704980868f0872601425c86530d820a0c34785fb006611b4220886d219e025426792172b821c3495491e30bde1adc14c83c7120a3b821e3c03308da110443990f10e86510a146c3e922c9004e009828d20210b368f19216854f2b2c566836b159d004e2228013051a00341538b0d203e0964400890f059a530a153c28d00265bcc15383c71f510fde8b2928c878f41541378037026a028c3fe831191263b7a153c013054e12d487582cd8ad615b491442a7851a4154137803700265bcc153800d1bc23ef411e92a921065c8c4028841277a541c84e40138026111214dcc490f4a312a009c00d051a371c400800d00260964146901f059a20bc1469069155e194c267890f23f215844888037051a197434b809f0ffa433c56186bd0cf619fc55f8ac70bfe41244e38a53078e3b7c8378abb299a0a6c3a283f70ca205cc18842cd80260a344178807059920be1329048900f004c146904900c6133c9254801851a0a9c82f4013851a) (ReplayFast.packedGroup 6 0x17245924745adfa33041b58cd6845b5bfc116837107062bc22aec45b0ab91cb62478b6685571c74155825c8ca31044b2183dd251917e61f483e50d711016170842313760aae861884681ab03540068651099e1b0415581610e5a1012155c00d01aa1b0439682aa87ef38640a08f7885571c2c13e868d0e8a1fbc4f985f881cb06bc17940d58ca21b04006827d27e60034328827d01aa133c360889101ca058404c80c910020aaa040c9590102426c2e2909c8103487c6c1808081cb003413e80e520aa1b0426788ff07ee257a47fc27d01ca133c36088ff07ef280c1fb89d491ff09f436084cf0ca62914ae089d305ba23fc4f949d3899e23b41af811b1c2a2004aad913292bf09f436095c113a6257c4f949d584fa280c44b8425174d274e13e86c12b820b741af895f81920492448c00d0ca209f407280d520aa133c360868d080a082c501816107ef2e9c212889107ed19460b1865092b35144740465192b2194235bc4cf0d6d2566006827d0d822564396868c92b31fbc4ba93e29223478c09246518e060354328905491ff032409448f983fe0bca46fc47108d6376a45ad22f08d22d1491f8a2c912f1a0c17b894926022226014820885bb2e945d082dd172517e6126880681ab03544f981610bf1024eae285c31f9e3a342b4809290ef34d469887a919bd202655e863d169d201e5c5967717dd1ade006827d0d6d1fd640082f2880b1b043fa8809080917e63608a8c89c317e46388c85196e0dcc66340d5899e003406a84e11012201a42ac7f719fa20be417921f1eed212e238846b1bcd20be73f8e8d1ad200d4aab480984fa1b0418984f50fde07fc34648078d821cb420247e388b6157a202c27d0d1a20dc4ba840505e5138606a84cf0d8200340e880c90fea18548f184e1001a133c06a87f5019202643f18801849a48bc85d47e3801a133c36080d501921f8c13e82aa8fef17242e190a3243e3a32155c2f305da107c0d781b9055648bc8d2831e8feb0324360827d0d1a20dc105840509c30abc0bd9816880b502c501840481931b0413e801d0056032406682090422509c126940b14ca13823f1c0d5001a133c32986c104fa074436f861523c6285ca1b812911da0d7470a831f2816556a06ac6c1001a058c06a872d0e8b09f434686df0fde09348f7472d84fa18540ff8a2f05e51b7ea3c868c81ab058c38180d50ca3133c006827d14f21adc53e838d06e62a445018a7e89eb1b0415784f48bf30fb4b9e8c708b27172c6d7433595ee2b5c1c6837316a2280c58240d581324aa4006827d244a1b0406a833500ba093c0b185f90ce6562419d91ef0b2517e6006803f049e09f40e8942f0416082430a802b23c60494641847d0bf113d694683dd05d50cd66bb8d611bb636ac5ed8ddc81ab1944238870302c62a0c54485eb0a6a15042a6854f0f3e2a1c5428a8f172e299c27a833501aa237c44b85248d6f1b04157928d07ba0bba328c5cb0b863fe22fcc4cf0d8217dc1578a948bef558c9178a2c8b27490c3f7868c8a1f172c804431186223ea2222c89d1dbd02e602684c526ae202405c401fa79a3b7a006c00d1ea5004e4d8931e801b004c00f8653001a143c222828b273a4c5c01780450bf6164c25e954d1b75164e23884bd2a963d02222c00d0a1e36dc0098653003e4f9422285930a1e11c480586b7097a17dc7ce8ecd26ea4eba2fbc471048200d4a258ec68b27143c0068db70a1e004c00f8445201609042c996d5201d164e25e865327ca1114238900b00c6133c01a93b32a96222c44685fb108220ac8e78593221a5cbc9d14593a01a3e5c80c8fd10b9257d2287c013003e29ec2fb8013003e0034222850f04b2370c11c86b715861af45ce823904c62cc42c98de68bef004c00f800d088a3704287c013003e29ec0068013003e111412c85f708e208f40098653003e4f9422280330d6e17e4287857f20a62b0c35e865126ae1fd44b78fa68ca3164c78145f988e208f401985f90ca11ade00996d5003d19467759775098231b22fcc0330fee3b622fbc4710026007cb6a8013003e018c006844504b2133c11e850f208e15fc873910d155e2adc33d86ad0c6a14ec233457f84c6414a287c0330c125612222c0950972485c26786530d820a0c643972723be189cbc243c78eee1a4a190c7a112010a6e39f8360845f00d45f141df87e2172c4ea41318a0e1d1200fcf3b001a004c00f96c702625714117978f03be378a117c00d0026007c09881df301e3712098c013003e04c40efc0452a1504c60988b311ee104c63288f5080db5a8496b40178fc6005a00fc06d088a004c006801f08ea42e412c8d8b047258e200fc00d088a01b46e4801f078e077c14d82591b9204c42e1950483bf003403684450642077a098c22f04c6143c1f9813105a5143ec078de689a723b4a548360878f35dcbc88dda83bf0034222825900da27840ef414580c6134a00fc01300c6025425c9217003e0f1c0228144878f0034222806d0642007c00980950972485c679800d088a0964031806d099e194c1e395c523a65b8c9788abd0d5a134eb8e853508cd077eae281df085a17aca608c28878f09644f0401f899e004c25c8653100e004c4e6800d088a096403680950972485c00f95c5085a17ac0ef94c118525f0cbca822f027e1b7c47f41df9b5e603c6d6401f801a)) (q (ReplayFast.packedGroup 6 0x3e600686530d16124c20890fd0e1e06b40b084cf01f204041ae812b179e4eda1aec4d30e760d7470a831e8e1f104487e870f038e1544511470f882243f432980db02021eea208c0d501b243f4267800d08221f040b081af123a208c1cc870e90474204329868b0d1a124c4118e73066e1942411d3b7246e04ac269873b07ae2a1a3e0c4110f821f4451147c18822035406c84cf001a194c34584930f821da43e4c125024e48749db47c18bf210a41a18a228f77133c2fc855d863e329c29e8e228823035406c90fd099e00340e8841102c2157410d87bb01321c444f3981d23c61cd48f7812a8f77003420881610aba02640e885f784161a2490b91e30e0a288a10dc6530bf205e48b28e1504361ae22aecbcf0bed117622e855c8bef003434682610ca61a2c25884930822058406a80d921fa133c9db9237093a236c0e4812b183a134c39d862b18c91276096811102f208b4211d055208a56c45d2441181aa43f42678653039607042fc841121a6385435c849d01aa036487e800d084620dc10591ef13ce1cd40948768884707442678689298a0adc90b8c8723a510465e7865d0ca6003426780d921fa07042fc81cb032248dc202854d185644b447689e0880b133c60e862b145a17dc29b834a81b3036420286bd01fe43f20cfc05d001a00fc8d040d9880a1af406a84cf0ca603641a288570555036606a86bd080a43f42678653033e06cc208842311b648bc06c87bd13a5036600686bd21fa10440d98a250ca64d8c3dd8a8501b201da3ddc00d0d1a194c621876993e62a320cfc00d0d7a101487e865303a2067c0b081bb035a02643dd87691876478c105868922851eee35e93630fc21f7438587910f1e4edc83d419f801a1af420290fd03a2133c32987bb0f82071c2fc87c9033e4e223e4c6bd236e43f23e0c7c914451eee35e840521fa179c3f09697143614fc7114405801a19cc202875d0ed2133c32986bd01aa00340e88bbd0f82215c65a8a95025a058404c87bb03920444089817922861a2437782ab062a0d1c19c978725fe298c23484570ab2141c41182a795e20a9a3ddc857099e194c35e87bb2846274a65ac7bd0846385412e4a95ae8a2ef23e0cbbd080a1af406a84cf001a194c3e085e7196a06bc4ba87bd082248dc54a4cb582c20264329800d0392044c8a1868904162f3e3858a2294c7149c5164405801a19cc202495f998a32d41bb8cec880b003435e868d0ca64d8c26780d5177a2f3c65b81f703f21c7442b840502c2298c4d0895e880b194c20281ca996f2f3c5de800d0d7a1f040b08cb7197606bc2088423245e288c385853b276e388c8aa4cbb899e194c35e81c90fc217e40bb853b0e464dca65bc7c102c22f3c5de800d0d7a4d8c5a2895f0e1648dc516800d177a07448c2495f8fc21f5c0d788ed2bb226ea3e0cbcf099e03545de86bd0ca6072c0e18411084627546538a230a761f04711895e994f2d142fb4bcf8bce2ef635e90fc94371f743f087911435279600e961e8e1f0034267809903a21c3c388981d23de5a1a387c00d099e194c0e893b72d0e04ac387870512965e121c0d0551442415a159c00d01aa215c501911f0e3a08c497895bd02f20a6415988370e6607145dd82612fda467c2e0838108d22ef44f2895707ee137c442888b0ffe21049de8d8b13b2384a5e2c039234d27965e28bb906d62eaa1c0c9e50702237c1fb846b08e2363a1c0cbbd19760e0466d4bbda08a580c64b49e5979e237c5aa89e51ede11bc5de83f31ba527965e2846b08e20fcc6e848df91be4152411d05513ca208a0cfc6530ed21d748f184d3033d325e26f9054991b13fc27d8558990f05e4ade81230ae21ccc8dd93b6822f02643298681172a045c8a14c8581320744329820b0e321a048f1914298e356640164c6da0aa411416984bd28c5319e267916b025623b42698c658d720d7415b4c49899e0494094916b0436602a623c4cf0bf25792621d437024a10149db472b8e561d4a61fc063099e44343568144985741744ab88068b2b16548414be1997e5cfc65e4b55909637ac84e4b19ab622f82428d11f122621445fa4b17aeda133c0e483e90fc71f8c35d46358c6a18de31e863716a92b8e8288ae3158e18f45ad4ae395662b8c58b863316312b8e164837115c52ace55983c515692c765858b6906e22c72614d54f27225ccc58e494797ea251a34ecac70d3a2b1260fca7f151e2a441e28a80983b119c29a84629833323c64687af18e92e065288b81188d2fe626786a910751fc60e487f107d22e5a5fad1931cc52f6e5ed87ff110a4dac5138f0a97b702845138e8c974b237c26f88850ffe02846b08e6f045e37fa529ca531b8d2e5e1168b9692e32a444b88a889743060c6324b9d992e338c69b87a519c12e5e5b0905c972718f45474b8b8bd6481458a82cb15ad2dbe26792f101821ab4ab24b61891e553a598cb1515d20b1c56b4847908e4152578caf106e64ed2578caf106fe2bfa4f2d04517f22792411d055097a289c4118e70957717e4b43835d09a52ae62a9853f14592ac642b8a22952b3854543d23b0d712a16345868d092e2e52531c315039e0aac1074a23a6962b0a50bc37319892796be38e7093c32c245b18b65078a2c6a4eac0c12369274e70a895f856e1ae247fd05d0b925cc2448c37f06da32c2423c8df20ba) (ReplayFast.packedGroup 6 0x8c401f84cf0ca601641ae91490e0617ac7f88a8114fe0dac58c4117801a58b402dc0d9022e035438784cf023a19f498089e7242e19fc3a1805b223e047c096816102320a9c1c044d395022a3c3d48a92823f036406a805b223e045c08e867f0e1e133c33e930113ce0fdc42b9217001a4bfc52b919f036608c408f8333038228e489385391c450cce38185eb176d047e8e1856103ae059408f82a720aa237cad888ff192e136419985eb036a222c0c88c1d0fd2189432387a9162629b48158af287ef41744ab8a8114fa0dfc53c411d80b6194c26780d510ae0aac18a811701b204740b181610436236c1fb91148443088458d43f7899e0adc862928c85670fdc82a422196c61ea45b3411d8ed2016c32984cf01aa003442b82ab0672045c08e84930d122794913411d80b6194c26780d510ae0aac1a28315022e0364387935d151a1ae438182b3056d045e08b80d501b2016c0d9911f0e1e0034329811d02c2088408c88ed022a450c614868108760ce40fe896304b910ee82e841197ea08a6567968b15bd088608e816102c6045c06a80d900b606cc42b911f0e3a1c3c00684cf044255fc114812b003a00ac10883391776430c7ca8b450a6a14f40e44229825a06c40878229045a0ce40f681fd245e00b2114d05d2b6233741c042218d02088208ec11701aa036402d81b3223e1c3c006865d02f630a4476811d13e6500c60f417ba0ba255c0bd8a81152207dc1c18a7c823b06cc42b911f099e003408e8127092655fc110d35d03ee30a4116905c83672684711853b168905ee82e895702472a04548838714f1047642b871d099e0034329811d2afe04a400e802b04220ce45dd83072222087c371964e823b215c88f84cf0d0207dc90b822d023a4d7482e8221134230a208bc65300b6133c06a885705560ce41a3831501b2447c07c822d11da1ae489682b712ae018c05f884902222a3207cd05d00cb2d945b187af1635016e06a870f01b2133c00680f90822019421185f7022e28940d98bdd14720c6c1eb805b08764edc0914117801a03640328423099e035407c8411022e05840dd81ad02f655fc8f7812b11da30a45fa8ad704522aba211c70b0a7e154c91b8a2c82f7045c0b0809901f21a0490b811901aa00341308065099e036420881ad11b606ec09681910cba05eca5e91c308462c7450d8a6306fa10163d987ad163d0df65828b1506e22d420bdc4cf246e2e5c64286a915a9045e032800d099e035406c80f90822045cabf820b23de1c2c9e289f3024a04a40da88ed16c2255c3e0411780ca003426780d501b203e420881910cba1a0408b89f302f6071c2a8890b183e513490b417b836a2a045488a8909a61ec482e411781f2019400684cf01aa03642088117038e154429c854f08be1aa4614905d12ae18fa08bc0f90d02026490b80d5001a019426780d9082205ec08f811d26ba045c19d922f1729045e00684cf01aa036407c841100ca06d491b8ab91509019607c800d080a019433f92b080cb10141f6800d099e035406c80f908220df40968161035e247404c88db022e09843408065242e1c2c55487090232470c211970d261a1654114d051048257147bf4117aafe082c8f7921d0255019606a800d099e036407c8411080a0df40d788db02c2026448e83ed0ca609843409217023215cc4f68635022e4ea403282290fc518d606c80d5128e058400680f903a23214b868507235618d42cac5c912b2294c2ca4635825a2f6c7bf437d880a003426780d501b203e42088653150e236c0e185c106fa27ccc1687c5041629f41308681242e513453f93832ed618d23e2c70b08750df62e088db07da1f24249957f0f8a15cc1308b7902465dac9db870b152a4f144ab869d156618f4583837d16b52ace585837d16d12a5682a904518da09046bb8ddb18c63582543c00d099e035406c80f908220f6c0db8429066e0d0c10587830d02485c08f8a57150b18dc4a3895707ee1724b864947a0ba56c403c4637951229fc53e93832b6110ee4f993c4880b003426780d901f210140b080990bee10ec31b957f041647bc095870b11da30a4006820b0e16036406a89468c6f003426780d501b203e42088405087607242e088db02c202642fb812d032219741308681242e0464bb58635045a1c2c58e8a1b14c630a4354863694c704b45aa8f7f0c7a20ba50dcab3158d18d682a8ba5208910ee00684cf01b203e40b080990bee035420886530362044408991430d02082c38587c1163a10ec61486a90c69208e56787af15bd10ee5fa843a8f83411482e95b12f963062202c00d099e036407c84050bee1c3e04c982c880b035400684cf01b203e420881cb03821014385870f2afe47bc9e289f30252262c3e0470f81aa003426780d901f2104461f86810e1e27cc04c817b242e295c3e0cc290f77255c82e4405801a133c06a80d901f210440e58c3f0382074410592370d021c3c4f9809902f6485c20291e30a82153438c470f84c203542e0800d15022a442699055208a5e245d24411885a1c0c0b18a8114ee2a2c48594c1082217dc548838314fa1c2c5c945f78cfe19f4c0d820a89a7242c3298371070e29fc53c811f0d02450a208d045048236aa07cc0d901aa133c87e841101f228940d981bf0682194451c40f9882200340e8870f02c2026407c8c3b0bed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16400682870782051c1dc8245218249ba122cb4500b2003414383b90192133c32984b11316091435c472ba25a1652122c28707720f7c1e0824528460ada122c24516511c3e6e9846f210509165aa8b4d16361ec45b240c9801a0164143868d099e194c25c8497048a093438786b71002502c91780c9019603840ad9427017e0efc1e0873b25e51c3e0068245048e093402c82870d1a07bc10085fb099e194c25884b9092e1064ae1812d07c61ae453288f70e124e1c23481c92f261534896838e87c710641dc83e30e7618fa384c4cf055e299491780e908c109160068059050e1a3426784b109ea09148c586eb0c7e0bcc20d85eb22521a265a680d50d032d9c3d18b648c7f1064ab64245801a0164143811d099e13d434686150bf6194c25884b903a218fc234868105e6104c20d8aa90bd61a2433989110b0209141c746898d12388cafb85588d13133c073845729d11a06006967b00b119ce0ad83972d0d18fe5a284cf001a016414384f5080218de917927d063d0166006912300b1046625e9295275d045635796ed14ad03562878f7e80b3003426780d500b2045401f86370c7e00346a4800d0cee19ec35e842d0ce6562408c463f822a17dc87e463780ba53e429f847d08c117de6a4800c884f017401f802d282a485a199c05d08fa157c51684f923150b76a47930a81f703ec02e803f011228b40f780e92bf1048601f84271402563a08cc6bd17f20cca08ac00d00b2185406a81d1022a1af433d86790cee03640b089f30232238488f8a2f0e1e485ca2682dd208a41741e88a91151e1abc090411980b2045433b86790cf61af400686150bee1c2c18381f5040e562418b83130c6a207c08c4635812e018cbfc90ea8bef27cc02c81150cee19e433d86bd01aa19743879217289a1384822905d150229e41fd82cb183e523c53b42cd9226207448782c51229057e6298bb28247523c49a4119949a048c5488a810f2e2a3a08ac00d00b2185406a81d1099e194c08c815f022a0f640b18161145e10ec0d7811d11b60b34b43438f905e3dfa11fc52b01d5045608c84cf001a016430a81d10e1e05848f18c73047e0e3c08a845d96362c241b88b64871f03540068059071e1c3c92180630c2a0c1c18983152b121c2c26781d10ca604640b091e302c60b3422e45959efe212c417445d80c6133c329812b2f0e06c422e438f847e016406a870f099e00340e886530c2a04640b091e318e6057c2708111022a236c55d82cc871b2bd41c68b2c859b23b44e9423f801a074402c8615099e035408c81610e1e478c639815f07ee0b343ee878f06ba114c11f435d92865a6a166c5e702c508fe00687dd0f1e47d4a13415f8232003402c861503a21a1c06c8160823f2c6caa08b648233133c329800d00b2185406a81d1023e1c3c08c8a2f08760f6408e815f0d060bdc3e88c73112e0364980820922d61ef43e79427004a1ae427d84ff2476347c2ac415f801a047c02c8615023228bc32984cf01aa10ec08e81d102be08a6114838f15f60e44565422994fa29e41c68a9082bf28bc82a9045151a1c0c4f98191020e24440db8af916ca2b0c5a6823f0b8638ba08ec01d2bd1046606a870f001a047c26780590c2a074408c830703fe0c4c08e868318e603648e98a0323ce057a08ec05902325624006820703fe0354387811f2b8204741ae81230e0607044f982cd0236312208ec059023200340ff80d5023e165208cc0d50e1e003408f84cf00b2185430b81d103ae197408c811d0d0631cc06c944c823b08a446f83f70f3e2a343818b1b15f22d9459486fd0646250c3ab85e7168d046600680d5023e016430a81d102321a0c08e4119974e00340eb865d07ee1e7c08c459586ba0dbe2ca836f070a0de457f436f959a0dbc567459594fe165453c415f949a057c1ae8a7f0b2b0db4540435d86ba411221dc857067e0aaa114c38904522a041bf8a7c87ef411407c948f06bb2c6c56d82cb15850b3604b84cf0ca618540e891e302f256f46399437024a23b41ae801d00560b343858a2f225a1f643dd8bf5173d0b361048347067e44b43ec87bb17ea2e4482e421b8a8228b208fc00d00b218540e88687023b03643b4411996362c2457c872b16c9045e3d08d3481b30264166405b899e02fcb958b6e80b3016c006803f01b2035402c81170232047408f417b985241745fa8b1d159e2b7c1e28acc823f017408f83070dce1fbc385870f007e133cb1681ed005a05ec4f980cf2b3229e418d846717ea10a43548c2882f707b402e811f0fde55fc385870f2e522fe40bd921d07b6049a08cc1190019045e02c805b001a00fc06c80d5022e08441c0811d04350cce614843a8437003401f8bf90436003401f83f722920cca1c0c05d08fa021429f8c3482431e84549411780b6003401f811d01b2016c02c870f0d022fe490b867f099e0174006803f01aa045c858812102f6086e8a4842c82f730a40bd41218a0625048a48d0d0dc615d438181210c6d016602d805d001a016408f87ef02321a3208fc03f04a20cec041411980ba00fc0fb91a080b3133c02d800d007e036406a865300b21a3c34688370422125c015811902c6058493d821b18cd04663468837244e1da202cc00d00b600fc06c80d5099e045c128811900b204768a48162823310b432882e080b31da400681eb04a2) (q (ReplayFast.packedGroup 6 0x12e4249800d03a21a5c46182af22d248bc45a831f0dde034429580cb08c214142a08549234a020411080d5162a2d3c5a98b3d065e0f2c36d408182ee0204b4b40a79c1a024e2e480c8810305940068287025a039411882211efe024c5a640058962125c0068059050e074426780810d7a1b0433c800506020bf40718393074a08fc35786a907ba258489482c71f2a48bc0c886eb03da07f4290802d183a56640838b8d0286029c7c24143971a2ba45448b51160a0f340a1423f8ca60204360800d00b200140718393074a1af417a82fd060219e425c8493050e0744267810d0e8247bc51a86ef02520adc2f581bf081206dc60e823f28f90ade15b858127890ade1b484cf0d2e10244ea82b701922a4c4808a7e856f1a7403c89850a4e388c15b8833058a2fdc56f40e381021af40028059001a0bf418086790d820a1c0e884cf03ae197407186af0d52262c1de82c703fa215c12e8f9512c65664083814706ba17ac1a6435d814e03521a7c82315b90d365748b1515ae0d3c58242c7899e28d489b84670a52149c18f87930ddd038e04086bd000a0bd402c800d05fa19e436084b909260a1c2678653021a47bc51a80e30bd63074614862b0d5a0b1c9e280c92a1a53ea163c39b037606c48d283eb063d038e040800d00b20a1c32984cf0d82001417e810d0d7a0bd417c905106ba003402c828701021b0435e800505ea194c26782fd021a12c425c80e3058e0ef217ccc4d173a23544c28cf10596338c3d68cf4858f071c0e5969707c21572071c12d16c216547bf884b259622143ff88092b8a43ec2e18e8c800b020433c86c10d7a12e40068059050e133c32992ff041608c438e88570366001419f825d218622d408681cf1c462d1410f898b042214d41df802f025a443407180a71efe5714965944b110a491470440e396922d3c3178b4a800b0034040867900b20a1c10586bd07820ee41a6898b01c600142f540e38ca6133c04086c1001a19e402c828704161af41dc898b021a0c541e081b310ae4bfc25c80e302b62d84ab090512476035459841f58a4649d2086c8570e3a0974861821f0d75001602c8147025a020435e86c1036608c425884b90b8230a47bf884b0009038e02c800d050e0f040a380810d7a1b0433c820b03664bfc267975f221a1ab4b8e8469097212c40068287078204b41dc898b01c6043470695c5259622143ff81f521f600d473f410d801a0a1c10583c1028e0ee41a6812d046241bc002c4df110a20840fa8001000a3e1408684bd1b46511c71941f58ffe027471040e3973a029e2e48e0c810312c425c8493092e003402c828703a2133c329868d0bf6185404082fd03fe07d410380a707260e941ec86fb245e22d401682c701c61a24894842f0dd6111c17c85c1036e307409386b307922a3486c84539b1600d44c68f6085f32e347c28b4d05f241a487395c485f3172484540e3899e106c20c8aa90bd644a437584470ab2038c9a694e8858f194c70a8741292a0c7a053c00d00b20a1c3468081040e07d40ff82fd0bf6133c32984b10972124c24b82c705f21a244c582f508a60ef4096815b014e22d42fc87932919029e2f58855071e029c67e46898f1e1e44a13922f005a032c280937288a7194c02c800d050e125c24984b909621a342fd808105fa07fc0fa8207058e0be432e898b05ea06444f043c995861a2456d42f9899e385435c88f705f20f243ee87d90a9a14dc31b846107be008c47a83bc87930bd4896905106bb3dfc2878b8a85f30be43ee8ffb0fb10be617a912d01d604b458183bd1efe0f7c18f943719f23c7c3e58da2858f003402c82870d1a23e404042ab871e03265818f248103003402c82870d1a17ec2678653096212e424b83690192020421d885705560f041dc8315068e0d1409680eb13161cec3f08c55238a056c46d84532f0e0adc85d845b058e2a7c5968b11165629bc0cb83c8858f0be456d8b1b058e2baa17cc4b104371c3c23881dc81d71f643954081801a12e40648059050e1a3430a84cf0ca612c4249836903a2047404080eb07b2086c3b6835d0f3e105c3c794270ce6149c282854905f11a261628aea8887172c22142f996c62be417c8a708ce7133ca3f435d8bf617ac217898b077e04b43398c8325e22d34359971d08d20e3c3fb80a7814e487c4ac421b8ca6133c07583d9097202040068059050e047434684931c2a086c20b831f0d1218dc294854106b91a2620b831f245e0a1c08e868d0fae4ce4294835d8a0a509c3a0835b072e09162c08a8c843717ac344411181aa2d32075c4b9019202040068059050e047434684cf0ca6124c1e083b902b60d5c088835b11b6509c4e9898b01d648bc122852704361412122c35d23e903ae4d987bf0696149c2a285048103003402c8287023a12e4064868d0bf6194c25882450812105420e80eb13160efc09681bd116a0202075c4cf245e385435a831f01d606dc86f91a481d71e5c18f922f0f7a115c95b80eb02ee1a041c78b03169a3a247e746818d022d323e0cb6316ce1e845b247bd899e18da3cbc4cf08d218da122c00d00b20a1c08e868d0c2a124c0e883b9048a1e5c4a185e70fba1f8485f91468f2f12c4122846900b2003414383c1025a0ee434685fb0972262c1c7912d0a9a0a1c23483c10d1a17ec3b4c12d01032d343fb8080848b) (ReplayFast.packedGroup 6 0x29e0068059056e029a083ca510f461eb462f40a781c6032c0068059050e00149be84cf0ca6029c3498765074e44a40f6820a814f003402c80e301960a1c002937d03a2133c32986151552029c3b282f70cee0e9c89483d90876082470a86b50dde274c0148b8321d613ec2ac8341256e10ba053c00d00b2038c002811501960a1c9be84cf014e018c083893d0be5041e26784152f2d029e0068059050e00149be80cb022a029c0c381070286485c4f68581175d07b619f810c820f029c002811502b5029e0068059050e00149be80cb0c2a2aa430b85fb022a133c204810702864d740dd8971014e01e20a1c927014e242a083c0cb00b2105420480e3001a0a1c002937d0c2a2aa430b85fb099e194c0968595116a041c9ae8079021a26143fb869d022309046c84107932a24da071c0cb001a016400281d10d8246c49bb84190c2a0eb406c92190489032e0068059050e00149be84cf0ca6041c08a81110b8217ac891976b02861a3c3498c3f0e861d940f685610aea13fc711821b01c6388c3a181910b82133c17e83b304ba28d460e84610d5a11a42a781c102ca08fc86c80cb1b125e7474b423f87a208fa071d2ff04160edc2308231025a11a41638d9101c63862163c4df110a1ffc4f785891ee24c3c70d423f847e399c6e9908327aa3bb211fc4df110a1ffc4f782db0b124c3c734421b87420e7410588570e3a449c40f41ed8ca600341438693228603cc16341438222003402c8287000a4df4bb59123022a17ec0dd800d0c2a01640838111050e00149be85eb22465dac08a81d1099e194c0f6876505ee19dc07992170dde1584bc2850309fe13ec0a180632846311c92192de828703cc2fd85c102862ca42a6845b044242ec921878913161acc1db83c9025a08fa0a1c5eb08d228b4012814305f20edc0ff82f504421acc1e4821a85f30e744c5820903fb253411041ed801a18542fd811100b20a1c002937d2ed617ac89181910b82041c08a84cf0cba4b9c61f8123242e15840f6857509fe07f40ff82f5069e30a43c486af0d52262c22f83bd08d204b417c823f05960b1457242f994362b1211fc23f21065dd426c42db9cca43ec6e8423fa43e384a0fec3b9131608fc614412381ea260c0914111800a041c08a800d00b20a1c9be84cf0ca6044482881fd0d1e1a4c3bb876501a20b1c2ba84ff1c463234893820b146a0ecc23392190d5a03241e842c78ca60034143869326fa450c00d8029012a084406483b3121507f602c800d03fa0ade021950a83fb003402c8287000a0454088937d0c2e2d542fd82aa822b003402c828703a2194c04c92170ae215cc8f19427078d0446083800d00b20a1c002937d099e194c088868f0d261ddc3b280d1022a485c2ba84ff1c4632348938a3508ce1aa40bbca43091e5cc43d98b6a822b006c014877f041a215c8b24111820e003402c8287000a4df426786530bf6185c08881150eca19dcc009427242e140cbc2817700c6311c9218367076e448c3b441778cee0034143865302ee45a4189955f13a505de11091650d66215c1e4898516990456002800d00b20a1c9be92e702ee485c08886150c2e17ec08381fd022a08fc17c820103de1c7431a423f85ea1c941dc83130e7e0d9a0fec00d047e5c6c006823f03fa0adc67280a70fee383215bc7250aa6608a0fecb2d164a1ec45884111801a041c02c8287000a4df40fe87650cee509cc00921709fe13ec234811128b2155a0fec005001a0164143937d02ee485c0fe823fa246056c2c08a9115121ec454041fd801a11a430a828703da509c27f84fb0aae0444080872483db1ce439f8c2905ea0ee20bbc01b00521a544a24107801a0164143800526fa074491291b126ee17ec30a82f701b2041c2f594f502ee03cc0ddcb55055505de0e884cf0ca61b048d8861501b252bca139377050e4df490b97850a0613ec0bb845b21760bca0bbc4cf0ca61b04a13852705ee0a1c5168025028607b435c82af0e120d9c17e83b682870ecc0dd8209129a156a083c00d224600340e880052362185406c8059050e4df4083817701921b040068143236107b614391651316211427a4177801a00148d885fb00b20a1c9be92250b2a041c00686c1000a46c402c8143a95e509c4a792170a061b0400682870d6e1fd2088c4690aa9041e00686c1000a46c402c828726fa0206a4782f2800b003402c8287099e194c00287650d0619f43b88081074e44a41058e150d720cfc16d825c8103003402c8287000a1ddc341877101a219f404091650d6e2ac2065c0cb1d3e01346c840e3a48e00c47828563234d03562e2909a8197386474f80391e3a4ec47bc4081899e194c002867d00b21a0c3b287770926003414381d11c2a020437780cb0a4e035438e885717764bfc230854113ca141206ac49323de28d44c985048197003402c8287000a1ddc341877101a219f406582210221034617a89410415032e02c80050eee133c3298765001a074404086ef0d06124c14380cb021a082c8f78a350766149c230963f0a09032e02c80050eee133c329867d0eca00340e884b901021bbc70a87710d0612c4143865d2ae6253489381cb025a2d342938c7b0ab211a4283822101964f9c0f0909c8197571496588850ffe21bc87d94051cfd020632980050cfa133c35c8e1500b21dc434187650eee))) (q (ReplayFast.packedGroup 6 0x86006800503a2038c00680050042016c07a84cf0ca610b41438a2b022a194c07a842d0e9e18541438a2b0ef60744451823f298605bc1664115927a215c19f90c31ff903d625a84cf0ca61b0413e8b0d23620f64b9386150856093411f405b800a00340e8805b01c71af48e786151261016e06c8021000a5bcc25a800d03a2133c32980e300b6477c05ec981121a246ca60893a80b7003400280e303a2008406c865301ea0a2408688a30ada12d4345896d022a02f4031805a817b0034002802101b2038c07a96f303a2194c144810d114615b44b681150a3e02f4a268561096a098432e818702461c2c0fb81592b9a17040ca878914ae0c6c08281b303f2530454e8aff150243bc53641f99f1a3f2c60f41b3a0aa237c26f84bd110621f42de81ed113a26246ff419582b230a49e2905d298e3c92091c00d000a008406c80e301ea5bcc0e8865305120434451856d12da045428f86f1017a51342b084a104c212d434584cf0cba1c6411681b320aa4114ad888df246e12f464b888b1106210443e8123032a1e24354945f0b710656116905d099e0fac14c86ad2a6e30740ca4123899e4d74339854d041d0436b7984b5298643ac4c0891b121a53047c688191f1e04d40ac890a81eb0034b7984b503a2185445194c321d626044868937123653047c78383070e245c102891281c703640028577001a0744329865d06d20a1c3a7877b0c2a228ca6181d701ea24dc48d812303fe245c37e83230ead036600284b5001a038c8d840cb87b2274a010c00d000a194c25a81d1099e00843ba876323be228c06c86ee804300142ed802116be12d400691b10ca61d3c8e780cb223e02f4b79819103a2133c0eb868b2b9a06e40d7810d0dc6146c1b29129022a590c35d894b0e1608340fc820f8a7616ba0fcc8472e1a07e45aa8af506ee2c02106caab15f629cc17d8b3883f31e8c57e8377161d04364518a2f0f06530a065c005096a003401091b1021a215c18d80bd2de6194c3a791cf0322074432e8b5f0bb6032c37386e30eea146c1b295cd0b42033c250820d0e162e5458b81ad041e07e422c845b0b5e0f9c10d837d163a1014571421ba0ba56c4672420f91be2d541be8405163908360068021000a12d48d896f30ca61d3c08685db10ae032c3ba86e306ca146c37891cf0322197438c819508460fa40e441f996022c4459683c5165504360068021017a001425a91b1239e5bcc26786530bb6083438e81f903d618d4baf818f021a19cc0e4916514ae5832106c0050bb6008400680bd2de6194c3a7835f096a473c32e80cb0de21b8c3ba851b0f32168408a922f094206440ca8b9512f6259407081c8832b08b4ad88abd15ee2d4c58a8b51064a065208ac72105fe1c62065c5db001a194c3a781d11146530c00d8029041e0c1c4cf89bf039102f600680050ca61d3c25a91b1239e074426786930196477c00d8029012a083442b916510a10086002800d03a2185408a80052e4e008405e800d0c2a0744267821b223e08fc21496430ca2228c33b82cd298508fe0e883371146530c00d88888437038c0024021801a185400281d10042045633d8930804302f40108005001a074430a88a3298600a400d831301c6215c8ff4021817a00142ed9727001a1854b7981d11146530c0138021003600a41af915d1226246448d836d2b61038e0068615096a0744267865326ee1d8c8ef88a3284e03664b6802723e902f600680050c2a07442ed81550ef612d445185a680b3063c0e440058436003402c80d92ee200148e684cf0ca617ac1ae811501c602f411f824f1a5224f421786dd07ba2a8c35d8f290b5e05b422b8edf1dba11ac592423faee20a1c329820b23de0bd44ba8393074a0a24abf81290b022e6208ac00508fa003402c80d92ee2086c1ae85eb000a045412784cf00ba092414381d128a628b4122868d047e1ab4598905084930034002803f00b20a1c06c977105ea0e0410842458eee1d94aba423f8d1a1aa45ce421b8bee001208bc5c520d103ee01f80f780ba46ba06cc0f7001a0744002861501f6036402c828726fa133c32985eb022e2aa408a824f04a207bc49e842f07ae0f741ec867700ba00fc329847d145a149ca13874117aa443a0f6c89d1d7e05a4758419f80ba11f45a29500822f003402c828701f64df407b85eb000a017401f811503fe07bca478117033e109c013898122ba243448d893503361ecc2879004833f1d941ac83b8822f00341248251099e03f208ac19f000903f623e863681ef00342678005007e34340068059050e03ec9be80050c2a133c07b8725239a03fc19940f7807e0944985825105fa105407e834a80ef03dc03b942f2199044669881171a6503ee006800500b203ec02e86830926133c329847d168a18dc5168527284e1e4cbf240fb800a00341898315092e11f407d40f59226246c487812305964142071c33f2ae5032e17a81b30415029e0ad8a8c800b003402c8287099e194c002937d0196038c05385eb036e102420a88db0ce614d4711825d01ea0e9caaf820b0cee274a07ac0e3019601640068287000a4df405385eb082a102489186730a6a388c12e976b116a06dc0de81bf0b82045426786530d264b9c2fd88e1037603d49ae869d171243642298143131a04420a1c0350072355a07ac027004203d460e91a52185) (q (ReplayFast.packedGroup 6 0x806ad885db169907be17a84b503ae197430a87250bb654e40f74115896a554c34695c10d22183c30a84a30cae04520c7c657304258ba0afc021096a09f434886570d1a183cae085db2ce9045617a894123fa047489e40f996122d941bb8af881d3343c68987a11a2101de127807722f900868918d49000a03ac01080f501d209f488f8a2301d209f401080eb223e420400280f524fe17ec30b910701f2080207dc1af0b5d03e6afe869c81d31a343079553004203ac00280f9223e291420680e881f30014075802124fe03e484095350792414482280fd02be487411440f98042107c206922f0d1a183c30b85fb2aa6001407580f524fe0bb49838c1d08c611a419281fe81eb0bd455486e50c2a1a340d9827d00ce420488f862d246e063a010cd490041020614d8a0d06bd019e03381b301f6250423e86e5216a514a033c03f03f603da010c02101d604540fb806701f206ec5b24067800a09f442b879b03f606cc13081d70cba2684040822300ce307407a4115804203ac08a8a23036609f413081d7000a197417a92370fda020407a81c98f361e5418986e30e4903d617a80f50391020604091ec83930bd482e822d16aa016c2a981c90396127442440f581ea2d320d9c4912ef903d607a8984822b008400280eb03ae197434386170cea183c10281b301f2019408a822d16aa4994561805b041a0c6431695fc841b0a6c25284552bf906ce01082050c2a185c13e826101d6075c002865d0e4a0d24189879b036508065aa81ff8f760e3a0f7c313069226641af81c9045a153446f805a836706cc0ff849d0396153402d81ef16c907fe0c881c90a861534106805b03df237c0ddcb1b07062be2010c1bb0d1a185407583f7004225049b080650821008634680eb03760fdc30a860f2aa600140ff8065004249940f741ff8376001482882bb079107be3928333062a0afa0ddc68d0c2a183c30b955301d60014522942905e609344a0936101d20c6c0dd912d22ae0bba0ddc68d0bf641745aa8389071d063e233853b08c503f60de868081d75c6c143868d0c2a570400280eb096a28ac0aa8bd91542128c90186570b4e13f42a180fd0576063c20a8409036e41ec917836724860efa0c7c3c1225a07fc086c3c920a103f614395c1096a05542d38a2b09462f643469553000a570c2a082071796536a075c2870d1a18543079553000a03f42519203031e0aec0758415081248bc0dd834d08fa0432075c18f01d506ee85a8bd12175063e07e8657050e1a3430a92030946183c30b9553000a1064a1481bb01d218fcb52820705fa4c1c160922f08ce14048b540fd8696102420a922f050e554c0c7847d01fa118c111810c831f001414395530d1a0aac1a5840905761054917927f0d22125c30a860f2b820d340f790b5040242ec2338463183a140429e86ef0e820e5c1ad818f03850d36002927f050e1a3430a8aa90c2e17ecae083c920a21a044c281b7037a2e246c5834d069e0494093921d02390d3e2298cf8869b11c4387434b855603ae143868d0c2a183c30b9553000a03ac18c83130c5a1c9415d834b1076215a1a5c5fb066646f468383b9025a081c07b80650b2903ae143868d0c2a183c30b85fb2aa600143cd82bb066642d44a081ff078204b441d80ea86670f24828912d130a1c945a683150a6e153492f42ab850e1a3430a8617083250a415581bb88321a342fd83130e4a0ccc175949b07c60ee4896835703750cce189831b08320f7c8ab83bd225a051c0dd42ab850e1a4424b868d0c2a183c30b85fb2b82554c00280e905565a92074c1ef049a42d4a05820101d23e52155c79b05824c1c18a806708c61c947ca8469225a149c15597c50ddd0cbe05f81b706490c9e2ed8325969a2d8c3d38b6686471264bc24321ae6a2552180c46b0c890bee137973685f311b46f642dd86d2494216dd5b92b6d05162688144859b178c95642c78986309215bc4c50b590a260488ccc84a319744d3424988de2b02122c00523ed08fe3cf8a5e81e30c9c078421b81222202108caed28a9083e2e088c483f30c7488c41d18e164e5a0d9c9f3229d063e8c8818e832b158c01c85c302df05048d341238dd2279a090c27d05e5043601f8087216e41fa07ad5b107e60364676898b0f4633ba071cc9118ea1e9464740d987e6257a05ec7390dde13fc27d855a8103151c8e1405b965a2bd45978b110e521e943a9402995520202010c2f515521382006c0392aad001606c84cf00420174006803f000a12d40e8865300b602f43ba876f0ef6477c21680292c8e10a432886770cfe28bc10840bd80b60364010805d000a133c006865301c602f435e972707b20a1c09040bd899e0084006803f000a07443298697085a0da4143874f1456185416e88a3298600a4a418937126a10bc4b083d712720c8448c405b81b20014b79805b01ea04343b780e3017904360028021021a1af423e9268821b03d4250809500b600340108d490219045648d89370706245a086c0d9021a001207ac653001a133c0e880052de6008402d84b523be450c07184b50ada15aca138289007e34340ac95cc81c717dc010405b81b2133c010800d007e0014b7984b50aee0744329869706d20a1c3a7877b26fa28ac30a82dd1146530c87589bd030e246c4898935126e23ec4c186f320a222e44cb86af1271) (ReplayFast.packedGroup 6 0x2d9a06ac03901a902e600f879f001a426c817815f02de415200fc79f001a001400f80b881d7326417980eb19dd02e60e895591cfa3944c078e8a803f007c3cf800d000a057c0e8955900d206fc05c903d307230c205ccf4901723db20e8c79f24fe1e541ea94ad0dc601944a082f0837f428481a909502df353487996a282bf1e7c0af40eb86fe1d6c66140b984de55a200fc79f001a057c07583ed003e00142e481d12f1e1e7c23584df110a222c44387ff10de22c43fc80b91c4a391c6ad8e511c9a00d49ab95310f161d3431e87b481734e04987929d04c217ec34687430f6e02e40a0878b207902e63c5902c803f415400f80b881ab05043a68bc68173426c73b80d50e9a158c05c816e81d71e7c00281bf01d601920e8c79f0b9212f426e8885110e1ffc4f787f903a207bc01b8d4d03ba237c6ed93571de907be71292a71ac507766a6823d1bb5074681390312d4639220dfc0050f3e072408f9169129a0c5418982c105e1057e00280f507aa10640af8220803f371c00f9010836730b45fe8c5a82bf106414080f5000a057a07ac1b301ea001493f87c109622aa47c58613278106ce03280050392047a0c7c4b1050210643468aa10d22184c89686570e4a0bd4189863e81eb001407a80fd80ca49fc3e040f5801a03d400281c9023e2d945b38aa9068610243d1870720fe2d340d987ec81eb063c0028259037e019493f80fd0d3a2a34be18b6501ea160c59a41bf84b200140e481bf023e2d9407a8ac3166a0ea4be18583151906fe34687071552047a0c7c00505021064346956b0f2a44b4383802882f7470c6f48731233d048e2e18f0a801b448c0064121a3a6129207dc0fb173e31a41ba8c6e81f703ec1c58379196103ee5dc8373175500366a4800c81d70f541104059992a1ea463c40218d064c044a4400d804203ac3bd800d000a0aec1ea81210d0a0164828905d02f6016c1d8885714064e5a02cc00507aa03ec3bd84b5044225348b482f5276e0c5c18983490bb6463402c41218ef604845fa8ada82431dd43bd812101a208844ba911f041504863bd818f01f608844a682f507920a9c82240eb801a00140108121050e1a14bc482bb07aa03ac091817b8fa2447c511412384421c144a6878100b61cd40e89044824304848e191ad1bd10486006800500420f5409085fb2372048c0758221064a25d410592ff15621c7419f90c3183903ae15d905101d641ba091c70501a1048615d83d502f604843e889750732048c0c88325037a06dc0df937116c62be45538a7101a6256a0bdc2bb15d64acc7be412185760484091c0eb20a1048615d83d5044225348b48aeb15860f24080892d097a29c40a1954b00d6077205cc03100723782006c27d0042001400684b50ec61dec3ba80b923721a3c32a8121083e10340bd90b5245e03e2090c27d096a1a3c32a91b90eea1dec3b18005024642d48b6896d0a4e03e401192ce81730084006876301721f44a13860f0bb625b48ee85270372156205cc021001a063c3bd80b920ba09f40909361054d02e601080b90fa2003400283d5064d03ee3e883268173008400687750ef61d8c25a827d000a02e48dc868f0caa048c123824d01f61fbc97f412385d6082cb0387ee8173063c002827d02be048c175824d0171063e3bd8763304244c2091c00504fa057c3bd91db2c0e02e2084ccdb1a1e1ea468940b98ef600141ea85db230221dcad887ef17c2224450b4077846202e2006d789001a042413e8021024601dc6a1906f0246107c13e800507aa2d540bd82312ec207bc575892f12662d9c25f92db0d36220c40a856320e905ee10587112a8d01de13e82f7031e103420f8076824709f4002942902be2d54837818f03fe082c091817a83ff08c43dd81ef25b622143ff8dcf21f6398a0c7cb550bf607fa006c10904fa1064a148b55004200140af906f001a063c11881ef25b6221c6e787f91eee050c9ab8ea683df3a3c78790a71be600e4a25418f906e1d9410591ef073a205c09480c9100d00362fd827d083250a40068f77028654c2006ce8f215e0034853410984fa001401083d5031e0e6420c81ef106e04243e8832483df00840c7841904fa00144a4873308321f441cc83d5064a04260de81b7024e2b6c5b38a8d154e2c241bc81090f163eea0c7c27d000a00841ea815f044105ee17593071a7904760928127073a04720afc94d2d1a45a208ace1f2aee04367c181371e4503ee31680f9aaea119a07acb6516ce1e843d18b630a862d32075c0eb15d60a8477340eb9d1e3c3c85790a71c1637ca02dcac316360b2457540218042016c0a9921880b7008425a805b0c2e470c28b851f24061a2a033c4b5093e15b42b594270d15016e075805b02be4204002927f004203d40868d49223e019c51184b50bb654e482e800524fe08148838bfb01f6513407c40fb8bb604542d3852f01f5043684080052a6a12d4aa9868d2b821a4430791070cae045451b846700ba447c033810c822b16840de85a880cf176c340405b80ce03ac08a815f0042352482e81d7000a2d540bd805b040a07dc511405b896a001432e822d24ca016c2ed9539289a0d7cb0687f10b4d05ee25a81910cba1a345508691031e05ea08ac06500cf00140e4815f004203ac08a806705ea12d40f7868b0cae0804116836107c258bc42b93b7263d)))) (q (q (ReplayFast.packedGroup 6 0x1e2c0028200837b12d41024157b026055c14581bc8453304ca3a8cee83fb10b4a608cde832f34d40b7879b237a49fc3ca83d507ea0fbc1f48ccf0e4e33f46058169032e0d4c5b888590a7e152c44d8d250fe6345a02ac013000a074402a822903fa08347b341fd8b92001410681fc83ff1344031878b097a17240ff41fd807212f40fe422980aa00147ba820d8f1612f42e4806309a213740ffc883002e509443e82990c4a23cc9a2846680ab074400981ff04520832029c4bd0b921374441887d219e1e2c3cf97ad02da014c02a8c1326d216f42df8c83292e0a942b3852519de227c1fc885284531e2c25a84bd0b921e7c00284dd110a1ffc9c082610401083600981d103fe1e2c3cf8005041a3bac7f7822382da5b6a106c4bd0b92004c1068fe309ba22344158e9d131e3da2106c78b096a1e7c102c005050208065508b6683ff00147ba8f67007212f42e4800503fb3fac26e9577110a04b43ff886f27020984bef95ab293a0d420f7c98f02764b820eec7ff261d076669a927f07aa072467e41d1802606563cf85eb02eb17245a64173a1024cda08ec17908324c84bf0945d10d100ce1ea831301b249e4345401789a2018c2e484c30f16222c4419425119a21f4312910508ce1234906401380261e7c0028033002d034623e965c802f556400b406795423262019c79b295a05fc479401f87220e143db401782be005c0028033003e3dd42e484bd00ce405c8918e1e80cf137444287ff2fb24e02019c017097a172400297170066335468a8e7c80675c5c25e85c9000a419401984b50ef6055406380671ca1031e3bd84dd110a1ffc9c0826108d656ea019c0050026005c2e484bd20ca00ccb8b8e1e80670b0c0198f492b163732019c4dd110a1ffc9c0826110de00e4abb812d08da11042fd91b90d1a20dc80b84dd110a21bc23684410bf6221c3fc971723e604540bc811d2b7a4b348f24017800a41b400980050b92005c06380d11a2a00ca075c46d131100ce0eb84bd2112425403f92bb05ba379473e89d900661ff44bf887d08d25e7ca3385691f8103460098017018e001483280d101ab001482740d1886612d425e85c9002602cc00292bb01a23944ba8827d006a11b46af8885110621bc22085fb23721a3cac886492b4238c2068c01300fe00146e68039096a1e7c23693bf1312221444382612b5a21bc3fc95bb15424a743ba85fb01a246e48f9832f0441031e002801f000a41940639091208a409406a91231cd903563a68194818f031c70f84b910d63d22063c07f097a17246e693bf110a1ffcbee90fa80cf019c4904017800a005c00fcd1520c9005e0098005002e3d9cb8b879f000a0a0420c932105e652b42358d5f110a21bc70f879f253a17ec0fe868c802f00148449035080256fa009c013003e035400b80c70f164acc3cf80052e2e41541f980eb295a4d7c67740eb995a49fc65140d580263b7c0098017018e0354bbf8e5a81ab1e7c0069010818f007c0099048802f057c009c0d50f3e00342e484bd002e03ac7ae9717018e004c76d83f309ba222c4208ec704c60b4c11b8d7280275c5c7ae8153097a1724150817309ba222c4418841219e49cc908816502ea0fcc61782cf1b36098400941759eba370a0b9d3cf22ed031e00f8ed9003e1e7c00680d501d6005c0b98f5d097a172426e888310fa488480580c71b8105ce00f904681d7005c06a879f001a03ac0b997170f1612f42e484dd111622c476d94871dc105ce3c584bd0b9212e4150971702e6137444588831162433c8bb92112c4612e40ba94871f3e5c2c6de41759b725d747cd417385421e2c25e8173185e0a848498d1d28423edc441970b219e45dc6ed41738b9240c481394211156521a075c01f1db2007c3cf800d01aa005c80584bd0b92001407584dd110621f491080c71b825d747d140c7897a1374442886f110e00ec219809108da0134bce94052a96512c0ba8173047608cc0ec87e509ee031a075c4bd0b9212e484294211106433c43e92211f665c2c6e8804d2e11005e06a879f001a007c00280171dca00147ae901720ca03ac6cb41bda58a0d4200bc0d50f3e003400f8005002e3c0468a8ed4802f17247b384bd1e92419426e888b10825c5c00b83f304c60b4c11b93431b99005e84c80172686377a0b7cd3524fe337a06ac16f1a2a03520b7c79f001a3b1c00f879f001a03540b7878b097a17240c88005037a13744458883119a21f479e82a10b9211f416341bd96ce1e6c8de927f07aa52b49cf83c32f762c6c22e8aeb154e2b0c02d832b07fa0a8c0b9862282df001468a8f4881d71724236804d28d63d9a06ac5c90f3e003425e84dd110a1ffc807801f2e82396200fcf53003e12e43cf800505062a8490a9809001a03540759263005e3272075d55920c9035680685c91e921e2c69a8c99037a33bc07583871aa5007e06a8e1901aa001400f879f001a074468a85c902de39f20e8c0d5003e1e7c00685c9000a39440b7c78b096a1e7c0df96c281ab03547a9415f800a3df206ac005003e1e7c006815f007232742e480390172035476a95ad1a15057e05c85c902be03540b741bfaf921e541ea974a82df00dc780909504de342a0afc0d5206902e625a877b02aa0a04ae08920803f02e400f80051d0a03563c5816e8173007c05c815f20aa0354834416f83a2) (q (ReplayFast.packedGroup 6 0x1464258811d0a6e1534309844b0e4a006418a910708c90086010878b0b920652100c4b1129a1f441798685023907f630b830483b31e7c0ec41958f3e00140ca83d516cd0656002818f969a00cc258879f01e22d9c0bdd27f00c903c60e482f50aa2150c2a6811d0a6e330c5b98d231a26523c6938c5b00d603c208ec5430a9a112208ac0330f3e0014896879b295a0c6418982f12392096a010c02104fa098401991c701e712f42e480051c3e00a626e88850ffe027c01b8f48804300cc03385c9000a008488585db238e0472010c0050066172403391c709621e7c55080b90e8605ec0798e1f022a04b47e6802123721b7c980801d233e1142010c5c9238e02e43cf817b023a1d0c3098021129200a424c8735022a04b40938fcc80531e7c0db8029044104769288c8a81731a3430b925115b5019e01984b10f3e00141408aa100ce1decad495ab02ae570430985190f8214dc2a692030a0a00746a34067832a00cc00280b909621e7c1408aa12ab101663cf805900cd02e62e480b900662d34bb5800500663d2408e91c91d4a4a9c6cb4115897a07f4abb40b98066471c00280b90f3e17240c78743169a5dac086811514423a2a08ac4bd021a04540feca21006e40f2086c10d1c3d07be01a846d2a95065e98787ff02df2214a974157896a1dec14095a92b82547a063c14b282101562f5835d1699014e2358cfe8067004c3cf805300aa05bc0cb80c702ae10b43cf94c120aa12d400281ef20da1e2c01941ef896a1e7c0028aa12baa3df2063c0c7032e05bc25a805500a6004c3cf800503fa1e2c0f7820120aa10b4a60820500673d843cf8032840b12d43cf8005154233ba100c20104c2086472d41ef80a6004c02a816f032e031c0fe8e5b09861e2c82481ef1f5107f600281fd1d0900ce590879b237a5f2401941fd800a42340fe8fc707f61e7c10282612eee0866a9992c514e908161fd879f04024154216826918f1080625a877b2a66053c515868d24661c4c90141fdacce28245e141ef8b9a599c2b481692a5220920cbc16f096a01542e6805300261e7c00280c7032e41541fa81ef050641b43c581fd10d608020fec4b5000a0a0c550905503fa15bc0a692d513621c5c89a8c83292e2f2463f838b197107f682a8005146211140c3820503f907be02a8053002605bc063819720aa0fd42e681ef0432386413080390276028c40188292b2a572210cc16f0026014c02a80c7000a3df470c819720aa04ec25a879f000a2a843c583f50b9a08645f9806719de16743488d530cae0dec5bc8cd8843300145508b5283df014c02a816f018e004c0cb90551cb607bc76f4205896a2a845ff8b7d0b3a1a4460a962f06f630020fec445030e07f493f8c0283fb11140c38c0c832f56acad486550cae192425a879f000a0a0455085cd02be1e2c2618197040a297421981fd1e390816a9996b9146e2efa0fec56902d240ea0cbc79f000a057c3c595a90caa195c25a82811542065c4b69532832f11140c38c1282df01542e680130f3e17ac0b781fd00aa014c009879f0bd6065c141879f000a12e455085cd2d7a057a0cbc0c700aa014c0b7905507ea004c3cf85eb0b9a001410285cd000a42a47428563027e1d345e2416f80a60154009879f0bd6065c002815f0f1617340b783fb209108163c5816e832f004c3cf85eb00aa173402980050502065c3c5815e832f1e7c0b78d3507da0f54a568cfd1f6a0baa063c05320bd01560098fe500a7004c3cf800500a60b0c063805507f607443c581970bd608140ab842d19de52b49cf88f2840b17ac161800514f610b467791bd273e3014ae9821883a300147ac40558b92074402a820484535f243ca8739094908160e8878b0026031c02985c90f3e001410282290bd629ec11983f31d7a0a84b8a8dab08fa505c4458883119a21f41634233858610b467794ad19460a8475c422989721e7c0b78d352f460fcc55082a105163af2102c2c300261e7c0028ebf05425e8c2f58157085a3fdc67794ad1945074600980051fd5031e02982c30026074479483fb040a08a4a0f81ff018d08b625a803927024c3c130812d0d1a5704a4f40c7a83e22143ff82c307f6081425e85c9000a031c1168145000a5962116c79f02de07f466f87890ef64b440888e31068605a421783db1815031e9c080c72fb108a60098053058607440028f2907f608147ba822383fe507a102c5c90f3e00145a68b1b127a10b493f8bad0ef61f045b38aa70a6e16dc5a041bd8bd62d3202ac1ff282d014e009805503a2014c0de8fdf096a1e7c002904f14f61e2c822842d298233bc3cd91bd2f920f5455083130d1649e410241bd8f3e0014736878b041a38e41118dfc80a7074425a80130f3e014c0de828310d629ec100d263015e00640a6807f09a24bc446d85f305524f2418b825b05e5064e0028e6080a7074425a80130f3e00140de932b05062a84100878b045a055c02983f5045233bc0b4816d12ee2dcc0c98bf3029a3a42029c0531d3508b63c582831932055c7968e930b9212f426e878b1116220c458887d003e48845f9814d1f19080699584bd0b923cdc26e8883219e3a94a768d96837b074425a805500261e7c0028e1f0f1606f471b820104fa55643cd91bd2f9249fc1ea83130d160c1472b820587ea257a0cbc5c90f3e065a100c4b50f3e) (ReplayFast.packedGroup 6 0xc862e18b4c81730a8405c422fa68e220a08ac00920e2040c00483210666045475185c3045e05b4bce8d94845f08bc6d84115822a0c821a7d38d282d0d3625e966886670c84081800906663a8c1a5c22f1b290cce6a48009064211f42e1980f2082179c0294321a0d60026004828980ce3d42004cf5302060a240048ee1097a5bdc7f3400985123d4c25e80092686565a144c2891ea60c6c21984bd00125084442886f125e55e4199828506410cce56d9649025a197c5104321a4ee43dc6e142899ea6002418d810300ce0c8425e9421110a2084441847d06663ca474b90cf0ac60a2496388eb0922133cb9c8f22866712f493b8fe1065f3b6c195c4bd2ded0c862e18b4d2866179cbbc8320864f31047d043258f0e2d92190cb65140e2ea4b08431b80ce03f216ec4310c0611ac682400985ba0024182c1151ea500260338e5905ba3d4c033800920c212f42e18cd51e810026830826d011e12f42e1856328423344004800326921924ac58f75110621f402e84bd099e3b7447882990d721e2492e85b885bb3d4c16e8103167e39742e19421110a21bc18284bd049211ac9b78d552faa3562182c5c3097a2d342f382491ad10b760338e591ea6019c13684bd05ba5bec6f142dd897a170c66880311b890b3e26792c68593180c55f41fd898a07f2065c47527b642e43898515012a12cc30880ca858f170c2e59006855712f42e18cd52029086602e8a2d19d2149c10c41fd8062241a07ac4750bce33fa033cf5700ce076407a400380060024abc41e5a1724f4428384691685019e07a80450bea03d40f28f5304b211d485c93db230617bc7aa81fd0b8631140338bfa83fb090411c8db683cb03d402284b31ea651bc2fa84bd08ea42e42fd81e509ba22144b98f552cb63d3a0f2c5c31ea903d60f282ab01ea01047a991990bea010414b823a83cb0b1c13680f500ba11dc8cc90e103fa5ebc0f24007a426201441889ab04da08e44e38605000e0b4c33588670c850b1e13680f500ba11dc918915f03fa2b6c0fd81e58a66079450941e7847218140f342aba39203d20f2c49108c107268ec8faa81eb3d4c15581e5039203d46b441c9925e24cc25e847501ea35642e5941f169a221444185d910fa35942b181c9267a519c6b386491aaa133c0b68eac852f172c9ef41e59ea60aac0f2826d097a11d459484711b6a172ca7f8cd11bde00bc2fa41e584da2b6c23a8b2905920a5c07a82c716be17649e587730bf62d3409683a92d36172c0f28db2858f12f41638cd51b4a53fc6de42c988ea3cc42388d9304da12f4a7f8da6858f170c2c942ab8556398c1558f531b9e0afe25e803108e259ba155cf5305560afc28c937b052e4d9456d42bf88ea179c15f8259300630e462285c308e2359215fc259057e5f0c56142bf897a170c66a8c450482361a155c0470bea11d459485e7169a170c2388d92854b11c46bd42a3812e11d4023844d08961864078429b80ba13f427c8c350059091e2f08155083a08148f8937a84772d342a28d0d09224372065c6ef099e19643c7930101961f72119d1bd077508663b0969a84270504a158212840b17843b9931484031b9c30e40f189a2018c5df971d267214b429985ef01e22cea0ecc4b321ba284c88d915f03b25eba0afc4b321ba145423b8a13008a0254674815f22b107f686e8491008211dc227915f15b65d1c0ecc1fb21c10726325893324a506f601893e8832b2d6485c418f88ea05ee85c93db2e3a05d62f7918282bf458402e8713145a04769d3811780ba14ccacc90bb2f550456235847d165103f6301961881f711d49788b5f22125c7207ac47529c903ce136823925b103c6980852d0fae1cdc05e84a481b3192c15084c70cca439431986a081730aec6544059807209b4b0a93f880671e7c019800507aa55640784033804200cc258879f000a016405c905501f61e6c8de97c924fe0c4c34581fd01b21d14b13908a817300143cf805901e600ccbb585eb004203ec3cd927f03920c6418980f504ae097c80f80b881f70164078878b01e600ccbb58021096203ec02084830896150c3e0405981e203cc3cf85eb00665dac258800500b249fc0e4811480b301643e040fb84b2407c62d40f3804203cc002879f07aa55640af40f3806603cc078878b0042001408b81d881e7146425893f72b4d03c6010815e80b31e2c3cf80f0805312c450997af2f690086014803302ea0084a8980450f86150485c4021800a1e7c01483d52ab203cc0ba802100660014bb580590642387a079c175000a1e7c01483d5004200cc3b2976b2ab200140798259158636fc7b340f3b0565cb205ccc2d18ae1ebc62c4029800a1724014878b031d00a62e48b4d005200cc3cf800501fa019e2a1854d27b500a600280330b9200a45a680b904c20166bb580f28053008401980050052346c87f825908ea2b0c5948dbf08e23762014c5c90f3e06f42e4803309621e7c00280f5012e2d3423a8bbf09a214dc11487c0804300842e4800500521e2c0ec80330f3e17ac87f976b000a2d9c3cd927f295a3ffa014c02100ce12f42e480330f3e001408e81750bd6163c2ce85992ed648ac100817b00b252d41cc925101f600a473a40598066001402c417b8d0a2d7a02cc4b124a2016208ec005006600842e4879f169a17ac08e817b0f3e17245a687c1023b))) (q (ReplayFast.packedGroup 6 0x57cb2e82bb025a08ec4968aea84774c3c3ff834c82d7004407b80ff0bce00140b584b50ede5884a9c823b0bf608cc28385130a36480c3488261030a12f490780a10ffe22147ba941725b63b7405087fd219e201446682a124e650f42d986390d4908ce3b784b508fa16842af8499094215ac38f94530bde47f20b5c01101ee179c00280d108fa0174008800502d63dd41198247afb63dc2119c0ff0642424c77e8269054250f44e3823116fe40c20b5c47d000a08cc25f847d02d508ce25e80532972170c134909882d7014ca5c85c32f8d03de8248e5b20be179c07f800501ee12d43b7816b2a724154119823b88fa4bc4a79971d221260ca119d811007209a411980a281ef179c23e800501ee10743b887e10fba1c7c39191bd02be04b40a3965d00720274119c3110ff903de002905505660344002906d04d203dc134823281ef00fc07b8231287a3b7a119ce9f2ee63d0a102c46b03b505ae25a85e714b210740aa856d2cfe5ada0afc3bb077a0a1c1844011801200447b2414388e22c92008c011040a050c0049051096611d4151817a802308140a196d50021032e4498f8c802300247b180091d32050c102800901960c6c23a93db0a0e42e42fd816b0ac6110c0089179223604b413092590b0e551402688a1059e3762008c143040a00240af801082d7091c221847527b6141c85c85fb02be3fd407ad54501ea289a0a1c00920a2032c0b590491e5608cc0a190848467040c00480cb209208ec79541ab8a4605320b5c0092c76002410280cb209241440d590451e5605ac11d8eeb00235eb4008823284770cac76c42338122582cabc416b82d608cc7758dd102da11c49514233897a0cacb198d7482d7133c25e847d029a33a4293876102d63bac96396f882d712f42b1832b08d622cc3018d11142a0a140b5865f190106ae3a881ab1d7604fc51041ab8ea2170c25e856303560766a0489ef2fad06ae0488fef08664d247fa81ab049236a20d5cfef08fa33a423586031a222ea4682414d80ba461a065c2050012414406581aa80db4b5c442897313de170c2b1858900da04b428389a927a209847dc40f584c25eda065c0450966412425e80950bce07640a685f508ea375485c93db0a3a03c47778091009a11c407a92a709b6286481082b70196582a0a6d0490b86053407ac47101e90866897865a829b11d49ed8095096642e428e80f103b235d4048847527b642e42e185630bce05346ec80cb01ea09648c18c450c4e18e469741ab84660024828820504760c1484284b702a608640d54305860a412210cc41d02a2179c10c4305897a58da11dc009046608ec823425591b6479c4d7423ba092170c25e82491b8108ce9a18204843308cc9bd420580123954102831b04aa0024828823b04321dcc2ec8305095e146423a85f516be490479880190932118c23089d70a524d343f0841702090c1625e8332843308641238475000653946ea424788ea53946d44219843212f4001830484333fbc7f98da9007211b410c423b80120c6c102823a800704f42e584bd29fe55dc510865f000508ee123804121fe4664221823a86670ccc2e58b4c8667598c7f74247897a598c7af4205863609540049051048e081412383331cd108160048205063612f41a58dd506a301ecb7d434b86664142182d66321090a2613996fa8433180caab42058636095400490510512081487f931d08ee39a46fe85630b86024420e85e7043229049a48e6c840b0a2473281031bfa024402e841d0bce11f410c8e6d0c960d2c9bd830504090d2e73284331cd211acb70428986960a24102937b00ba4ce21a5d1c906950d3e13991708697023c20e84bd0bce11f410c9663211242142b185c302990c6e0049048860b4ce4144c4910932296212ac00904aa0c1414490490636395489d84751e625a2218dc4bd1cca374489d96fa860b0a2487f8f5e85134124709904505123d8a0c5c18b27010956004825520910a2689d82138ac6170c1094255acca39520d5d3a303560a3a0b4c4690c4a5c720a6ca412691036646680d880130024144412f825e35147db4115abf2067a05dc18703da2a9a058d3d30ffa4d52004c10300123b8c7a98009060a0d2a033c0350175016e2e5834e80133d4c081800900ce045425b814d04aa0c6c02180b100b602b40c38261154e4bac6b781691ad902c6021815301620984975959284ab053487c8d88846708143b984b712865a6c4cd91fb0465053608a8f53020600247ae814d04aa3b142e5978f1dae5124bc04255829a3d4c08a8009020609542e585d908fa014a12acf5d1d7105360a680091ea604547ae84bd2dee3fb20a6c0091ea604547ae85d9097a180c23593b326a22214441800110de433c21e80b70a0e0d8c44e41159ea6040c0048115060a09541a8814d1c110d467a98115060a095400483511ad239041a9c04d2f590d462ec8b4d0b9643e46ac4255897a09b401c8cd1061a172c6d3414d9bee050e2e59608822b3d4c08a8103167e37d208ac1151ea612f40a19350822b3d4c0048115029a2cfc710414d883a17849bd850702aa12f44be816508d6304208acf5311a211f4149846b1901016e081926d008612dc936814d003a02bc95c91351906045418e8255051e0e54a5b805a822b063436e97bb07ca016a004c067001204547b943338bce) (q (ReplayFast.packedGroup 6 0x5084442897308e21804113431ba3da0c6a199cf571d2e11d4192d1ed06434a9c79d422fa54e405209bc1371e41089e32e8437086a286450789f50da21f343cf8a1d08061d1c3704149897e170cb3581488233480cbfe40d39ea2034c08c83211fd6174423a84bd0ac608bc4f140d1ae3a018c04b84b3008a54549ed80ab044e034446d4321a552034a08cc5772552046473092f105525e7c46d84d100c6025c25980452a2a45e4c0f802d2b32466c233910727a10466bcf847125ae22143ff973b1e4503be25e85c32a59034e7a880d301dd008626a802120b9034e08c80d30322090a08cc1191c210c6e9538e42861f170c96b8a0f055508069d78e3281df3d4406981191d4a37ec01884bd0b8655dc09b893e81a7046410080d301de38fc121c031009a1304238978d288e2e3caf1888281df1304bd08e6081a70464100830f063600c402684c108e25e349a9944711062e3c1218235219e02dc1e980d301dd0c6e26097a0861f38dc2e8857708e2135423a94e5164a1b142f54305a54e38d2100c119040108662388a8284033ae411d8dfa8233046488d827b2ca6471c74b8201254e405a100c577026312cc04a847521724f6c10087130432460a08cc30502323a4c2e889e3110a27bc09895de860b0c141878f37062313540028f34861f0d4c752830989aa001475143059e2a3ca4182878d1e9d0c162e889e3110a27bc4b98510860313440318d80814b0a0c25c80a485bb08c4b4042b784e2459a159c5632f350a8e26a82a285574cf444242a3800a418a137c72f201d097e0a081e48493220cac0423ba5821ffc9cc41e58b5643ea0eec73f0949062e3018431154901560af805482d704fc2e3816d10ca21320a4c5c30ac60792068d19b0059014e8e48007800e0344003970f00a500ce139816a800f001c01993431c2500ce0198053800e411a019cd490066057c003814900a6062c822937b0a0e00e404d846b26b64c443e384c1000a3bca0c5c18b007211aca8b88cb1de60014778418b84de402a029c0070292062c01c805308d63bcc260954b0c123cf20c5c1dd08d600140c540538066014c0af41dda08a00e42358ef32a2e4d9caf68885028207720c5d0450072406ca8b8b851d922ccc7774149a092001e6a48006817354bc2358ba2800f02e47ae81491cb2052400392f10532271c807400782923b740a481910316001c832977f201d001e00284cf20c6403c909971f100a11a4003418ba0be052605c8f5d0316052472d8e432f2237ea0a4c23b029202e4019815f0daa17843b784b52a7253ac76390171f2e11ac15081712d3108ee0a4803901723d7400287c72d662cfc23595171da505260a4818b8206034600280d0829302e40a48edf20225dfc8364149806600140af85e12ec600e483590110c124fe40c587fd025a052418841858616524c18183370dc61f6a06cc26d030902e69a180d900664bc405c86d50d5a3bea05cc005017103667a8823b1c21027e13680d9013d08ee6a48f532d524822119c2692b95057e36c80050dad02e607f803308fa562c9788bbf2e3a022c98293090a4e1b5c39186e50bce1902029c05d08fa28b42948b451376179c29384cf08c633a407f876119a61c8c12b808a8067057c02980b921fe00ca0afc053002602e2029d1c900a503f6a1980fc80a74d0c02940fd8f3e08fc192405381fa014c0af90871a92408c7358039193a02e20afc0531ebe014c70980fd017200e4235936f10e2221c6af40539a92057c07e80b900a639ec119903280a7057c07e970f00a6393cbc88e04846712f42e48cd480a700e407e815f0172014c64e94ee80a711f49dc85c900a6176c1558bea800f21043f494530c4a001a0afcf5101fa11f46a482dc81fb4124835905f02be08cca1980fc8467057c05c8f5d0f3e41543c3961682d7182c0c5415fa0d602e411d8e5b02d6176c0aa815f20bd05ae0b582328477386405c90550e9608ce02c8f6e837f2eec1dd416b8e9241a20afc26d0c06062a0a3c41508120c7a091c46128ae31c207bc147038d0166301805881b3036440240b9a686004407f80b921fe097c8e6812320a2398c00282332f5608c40af80f71e95057e78790af3062410a091c005090603fc2f380411a8e5d54309860d3056473425897ab00ba546c23294530a62126c377875d0d225a443f040f7897e3354a818122817302e423e80ff0022057c07b8e7f1d0e05aca79971d0116394c3128231060105ae7438e09001a5e4472940f788fa004482880051efe597425a8005001a06fc07b90a71e065dfc81b40f78bb603dc23580532aba344c76b85b305425a620afc0b91c4202e4828847d00223dfc0af94f3165211ac0b5415f800a00340b5815f01ee170425f8cd51e9508ce00290ad1e0e003415089c7207105ae851830f206d057e07b80532aba170c81f40f79e1e5e4482140b98022057c70980f701fe179c05c96210466141c70b84bd0bf611ac21e8871110e4eca05cc0f70bce0014068816b1cf239f405c8e0082d711f40b5847d08d6014c2e1823b1c0502e62e180b884770a84652416b9d16170c029415f802203fc2f3815f02d612d43b796210bf608cc28385130a36480c3488261030a3d7a0b5cf5f01ee179c23e846b19fe170c7b1415f802203dc2f3847d000a05ac20e87710fc21f7438f8723237a) (ReplayFast.packedGroup 6 0x12bc25e80c92d3e5bea152c4bd054a0b7423a85f500321464943801d1e622d7c25782c7028e0d6c40587ff25c63d22163c2c713b21ff486794ed1fd50b7615284750bea00645af8f310a3212bc06496fb058f09cc13a902c854b2d7c2fd84751e621974325929b04e609d4152804d2f5a2842152c5f5003211d47988b5f0a3212bc0648f3e840304346fa818d831a013423a8f31038b5eb4182418d9c3e2d7c25785190bea006423a80c913f617ec7988353153622144418973219e495c9d7888e821b3b8472e810d031a098432e84d50da211c4026803128964a24974418d806256bc685410d821a3974018841b0dee09840a7c47126a60b74a25410d9cba00c4086814f1dee3c2451f82751389053e72e84bd0cba13543688471009a00c4974944711fa0a64118826105d9043672e810d1dee3c2413a82a52dcd043672e84bd08e200c426d8b8f11fa221444185e901da09d43ff90cf1ff243eca6684250bce04b4b3c40d38a3217d423a8b5f0bb64a1c1b140c982aa176c0a74093897a034c0499071095e043428c85f508ea2d7c00e8019250e397c0a380c90b82053c0968908829f168c89c9752828f15bc0a7950f024a4ae41f0818d01ce1d9c2f78464821b024c83881550a3217d423a8b5f19f6176c0864093897a12c4049877b0a3217d423a8b5f2a66470c01792870c2618341b183550b8217642c8812d2aee11c4594866d028e49fc1cb874124b5051e3bd828106ca051c4c583b8828f2c4459684df1106433c59787a504023822049c4bd1cba00c423884db110a220c44387ff219e1fe487d812d1dc201344829357171e02dc14c823101da059404985e91fcd024e23a8e5d050212c420c82c7028e024c17d82eb038a19dc224844d0a5a007400c956f08c10bee20c847523da0a04ae182fb06cb526c8ad960705d10bee23a84b1089246b434942c7a37a341c3b883bc828f1dc416340d381a641c472f84bd0bea011c04696fa81a712f40a380d30a32470cb4a96fa81a7051c25e847523da00c4069847109b623f444282fb2489051e2588e5d028e14642fa847516be470c94386130c1a0c2c1b185db0bb205641aa91310cee4dc401043638c1a184c28c84b125ca496a1aac8a30b51051e72e84b10ade0d8c28c85f508ea2d7c8e1929f003a184c185814706aa47441b2867b29c90d962388ad1071a395a1aac35516990d8e4fd8e5c8193137444190cf0191043689c80192ea61de2064cf21275e3a8a049c4bd0192024c48440c9806212f4abb84dd110621f40868f1f01924884750435b913a533209ac1351a9a3c4a1aac67717990cce2e585c91fb9051e2e585c91c81034e77b92a7205102ae0698dc10156034c82340ab81a615dc055824308ea5c740a384d5000a4bc43568332828f090c23a8b45177e5c7426a800500c6025c46d81792b32051c0228355217200b40f9911a828f13540bc81650a52148c002835b028e135400292f10d5a1acc00885cf044214dc5a6435b86b622b40774361a2c2504a1adcaad208a1ffc4f790fb1c5239ac2e19650827304fc09c8f8c86af1b54199c0110f3e0152192c47502450c6e37289f685ff12c432b91ad2eb1090e23a965c847711c495593ae8157034c05582431caa0bfc11d8eba85ff13041994243832239541218ed8858f1b2cbc94149a19e0522069c0d31b11097e19288e4844f458430c93a68347594c88d827b026102ae02284b3044e02aa0a4c16d0566506c9b440d39ea2034c0a481a301a311d4068421991b61344031809705fd068e7a880d30292086412f8475177e148cb8e831b02ca170ca0b81a301dd097e12f86970aee0d5c2c0834b1c3a0b1c01884bf2aed077639e81dc869711d45df85292e3a134404b834b11b50d5e2e1835b04be12fc04b84d108ea2efc293835700625bd479a435b88ea2efc29384d1012e12fc2e18e1d06af12c414081190892141c8d684dd23f21a4c44285610b09097e23a971d0c4a1a5c2bb92f105320c9412f85c32f3e12fc70e8031026e55da192d2f12f3e134404b93070d620c9217fc2ff0be50c6e31288f30532097eb3988cd063508662bb825f0e06058c10c434b83120c6431696ef064b44bc8fc421988ea086208cc4b10c26046217fc31d01ce119c31696ef2ffd02061b0873d0101097e03180970aee56fcbcf95b325e2107c1af829913e605848f3825f20ba005c54b425f950229fc18b836f06d60dc453e94a515220bfc5ca827d30521e12113c12d06490526113825f02910c9623a8fd527b5052602284b32236471c13080ab025a0524771425f844e097c88d826108ea42e42fd925713560c6e4458a9a84bf446c8e3827b045d089e12f8227063615dc192959b03c90c96113825f063600c425f832527265bd47f04325844e0c9418dcdf5063611d432580912af211c448f430f8e06058c548425f844e097c1878031097e170c1a59576861f37ec048864b0cba1a5c26a8475061d097e12f8df50637397c23a831a86a74a9c723434d88ea5f8a12fc227064a11d477191ed04be12fc76597112df50c9623a832504be41621a5c1411e9d089e113834b1bea0134bd68e36869712fc01896f51d7212fc199c0312dea090a113c33308ea089c6fd864b0cba1a5c04884d5061f55e4238830f19422862113c475011e192c20c819106d21a5c26a85c32af2))))) (q (q (q (ReplayFast.packedGroup 6 0xda40a892b72542332c36894ad0fda2d9c9888b1b07fe2d8a072d5bf083e236c97889cd09aa416442480e505b20b542188a230eaa4e5a072c0632b66236c153836f286a0c2c388942301ca0614368410dabd60434839418d80c6134446d85f301ce60948c8414f829e063403a8308831b13540a780051eae5e2c00d414f8162006c0a78ee5031a0666891818faaba3a520c6c4bf006a059e9a88ea2829f006c058978b064205068918f56826f557476840b189aa006c058813708da0014b20413789aa02c400280fbac9a006a058c0b100ea006c70880fb026e05047ac4143a346405a0a0c46d006a12fc961814f028254bc44281ff10de11042fd939b1fd9050625f846d028605049618fe0829f12fc236803500c65e7cadf95b301ae053c26d954b110a17ec3ff88c32e765574789414f829e07fc54b414f9a7e065a0a1c46d2da504de83b80fb08da12fc9618f3501f65e7c09b819681f741c483980fb1fce050ca9785fb110a1ffc98795b92736088c7c24143806a54c2086d55d202503ee83984bf006a11b4adf92f111b6107c14c81650202136caa59311110a222c44186ff0ffe233443e930f025a072c2e081450c4a4c1c35085ed091a193c43d85ba81af0c5418b85e70e460802069d76d058102c600d80b101a641cc7058ee481a702c470f40d183220232058c4bf00ea006c01a846d086602c4047952f2aba54c42fe8607110a0c3498887ff261e3d540a085090af6213c327827710f220d2058cdfb003611b4026965501610326aae8e42816312fc046c04d00ce035c1988235252a28ec86d937e80eb592c00dc01b1b8201d400d904680eb01d404640ab8cba063a046c01b01560234b7884d5000a02c4238902304b21f1c148823d08ea305a058d6f11caa094437b408d815603ec04640ab803602ac26a8e690162001484784bd06a102c600d80ab01620324bc4908e8193006c0559091097e0d4473440b1803602ac84884bf1cd200c4238850d11f902360468075adaa01d2046c01b00ea023476c96f109aa0014058847100621304ba440b1a54e3912046c07500360234b788ec904b211c411e90ec811b01d4b788075003602c404680c901a604347ef40c9a54e408a058c01b17620964903408d854a063203ac0ab2096006e03a8dc500ea02ac00d80450bea372200dc0750156006c95484d5000a37240468d5d016235f46b780c92de235c2064d58325c502c6b7884d5000a03446ca408d9ae6133c26a80051b9212bc2608d5708ea17d428c8b5f0bb627ec5a28f31003200bc0648d8d145a118c294862713ae4d3492a8101256e4c8c532840d19a60bc4354957702ee56c46f880b11b45006e05580751b92006c07d8d6a803701d40558dc9098202346ae84750bea14645af801b005e4a1c6e583630c26183492d85c123fa1d8c7d2812d2aed023603a80ab1b9235740468dcc81a3361c6c280938b960d3a046cbe72de236da03ac0ab00ea02340499061096e4aa4435826e8127011495485f501260342097c045096611d41a6822721710346750804d2f5a3cca049c4d5000a068a046c075011a03447a8408d80ea02ac7a88093008a17d40464093808a17d47708093009a5eb402285f51fcd024e23a90b90bf601142fa9653223609847c1804d24ae22ec86781c8811b471c838407581264aa40978093015601d476e81c305463b7483084710eb2176c26088bd0832516a03ac12f012602ac0a78519095e135403a8005099e11d45af85f51e6217ec00c84630c4e49540468ea32cfa276440289ab25ba5bea046c4d5000a06e40a1863b011a543cb5d94a702ce3ad20a1c4710332050a0dcc75902af09cc79d414f80ea3b840868fe680eb053c2ed84d5000a133c23a8b5f0bea2d1479888630032006c2318a2d0c4e275c2949255167601d442e8101264606e424f8a6523d2334c17486a904c205dc3ac8ea6829f3b8426a800520e200c43ac82612fde10640a74143809a13540028ad90c7647aa097c093015639649548e5d025e17d40238df5009a0712097c4d5099e397400286970bea11d45af85db0032011c5a2846310c6189c4eb9255167621740dc92b72646334c84b86a91852382472984711071024e055809302863964830906504be0a24097815703ca4eac16396b925a25e0ca9942c784463f0a0f2c4bf200607fca3941578d9617640ab412f896a12fc2688031012e3f8c097856f2d62129432a8657240625b43ba8bd9179a04b42e09576825f04bc0f2428989aa3f8c25d8f7284bf56fcbcf85db0202273c90781e48287024c72c81431dba070e7f1810d88e204320a1c09320ca02ac04990611cb23a742ed85ab21f604b4238804d097e00c496d8b8f110603b486792350385024e04980ab028505a618e95fa828703ec0a14147977e11a445f89908287051c0b4907109621344031809709aa11d4b8e8bbf0a52149c17f91f90696470408c862908925bac99c852d062608041ae814284031b2cb74416984be41c20a3d07309aa12ec7f38e5d028e011c2688063012e5e7c1924147a5e20a640a388050ffe2334442967302d24b6a0a3d2e3202504362f49366812702ac049810d095e12f410085190bea11d45af8f31003a006494382a5058e051c1448ed4828f17ec018882704e65a7c75b81472bae3aa2163cb5f0bea006423a8f310a32) (q (ReplayFast.packedGroup 6 0x4b6c01a84bf2622141c0f785fb00ce003402788a500a20a1c03a4051802e12fc0f785fb00ce11b401a93110a0e013c452953306d2025c006843900a20984905815500920632028c46d25b6221c3fc888b108222144168035097e07bc721823700e258141698073001e0a7c19681e300a2210c380404f802e023c891804f1e76098c7a7408f88da4b6c01a84bf2622141c0f785fb00ce0034068826100eb07fc731876f2afe4a7a027c4bf09a2018c236804f2219019e0068017011e01d407d810d2a16010c26a80051e9208dc0338ee481f7005cb8a808f1d2d03ae0068dfa80eb023c03a80eb09aa001400b8141001a03ec8918f48828308dc13180671df103ae00b97151d2d023e075808e81df003470840eb9eaa11b400b92db110621f4161806309a21354002965908ce236c291816501dd01d603a80eb09aa00140a084c11dc905060a0846d09b6221c3fc801709aa0014891814726b2405a0a3c0051dc905060068017021b00d426a800517c6381a075c0172e2a01d400681992e2a37ea03ac0d100c6134400b82c308da135400280eb00e903ee26a819280eb135403a40ebacb2119c46d852302ca2fc407740d188da005c25f92f1009f090414c9604801b005c26a8005001a013c06880fb097a0c32068c03508da4b6cb8a95cb110a098413495bb0ef63b6a027c00d002e013c06884bd021a03ac794410d806a11b426a80050bb64c4428396712fb103ae2e580ea81a31aac00b404f801a005c161803508da4b6cae5888504c256ec3bd876f03fe464a006c01709aa0014027800d01a203ee772846d09824d9c0338883058a4932068c46d09aa001401a95171d49003601a846d25b65c54ae5888504d21ffc74d8ee125823ca423692db110a1ffc87d812d110e1fe401a95cb04ca5c54161843909aa3174076931b02be004c0068ed6809f013c047c4d503a1013e23684bf009e3ca49618f54809f3d540c8846d002e4b6c44287ff21f6221c3fc888b0fd212fc0f7803526221bfc441808f086614242bd884f0c9a193c12089eb18ba013c0ff88e9118e191c44c85250866494c2e185630d324bb2064d14d02dd023693585f2802f3d3400d8017011a034406440d78d961dbcb6e85d90d2257042d085f12fd1034699284b7012e4aa403184d125e2236cb9592490552034414192bb015e062407390b3220e1ac4b6084a481a34c942689249255212dc43580d10322035c7ac84d100c65cac46d8189062e0c0c07393c906be4bc40a39059054e0b649cb40d7a5523d6499284b710d61344031972b11b64924068819103120c5c18180e706be4bc40a390590bb2035c16c82d7272d035e82c85cb0669034697882a9264a134492480632e56236c95484b710d600d423684d501a2035c0c493c9062e3fa412d86030da20bcc7f582612bdd035e0a993a3256e176c16b81ca81a34bc4154932509a2492495484b710d600d4236843901ae3f5c1808fe901a2110206bc15304a9034643a88cd13223faa064c08d002e006c06880c901f6035c08685cb097a03ae26a800508da03ac9df8261110a56ec3ff877b2fbe4c3a086c223006a11b40b787ff10de4c3c21f8441025a04ec28385fb2c36417207dc0c909aa001407d8e61097a172c9df81ff1cc503ee06496570bf60be2072c2ad25f5032626a8005019203ec7f580c901ae03ec23680e51fd903ee23695bf083e04042ed81cb025a5c6498740d78d9612f43b7846d03b617049df8c9b01d5032626a800508da035c25e803509b607bc9888507019238fc0ff8e40819317ec26a800509a212d404b82292b7e176c20f9671019209f4126820b0e1605dc73140c98192182472840d789aa035c26a80051c7e55746288e3481af018c00295bf2b66035a072c1ff1abd034600d8017011a0344236964b1cbe4eac17c94d30bf622143ff930f0276416479086091e8e230c0728f870562270c38d40e588da534c4429059006a21bc21f850704464de47c440d1ac963fa403192a92b7e56cc18a841f0bb64adc0e5812d1cbe4c3c3ff88852a5e41da046ce97011a005c00d846d009a0344b2a92bb1e510346026801b08da595404680170036039413d80fb08da547426080d126ea28ea072c01b002e02349d180e481f75e2c9e68fda81cb130401a93511e6903460b88f14811b005c00d846d09aa0394b208005097a034404680fb1d86534c2e5888513121ffc130930f2b7604ec3bd8ef881f711b4b2084bd006a54c4a9785fb110a222c18687ff1162098498796dd2b761dec07d8c771d8a3af43c5801e81f7172c9ec408d88da0134b2a808c81a311b4b2084bd096a00d4068830d09b64c4413088850a0e1ffcadd930f0ef6176c9648bb481a312f406840e59bea006c072804d08da595471b40e5802e006c07d84b5009a12f401a846d0bb6136c98888830a0e433c96491d91c4d02c68388075800a41ca00bc14f255201d4058814f0036005c0868f57097a0a0c25c80af11b64bc4154806309a2025421982190226129432496ef2e3a119c29a85c3277e24941554017816201d40a08f590162053c97882992b7e107c03195b309a2006c03a810d08da039425c8283242a6024040942301ae061482e801725ad0616153830b0e22170c1be40e580361354058814f00ea00d425f95bf083e0c5403195b325e21344236843901ca) (ReplayFast.packedGroup 6 0x1354005800300a60044020847700ba133c51689c90c4e0034047923122be037cafc80930aee149c686853f00aa1e4420594a0812743fc7f34073812a12ccb9c8072811f1354005800300a6003402e8477011e44ec918915f013643fc03682db02c607ec53c408f8016000c006805d08ee00445168093011e135400580530aee4abc3818a2081271354005800300a6003402e8477002228b487f8e3d011f02540978073a172045c9ed400d8022002c8708003801613540088005001a01fc0018ee2801b002c02e8477002228b429184cf00e60034bd88011011e000c188400d800613540088005001643fc83840038016024c03f8073239200340018eb8812702f4006c0930162003413c800b049e01cc260801108ee017451691c9008202ac29382af080e0d843c9835907d6170c0b284dd2d564c4a049c00b21fe3d52006c0930016472403980ef001a3f4401b982e81df055c0394093801643fc03991c92026024c7f340b180e602c400591c901de000c7f040ef84ea084a058c0b1017b002c03f90ff1dc102c600580b121fe415a058c00b239201cc260800b21fe3f9c6449302815714a446e819e80e7002c03996df00fe37ec00580732dbe01748ea80ab0b86004425e8483099e137444192c71c6d02ae03996df005300a472e4075876a5202039c00b090601cca8a824f0022023c01480411cba133c0a697ab261614e42e1870302c6085a039c00b09aa0044002804100e612cc2418ce922b101ce26a8011000a397c005808f005201fc72b801100e612f403a82b703b237e203ac75100ea23048788703288501d671a8e3b220501ce0058e031ce2393471e82710c0a05342919407283e1234441887d1fb100a687f800a8023002c87f8010803709b40064011802200a40054011811e006c7aa808f002201cc03a8feb001601fc05597b50a0e22a477240ab827a017423b8f0d1152141c86e849103ea118203ac08f1e5201cc00580752f6a141c09e8a2680eb002c03f808f002202ac7714073801601d470f800b00ea023c71b800b00ea01fc03940ab82920922047d1c9001500467aa80111fd6000c00580751cc1004600880031e510046005801100ea38dc039c5c3282e01cc441407588ee42e4bd793da80e705246fd406d80ba11dca0e400da90a1ffc44285d109ba121c244800c803713541ab4011a63a002a006c00b0082521409e934080173624006801b01620afc008800b001a3962008c00d00360b0c058865d09aa0904238847529ca2adc36a815f04b2215c38e8b450f3e075c5dd89a115ea0ca4595400b80e601142fa800d003602c4238800b0022130426d888512e611d485c8f4f2eb63d52008c0111dc20044005847101623a6c3a8806c8017023c00580b10cba01d2047c4b328dd01d6a6b8130802301cc02285f500ea018c25980450016025400889cd2f32446c18b8475069a42e4067808e802301d40318045001602540088475025e42e45df815d2b3226a4047c1f30059004603a84b300c6002c04a973908ea004485c8bbf2b3242ea008c4b32e720a140318045099e0254058800d00360b0c32e84d508ea0d3485c93db28322efcb8e83610c324ce4294852d0a665664980865b017a490c39f83b9214a23cc98480ef002101d605580b080171354058865d001a006c16186d5001601d404780f1097e03d4a24892d2cda0904b8140f58162003400d82c30cba09641208431189e03d477f40f181fa023eb6a800a80eb002c26a80b10cba003400d82c30daa023c07d807528920044106800d003602c48009095048211c413581de811f003400d80b10586197426a80f080170434005808f01f903d615093528017043426a80b10cba003400d82c30daa11d400880fb0016434408880f5048211c40ca826b20ad04463cf80b10cba1e1c7c184d501621974006801b05861b543a484711a21043626a80b10cba003400d82c30daa03c407e84d5001a02c432e801b05860834008407580ea004207ec00d1ee903ee26a80b10cba003400d82c30daa005a078c4d100c61b5404a8045096611d4225844d002205ec5df971d2672147429680f12212441c091822911e60c544e69739292e1cb2005d3db0a0e42e42fd800d003602c488d917904c204b45138f830c96495ca03800b1d8103d69ed8507217217ec05885c301e903be2e4811081d701ac53340d1a8424282058cd8900e603bc02285f500e603bc07580d101f63b8c07e8697025e1354058823b1f5903f606880eb1dc611c4026800d003651b483b40fb81d603441178ee281df003400d80d101d63b8c3b58e5e81d7003400d82c300e611d48f6824104b25c02068c07300c603ac068800d0036134416184752e3a2d14077825d13420cfc8d484d5002211c408486b3221903be03980eb001a006c23a84710482475a075c0d1001a006c26a82c30daa004425e85c909ba07fc83b40d1801a006c161807309aa0014121408f801a006c54d8883219e45dc76e40758086276c07e4073801a3d4200bc2c304824f1a006cd89006a005c5f180352c560032033c4bd02cd0036006801709aa019a038c19d14d5019e16197a880a300e496d8c9b2b9500360068d88809f00e4119400d81de448c00684bd08da135400284db110a21bc0a1400d809e448c00680172e2a063a027c00d002e5c54075400d88da))) (q (ReplayFast.packedGroup 6 0x2400280030016428473e80d1188200f40b6888d1f8220ac97a94312129003601b800d2f22023a006c013003600dc043808909aa00240028003001a40d2044c4d501aa0022043c0872f2200dc0474087811215dc01b801b0026130405984d500120014001800b00d25b9481a803d2e9a05b40434089806e006c00984d5001200140019025307a4222043d09507e2098c496929080b75bd47b14037810e5574009805b006d021e00d801300e7016c00840678072002426a846b2a5e54c447e88850bf609843ff95bb048a4c3c3b7877b0cde04ec01040378036402a00fc1d50059006e012801f3072006c047401f8036009400580092656004c26a8005307a394200dc0252aba007c01280130982006c01c85cb19ce55da00fc0252aba009400f8039002606442608009006e0ccc68582612d2a1dec05c403780121b2c2ec8204803f0094aae801b801601cc00440139e52004c033801b3072019c00d8087001603fc26a8009000a11ac7a4803926ce22143ff809d025a220c867888b1162545c219800309aa002c0038091003e10640e0816526d2404ca0d9252803f026c3dd85c90f16007c79f401b8982006c01b808701761374685957711060984867800b01fe04b400184d50016001c12387eb083207040b29369053244fc1744087800613540058007098202cc8b9933b02ca04b4989936708d2021c8bf406780ce0224c1c808f89aa00240028f488113019c00184d50016001c2ed95192aba002425a846b2a5e065c06488850ade1ffc09a8f3e80cf000c26a800b000e53f4a8c809b0982019c0449577025a450490740898006172483340678006135400580072a32002425a80ff0d9610943b780d72d7e45cc5b29053075e06ea00dc003201d004e009883f0035004e05980090006002c26a80072656004c23e914922fe00bc0338e0f010e327473140878016000c26a8007049603fc004932b000a1b2c2f391732676034c89f932102c1004e005800900061354003932b000a004c73e8e51007632740438e8e8027019c2ed8087002611ac04440138016002400184d5000e4cac0098e628113000c26a800b000e11f48bf80ff00124cac4b482e70a5228f446e83e91cc61e2c2e48d00810f000c26a800b000e002400286cb2c4210948b98dd72d6d01ce9958e4280cf002c004800309aa001c9958e58801b172c4fe40099eae0034004803900161354b87807300cd0026044800d010e01cc036800b00ae023c01f84d108fa11842948009022a2e84ac1800326663c6a004c00900063dd2004c089010e01cc03684d505861a5c36a82230011023e0449583001a021c00192131e810226005800309aa02c4043c0730006002c036807f1ebd01ce006968f00490106362840f13821f7a012c0031ea1003e193903c801b002c26a800d2e1e003c1958e96801f0034007802509aa002c0298f28804b021c012800b09aa5c3c0208073097a11ac04485c32c263c9c1958e9480e7002c01e93e1065e002c01e93e11fc101060128073097a11ac04485c3011e584c0204089897a11ac7a28f330b96584a039c02500161354b8780032872061c74b889d03150096005803d28763d7426a970f08d601cc127919d04f6597c096808901fe444c0128a3504121c54183899922e641746af888513de5f4c7b5408988d6023c7aa4073801611ac25e8f5d1eaa170cb098f3a801f003c006800b09aa5c3c71b832b1bf500a66a4800a801f002c6a4800d2eca000c218846b001611f4593400d8006002c014800d24e211f400780b71dba507c441800300b641841679064801f003c0059271007a512405b808900e5003e0059271000602dc76e941f110a20b400197ad001e00040494089a83e2234415888b1082172c005847d00ba000c1f896290462022407681a902da3a7205bc00b00061354058c2c300a63f8a014c003001a00a482380879646002a014c0030162411c00580b7000610c423e807f0052170ca108883010e3f5c77f8605258e05242679034810f00f402e847d16ae2d2404382e3288a343205dc0030b92170c85140b7a686002a058c00b007a000c7ae80b11fde12f480e9567283e172c302940724e2220caa2848d0c923bac43e908927ca22740d585ba8163002c7ae8003086200f426a807f2872061c0f68aa51fae172c55185d901761b442678d0c8127079c807408f8ea217fa039c00320a501b60018edc808304fc79340298006418200dc0031fc500460019046801b3964001c4d5002200147ab800b263a002c01490ff00da0034001801b1dc1000e00584d50006014c0148eb8801b002c0068011008200a46fa406d80063b64014c4d5002200a40028f568083133c4e4862700ba11dc5168041016100a600580110082023c01484cf001a457c8cc807304da343403685cb03f62b5a039c00b002200a487f805d08ee28b429184cf011e5ec4001904a80ab484c3fe90cf100a210413680f30472003c169819b016d00a6008800b08ee0174516800d012601cc04980110016133c4e48627001a017423b8a2d09aa000c02980412462457c06f95f9005215dc2938d0d0a7e01543b0840b19a5024e008800b099e2724313800d00ba11dc5168041012602c604a84b321724f6c30c829b023a28da049c011099e1354005800300a6010487f8d0d052e058c3818a88811f) (q (ReplayFast.packedGroup 6 0x34a003c0071ea100d604981c6800f3d5c01b8041000e00d403790f91e9900d67aa803521f2384c25690f70c06267443a887320a226ac87887492fa619ac096806c806b00d436384cb0bca13bc2568e10806b00d470897430c0611a4220886d219e53b47944041a7fa00da019c8bb0281004e36193ee801b13140b685c70ac62f9494740079b12003400381430026418ca7b852308f6133c01982bd1e5e5ec47b84033a8aa11ec04d84cf09522814a6c976728021a9c08e811680270034a7b852308f6001c2678013057a00cc79a97b11f0100ce15e945508f6133c25494010d4e047479a97691e41004e0a18007001a004ca7b85230862515423d86970c060af401980411e563c9c7998d1901b2016411c80f3098a158c284850b0ffa1d243a3857d2202073443e88c70b720a749404041899e013c02097b11ec5013ebd88f448067180c49586270136133c34b8577095250042eb86a70d520474bdf88a30de2015401992e3025a05643fe836901964b8c40289ab27ea21041399297009e044202acf272ed23c4a027c273138e08e402a829d2b9e22e4696402982da576a009c4cf29ee11ec36394d909e25a0c24a84a900260af42948d7f1a1a14e400e808b04a6237453285f90d72262c09586f90136029a009c47b29b212a424a86c72d0613c4267843129ee026c30180b50a5235fc6868539003a022c12988dd14ca17e435c898b0256458c0ad8a8a801b00a400d8051028610c400380130019010613989d101e50036301809b001a09cc87a40138286001c0a685290a4e148c674847d099e02d4006801125c613140b697b10ffa008443e804f002617340209298809f2d1436285d9081e1d7cb4d4007828e001a020c48d0b75001e0a18029003610c4020847d000e2d1402e803d21c501060288603029e11f45a28ce903aa01049a180068083001c495814d0a52133c23e9453168a33a402e803d015600b468680852b3214fc569804100ce0d743c3804f1a55053e23e8b4519d20754301892b029a0174003803d287231c20a1cd891ea200dc0a781431eae53dc15e852308f6133c0ab81611eaa5ec479441619a32200c41482bd28aa11ec25481a10bba1a9c08e8f290dea5da40b695db1f5d055ea7b82bd0a46133c23d815702bf5ec47954157a0960af4a2a84a903421a9c08e81111fbd053e01b8147828e36220a4c4ad1955051e9f58e1082875a9c01b404f8e961d4402740938126072a086c099021a31ca0a0c7490cc504de1419554826b528c25241318ca6001406884ab186e0a04ace80f1011e1c34942412f8ca6001426580bd1a05048e1368006823b0264be641179c2e25749eb8f1a822b04f47094111aed23e8a086c5710ae6509c41b40ffa2c2298207ec15104fe555200bc069002d03263cf80c881f71734b1240f58dd64e9a078c49f064503be18a81f8811f023c97340df96ba001206bc08f21d50356a59800481a7435c00240d18d7e0012064c697271d02f625897fc8177192c730409f80a2027c01240b984da014205bc2bb15d102c625384c908e64fb4275844d02ea536a049c0ed02ca00c495a408f89560012044c4cb0009021e3648f1080e721344918b7680db0984057400380066052033c00320a9016e0018e8280a3000c7bd404f800642aa01bc0031ea500a60018dc6804b000c8244021800641a200dc00320bd004e001906e8023000c7f2400f800641b2006c0031e85002e0018e668013000c74f40079cb6000e00184d503a20022001c07300161354001807f00a600942358f29135a3d540398007004a54bc44287ff261e04b425f803908d64c4428395310bf652e4130804f0016000c03f800909aa014412281e9241619bc010400789aa002c001807f00a601cc25f8009000a001c01c846b08fa5c74006953111fa17ec13089532dde091402d8fde801b002c003846b00e600e426a800300fe014c25f800d0886135c442886f239640844d68fd2801b002c00384d5000601fc0298073097e55740338fd2800f002c001807f0021000e03984bf001a135400580030586014c007803908d652e4a9795312622098479488850bf6141c4d6801b1dc1000e03984bf001a00dc001800f007200a4003805b1d75001e0058073006e003c001802908fa00e400680092a62065c2fd959b2736004a001c03700e60034007846b000601b44d6813680070034001980f1dc1000e00184d50016001c00695fe806f003401b800f1d32002c23e8073007200246289551002500de01b800e80e738440059271001a3a5a036c00d307d00de006818e801f01b4006c4d5001200147ac800f08d600dc150800d01661354004800500160aec23e8ae6806f00347a6401b8ffe4c3c096819100121354add824524161dbc9ff9780801f0034039800e801b003400d8025001e11ac3fd8f54801b002425a800d04fa035c00d80250072002ca9885fb08fa004a00dc00900164cac7084013801209f4005824f09aa0014a5880130415003e0078f288027187c17a8630801f002c6a4800d8026130400d80370b9600340448cd5011d00360098037001a006c04397910126003401b80130982135400480050016394481e800f007a1744a3892f502da2234a5f902c8127004c00d8037001a021c26a8009000a4244c079024810f135400480050006422485085d109aa) (ReplayFast.packedGroup 6 0x2f4055800100723ddc263816d245a522c08c4007a4ce0462001c0cb001e000c01b82cd28aa18947a68439000e3d647ad80731e51009e01380cd23c648e2010c0b90049003e0018439000e3d640018439000e00e400782bd28aa1894a7b852309921214028802102be3d8a010c4c700720a840108f3501563e02028c4c7000610e40038039001e0af4a2a862509523d3415080211e6a5da44268f21102204744669468804334644678f92801f027c0074011801a4e82001c05500a6004403b8055001a003c00d884d21fe202c01087ff115202aca428507000609b48e1805080ef009402acf51001a4e8401ac0351eae015401b85e500ee02d49fd84a71ea101560988055006e362408884c701323c5c79581fd02da463c7b1812d0276175c254856f0b4e4114064877320a1026604c8035006e362404e8f351e8e07f47c097a72f4a3dca04ec099006e36247948f3b03fa53b47aa880b2f4e21bc87b8f50813304446c48037006a0264026809d006a3d5a04ecaef0ffa433c9168f28813345145f38c6b1ee500d60988f4d0222362401b8035013a3d5423f80990d2e4c9c291944f1e51027601b86cd034100d601a807782623d3201ac03709561b3402780371b1204442638f2902da463c01a93fd2b7100d66c48f2903fa3d4401a80372b1a3d5201ac03700aa362408884c7006a01dc04e8f8d113a452c8c74077826201547d14035826201547d18281006e1b346c48031006a0264050954908d20a6403b4035806e1b3402a8d891f1a0d6c0fe880b0ffe21bc06c8034826304c47a881111b1200dc0998b8716f63cea099c04d006232bc7ab4131822236248bb89cb101901566c4813112de1ff201ac0371b120444263930f00aa04b42f2841908de00d2098cd8900625c94097c0411ea904662b19522822f12ac6554111801a3d62055d2bf01561ff207fd26108c103d60068fea81e7192c01940bd890a35fa055c87d219e131c2e3856302da0acca95928e81431b34990409d8d9a548204cc6cd299501ee840963c80db5f3c033404784e6181486480a2805f13140b6806d29d90036003800d006e132ca324029951a0ed45b2400d9e52011c0038037001a132c04c813d1ea900367948047000e00dc23f84cb001a22a42838e2b005e206a006c007006e132c0068099267e00a403d409988fe129c1e7407b9f0a3c7c08b8f62805300340238007006e11fc07a802901a63e02014c16d098a001c99f807b231e02844018829013237bc0148dd48133026425384810a2a147467491e30cb500360238007006e5324006809d098a22748c78d84813b011c055800d006e001c253847f09961b1c27485c129924cfc2b180f31b0a00c404e880321e2161c2838c23017a3fa2079c563000e129c26586c709d21704a648d850062469c3a48fec8157003401b800708fe132c36394011fcd003601b8047000e11fc00680aa817b194c05e400d800e1b1c26588a9001a141c3fe8e2b005e4afa055c00708fe132c3639401299213140b6918f1b25011e0038037267e11fc02380ab025a03cca68804527b642e44d485070a2a17ec13080ff1fce04e479c8f2d166e480479a40ff800e4f6c28390b909963f9c08c8f35025a001c4d482610bf62cdc7f640ab808e02ac0798007006e4cfc79c8007006e03fc7c6847f29a204c4799889d02222284059818727b6145428384a7099617145e0858d0e9a3cd45c3812f04b25e540ae8b748223433c9d78d8481ff00dc003933f1fda001c01b847f01fe034c7f440ff800e11fca6893db0a2a14747f38563217217ecbe988a7135604440a580ff2c3a462207fc749012a129c2658659094a15cc07f8fd304ce162a088c00708fe53447f390b90bf626a41308c0681e7011c71b40ab808e001c01b847f2e8638da023c007006e4cfc23f84cb008e02ac09680f329a201149ed90b91352141c2fd82611eaa04cc09f8f251e322cdc9008f2081e711fc25383cf0b0102ae0798111000e00dc26580aa825f025432980d1051604d404740ab88fe02aa088c04701e615dc059818702da268a079c047000e00dc99f847f099603cc09794d1026204446f78dd5022e3682098c045012a129c26593dd2a7e0574a378b9b2ffe4562097c47f094e0f3c70d41178052224c41240f3800e11fc26586c72e86500470d4047808e04b40038037267e11fc26580f3027e384402293dd27b642e44d485070a2a17ec13081172c8a046482c4117822e53b440589ef17823d6a08bcb371b3103ce003803701ea3d52023c007006e03d499f847f01e604bc00384cb008e02ae9ed8507022d011e00384a7099604c406984ed022e38742838e2b1846011c4318259015625ac56387491cc504c604c8007094e132c36381411c3a194c8fc85710ae6046409894d51845050600688a12fa63882006d0cf10fa0034159412f800e00dc240850701e611fc26581178b8e158c2c392c7114103ce003803701ea03cc003933f08fe386cba18dc9022341d4a76880f105200a47b140f589964be2079c007006e120428e851508fe001c09784a701ea03fc108409381221314be8809281b31dec11640cb857a014a006c649001902aec018bb0814f11e42af4093886645ba019cc1b006501b62e38d3880bb03444d240598956269202acf332ed23c7a027c5e51925001e003800508f2)))) (q (q (ReplayFast.packedGroup 6 0x25603180008127025c0004009801213aa048c17901ed01b6a7192f1094e4c9c239806d10b502360ee8366810f130c08c408581e2189caba93188103025c26684a480f702040c183df018501de2668c0e80431c143be400b8042002a038c1af214901b69fd974f0a5a308a033c49f093641340bc8023018604ac1ef907a80b7018c46d8bbf2e56039c0c44059863a017cbb7404d8f16192c26185770ac617143a48a47149634ec02689f91a59012e2378a28801313242688008808b038c63e87ab193d003e2a09782800b0014022950b000a019c88d800f0002019c00284cd09725382008c3e726b9003e33d94de800b000425c865d012a001432b804b00ce13348919301094a1ce400786932dc60a0c03680d120ba004412c979500b2416c3c58173186631843d885e51895016600080050096019c89186570972025426684a52602003cb7180d100221a4c141979504b21974036842d1fc2530455a400f801e0012025c65709720a2c3b28693001f448cab54005800a003c53d8066802f52ac1b383e10189003e0028001099a43a40008005099a16c4002800114f61334043905d2246003c4ee92f713d24e8c50585df02a60064068825925a619fc27997950b4a01ec2a388d4801f0014000800f01a25c82007c0012246001453d979504b21334043842d20ba539c25c809500b6003c252801700324cd42cb859103a617347f04017899a0234279400faf2a096482e842d0bae127c266932909de19bc89588d4800b01640008037000a194c24d84b900b6003c0259044801f448c329800f002e370a007c001288219c40074017a0b60b0c03482590482028400b86c920b9016e969879d07ce030a02cc001006e001432a865309365c5ca08950b0296006427980bf0be6039c9838466800b016403380c7000212e404a84d1094a5c5c00280630aea44bc37380f9260e18b40b480c480b3000425c8095099a448c252805b0dce1bb42b8808500ee415c04880710c420164b714071897200042668095094a016c37386ed0ae2021403b9057012213b4006912300220964bca8070812313fc37686e70002448c26686c901a2254482e80110f2a0964bca85c50122139c07f409197022aa40e94089aede017c0c488e2810b000426697172a1600642f9831d01121b3404240898516448c25c86210d1d021626680d12edd01de25c80950002133425286cd25160292008c001099a277c9ee932b00ae27c40088113011901ce00089cd0ae901c6273928b0bc615343ca842d0366417202dc4b9012a000426684a51e9e50440a5857480b3022432980d5133a166c090403b90fa240a01ac7230841006e88d801a802b0054245810a8003000474b400b8016048c02d402f958a0b2c56e400980020022008d15300ae4f7401e81ad130e020a007c4cd0fcd00362668a48800301047aa8091006e0004256800f0222131c006940d002200bc7a3932b238e0a0c09b86cd1b0e3d0409694ed0866158c2e38c20805f04443258011000200dc006940d098e003c256809102da00d47a084330126494c01788a12812403201ac47f1afe01647a5402f8022000401b800d281a35446c3401180e200dc088800f0ac6171c00894ed1016204c437802f0076192c10d80350bc624a201dd1a31ee500be088800f0ac60044017878b00e200dc006847f007635fc7c44011802200ec0388f568077003401b800108fe35fc007816d0222131c25680591eb50046007816d0ac601c401b800d0222131c048803b1ea200dc000800d1aa201c408884c701223d5c0088f4e8077158c6ca8d8f0c96182c219803b109e2054456886d02321104bbd8d9880e300dc000800d095a012e36689a4806b158c088800f005e024c3c58f76801b003c0b685c70222131c0068037000202cc7a682a124e605ac40788af0232012c01a85e3016d00d682e82bb03222a640c38c8312ce00d42cf807115c9012e0078f4d022205b4939880f1052171c0008037288212149ee803d04c204b40d280ed010a022c02582310b6900463258751002100ce25693fa801f000401b814900e619740068033006e0004256809d00ee011422593270a5a324c3698531089a17ec07a809f1fbe192c150824122ee003c40588110f1225cc4209117136e0b4203bc0991b0a3f8c07a80730c9601da04ec479006d00ce01b8479000200dca0680730cba03d400684ad012a35fc2648229013a00cc02280b08067192c32e90031fae10c43c58a55006502760008037281a192c32e843312f20272039cfe900e6000401b84c908f23f7c366933080e700dc23c80f5013e45dc40788af1022233401b8fe9059a01cc7f640a18f162b2204fc0991b4d027660d88bb2db23ce204cc03727d6000202cc05910fa046203bc091086643dc929886c807300e489090f6809b2054427890311920132039c563006e1324263878b16ee17143128bd70b71016645088bb2db22fb45e040018002384202ac03700a71b3402c40518c964412026c69f0c5e1ed2008c4332506004201cc603222d00d60a5917a802309c4334400f809a0a843514001800200d2001ca092c1d000601b93fd057a1214006800100061324a7b97b31e6d000e000800d1f05000600180012a12550c7c08be71e8900060088001000602f415e8f391e5e5424aa184331e6a3f5c07940018006) (q (ReplayFast.packedGroup 6 0x1b4a007c47f0002018c00084cd094e13b400784f32e9e5c740004049a6320002023c001001a309c51a976e808b0004006805880730004030821f09e5007e0068315063210ba008c0930002526400880c2801f000423f8c23001e348200ac291001b000400f806d006e1334b56800d016a3d5a006c001001a098401b806d099a03bc03a8015007246d412688c308020bf42bc974f14664a4a01cc001001a007c01c803700da1334a3296ca802b0004006806d006e1334a3296ad17a6007a006c001006e13340369465003e026c0068045016a0054907800100920056000801f008a01b405a8037099a02f4a3290650002007c022807f1b1200c405187fd100a26ac03680b5006e133407794650bca01d400684c30c96495c02385fb137246d446b8165002a3e7423c93fd11865a14bbc8fbe802b432c00a959e809304b40368037099a03bc2f2807519950116000806d006e1334b568f56807300040368037099a5ab4a3290628067352c5f7401f803e00dc2568033134a000446d84cd001a026427381b100b500ce00f8033006d007e00f80551cbd007e0008037099a01b4a328093000200dc03680750cba02f426680ef001a01bc367879b00fa0b7c16c801f095a503403b80fd013202dc0468787036246d47ad8f4f0cba10c43a584e1008a2d4419e8271041e180c807401f800200dc03786cf017a003403f8d890176007c73f8e8f1c6610ccb1a401f800201f414c806d017a01fc6c4801f00721d243a5804900a2232443790f71cde055473c40499cea05547454039800201b4adf807d017a02ec14c807f1b12025c04080391c3d007e000806d2b7e01f405e80bb053201fc6c4801f0092025c01c93f11cf900e6000807f1b1200e402896cd1192234c46140979f62199c73e88bb10fe0142024c001003e01b4adf803700ea01bc03e82d905be197405e86cf0f36003403f8d8906be01245d3833d0676072c2ef80810f0e3132040c65d016241f2024ce6f007239d200fc00100da00dc03788db02fa56fc031807d05b20b7c26680ef0e861d2c72b8001001a01fcae183bd05fa52ac024801e80fb4bc4000407580021334072406f806e5484036401f81261bac37480cf003d01b601b800d00a700041809318801f003c000404d8256025c092403599fa00d43d887ad19d500d667687b31a9d003601b8001009a1b3c2f1800d0069013600080bd00da00040498075009a020423c9511018e027403e80bd0f3601bc02984cd01de01fc031885f2632236c97894570c6e18b488385390a6e104c37286e911861df402480b3225a00b409682d902360ef203ec00108f254440378081009a01d4029809d099a03bc69080bd09e2031c3cd885f11b64bc431b862d220e0b6416f86e50dd2230c3be807d2ac20bd4054406f88f20004040804d00ea1334029809d2a221e1c05c80c5017a13c4063806f0f3603340bc80c305be0322066c00100ea0134040951100a61e1c05c80c700de1d2c18740c98e960b6402297ef1cb9031600080c5099a03bc05e9107028901be000807f1b12424c0378e70818b00040298075009a0204a8880b90bca0312063c00100fe3624851806f1d1903163c381630e060c3cab88603151502e605e806d0001020623c80810001013623c8001009a020626684ad01de536499884eb013202dc08980812dde051205bc001099a02fc061801905b2431a026c0010aee00d4029885f25521334077862d0dca1ba43be92f1221211e4a2b806d009a4c6429c88db00c6179403a807f1b1202dc23780b90cc202ca05bc0010aee00d4029885f25521334077862d0dca1ba43be92f1221211e4a2b806d009a4c6429c852d11b6018c2f2807500fe362405c80b30cc2180c05b858319ed02e62bb9779061d02ce0008093099a0294077809d063e01fc6c4841311860124016810f023606fc055ca8301d629da026c001099a029404e80ef063e0004a488577006a014c026885f25e20c6c984404d8002524447780010156524404e8035017a01d4266805301de0134883885e809b000402682df25e10136000879b25e20a640008d2100fe362442f84790c4a013403780b9016641f44618be88173429c801864b09861a8446792c0809b398c3a480b7009a39f205bc46f0c063422059c749008902c601c8e60806b000426680a5013a03bc36785e3006a02da055c00102f2179446b4075a7fa014c83880ab013602cc05c80358002178c26686cf09de124c0528053013a03bc52782b100460c7c207803505de01d405840b9800202cc2f186cf099a029404e80ef016f0c7c2078723237d02ce00080ab0aee014c04e84cd01de01fc6c480b3016e04f49608803105202e42e080bd0f36217c98c88db0c5a14dc0b286e50dd2069c3be83ed185241e205ed2a9000102e605980b700a6027400092a90f3641e42e980b916a502de0298fe88157014c0558fe90167000426680a5013a03bc0bc85e511b102ae029809d01661b3c36380b70f36397cb6b85770f0e3e2482c80ab07ea33d405cc78b1f0d02de000805305ca0b7c2798019218e397a059c053136a397a058c2f105de502c14a40ab8e9a1d2482c40a58002017c0c080be800f130c00389fe81431534110409f91b6000204ec001099a0ab40c180c280fb01f430196ae813300042569335181202ba04bc3a123b5) (ReplayFast.packedGroup 6 0x1a201ac0ab015a008c03a93090245007601b805900ae030c090807701ce041400e80ad0252134cb5a806b011500c601b80590f3e00bc00d83ab01e200a409b867f00a100a601b80291925006e0208001005e00dc02c879f0162006c07c88e70f0e12ac0788029814203a200dc03700b21e7c00d8029095a0042014c01b0f3e00bc01b8059002212ac04e401b80821e7c00080b100361c0c0b180e480371e7c00080b1006e00a4385806b010600dc00d8025095a016400283f300f609043e940298f3e0004066401b807a006a000c02f006e1e7c2f28079000203e408c80ec8003010403c803700861794017800f00b21e7c071800119f200a407883b500622a4c3d58a88806300dc2f281cb038e01b495b806100ea0a6408080430122032c5e48031011d00a603c80370bca01643cf802916c200d409b80988053010401b800f008601e42f28001005e038c67c80590f3e03b4008809901d612ac06283470e420cf400a87990dd2186c91b80750d5e00a203cc041006e010c06585e5005e003c04f8079072a038c0678cf9015101e6017879f006e016407e85e501460b8407c8343023201e406585e50176041a08cc059002212ac256809c813f06bc04f40eb81d6026207fc3fb00a903e602088e719661e1a059c3e9016601fa078d42d051a01fa076c0ed16422c7c3d18b1481db03b45b687b116a503b63d287ab16a103965498a810f4a2a42071c28b010502b6020812d2445023e01b8043001e03ac3c58e7c80d700e41a3809301c2025a017c037011e2b840178acf0f4a1eac3d48adb15be2b5c56e91510aa2139c035402f811e2b84017803700b21e7c04d804906820d0c0358add0f4e2b6c2738ad6811f00dc02c879f002200bc01b80590f3e2b6c27180ad159e023c04d834100d502b6020803715b6139456b84ab0f661ec456e80ed15bd01ae5348aaf15a201ac045402f808200dc00780590f3e010c04880ad15c2262c04c8011018a03ac255916515be08fc20a83b9159e0ce419e87af005d02b63c480ad0bca00da067c06f2fea033c037849900ed00a658d80290f622d32018c031107902be1d680b0815b2b5c57087a70f561e8c56e8acf0fa22b7a00bc017077d02a605680bb14ed029e120869c811b018402b92ff146a0ce4046409b81fa02a2024c0fd0091010e08b80cb08de17940578093068a0d1c0568043025a026c0f08507014d02be06580bb08de11e455b40ad81260d1452d409b832238dc07281372a41024e01c808c8107010c01b405380aa2b243d287a9158e2b1406380208087020c0218052810705247ab800f0faa10c40418f510102009412082c8810712b402c8057007a01dc0739335015a020cae840538016026c863803d004a09040408aae80370484095400b8016014c07182610035014e0058261095a431c89280af007a00947ab938b02a2052c029400b801603fc0498f5704da009407040939cbe002c007811101fe024c070c05900ae030c090803f020a01da049c0930245002609080088127189407840178126005a06dc33903ee52ea041c31701c2036c07c808303d6046209bc07d0d5a048a09ac0a501820c7a099c315062602d2061c05900ae030a098c10f008d04160958895026101a60348104811b01a4046408180d20202098d1971b1104aea308d888107020c6c4408b81163622090c4851b11032e0658d88807b00f46c4403f807e362202bc0571b110436342810c80f701ec09041158afe0242084cbdf012103c605d88b681db1ee488e40e980b213b2041c057010502ee1208024811f0f74024c33f015100ae08a80ba804b00ac03e8069004a024421c8049024611e407880d30d5a020421894910a6e4d3a015c025005612ac23c808e819b02c4614402b812a009402c80e700fa024421c80f127fa012409184790ce61ab431386b3002613c407685e50a6e014c06680e902562ea400e802b187a0422095c0ed004a5a0c0748787025604a41cc8220825703a41d6822081e30094072c47901c90336237809081334e7ca56807e812302640078024811f03c4072408981a2023a021c043019900060488000801b003404480008127024c0ee407b80f60002092c00d2ede0002091c85f0001005e00b800080cf019c0004085810a0002005c00d0015032e00680ca8243024cb18411d812604d208ac00d0229046e006963c8233024c006821c8223003410a410f801a287a085c00d2101040e0498c7281ff00343e340fda13e000207cc093232103de04988f681eb003443040f3a09a000206bc0d7000103c686a800081df4e9400040ed801a4142075d7990001037606e800081cf5cac00040e5801a597400040e38002003408140d9801a4cdc00040d59dd20002067d5bd00010336112800081930034a4440c781264c02062d2fd0001030606080008187443400040bf83060002030c0610001017e02f8000817b003473440bb801a3d8a05cc093094902de0068f66816b003415c40b3856a0002058c00d085902a6006842e81470034214409d801a0a4a04dc00d051d02660069046804b00340124097801a095a046c00d04b9015e02b80008103003412c402d812600b203fc0c3000101de05f800080eb13cc000406f82f20002036c17f0001018e0068e6c80b7003471c4059899a000202aca6d162201ac55a4051801a))) (q (q (ReplayFast.packedGroup 5 0x401b800f00b2001400d80f5005e015c03b81651e52001c00e8003827a000c987401d8082001c000800501ea0054794802f006e002c3a1812101a600ac73040078082005400080051e52002c01b802f01ea1d0c003801d0242034a003c001001604f401b805900ae01dc0b2812101a6001a017c0151e5200dc000800b095601740208001000a03d42e9802507f600dc00a800f00361e7c017801f01b100be01b804b16290016020803700b2000400584ab018e0054130879f218e55540028019015e205c1b4807523b62bc2003c007016d00ae01b805900ae01dc0b280fb0076021a00ec041002a1d0c01b8059004a018c02d80bd00ae01dc0158165000d006e084900e802b000413080370f3e005400d81512aa9006e01b80010086003c08b8110802b01040218261001e01644a887870956013c06386770cde279c05c811d00e603cc97f85d4802301640084001803a00bc00d80e3000200dc02c879f006200f40088099131612ac05980150f32038437186e900a204dc03240518956124c071800f00b2032404d804907460d0423c80ab015a186c9db403d80620074000803700b21e7c614809b00920d0434e80bb006b04840454031803a00bc00d8001006e01643cf8021006a014c01880ed01ca15442a6803d01ce015c012806b00a100f6020803700b2038c0ad80a5063e00e40458055007a0092018c04100a600d43cf803700b20004010801d005e006c0718011013212ac06080b3002a04d418f815b00be00c403a8077040607c407b4053808200d4017801b01c6000401b80590f3e16040298099016604d2029c03700b2000401a879f0042007407685510a9a014c070808b0072025a029c041006e0164017801b01c600042c080a5025a00d43cf8021003a014c01c80db01aa0c7c1dd83df00fd014e01280370f3e01640008021003a03b42a6855100a3015401ec3fb1e5100d6020879f006e01640008021003a00bc00d80e3001e0d1c1a4833d006a04b433083bb131603b42a6808b08de02ec55b403580820cf418983150f3e00dc02c800100420074017801b01c600c40ad803501da153408f84e5007a034433880b9016a044c03f403d80820d1c1a4808b006e1e7c02c80210176014a01ac33d0e420d1c189879f006e0164017801b01c6003c00880990f3212ac37480150c3648dc03a86b3024500c63cf83bb13160392010c34301350076020801b005e0e7c1da83ab01c6000401b80590f3e03c40188493003a008454682210b02029409380bf006a02ec561403580720d1c18f402180821e7c01b805901e2124c255801d09ca138c0bb806b00421ba401a80dd0692) (ReplayFast.packedGroup 4 0x160008261006e000c02c879f001612ac0448615002200340028019040e01d403b81250266001c00f810b035e03cc00b40078f3e1c94003400d8f3e00dc000800b0956004400182610112016401c8941024a015c049833f18510016020803700b2000c0008261001602242559125001e1e7c002812500ae28cc01282f5001a03f419b811b0146026c03f83a5008601bc67c83d0801b1e7c01b8011000f000c6144005808200dc02c8003000209840058089008a1e7c25580110c1e1854892800f00c20c5407781cf005a1c94013800500865fdc67c80b90cda44b40388032800b00dc0b480ee80070004130803700b20014005800700c2030401c8003039e003402340038f3e001c18a9169002a007c01b8039063a000400584ab0022000c1308005224a00fc0128069044205dc27380ff1c6d003602c84ab018e0bdca1395b50205001e02080370002002c2558059018e1e7c1308005003a25ac3868011002a0434003800d01fa00a200ec0df011a0492003c0d1010a035a001c037002a1d0c02c8007004a3ca400e812f0006174c0de81650ac2159403b807f0046013478a401d808200dc0079061000e009400a8f29006e1d0c00780590ba604f496081bd100615842b288292c1e059403b807f004601347d34007806e0384002c041002a)) (q (ReplayFast.packedGroup 3 0x340248021014d0036012879f006e000400584ab0022000c0028c2901da15342a880810482015456387a51591001e00780430016006cb8b8115201d001602080030002098401b800f00b21e7c8928005002a010c00584ab01121a4c008865700ce023400e807500ee039c01c8131041600fc17a8cf9000e003200ac037002a005c00c8075003f000c0008261006e01643cf800b095602240088133013630a200bc00500060004130803700b2002c04480470072007200ac0050002098401b879f00d60bd4105400d800600dc5b0912d09ce06c40da80aa800f010401b805900ee000c007804301e606dc0d78cf912e1) (ReplayFast.packedGroup 2 0x6e000402c8095024611e403e822b00260492000cf5b006e016400082610006002c2558089001a015c06180e7021e001401a85510011001601b8001000a001c006801f01850036012879f006e000400584ab0022000c002800700b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42318 : (runProg 6 (evenMask 217) (s42318,get4 s42318 0) p42318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h47 h52 h56 h72 h74 h85 h99 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s42318 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z7451,(R u1 Z3 1)⟩,⟨Z925,(R Z4538 u56 56),Z925,Z925⟩,⟨Z1629,Z5257,Z1629,Z1629⟩,⟨(R u52 Z2552 52),Z6891,(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨Z187,Z3670,Z7640,Z187⟩,⟨Z1136,(R (R Z4757 u8 8) u72 72),Z1136,Z1136⟩,⟨Z1857,(R Z5469 u56 56),Z1857,Z1857⟩,⟨Z2795,Z7010,Z2795,Z2795⟩⟩,⟨⟨(R u108 Z610 108),Z3886,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1351,(R (R Z4839 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u121 Z2106 121),Z5773,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),Z7135,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z761,Z4222,Z761,Z761⟩,⟨Z1512,Z5076,Z1512,Z1512⟩,⟨Z2345,Z6747,Z2345,Z2345⟩,⟨Z3207,(R (R Z7280 u10 10) u74 74),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3443,Z7506,(R u65 Z24 65)⟩,⟨(R u91 Z970 91),Z4590,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1650,Z5352,Z1650,Z1650⟩,⟨(R Z2591 u116 116),(R (R Z6916 u10 10) u74 74),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3742,Z7757,(R (R Z271 u8 8) u38 38)⟩,⟨Z1158,(R (R Z4776 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u101 Z1902 101),(R Z5528 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2829 u56 56),(R (R Z7047 u10 10) u74 74),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z663,(R (R Z4014 u8 8) u72 72),Z663,Z663⟩,⟨Z1394,(R (R Z4858 u8 8) u72 72),Z1394,Z1394⟩,⟨(R Z2168 u74 74),(R Z5812 u56 56),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u108 Z3094 108),(R (R Z7185 u10 10) u74 74),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z793,Z4290,Z793,Z793⟩,⟨Z1536,Z5100,Z1536,Z1536⟩,⟨Z2376,Z6773,Z2376,Z2376⟩,⟨Z3265,Z7318,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3550,Z7565,(R u65 Z65 65)⟩,⟨(R u52 Z1008 52),(R Z4659 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1735 u38 38),Z5388,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2667 52),Z6945,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z349 u72 72),Z3814,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1200 u85 85),(R (R Z4794 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1962 37),(R Z5648 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2889,Z7076,Z2889,Z2889⟩⟩,⟨⟨Z691,Z4078,Z691,Z691⟩,⟨(R u91 Z1426 91),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2260 108),(R Z5857 u56 56),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3155,(R (R Z7205 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨(R Z824 u72 72),Z4390,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1552,Z5141,Z1552,Z1552⟩,⟨Z2435,(R (R Z6806 u21 21) u85 85),Z2435,Z2435⟩,⟨Z3297,Z7360,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R (R Z7591 u21 21) u85 85),(R u65 Z126 65)⟩,⟨Z1095,Z4722,Z1095,Z1095⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5417,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2771,(R (R Z6969 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R u91 Z550 91),Z3859,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1238,(R (R Z4812 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2042,Z5735,Z2042,Z2042⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7101 u21 21) u85 85),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R Z722 u74 74),Z4146,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z4896 u8 8) u72 72),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2276,Z6720,Z2276,Z2276⟩,⟨Z3188,(R (R Z7230 u10 10) u74 74),Z3188,Z3188⟩⟩,⟨⟨Z901,Z4470,Z901,Z901⟩,⟨(R u91 Z1591 91),(R Z5174 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2477,Z6840,Z2477,Z2477⟩,⟨Z3316,(R (R Z7412 u21 21) u85 85),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3382,Z7478,(R u1 Z7 1)⟩,⟨Z930,Z4554,Z930,Z930⟩,⟨Z1635,Z5282,Z1635,Z1635⟩,⟨(R u52 Z2557 52),Z6900,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨Z191,Z3692,Z7650,Z191⟩,⟨Z1140,(R (R Z4761 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u37 Z1880 37),Z5488,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2799,Z7024,Z2799,Z2799⟩⟩,⟨⟨Z621,(R (R Z3974 u8 8) u72 72),Z621,Z621⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R (R Z4845 u8 8) u56 56) u72 72),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2122,Z5777,Z2122,Z2122⟩,⟨(R u121 Z2975 121),Z7161,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z773 u111 111),Z4242,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1516,Z5082,Z1516,Z1516⟩,⟨(R Z2353 u38 38),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3211,(R (R Z7291 u10 10) u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,Z7516,(R u65 Z29 65)⟩,⟨(R u91 Z979 91),(R Z4606 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,Z5366,Z1654,Z1654⟩,⟨(R u99 Z2636 99),Z6920,(R u99 Z2636 99),(R u99 Z2636 99)⟩⟩,⟨⟨(R Z294 u72 72),Z3749,Z7806,(R Z294 u72 72)⟩,⟨Z1180,(R (R Z4781 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u101 Z1933 101),(R Z5568 u56 56),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2837,Z7054,Z2837,Z2837⟩⟩,⟨⟨Z669,(R (R Z4023 u8 8) u72 72),Z669,Z669⟩,⟨(R u27 Z1398 27),(R (R (R Z4864 u8 8) u56 56) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 (R u99 Z2205 99) 108),Z5840,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,⟨(R u57 Z3106 57),(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4310,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1540,Z5120,Z1540,Z1540⟩,⟨Z2380,Z6781,Z2380,Z2380⟩,⟨Z3271,(R (R Z7324 u21 21) u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3570,(R (R Z7570 u21 21) u85 85),(R Z87 u74 74)⟩,⟨Z1018,Z4670,Z1018,Z1018⟩,⟨(R Z1759 u97 97),Z5401,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2700,Z6949,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z443 65),Z3820,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1206,(R (R Z4798 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u101 (R u99 Z1985 99) 101),Z5674,(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,⟨Z2899,Z7083,Z2899,Z2899⟩⟩,⟨⟨Z701,Z4094,Z701,Z701⟩,⟨(R u91 Z1430 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2264 108),Z5862,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3172,(R (R Z7213 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨(R Z828 u72 72),(R Z4406 u56 56),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1559 27),Z5147,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u47 Z2443 47),(R (R Z6812 u21 21) u85 85),(R u47 Z2443 47),(R u47 Z2443 47)⟩,⟨Z3302,Z7376,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z141,Z3619,(R (R Z7606 u21 21) u85 85),Z141⟩,⟨Z1109,(R (R Z4736 u8 8) u72 72),Z1109,Z1109⟩,⟨Z1818,(R Z5439 u56 56),Z1818,Z1818⟩,⟨(R Z2778 u38 38),Z6976,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z558 91),Z3863,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1248 u72 72),(R (R Z4819 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2058,Z5741,Z2058,Z2058⟩,⟨(R u121 Z2939 121),Z7107,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u47 Z728 47),Z4166,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1500,(R (R Z4901 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6730,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨Z3195,(R (R Z7238 u10 10) u74 74),Z3195,Z3195⟩⟩,⟨⟨Z909,Z4486,Z909,Z909⟩,⟨(R u91 Z1598 91),Z5180,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2481,Z6857,Z2481,Z2481⟩,⟨Z3326,(R (R Z7420 u21 21) u85 85),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R (R Z7493 u21 21) u85 85),(R u1 Z11 1)⟩,⟨Z934,Z4566,Z934,Z934⟩,⟨Z1642,(R Z5308 u56 56),Z1642,Z1642⟩,⟨Z2577,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z2577,Z2577⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3708,Z7676,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1144 u85 85),(R (R Z4766 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1889 101),Z5493,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2803,(R (R Z7037 u10 10) u74 74),Z2803,Z2803⟩⟩,⟨⟨Z647,(R (R Z3987 u8 8) u72 72),Z647,Z647⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4849 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z5784 u56 56),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2979 121),(R (R Z7173 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z777,Z4258,Z777,Z777⟩,⟨Z1520,Z5089,Z1520,Z1520⟩,⟨Z2359,(R (R Z6756 u10 10) u74 74),Z2359,Z2359⟩,⟨Z3246,Z7297,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,Z7525,(R u1 Z36 1)⟩,⟨Z989,Z4626,Z989,Z989⟩,⟨Z1658,Z5371,Z1658,Z1658⟩,⟨(R u52 Z2650 52),Z6930,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z298,Z3756,Z298,Z298⟩,⟨Z1184,(R (R Z4786 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u101 Z1937 101),(R Z5594 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2845,Z7058,Z2845,Z2845⟩⟩,⟨⟨Z674,(R (R (R Z4034 u8 8) u56 56) u72 72),Z674,Z674⟩,⟨(R u27 Z1402 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2252 108),(R Z5847 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3136 121),(R (R Z7194 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z807,Z4342,Z807,Z807⟩,⟨Z1544,Z5128,Z1544,Z1544⟩,⟨(R u47 Z2389 47),Z6790,(R u47 Z2389 47),(R u47 Z2389 47)⟩,⟨Z3280,Z7332,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R (R Z7577 u21 21) u85 85),(R u1 Z91 1)⟩,⟨Z1029,Z4686,Z1029,Z1029⟩,⟨(R Z1763 u97 97),Z5405,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2722 u21 21),Z6957,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4803 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 (R u99 Z1997 99) 101),Z5696,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,⟨(R Z2906 u116 116),Z7089,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z711,Z4114,Z711,Z711⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z4887 u8 8) u72 72),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u108 Z2268 108),(R Z5870 u56 56),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3178,(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),Z3178,Z3178⟩⟩,⟨⟨(R u65 Z866 65),Z4430,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z5154,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2450,Z6819,Z2450,Z2450⟩,⟨Z3308,(R (R Z7398 u21 21) u85 85),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3635,(R (R Z7620 u21 21) u85 85),(R Z164 u8 8)⟩,⟨Z1113,(R (R (R Z4747 u8 8) u56 56) u72 72),Z1113,Z1113⟩,⟨(R u52 Z1837 52),Z5452,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2783,Z6986,Z2783,Z2783⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3874,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1252 u72 72),(R (R Z4826 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2062 u72 72),Z5750,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2946,Z7115,Z2946,Z2946⟩⟩,⟨⟨(R u47 Z739 47),Z4182,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1504,(R Z5038 u56 56),Z1504,Z1504⟩,⟨(R u101 Z2320 101),Z6734,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3199,(R (R Z7251 u10 10) u74 74),Z3199,Z3199⟩⟩,⟨⟨Z914,Z4510,Z914,Z914⟩,⟨Z1620,(R Z5188 u56 56),Z1620,Z1620⟩,⟨(R u121 Z2519 121),Z6882,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3339,Z7426,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R (R Z7500 u21 21) u85 85),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),(R Z4575 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1646,Z5320,Z1646,Z1646⟩,⟨Z2587,(R (R Z6909 u10 10) u74 74),Z2587,Z2587⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3718,Z7721,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1148,(R (R Z4770 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1895 101),(R Z5505 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2817,(R (R Z7041 u10 10) u74 74),Z2817,Z2817⟩⟩,⟨⟨Z654,(R (R Z4002 u8 8) u72 72),Z654,Z654⟩,⟨(R u91 Z1387 91),(R (R Z4854 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2154 108),(R Z5803 u56 56),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2998,(R (R Z7177 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z784,Z4274,Z784,Z784⟩,⟨Z1530,Z5093,Z1530,Z1530⟩,⟨Z2367,(R (R Z6763 u10 10) u74 74),Z2367,Z2367⟩,⟨(R (R Z3260 u111 111) u123 123),Z7308,(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3539,Z7545,(R u1 Z42 1)⟩,⟨(R u52 Z1002 52),Z4646,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1712,(R Z5378 u56 56),Z1712,Z1712⟩,⟨(R u52 Z2657 52),Z6934,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z323 u8 8),Z3805,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1196 u85 85),(R (R Z4790 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1941 101),Z5607,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2856,(R (R Z7069 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨Z681,(R (R Z4046 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1422 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2256 108),Z5851,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3143 121),(R (R Z7201 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z815,Z4362,Z815,Z815⟩,⟨Z1548,(R Z5134 u56 56),Z1548,Z1548⟩,⟨(R u47 Z2403 47),Z6795,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3291,Z7347,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3593,(R (R Z7585 u21 21) u85 85),(R u65 Z116 65)⟩,⟨(R Z1038 u116 116),(R Z4710 u56 56),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u99 Z1800 99),(R Z5413 u56 56),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u101 Z2738 101),(R (R Z6961 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3840,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1231,(R (R Z4807 u8 8) u72 72),Z1231,Z1231⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5704 u56 56),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2911 u116 116),(R (R Z7095 u21 21) u85 85),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R Z718 u74 74),Z4130,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1477,(R (R Z4891 u8 8) u72 72),Z1477,Z1477⟩,⟨(R u108 Z2272 108),Z6716,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3183,(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),Z3183,Z3183⟩⟩,⟨⟨Z887,Z4450,Z887,Z887⟩,⟨(R u91 Z1584 91),Z5163,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2473 108),Z6827,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3312,Z7405,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z176,Z3661,(R (R Z7631 u21 21) u85 85),Z176⟩,⟨Z1132,(R (R Z4753 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u108 (R u99 Z1849 99) 108),(R Z5460 u56 56),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2791,Z6995,Z2791,Z2791⟩⟩,⟨⟨(R u108 Z598 108),Z3880,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R (R Z4834 u8 8) u56 56) u72 72),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u121 Z2093 121),(R Z5757 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),Z7126,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z752,Z4206,Z752,Z752⟩,⟨Z1508,Z5066,Z1508,Z1508⟩,⟨Z2332,Z6738,Z2332,Z2332⟩,⟨Z3203,(R (R Z7266 u10 10) u74 74),Z3203,Z3203⟩⟩,⟨⟨Z921,Z4522,Z921,Z921⟩,⟨Z1625,(R Z5204 u56 56),Z1625,Z1625⟩,⟨(R Z2537 u97 97),Z6887,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3353,Z7438,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,Z7452,(R u1 Z4 1)⟩,⟨Z926,Z4542,Z926,Z926⟩,⟨Z1630,Z5261,Z1630,Z1630⟩,⟨(R u52 Z2553 52),Z6895,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R Z188 u72 72),Z3689,Z7644,(R Z188 u72 72)⟩,⟨Z1137,(R (R Z4758 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u108 Z1859 108),(R Z5477 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2796,Z7013,Z2796,Z2796⟩⟩,⟨⟨(R u108 Z611 108),Z3887,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z4840 u8 8) u72 72),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u121 Z2109 121),Z5774,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2956 57),Z7136,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z764,Z4226,Z764,Z764⟩,⟨Z1513,Z5078,Z1513,Z1513⟩,⟨Z2348,(R (R Z6748 u10 10) u74 74),Z2348,Z2348⟩,⟨Z3208,(R (R Z7281 u10 10) u74 74),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3456,Z7509,(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4594,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1651,Z5354,Z1651,Z1651⟩,⟨(R Z2593 u116 116),Z6917,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3743,Z7758,(R Z272 u38 38)⟩,⟨Z1167,(R (R Z4777 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u101 Z1903 101),(R Z5538 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2830 u56 56),(R (R Z7050 u10 10) u74 74),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z665,(R (R Z4018 u8 8) u72 72),Z665,Z665⟩,⟨(R u27 Z1395 27),(R (R Z4860 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2170,(R Z5813 u56 56),Z2170,Z2170⟩,⟨(R u108 Z3097 108),(R (R Z7186 u10 10) u74 74),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z796,Z4294,Z796,Z796⟩,⟨Z1537,(R Z5111 u56 56),Z1537,Z1537⟩,⟨Z2377,Z6778,Z2377,Z2377⟩,⟨Z3267,(R (R Z7320 u21 21) u85 85),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z7566,(R u65 Z67 65)⟩,⟨(R u52 Z1009 52),Z4662,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1737 u38 38),Z5397,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u52 Z2669 52) u56 56),(R (R Z6946 u21 21) u85 85),(R (R u52 Z2669 52) u56 56),(R (R u52 Z2669 52) u56 56)⟩⟩,⟨⟨(R Z350 u72 72),Z3816,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1201,(R (R (R Z4795 u8 8) u56 56) u72 72),Z1201,Z1201⟩,⟨(R u47 (R u37 Z1972 37) 47),(R Z5649 u56 56),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨Z2893,Z7080,Z2893,Z2893⟩⟩,⟨⟨(R Z694 u10 10),Z4082,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1427 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2261 108),(R Z5859 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3158,(R (R Z7207 u10 10) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z825 u72 72),Z4394,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1553,Z5142,Z1553,Z1553⟩,⟨(R u47 Z2437 47),(R (R Z6807 u21 21) u85 85),(R u47 Z2437 47),(R u47 Z2437 47)⟩,⟨Z3299,Z7361,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3614,(R (R Z7594 u21 21) u85 85),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1106,Z4726,Z1106,Z1106⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5431,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6970 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3860,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1240,(R (R Z4814 u8 8) u72 72),Z1240,Z1240⟩,⟨Z2049,Z5736,Z2049,Z2049⟩,⟨(R u121 Z2931 121),(R (R Z7104 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4150,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1496 u89 89),(R (R (R Z4898 u8 8) u56 56) u72 72),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6721,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨Z3192,(R (R Z7232 u10 10) u74 74),Z3192,Z3192⟩⟩,⟨⟨Z904,Z4474,Z904,Z904⟩,⟨(R u91 Z1592 91),Z5175,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2478 108),Z6842,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3319,(R (R Z7413 u21 21) u85 85),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3384,(R (R Z7489 u21 21) u85 85),(R u1 Z8 1)⟩,⟨Z931,Z4558,Z931,Z931⟩,⟨Z1636,(R Z5294 u56 56),Z1636,Z1636⟩,⟨Z2560,(R (R Z6901 u10 10) u74 74),Z2560,Z2560⟩⟩,⟨⟨(R Z192 u72 72),Z3694,Z7661,(R Z192 u72 72)⟩,⟨Z1141,(R (R Z4762 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1882 37),(R Z5490 u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2800,Z7025,Z2800,Z2800⟩⟩,⟨⟨Z640,(R (R Z3978 u8 8) u72 72),Z640,Z640⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z4846 u8 8) u72 72),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2134,(R Z5779 u56 56),Z2134,Z2134⟩,⟨(R u121 Z2976 121),Z7162,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z774 u111 111),Z4246,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1517,(R Z5084 u56 56),Z1517,Z1517⟩,⟨(R Z2354 u38 38),(R (R Z6752 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u47 Z3219 47),(R (R Z7292 u10 10) u74 74),(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3475,Z7519,(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z4614,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,Z5367,Z1655,Z1655⟩,⟨(R u99 Z2639 99),Z6921,(R u99 Z2639 99),(R u99 Z2639 99)⟩⟩,⟨⟨(R Z295 u72 72),Z3750,Z7807,(R Z295 u72 72)⟩,⟨Z1181,(R (R Z4782 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u101 Z1934 101),(R Z5582 u56 56),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2838,(R (R Z7055 u21 21) u85 85),Z2838,Z2838⟩⟩,⟨⟨Z670,(R (R Z4026 u8 8) u72 72),Z670,Z670⟩,⟨(R u27 Z1399 27),(R (R Z4865 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u99 Z2211 99),Z5841,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u57 Z3112 57),(R (R Z7190 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4318,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1541,(R Z5123 u56 56),Z1541,Z1541⟩,⟨Z2381,Z6782,Z2381,Z2381⟩,⟨Z3274,(R (R Z7326 u21 21) u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R (R Z7572 u21 21) u85 85),Z88⟩,⟨Z1021,Z4671,Z1021,Z1021⟩,⟨(R Z1760 u97 97),Z5402,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u37 Z2703 37),Z6951,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1212,(R (R Z4800 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u101 Z1987 101),(R Z5676 u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2900,Z7084,Z2900,Z2900⟩⟩,⟨⟨Z705,Z4098,Z705,Z705⟩,⟨Z1446,(R (R Z4884 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u108 Z2265 108),(R Z5863 u56 56),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3173,(R (R Z7214 u10 10) u74 74),Z3173,Z3173⟩⟩,⟨⟨(R Z829 u72 72),Z4414,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1560 27),Z5150,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u47 Z2444 47),(R (R Z6815 u21 21) u85 85),(R u47 Z2444 47),(R u47 Z2444 47)⟩,⟨Z3303,Z7385,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z161,Z3620,(R (R Z7609 u21 21) u85 85),Z161⟩,⟨Z1110,(R (R Z4737 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u52 Z1830 52),Z5441,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6979,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,⟨Z1249,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1249,Z1249⟩,⟨(R Z2059 u72 72),(R Z5747 u56 56),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2940 121),Z7108,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z729,Z4170,Z729,Z729⟩,⟨Z1501,(R (R Z4902 u8 8) u72 72),Z1501,Z1501⟩,⟨(R u101 Z2307 101),(R (R Z6731 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3196,(R (R Z7242 u10 10) u74 74),Z3196,Z3196⟩⟩,⟨⟨Z910,Z4494,Z910,Z910⟩,⟨Z1603,Z5181,Z1603,Z1603⟩,⟨(R Z2485 u111 111),Z6862,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨Z3331,(R (R Z7421 u21 21) u85 85),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R (R Z7495 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z935,Z4570,Z935,Z935⟩,⟨Z1643,(R Z5309 u56 56),Z1643,Z1643⟩,⟨Z2584,(R (R Z6905 u10 10) u74 74),Z2584,Z2584⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3710,Z7691,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1145 u85 85),(R (R Z4767 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1891 101),Z5496,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2804,(R (R Z7038 u10 10) u74 74),Z2804,Z2804⟩⟩,⟨⟨Z648,(R (R Z3990 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1379 91),(R (R Z4850 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2144 108),(R Z5785 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2980 121),(R (R Z7174 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z778,Z4262,Z778,Z778⟩,⟨Z1527,Z5090,Z1527,Z1527⟩,⟨Z2361,(R (R Z6758 u10 10) u74 74),Z2361,Z2361⟩,⟨Z3252,Z7301,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,Z7528,(R u1 Z38 1)⟩,⟨Z992,Z4630,Z992,Z992⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5372,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2651 52),Z6931,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z300,Z3757,Z300,Z300⟩,⟨Z1193,(R (R Z4787 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u101 Z1938 101),Z5596,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2850,Z7060,Z2850,Z2850⟩⟩,⟨⟨Z675,(R (R (R Z4035 u8 8) u56 56) u72 72),Z675,Z675⟩,⟨(R u27 Z1403 27),(R (R Z4870 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2253 108),(R Z5848 u56 56),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3137 121),(R (R Z7196 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z809,Z4346,Z809,Z809⟩,⟨Z1545,Z5129,Z1545,Z1545⟩,⟨(R u47 Z2392 47),Z6791,(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨Z3283,Z7333,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,(R (R Z7578 u21 21) u85 85),(R u1 Z99 1)⟩,⟨Z1032,Z4690,Z1032,Z1032⟩,⟨(R u99 Z1796 99),(R Z5408 u56 56),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u101 Z2729 101),Z6958,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3833,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4804 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2000 101),(R Z5698 u56 56),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2907 u116 116),Z7092,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z712,Z4118,Z712,Z712⟩,⟨(R Z1470 u25 25),(R (R Z4888 u8 8) u72 72),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2269 108),(R Z5871 u56 56),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3180,(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u65 Z872 65),Z4438,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1570 27),Z5155,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2451,Z6821,Z2451,Z2451⟩,⟨Z3309,Z7399,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3637,(R (R Z7621 u21 21) u85 85),(R Z166 u8 8)⟩,⟨Z1114,(R (R Z4749 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u99 Z1845 99),Z5453,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2784,Z6989,Z2784,Z2784⟩⟩,⟨⟨(R Z590 u44 44),Z3875,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1253 u72 72),(R (R Z4827 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2063 u72 72),Z5751,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨(R u57 Z2947 57),Z7116,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u47 Z742 47),Z4186,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1505,(R Z5053 u56 56),Z1505,Z1505⟩,⟨(R u101 Z2322 101),(R (R Z6735 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3200,(R (R Z7254 u10 10) u74 74),Z3200,Z3200⟩⟩,⟨⟨Z916,Z4514,Z916,Z916⟩,⟨Z1621,(R Z5189 u56 56),Z1621,Z1621⟩,⟨(R u121 Z2525 121),Z6883,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3341,Z7428,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,Z7501,(R u65 Z20 65)⟩,⟨(R u27 Z954 27),Z4582,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1647,Z5341,Z1647,Z1647⟩,⟨(R Z2588 u116 116),(R (R Z6911 u10 10) u74 74),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z247,Z3719,Z7742,Z247⟩,⟨Z1154,(R (R Z4772 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u101 Z1896 101),Z5506,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2821,(R (R Z7042 u10 10) u74 74),Z2821,Z2821⟩⟩,⟨⟨Z656,(R (R Z4006 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1388 91),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2155 108),Z5805,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3052,(R (R Z7178 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z787,Z4278,Z787,Z787⟩,⟨Z1532,Z5095,Z1532,Z1532⟩,⟨Z2369,Z6765,Z2369,Z2369⟩,⟨(R (R Z3262 u111 111) u123 123),Z7309,(R (R Z3262 u111 111) u123 123),(R (R Z3262 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,Z7554,(R u1 Z45 1)⟩,⟨Z1003,Z4650,Z1003,Z1003⟩,⟨Z1726,Z5379,Z1726,Z1726⟩,⟨(R u52 Z2661 52),Z6935,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R Z324 u8 8),Z3810,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1197 u85 85),(R (R Z4791 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1958,(R Z5613 u56 56),Z1958,Z1958⟩,⟨Z2858,Z7070,Z2858,Z2858⟩⟩,⟨⟨Z685,Z4058,Z685,Z685⟩,⟨(R u91 Z1423 91),(R (R Z4875 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2257 108),Z5852,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3144 121),(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z816,Z4366,Z816,Z816⟩,⟨Z1549,Z5136,Z1549,Z1549⟩,⟨(R u47 Z2404 47),Z6796,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3293,Z7351,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3594,(R (R Z7586 u21 21) u85 85),(R u65 Z117 65)⟩,⟨(R Z1039 u116 116),(R Z4714 u56 56),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u99 Z1801 99),(R Z5414 u56 56),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u101 Z2740 101),(R (R Z6963 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3841,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1232,(R (R (R Z4809 u8 8) u56 56) u72 72),Z1232,Z1232⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5713 u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2915 57),(R (R Z7096 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4134,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1483,(R (R Z4892 u8 8) u72 72),Z1483,Z1483⟩,⟨(R u108 Z2273 108),Z6717,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3184,(R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z894,(R Z4454 u56 56),Z894,Z894⟩,⟨(R u91 Z1585 91),Z5165,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2474 108),Z6829,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3313,Z7408,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z181,Z3663,(R (R Z7632 u21 21) u85 85),Z181⟩,⟨Z1133,(R (R Z4754 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u99 Z1851 99),Z5461,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2792,Z6998,Z2792,Z2792⟩⟩,⟨⟨(R u108 Z600 108),Z3881,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z4836 u8 8) u72 72),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R u121 Z2096 121),Z5759,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2952 57),Z7129,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z753,Z4210,Z753,Z753⟩,⟨Z1509,(R Z5069 u56 56),Z1509,Z1509⟩,⟨Z2336,Z6742,Z2336,Z2336⟩,⟨Z3204,(R (R Z7269 u10 10) u74 74),Z3204,Z3204⟩⟩,⟨⟨Z922,Z4526,Z922,Z922⟩,⟨Z1626,Z5214,Z1626,Z1626⟩,⟨Z2541,(R (R Z6888 u21 21) u85 85),Z2541,Z2541⟩,⟨Z3359,Z7445,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,Z7467,(R u1 Z5 1)⟩,⟨Z927,Z4546,Z927,Z927⟩,⟨Z1632,(R Z5264 u56 56),Z1632,Z1632⟩,⟨(R u52 Z2554 52),Z6898,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R Z189 u72 72),Z3690,Z7646,(R Z189 u72 72)⟩,⟨Z1138,(R (R Z4759 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u108 Z1862 108),Z5481,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2797,Z7014,Z2797,Z2797⟩⟩,⟨⟨(R Z612 u74 74),Z3890,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1355 u89 89),(R (R Z4842 u8 8) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2112 u97 97),(R Z5775 u56 56),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2973 121),Z7146,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z771,Z4230,Z771,Z771⟩,⟨Z1514,Z5079,Z1514,Z1514⟩,⟨(R Z2350 u38 38),(R (R Z6749 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3209,(R (R Z7282 u10 10) u74 74),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,Z7510,(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z4598,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,(R Z5359 u56 56),Z1652,Z1652⟩,⟨Z2594,Z6918,Z2594,Z2594⟩⟩,⟨⟨Z290,Z3746,Z7767,Z290⟩,⟨Z1168,(R (R Z4778 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u101 (R Z1904 u97 97) 101),(R Z5547 u56 56),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨(R Z2831 u56 56),(R (R Z7051 u10 10) u74 74),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z666,(R (R Z4021 u8 8) u72 72),Z666,Z666⟩,⟨(R u27 Z1396 27),(R (R Z4861 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R (R Z2194 u35 35) u44 44) u59 59),(R Z5819 u56 56),(R (R (R Z2194 u35 35) u44 44) u59 59),(R (R (R Z2194 u35 35) u44 44) u59 59)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7187 u10 10) u74 74),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨(R Z799 u8 8),(R Z4298 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1538,Z5115,Z1538,Z1538⟩,⟨Z2378,Z6779,Z2378,Z2378⟩,⟨Z3268,(R (R Z7321 u21 21) u85 85),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R (R Z7567 u21 21) u85 85),(R u65 Z68 65)⟩,⟨Z1010,Z4666,Z1010,Z1010⟩,⟨Z1752,(R Z5399 u56 56),Z1752,Z1752⟩,⟨(R (R u52 Z2670 52) u56 56),Z6947,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨Z352,Z3817,Z352,Z352⟩,⟨Z1202,(R (R Z4796 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u47 (R u37 Z1973 37) 47),(R Z5659 u56 56),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨Z2894,Z7081,Z2894,Z2894⟩⟩,⟨⟨Z699,Z4086,Z699,Z699⟩,⟨(R u91 Z1428 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2262 108),Z5860,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3161,(R (R Z7209 u10 10) u74 74),Z3161,Z3161⟩⟩,⟨⟨Z826,Z4398,Z826,Z826⟩,⟨(R u27 Z1554 27),(R Z5144 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u47 Z2438 47),(R (R Z6808 u21 21) u85 85),(R u47 Z2438 47),(R u47 Z2438 47)⟩,⟨Z3300,Z7371,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3615,(R (R Z7595 u21 21) u85 85),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1107,Z4730,Z1107,Z1107⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5432,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6972,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3861,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1242,(R (R Z4815 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2051,Z5737,Z2051,Z2051⟩,⟨(R u121 Z2932 121),(R (R Z7105 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R (R Z4899 u8 8) u56 56) u72 72),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u37 Z2285 37),Z6725,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3193,(R (R Z7235 u10 10) u74 74),Z3193,Z3193⟩⟩,⟨⟨Z905,Z4478,Z905,Z905⟩,⟨(R u91 Z1596 91),Z5177,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2479 108),Z6846,(R u108 Z2479 108),(R u108 Z2479 108)⟩,⟨Z3321,(R (R Z7415 u21 21) u85 85),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R (R Z7490 u21 21) u85 85),(R u1 Z9 1)⟩,⟨Z932,Z4562,Z932,Z932⟩,⟨Z1640,Z5297,Z1640,Z1640⟩,⟨Z2573,(R (R Z6902 u10 10) u74 74),Z2573,Z2573⟩⟩,⟨⟨(R Z193 u72 72),Z3696,Z7665,(R Z193 u72 72)⟩,⟨(R Z1142 u85 85),(R (R (R Z4764 u8 8) u56 56) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1885 37),Z5491,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2801,Z7026,Z2801,Z2801⟩⟩,⟨⟨Z643,(R (R Z3982 u8 8) u72 72),Z643,Z643⟩,⟨(R u27 Z1363 27),(R (R Z4847 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2138 u44 44),Z5780,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2977 121),Z7170,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z775 u111 111),Z4250,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1518,Z5085,Z1518,Z1518⟩,⟨(R Z2355 u38 38),(R (R Z6753 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3233 u59 59),(R (R Z7294 u21 21) u85 85),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3489,Z7520,(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z982 91),Z4618,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,(R Z5369 u56 56),Z1656,Z1656⟩,⟨(R (R Z2642 u116 116) u123 123),Z6922,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R Z296 u72 72),Z3752,Z7817,(R Z296 u72 72)⟩,⟨Z1182,(R (R Z4783 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u101 Z1935 101),(R Z5583 u56 56),(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2839,Z7056,Z2839,Z2839⟩⟩,⟨⟨Z671,(R (R Z4030 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1400 27),(R (R Z4866 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2250 108),Z5842,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3118 57),(R (R Z7191 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z804,Z4322,Z804,Z804⟩,⟨Z1542,Z5125,Z1542,Z1542⟩,⟨(R u47 Z2386 47),Z6783,(R u47 Z2386 47),(R u47 Z2386 47)⟩,⟨Z3276,(R (R Z7329 u21 21) u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,(R (R Z7575 u21 21) u85 85),(R u1 Z89 1)⟩,⟨Z1026,Z4674,Z1026,Z1026⟩,⟨(R Z1761 u97 97),Z5403,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u37 Z2712 37),Z6953,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3824,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4801 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1988 101),Z5677,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2901,Z7085,Z2901,Z2901⟩⟩,⟨⟨Z706,Z4102,Z706,Z706⟩,⟨Z1447,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1447,Z1447⟩,⟨(R u108 Z2266 108),(R Z5864 u56 56),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3174,(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),Z3174,Z3174⟩⟩,⟨⟨(R u1 Z840 1),Z4422,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1564 27),Z5151,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u47 Z2445 47),(R (R Z6816 u21 21) u85 85),(R u47 Z2445 47),(R u47 Z2445 47)⟩,⟨Z3304,Z7386,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3632,(R (R Z7610 u21 21) u85 85),(R Z162 u8 8)⟩,⟨Z1111,(R (R Z4740 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1831,Z5443,Z1831,Z1831⟩,⟨Z2780,Z6980,Z2780,Z2780⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨(R Z1250 u72 72),(R (R Z4823 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2060 u72 72),(R Z5748 u56 56),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2942 121),Z7110,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u47 Z733 47),(R Z4174 u56 56),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1502,(R (R Z4903 u8 8) u72 72),Z1502,Z1502⟩,⟨(R u101 Z2310 101),Z6732,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3197,(R (R Z7246 u10 10) u74 74),Z3197,Z3197⟩⟩,⟨⟨Z911,(R Z4498 u56 56),Z911,Z911⟩,⟨Z1606,(R Z5183 u56 56),Z1606,Z1606⟩,⟨Z2488,Z6872,Z2488,Z2488⟩,⟨Z3333,(R (R Z7422 u21 21) u85 85),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3403,(R (R Z7498 u21 21) u85 85),(R u1 Z16 1)⟩,⟨Z936,(R Z4573 u56 56),Z936,Z936⟩,⟨Z1644,Z5312,Z1644,Z1644⟩,⟨Z2585,(R (R Z6906 u10 10) u74 74),Z2585,Z2585⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3713,Z7695,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1146 u85 85),(R (R Z4768 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1892 101),(R Z5503 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2805,(R (R Z7039 u10 10) u74 74),Z2805,Z2805⟩⟩,⟨⟨Z650,(R (R Z3994 u8 8) u72 72),Z650,Z650⟩,⟨(R u91 Z1380 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2145 108),Z5796,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2981 121),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z780,Z4266,Z780,Z780⟩,⟨Z1528,Z5091,Z1528,Z1528⟩,⟨Z2362,(R (R Z6761 u10 10) u74 74),Z2362,Z2362⟩,⟨(R (R Z3258 u111 111) u123 123),Z7304,(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,Z7529,(R u1 Z39 1)⟩,⟨(R u52 Z999 52),(R Z4634 u56 56),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5376,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2655 52),Z6932,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z321 u8 8),Z3763,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1194,(R (R Z4788 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u101 Z1939 101),(R Z5604 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2853,Z7065,Z2853,Z2853⟩⟩,⟨⟨Z679,(R (R Z4038 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1404 27),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2254 108),(R Z5849 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3138 121),(R (R Z7199 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z810,Z4350,Z810,Z810⟩,⟨Z1546,Z5131,Z1546,Z1546⟩,⟨(R u47 Z2398 47),Z6792,(R u47 Z2398 47),(R u47 Z2398 47)⟩,⟨(R Z3285 u56 56),Z7337,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R (R Z7580 u21 21) u85 85),(R u1 Z100 1)⟩,⟨Z1036,Z4691,Z1036,Z1036⟩,⟨(R u99 Z1797 99),Z5409,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u101 Z2732 101),(R (R Z6959 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3835,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1228,(R (R Z4805 u8 8) u72 72),Z1228,Z1228⟩,⟨Z2011,(R Z5702 u56 56),Z2011,Z2011⟩,⟨(R Z2908 u116 116),Z7093,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z713,Z4122,Z713,Z713⟩,⟨(R (R Z1472 u21 21) u25 25),(R (R Z4889 u8 8) u72 72),(R (R Z1472 u21 21) u25 25),(R (R Z1472 u21 21) u25 25)⟩,⟨(R u108 Z2270 108),Z6713,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3181,(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4442,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u27 Z1572 27),Z5159,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2455,Z6823,Z2455,Z2455⟩,⟨Z3310,Z7400,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3639,(R (R Z7622 u21 21) u85 85),(R Z167 u8 8)⟩,⟨Z1115,(R (R Z4751 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u108 (R u99 Z1846 99) 108),Z5457,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2786,Z6990,Z2786,Z2786⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3876,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1307,(R (R Z4828 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u57 Z2067 57),Z5752,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2949 57),Z7118,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u47 Z744 47),Z4190,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1506,Z5057,Z1506,Z1506⟩,⟨(R Z2325 u111 111),Z6736,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3201,(R (R Z7255 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨Z918,Z4515,Z918,Z918⟩,⟨Z1622,Z5191,Z1622,Z1622⟩,⟨(R u121 Z2529 121),(R (R Z6884 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3351,Z7432,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,Z7502,(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4583,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1648,Z5346,Z1648,Z1648⟩,⟨(R Z2589 u116 116),(R (R Z6914 u10 10) u74 74),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3722,Z7747,(R (R Z269 u8 8) u38 38)⟩,⟨Z1156,(R (R Z4773 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u101 Z1897 101),Z5507,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2824,(R (R Z7043 u10 10) u74 74),Z2824,Z2824⟩⟩,⟨⟨Z657,(R (R Z4010 u8 8) u72 72),Z657,Z657⟩,⟨(R u91 Z1390 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2157 108),(R Z5807 u56 56),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z3075 u44 44) u59 59),(R (R Z7180 u10 10) u74 74),(R (R Z3075 u44 44) u59 59),(R (R Z3075 u44 44) u59 59)⟩⟩,⟨⟨Z789,Z4282,Z789,Z789⟩,⟨Z1533,Z5096,Z1533,Z1533⟩,⟨Z2371,(R (R Z6766 u21 21) u85 85),Z2371,Z2371⟩,⟨(R (R Z3263 u111 111) u123 123),Z7310,(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,Z7555,(R u65 Z62 65)⟩,⟨(R u52 Z1005 52),Z4654,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1733 u38 38),Z5383,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2662 52),Z6940,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R Z347 u72 72),Z3811,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1198 u85 85),(R (R Z4792 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),(R Z5634 u56 56),(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,⟨Z2887,Z7071,Z2887,Z2887⟩⟩,⟨⟨Z686,Z4062,Z686,Z686⟩,⟨(R u91 Z1424 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2258 108),(R Z5853 u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3149 121),(R (R Z7203 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z819,Z4370,Z819,Z819⟩,⟨Z1550,Z5138,Z1550,Z1550⟩,⟨(R u47 Z2406 47),Z6800,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3294,Z7354,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3595,(R (R Z7587 u21 21) u85 85),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1040 u116 116),(R Z4717 u56 56),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u99 Z1811 99),Z5415,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2753,(R (R Z6965 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z546 91),Z3854,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1234,(R (R Z4810 u8 8) u72 72),Z1234,Z1234⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5732,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2917 57),(R (R Z7097 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4138,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1489,(R (R Z4893 u8 8) u72 72),Z1489,Z1489⟩,⟨(R u108 Z2274 108),(R (R Z6718 u21 21) u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3186,(R (R Z7227 u10 10) u74 74),Z3186,Z3186⟩⟩,⟨⟨Z896,Z4462,Z896,Z896⟩,⟨(R u91 Z1586 91),Z5171,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2475,Z6833,Z2475,Z2475⟩,⟨Z3314,Z7410,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z182,Z3666,Z7633,Z182⟩,⟨Z1134,(R (R Z4755 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u108 (R u99 Z1853 99) 108),Z5462,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨Z2793,Z6999,Z2793,Z2793⟩⟩,⟨⟨Z608,Z3882,Z608,Z608⟩,⟨Z1344,(R (R Z4837 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u121 Z2100 121),Z5768,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),Z7131,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z755,Z4214,Z755,Z755⟩,⟨Z1510,Z5072,Z1510,Z1510⟩,⟨Z2341,Z6745,Z2341,Z2341⟩,⟨Z3205,(R (R Z7270 u10 10) u74 74),Z3205,Z3205⟩⟩,⟨⟨Z923,Z4530,Z923,Z923⟩,⟨Z1627,Z5215,Z1627,Z1627⟩,⟨(R u52 Z2544 52),Z6889,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3372,Z7447,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3380,Z7476,(R u1 Z6 1)⟩,⟨Z929,Z4550,Z929,Z929⟩,⟨Z1634,(R Z5281 u56 56),Z1634,Z1634⟩,⟨(R u52 Z2555 52),Z6899,(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R Z190 u72 72),Z3691,Z7649,(R Z190 u72 72)⟩,⟨Z1139,(R (R Z4760 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u37 Z1879 37),Z5487,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2798,Z7015,Z2798,Z2798⟩⟩,⟨⟨Z618,Z3891,Z618,Z618⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z4843 u8 8) u72 72),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2117,Z5776,Z2117,Z2117⟩,⟨(R u121 Z2974 121),Z7151,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z772 u111 111),Z4234,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1515,Z5081,Z1515,Z1515⟩,⟨(R Z2351 u38 38),(R (R Z6750 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3210,(R (R Z7290 u10 10) u74 74),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3470,Z7512,(R u65 Z28 65)⟩,⟨(R u91 Z977 91),Z4602,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,Z5361,Z1653,Z1653⟩,⟨(R u99 Z2632 99),(R (R Z6919 u21 21) u85 85),(R u99 Z2632 99),(R u99 Z2632 99)⟩⟩,⟨⟨Z293,Z3747,Z7768,Z293⟩,⟨(R Z1170 u21 21),(R (R (R Z4780 u8 8) u56 56) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1932 101),(R Z5555 u56 56),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2833,(R (R Z7052 u10 10) u74 74),Z2833,Z2833⟩⟩,⟨⟨Z668,(R (R Z4022 u8 8) u72 72),Z668,Z668⟩,⟨(R u27 Z1397 27),(R (R Z4862 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 (R u99 Z2198 99) 108),(R Z5834 u56 56),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,⟨Z3105,(R (R Z7188 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨(R Z801 u8 8),Z4306,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1539,Z5116,Z1539,Z1539⟩,⟨Z2379,(R (R Z6780 u21 21) u85 85),Z2379,Z2379⟩,⟨Z3270,(R (R Z7322 u21 21) u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R (R Z7568 u21 21) u85 85),(R u65 Z71 65)⟩,⟨Z1016,Z4669,Z1016,Z1016⟩,⟨Z1755,Z5400,Z1755,Z1755⟩,⟨(R (R u52 Z2672 52) u56 56),Z6948,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3818,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1203,(R (R Z4797 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u37 Z1974 37),Z5661,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2895,(R (R Z7082 u21 21) u85 85),Z2895,Z2895⟩⟩,⟨⟨Z700,Z4090,Z700,Z700⟩,⟨(R u91 Z1429 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2263 108),Z5861,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3166,(R (R Z7212 u10 10) u74 74),Z3166,Z3166⟩⟩,⟨⟨(R Z827 u72 72),Z4402,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1558 27),Z5145,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u47 Z2439 47),(R (R Z6810 u21 21) u85 85),(R u47 Z2439 47),(R u47 Z2439 47)⟩,⟨Z3301,Z7375,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3616,(R (R Z7596 u21 21) u85 85),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1108,(R (R Z4733 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5436,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6974,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3862,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1245,(R (R Z4816 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2054,(R Z5739 u56 56),Z2054,Z2054⟩,⟨(R u121 Z2933 121),(R (R Z7106 u21 21) u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z726,Z4162,Z726,Z726⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R (R Z4900 u8 8) u56 56) u72 72),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z6729,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,⟨Z3194,(R (R Z7236 u10 10) u74 74),Z3194,Z3194⟩⟩,⟨⟨Z906,Z4482,Z906,Z906⟩,⟨(R u91 Z1597 91),(R Z5179 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2480 108),Z6847,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3322,(R (R Z7417 u21 21) u85 85),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3386,(R (R Z7491 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z933,Z4563,Z933,Z933⟩,⟨Z1641,(R Z5307 u56 56),Z1641,Z1641⟩,⟨Z2574,(R (R Z6903 u10 10) u74 74),Z2574,Z2574⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3707,Z7675,(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1143 u85 85),(R (R Z4765 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5492,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2802,Z7036,Z2802,Z2802⟩⟩,⟨⟨Z645,(R (R Z3986 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1372 27),(R (R Z4848 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5783 u56 56),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2978 121),Z7172,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z776 u111 111),Z4254,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1519,Z5086,Z1519,Z1519⟩,⟨Z2358,(R (R Z6754 u10 10) u74 74),Z2358,Z2358⟩,⟨Z3239,Z7296,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7523,Z35⟩,⟨Z985,Z4622,Z985,Z985⟩,⟨Z1657,Z5370,Z1657,Z1657⟩,⟨(R u52 Z2649 52),Z6926,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R Z297 u72 72),Z3754,Z7842,(R Z297 u72 72)⟩,⟨Z1183,(R (R Z4784 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u101 Z1936 101),Z5587,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2841,Z7057,Z2841,Z2841⟩⟩,⟨⟨Z673,(R (R (R Z4033 u8 8) u56 56) u72 72),Z673,Z673⟩,⟨(R u27 Z1401 27),(R (R Z4867 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2251 108),(R Z5843 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3132 121),(R (R Z7192 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z806,Z4326,Z806,Z806⟩,⟨Z1543,Z5127,Z1543,Z1543⟩,⟨(R u47 Z2388 47),Z6787,(R u47 Z2388 47),(R u47 Z2388 47)⟩,⟨Z3277,(R (R Z7331 u21 21) u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R (R Z7576 u21 21) u85 85),(R u1 Z90 1)⟩,⟨Z1027,(R Z4678 u56 56),Z1027,Z1027⟩,⟨(R Z1762 u97 97),(R Z5404 u56 56),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u37 Z2714 37),Z6956,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3825,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4802 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 (R u99 Z1996 99) 101),(R Z5689 u56 56),(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,⟨Z2905,Z7087,Z2905,Z2905⟩⟩,⟨⟨Z707,(R Z4106 u56 56),Z707,Z707⟩,⟨(R (R Z1468 u21 21) u25 25),(R (R Z4886 u8 8) u72 72),(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨(R u108 Z2267 108),(R Z5869 u56 56),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3175,(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z859 65),Z4426,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1565 27),(R Z5153 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2449,(R (R Z6817 u21 21) u85 85),Z2449,Z2449⟩,⟨Z3306,Z7387,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3633,(R (R Z7611 u21 21) u85 85),(R Z163 u8 8)⟩,⟨Z1112,(R (R Z4741 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u52 Z1834 52),(R Z5450 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2781,Z6982,Z2781,Z2781⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3873,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1251 u72 72),(R (R Z4825 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2061 u72 72),(R Z5749 u56 56),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z7112,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u47 Z737 47),Z4178,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1503,(R Z4948 u56 56),Z1503,Z1503⟩,⟨(R u101 Z2311 101),Z6733,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3198,(R (R Z7249 u10 10) u74 74),Z3198,Z3198⟩⟩,⟨⟨Z913,Z4506,Z913,Z913⟩,⟨Z1616,(R Z5187 u56 56),Z1616,Z1616⟩,⟨(R u121 Z2516 121),Z6873,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3337,Z7424,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3432,(R (R Z7499 u21 21) u85 85),(R u1 Z18 1)⟩,⟨(R u27 Z941 27),(R Z4574 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1645,Z5317,Z1645,Z1645⟩,⟨Z2586,(R (R Z6907 u10 10) u74 74),Z2586,Z2586⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3716,Z7696,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1147,(R (R Z4769 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u101 Z1893 101),(R Z5504 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2806,(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),Z2806,Z2806⟩⟩,⟨⟨Z651,(R (R Z3998 u8 8) u72 72),Z651,Z651⟩,⟨(R u91 Z1381 91),(R (R Z4853 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2148,(R Z5798 u56 56),Z2148,Z2148⟩,⟨(R u121 Z2982 121),(R (R Z7176 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z783,Z4270,Z783,Z783⟩,⟨Z1529,Z5092,Z1529,Z1529⟩,⟨Z2365,(R (R Z6762 u10 10) u74 74),Z2365,Z2365⟩,⟨(R Z3259 u123 123),(R (R Z7307 u21 21) u85 85),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,Z7530,(R u1 Z41 1)⟩,⟨Z1001,Z4642,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5377,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2656 52),(R (R Z6933 u21 21) u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R Z322 u8 8),Z3799,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1195 u85 85),(R (R Z4789 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1940 101),Z5606,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2855,Z7068,Z2855,Z2855⟩⟩,⟨⟨Z680,(R (R Z4042 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1421 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2255 108),Z5850,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3142 121),(R (R Z7200 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z813,(R Z4354 u56 56),Z813,Z813⟩,⟨Z1547,Z5132,Z1547,Z1547⟩,⟨(R u47 Z2401 47),(R (R Z6793 u21 21) u85 85),(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨(R Z3288 u56 56),Z7343,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3591,(R (R Z7582 u21 21) u85 85),(R u65 Z115 65)⟩,⟨(R Z1037 u116 116),Z4702,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u99 Z1799 99),(R Z5412 u56 56),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u101 Z2734 101),(R (R Z6960 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3837,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1229,(R (R Z4806 u8 8) u72 72),Z1229,Z1229⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5703 u56 56),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R Z2910 u116 116),Z7094,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨Z717,Z4126,Z717,Z717⟩,⟨Z1476,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1476,Z1476⟩,⟨(R u108 Z2271 108),(R (R Z6714 u10 10) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3182,(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z883,Z4446,Z883,Z883⟩,⟨(R u91 Z1580 91),(R Z5161 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2472 108),Z6826,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3311,Z7401,Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z175,Z3641,(R (R Z7630 u21 21) u85 85),Z175⟩,⟨(R Z1117 u21 21),(R (R Z4752 u8 8) u72 72),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u99 Z1848 99),Z5458,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2790,Z6993,Z2790,Z2790⟩⟩,⟨⟨Z596,Z3879,Z596,Z596⟩,⟨(R Z1329 u25 25),(R (R Z4831 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u57 Z2074 57),Z5755,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2950 57),Z7122,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z751,Z4202,Z751,Z751⟩,⟨Z1507,Z5065,Z1507,Z1507⟩,⟨Z2329,Z6737,Z2329,Z2329⟩,⟨Z3202,(R (R Z7256 u10 10) u74 74),Z3202,Z3202⟩⟩,⟨⟨Z920,Z4518,Z920,Z920⟩,⟨Z1624,Z5199,Z1624,Z1624⟩,⟨(R u121 Z2532 121),Z6886,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3352,Z7434,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,Z7504,(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4586,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,(R Z5348 u56 56),Z1649,Z1649⟩,⟨(R Z2590 u116 116),(R (R Z6915 u10 10) u74 74),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3724,Z7756,(R (R Z270 u8 8) u38 38)⟩,⟨Z1157,(R (R Z4774 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u101 Z1901 101),Z5508,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2827 u56 56),(R (R Z7045 u10 10) u74 74),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z660,(R (R Z4011 u8 8) u72 72),Z660,Z660⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4857 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2160,(R Z5811 u56 56),Z2160,Z2160⟩,⟨(R u108 Z3090 108),(R (R Z7182 u10 10) u74 74),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z790,Z4286,Z790,Z790⟩,⟨Z1535,(R Z5098 u56 56),Z1535,Z1535⟩,⟨Z2374,Z6769,Z2374,Z2374⟩,⟨Z3264,Z7314,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3548,Z7556,(R u65 Z64 65)⟩,⟨(R u52 Z1007 52),(R Z4658 u56 56),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R Z1734 u38 38),(R Z5386 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2663 52),Z6944,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R Z348 u72 72),Z3813,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1199,(R (R Z4793 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u37 Z1961 37),(R Z5647 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2888,Z7072,Z2888,Z2888⟩⟩,⟨⟨Z687,Z4070,Z687,Z687⟩,⟨(R u91 Z1425 91),(R (R Z4877 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2259 108),Z5854,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3150 121),(R (R Z7204 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z822,Z4386,Z822,Z822⟩,⟨Z1551,Z5139,Z1551,Z1551⟩,⟨(R u47 Z2407 47),Z6804,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3296,Z7356,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,(R (R Z7589 u21 21) u85 85),(R u65 Z125 65)⟩,⟨(R Z1041 u116 116),(R Z4718 u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5416,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2762,(R (R Z6968 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨(R u91 Z548 91),Z3858,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1236,(R (R Z4811 u8 8) u72 72),Z1236,Z1236⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5734 u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2924 57),(R (R Z7099 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z721,Z4142,Z721,Z721⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R (R Z4894 u8 8) u56 56) u72 72),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u108 Z2275 108),Z6719,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3187,(R (R Z7228 u10 10) u74 74),Z3187,Z3187⟩⟩,⟨⟨Z898,Z4466,Z898,Z898⟩,⟨(R u91 Z1590 91),Z5172,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2476,Z6837,Z2476,Z2476⟩,⟨Z3315,(R (R Z7411 u21 21) u85 85),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z183,Z3668,Z7637,Z183⟩,⟨Z1135,(R (R Z4756 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u108 Z1855 108),Z5463,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2794,Z7000,Z2794,Z2794⟩⟩,⟨⟨(R u108 Z609 108),Z3883,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1348,(R (R Z4838 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u121 Z2102 121),(R Z5770 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2954 57),Z7134,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z758,Z4218,Z758,Z758⟩,⟨Z1511,Z5073,Z1511,Z1511⟩,⟨Z2342,Z6746,Z2342,Z2342⟩,⟨Z3206,(R (R Z7271 u10 10) u74 74),Z3206,Z3206⟩⟩,⟨⟨Z924,Z4534,Z924,Z924⟩,⟨Z1628,Z5221,Z1628,Z1628⟩,⟨(R u52 Z2545 52),Z6890,(R u52 Z2545 52),(R u52 Z2545 52)⟩,⟨Z3373,Z7450,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42318 ok42318)
