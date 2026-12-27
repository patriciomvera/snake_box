import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s31817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342675) (lf 57349) (lf 57349)) (node (lf 6912532515) (lf 8486340027006813945880) (lf 6912532515) (lf 6912532515)) (node (lf 1859779) (lf 1112467182681440268) (lf 1859779) (lf 1859779)) (node (lf 1135037413930598572) (lf 693631317019148300) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 92918464454789) (lf 3383707) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884133) (lf 1116978477548699676) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698586323) (lf 990876586591281178) (lf 14698586323) (lf 14698586323)) (node (lf 16980549861) (lf 738668412804562958) (lf 16980549861) (lf 16980549861))) (node (node (lf 10182836931263069306884) (lf 107214061436974) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1098979476296319140) (lf 9150620980841263448104) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057749) (lf 990899678147739716) (lf 68725987057749) (lf 68725987057749)) (node (lf 9408965512754617893054) (lf 8781641055673546145818) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551960982613777399830) (lf 1144050657881211000) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723570745373) (lf 9298276011418640646208) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547845) (lf 6493992579054663139336) (lf 16443547845) (lf 16443547845)) (node (lf 3522847) (lf 999895882890199088) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3277151) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218145828) (lf 7895918118056491204636) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217821732469624815622) (lf 1071955127001006092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203907735727) (lf 8781442889593360089100) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95118293082253) (lf 131954482741360) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959783715618958) (lf 6862999530218191224862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832804037) (lf 990882085961695268) (lf 14832804037) (lf 14832804037)) (node (lf 1693419988264583224) (lf 7305793436785970806798) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1677910025) (lf 107215269199936) (lf 1677910025) (lf 1677910025)) (node (lf 1564839) (lf 8486313017503677579310) (lf 1564839) (lf 1564839)) (node (lf 1826911) (lf 1062970470351863900) (lf 1826911) (lf 1826911)) (node (lf 70926889394241) (lf 7305757420083579682852) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 12953313433) (lf 1135009370343440442) (lf 12953313433) (lf 12953313433)) (node (lf 106115557138605) (lf 1144040757645852768) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040911047) (lf 792708309798223880) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 8781641074365243818044) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9463472261) (lf 9463472261)) (node (lf 128654538801314) (lf 9297915703657241051164) (lf 128654538801314) (lf 128654538801314)) (node (lf 12175328519692063621130) (lf 882803942785318926) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16175177905) (lf 8191246158425383026700) (lf 16175177905) (lf 16175177905))) (node (node (lf 927837191354318991) (lf 878307490923020316) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 97318524493969) (lf 9371729708147047514152) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150809) (lf 891809491229130800) (lf 14430150809) (lf 14430150809)) (node (lf 9372081034554964132026) (lf 8781650056275731136526) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 981886983818403986) (lf 136352529055816) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526453) (lf 9150422829054728552500) (lf 12953526453) (lf 12953526453)) (node (lf 1004422578034032798) (lf 5682227753418909384712) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3383707) (lf 8781641061171104284708) (lf 3383707) (lf 3383707))) (node (node (lf 15235063971) (lf 6641530511643681980440) (lf 15235063971) (lf 15235063971)) (node (lf 8523358271) (lf 693629112828510216) (lf 8523358271) (lf 8523358271)) (node (lf 136355549839528) (lf 8707754990291166740488) (lf 136355549839528) (lf 136355549839528)) (node (lf 3506491) (lf 8781650085962545086532) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3473779) (lf 10134560903) (lf 10134560903)) (node (lf 11879686309) (lf 8486340029205837201436) (lf 11879686309) (lf 11879686309)) (node (lf 1827023) (lf 1112519959374577678) (lf 1827023) (lf 1827023)) (node (lf 1859795) (lf 6936669404126758780942) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 107213658783784) (lf 11879456905) (lf 11879456905)) (node (lf 417827) (lf 9298023796645367906344) (lf 417827) (lf 417827)) (node (lf 104576584825608357357961242) (lf 891816085010481203) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 8781442897289941483546) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386186381) (lf 138551552344160) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325083) (lf 1135009369001033786) (lf 12819325083) (lf 12819325083)) (node (lf 1876069) (lf 7305550239107557474312) (lf 1876069) (lf 1876069)) (node (lf 3326223) (lf 8117450194722365145136) (lf 3326223) (lf 3326223))) (node (node (lf 88255274378863047984037892) (lf 9150341748868272947224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567473) (lf 990866692798906376) (lf 70922862567473) (lf 70922862567473)) (node (lf 68727060930661) (lf 6936615359831718608908) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293509) (lf 1062970466929311836) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 155655) (lf 3473751) (lf 155655) (lf 155655)) (node (lf 11745419427) (lf 9150449835259330035736) (lf 11745419427) (lf 11745419427)) (node (lf 11953940559313576148996) (lf 1112485874379390988) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856897071) (lf 7305649320498383061004) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 756688309476966532) (lf 3309953) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 9150620974244193681436) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1071941381091909658) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 8117360104038119899150) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182981059645553131524) (lf 107214464090164) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 417831) (lf 9372080988917983051816) (lf 417831) (lf 417831)) (node (lf 12839492374438441861204) (lf 1071964475467087940) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023841345) (lf 8781713113267584204826) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12819095707) (lf 810733704497758236) (lf 12819095707) (lf 12819095707)) (node (lf 95509714830349899919622172) (lf 1144031961552699464) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 134706081079461) (lf 8117306057544056471560) (lf 134706081079461) (lf 134706081079461)) (node (lf 3506467) (lf 8117450201319434911804) (lf 3506467) (lf 3506467)))) (node (node (node (lf 873787397950718084) (lf 3440993) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342766217) (lf 9150296715071022415900) (lf 11342766217) (lf 11342766217)) (node (lf 1035941177349128326) (lf 135799082319884) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372026984762365821102) (lf 8117414146134136815628) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 94568470126724) (lf 878287699444989976) (lf 94568470126724) (lf 94568470126724)) (node (lf 62125695688745) (lf 9150395795362336374814) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269653364932) (lf 1062947929356861476) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523849851) (lf 8781532962685419290638) (lf 8523849851) (lf 8523849851))) (node (node (lf 1253527) (lf 1026927930309902400) (lf 1253527) (lf 1253527)) (node (lf 9076653869361316282518) (lf 864786790799114286) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701855) (lf 1071977665580089436) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926084087873) (lf 8781496945983028166692) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 12953297041) (lf 1135012668878323776) (lf 12953297041) (lf 12953297041)) (node (lf 103915996946589) (lf 1135043453861691488) (lf 103915996946589) (lf 103915996946589)) (node (lf 16711999717) (lf 8191201120230085984264) (lf 16711999717) (lf 16711999717)) (node (lf 3326257) (lf 999902479959965756) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221601413) (lf 3260781) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 9371720694350722990108) (lf 1417261) (lf 1417261)) (node (lf 1794243) (lf 990890333842407438) (lf 1794243) (lf 1794243)) (node (lf 811091) (lf 8191345237617185357836) (lf 811091) (lf 811091))) (node (node (lf 9731956873) (lf 1080971123422527516) (lf 9731956873) (lf 9731956873)) (node (lf 132503030833321) (lf 810740298346299432) (lf 132503030833321) (lf 132503030833321)) (node (lf 14363033752) (lf 999895880608145456) (lf 14363033752) (lf 14363033752)) (node (lf 70926889492573) (lf 1071934785230585870) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4093878299) (lf 1080980471888609364) (lf 4093878299) (lf 4093878299)) (node (lf 12953526441) (lf 98962489540660) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 7231754255613330292744) (lf 70925010329693) (lf 70925010329693)) (node (lf 3326217) (lf 999889285820432420) (lf 3326217) (lf 3326217))) (node (node (lf 24741763391523) (lf 9150287705672744402968) (lf 24741763391523) (lf 24741763391523)) (node (lf 8523341855) (lf 806234502379896840) (lf 8523341855) (lf 8523341855)) (node (lf 8255283307) (lf 8707854069482969071624) (lf 8255283307) (lf 8255283307)) (node (lf 3277117) (lf 1071964472044535876) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (node (lf 12684992677) (lf 7822284264148849655836) (lf 12684992677) (lf 12684992677)) (node (lf 16040714439) (lf 738675004706947098) (lf 16040714439) (lf 16040714439)) (node (lf 8389599349) (lf 8191048001141289992206) (lf 8389599349) (lf 8389599349))) (node (node (lf 221203) (lf 1144021519011135528) (lf 221203) (lf 221203)) (node (lf 1466531) (lf 954855486422417448) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 999902479355985980) (lf 14832853147) (lf 14832853147)) (node (lf 1139548160517701820) (lf 8191201130125690634266) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14832345229) (lf 1080989267981631588) (lf 14832345229) (lf 14832345229)) (node (lf 35738222026805) (lf 1144019866924679232) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930162274341) (lf 8781289765007005958152) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375385) (lf 882802292578353200) (lf 3375385) (lf 3375385))) (node (node (lf 99517413531813) (lf 9371729699350954491928) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575613) (lf 1062947927477813256) (lf 12953575613) (lf 12953575613)) (node (lf 13429734148749317144620) (lf 8190993956846249820172) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227975) (lf 1071978765695696990) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3178845) (lf 548899) (lf 548899)) (node (lf 15503515783) (lf 1134990677303361560) (lf 15503515783) (lf 15503515783)) (node (lf 116561454579844) (lf 1112497969007476748) (lf 116561454579844) (lf 116561454579844)) (node (lf 110621361578709332567834670) (lf 8781388846397831544844) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 122891) (lf 107213927612460) (lf 122891) (lf 122891)) (node (lf 61027123601455) (lf 9372062967922403770396) (lf 61027123601455) (lf 61027123601455)) (node (lf 64327672045637) (lf 806241101328810020) (lf 64327672045637) (lf 64327672045637)) (node (lf 974951) (lf 792711608333107214) (lf 974951) (lf 974951))) (node (node (lf 5838725143) (lf 1135014320561684532) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 1144008871808401452) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441811996) (lf 990900775847247923) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023743073) (lf 7231916400593078714404) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 12819095695) (lf 95667176079406) (lf 12819095695) (lf 12819095695)) (node (lf 106115557187757) (lf 139646433230920) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892455) (lf 738665114269679624) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 882808889648119868) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 11879653513) (lf 6862945485923151052828) (lf 11879653513) (lf 11879653513)) (node (lf 180324806475844) (lf 738668407637180430) (lf 180324806475844) (lf 180324806475844)) (node (lf 62129856946225) (lf 846753704350023692) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9961593097067773902854) (lf 878307490654584856) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11215908654132681343016) (lf 8486529181489698734110) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12618104422856248573974) (lf 98417297588260) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114833147) (lf 8707754993589701623822) (lf 17114833147) (lf 17114833147))) (node (node (lf 1269787) (lf 1116999922857476160) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 1144009971320029230) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418591) (lf 1071986461069115443) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162371) (lf 8707745998485074772004) (lf 3162371) (lf 3162371))) (node (node (lf 105563720745104) (lf 139647641436232) (lf 105563720745104) (lf 105563720745104)) (node (lf 7084401006900703232156) (lf 9372063014101892137072) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16711999657) (lf 7305793433487435923464) (lf 16711999657) (lf 16711999657)) (node (lf 3359031) (lf 8117459212916736180292) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006706695) (lf 3211631) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350157) (lf 7084360458003596869660) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 999897533097164814) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 8707863078881247084556) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 878307491057238046) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 9371756729744811786280) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 1071953475719815216) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 8707601877799440515098) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569883) (lf 117660831187030) (lf 51131384569883) (lf 51131384569883)) (node (lf 1531963) (lf 1144013269855109172) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 8707493781512778776584) (lf 6913040483) (lf 6913040483)) (node (lf 3260685) (lf 7231970450385677025328) (lf 3260685) (lf 3260685))) (node (node (lf 55528357404707) (lf 711652310450946072) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114341567) (lf 1112485874110955528) (lf 17114341567) (lf 17114341567)) (node (lf 15906726115) (lf 8781650052977196253192) (lf 15906726115) (lf 15906726115)) (node (lf 3375425) (lf 990900778263347270) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134925950983) (lf 3473785) (lf 40134925950983) (lf 40134925950983)) (node (lf 15906349229) (lf 85768350007324) (lf 15906349229) (lf 15906349229)) (node (lf 1966286) (lf 1112485875318915098) (lf 1966286) (lf 1966286)) (node (lf 8389566565) (lf 6493992582353198022670) (lf 8389566565) (lf 8389566565))) (node (node (lf 945853788618670227) (lf 107213927219244) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4094074917) (lf 1035920280117837864) (lf 4094074917) (lf 4094074917)) (node (lf 14698569883) (lf 1071960077420576828) (lf 14698569883) (lf 14698569883)) (node (lf 70927023595583) (lf 8117450182627737239578) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 1302559) (lf 1080990367493259366) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 1035933474257371200) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789637) (lf 6936669400828223897608) (lf 15369789637) (lf 15369789637)) (node (lf 3195163) (lf 8781541988576371720240) (lf 3195163) (lf 3195163))) (node (node (lf 8412526040113757855906) (lf 8412526029114077249560) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 869299194305118384) (lf 1071955126732570632) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 139104396091627) (lf 6051225687487578062860) (lf 139104396091627) (lf 139104396091627)) (lf 3424585)))) (node (node (node (node (lf 1335429) (lf 3293533) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 6198817663272125448220) (lf 26940786663433) (lf 26940786663433)) (node (lf 56630687899719) (lf 1062926485121556492) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203907735787) (lf 7305703363693911605260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1206988890263601156) (lf 116561319952468) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11142328850567662002214) (lf 8486258965512056012830) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12544308438262509879364) (lf 891802890870874148) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023655) (lf 8191201123528620867598) (lf 2023655) (lf 2023655))) (node (node (lf 14429708439) (lf 107214866743354) (lf 14429708439) (lf 14429708439)) (node (lf 2023609) (lf 1144008871808598060) (lf 2023609) (lf 2023609)) (node (lf 121510666338460) (lf 1071965574978715718) (lf 121510666338460) (lf 121510666338460)) (node (lf 70926889590881) (lf 8707655926492527198244) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10671595673) (lf 1026919680751468596) (lf 10671595673) (lf 10671595673)) (node (lf 139100906021045) (lf 1117009263874277460) (lf 139100906021045) (lf 139100906021045)) (node (lf 13208400242012120989734) (lf 8117360100739585015816) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408169) (lf 8781541995173441486908) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (node (lf 15772016813) (lf 756690505747988508) (lf 15772016813) (lf 15772016813)) (node (lf 876623) (lf 1112485874513608718) (lf 876623) (lf 876623)) (node (lf 16175194349) (lf 8707745985290935238668) (lf 16175194349) (lf 16175194349))) (node (node (lf 96217938927759) (lf 1116999920173121560) (lf 96217938927759) (lf 96217938927759)) (node (lf 11216124835161333661736) (lf 6641611585233067819048) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14967038103) (lf 1112492473865175088) (lf 14967038103) (lf 14967038103)) (node (lf 17114816747) (lf 8707854072781503954958) (lf 17114816747) (lf 17114816747))) (node (node (lf 85232590957988797898440714) (lf 13087014984) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705081) (lf 837768491569725492) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612375) (lf 135805524770924) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260675) (lf 8781541981979301953572) (lf 3260675) (lf 3260675))) (node (node (lf 2617548835) (lf 1035953268285292644) (lf 2617548835) (lf 2617548835)) (node (lf 9298010295745849426076) (lf 135805658841139) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16712081577) (lf 8781532959386884407304) (lf 16712081577) (lf 16712081577)) (node (lf 3506487) (lf 8707854102468317904964) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723173) (lf 837755297430192156) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449862223) (lf 1062947927880466446) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 1062926486464200716) (lf 2023651) (lf 2023651))) (node (node (lf 1187981) (lf 1144021518340046878) (lf 1187981) (lf 1187981)) (node (lf 8855301943827363070096) (lf 864783492264230952) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6241869851) (lf 96765614153776) (lf 6241869851) (lf 6241869851)) (node (lf 139105067049149) (lf 7305703371390492999706) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569869) (lf 126456924258400) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559963) (lf 9298276004821570879540) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504023779) (lf 6051171642093026263048) (lf 15504023779) (lf 15504023779)) (node (lf 3211535) (lf 8707709976285125509168) (lf 3211535) (lf 3211535))) (node (node (lf 55528894308389) (lf 6641584554839210524696) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 882803942382665736) (lf 17114325167) (lf 17114325167)) (node (lf 1925347) (lf 1071931486695702536) (lf 1925347) (lf 1925347)) (node (lf 3178821) (lf 1062958372301406278) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915728511117) (lf 8855401011470265925660) (lf 103915728511117) (lf 103915728511117)) (node (lf 1966224) (lf 882790193923776538) (lf 1966224) (lf 1966224)) (node (lf 16980582645) (lf 8117306060842591354894) (lf 16980582645) (lf 16980582645))) (node (node (lf 3557007385) (lf 1135014320024813612) (lf 3557007385) (lf 3557007385)) (node (lf 134702859460773) (lf 1144006672785342504) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057755) (lf 103362683920444) (lf 68725987057755) (lf 68725987057755)) (node (lf 1148555360443678942) (lf 8117459189826991996954) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 52228882915343) (lf 1135039060579942512) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311925) (lf 1144019866924875840) (lf 68723839311925) (lf 68723839311925)) (node (lf 125909316706469) (lf 8191047997842755108872) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326235) (lf 8781641067768174051376) (lf 3326235) (lf 3326235))) (node (node (lf 8412526040113757855876) (lf 7822257240352062128152) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 811075) (lf 98415418540040) (lf 811075) (lf 811075)) (node (lf 139104396091565) (lf 7305604284502109274124) (lf 139104396091565) (lf 139104396091565)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 9150422813661565763608) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 806234502648332300) (lf 1613893) (lf 1613893)) (node (lf 1135039063399366828) (lf 6493992581253686394892) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 92919001391241) (lf 3441023) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739076749) (lf 1134992876326617116) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 990890334647713818) (lf 14295916691) (lf 14295916691)) (node (lf 16980549845) (lf 6936768483318561112078) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182981046451145162756) (lf 878304193998700596) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1098981675319574692) (lf 9372026945722454507560) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332555767837) (lf 1062957276212330564) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023841401) (lf 990876589007536154) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10551960982613777367054) (lf 1144052856904466556) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 95507501207548606221221916) (lf 9372062987713613070400) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16443547813) (lf 6936714436824497684488) (lf 16443547813) (lf 16443547813)) (node (lf 3359011) (lf 8781713125362212110384) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 10920724715757726105608) (lf 711654509474201628) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217821735768159698950) (lf 1071933685114978316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773452463) (lf 792710508821479436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85771571798148) (lf 136352529252472) (lf 85771571798148) (lf 85771571798148)) (node (lf 1450033) (lf 810734800788160542) (lf 1450033) (lf 1450033)) (node (lf 16443482325) (lf 1112510065246175268) (lf 16443482325) (lf 16443482325)) (node (lf 2040053) (lf 8117450176030667472910) (lf 2040053) (lf 2040053))) (node (node (lf 3825410057) (lf 954870336271843392) (lf 3825410057) (lf 3825410057)) (node (lf 1564823) (lf 9371756733043346669614) (lf 1564823) (lf 1564823)) (node (lf 53332690034775) (lf 1112518865097424988) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926621089889) (lf 8117414159328276348964) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 12953313425) (lf 105562780532800) (lf 12953313425) (lf 12953313425)) (node (lf 139101174472885) (lf 1117024657037197408) (lf 139101174472885) (lf 139101174472885)) (node (lf 15503777959) (lf 7231970428395444469768) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 990895280705208380) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 128655344124076) (lf 6641602571436743295004) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695939) (lf 882783600276701198) (lf 1695939) (lf 1695939)) (node (lf 1974449) (lf 8707754992490189996044) (lf 1974449) (lf 1974449))) (node (node (lf 927837191354310790) (lf 107212853280796) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132503030849705) (lf 6862999535715749363752) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711868569) (lf 1112497971423395888) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 999877191192526862) (lf 2072701) (lf 2072701))) (node (node (lf 981886983952621714) (lf 138551552344136) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416622761) (lf 9297996781644673400884) (lf 12416622761) (lf 12416622761)) (node (lf 1144036915530088606) (lf 6051162634893771505672) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178761) (lf 990882086565675044) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 6862891440528599253016) (lf 1368227) (lf 1368227)) (node (lf 4228341791) (lf 806229004821676040) (lf 4228341791) (lf 4228341791)) (node (lf 1925227) (lf 8781541966586139164680) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 999906878006476868) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3506547) (lf 11208302727) (lf 11208302727)) (node (lf 12685025453) (lf 9150422815860589019164) (lf 12685025453) (lf 12685025453)) (node (lf 1958095) (lf 78073915924494) (lf 1958095) (lf 1958095)) (node (lf 1859763) (lf 7231817309306648477710) (lf 1859763) (lf 1859763))) (node (node (lf 1450129) (lf 1026927928699289640) (lf 1450129) (lf 1450129)) (node (lf 417811) (lf 9371810772940340330536) (lf 417811) (lf 417811)) (node (lf 14967087323) (lf 1112497972228702268) (lf 14967087323) (lf 14967087323)) (node (lf 1139548161054703836) (lf 792718205402873882) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 121506572230797) (lf 139646433230859) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845856923) (lf 9150611983537613340730) (lf 16845856923) (lf 16845856923)) (node (lf 59930162520133) (lf 8117206978352254140424) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195157) (lf 8191237171017337569328) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414894044026257412) (lf 6862972505321892069400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862534705) (lf 999873890375589896) (lf 70922862534705) (lf 70922862534705)) (node (lf 62129722662957) (lf 7231763265011608305676) (lf 62129722662957) (lf 62129722662957)) (node (lf 3342661) (lf 1071977666184069212) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286727) (lf 3490135) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 1143997876692123672) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115941660810297348) (lf 882803942651101196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61030076833839) (lf 8117306059743079727116) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 756688309946753158) (lf 107212585435160) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 26941189316623) (lf 9298194926834138529820) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995625029) (lf 1071955127940530202) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443416757) (lf 8191147080333092323342) (lf 16443416757) (lf 16443416757))) (node (node (lf 10182981059645553180676) (lf 1026927929504596020) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 516135) (lf 7084360466799689891884) (lf 516135) (lf 516135)) (node (lf 12839366271999406669852) (lf 1112519962998456388) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023808625) (lf 1062934183045595162) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 14966579355) (lf 1134992877669023772) (lf 14966579355) (lf 14966579355)) (node (lf 95509714816837451367415836) (lf 131948912312392) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 130307497435301) (lf 8191093033839028895752) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178789) (lf 8191237177614407335996) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 11879653541) (lf 9297870667660967264284) (lf 11879653541) (lf 11879653541)) (node (lf 1035945575395639430) (lf 693632411363393550) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9372022478413690945710) (lf 8191201122429109239820) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1171471) (lf 878296495538143256) (lf 1171471) (lf 1171471)) (node (lf 62126769446959) (lf 9297969747952281223198) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 1112518861339328548) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 882783600880680974) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416393353) (lf 1035935129564659776) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 9298023799943902789678) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 1112519964609069148) (lf 69825364451415) (lf 69825364451415)) (node (lf 116061638510497148659695712) (lf 846766898489557028) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 12953264273) (lf 1144019868133081152) (lf 12953264273) (lf 12953264273)) (node (lf 139100905971885) (lf 1144050653250650208) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023721) (lf 8707709954294892953608) (lf 15504023721) (lf 15504023721)) (node (lf 3391797) (lf 8781713131959281877052) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350181) (lf 6862972507520915324956) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925315) (lf 990869991333789710) (lf 1925315) (lf 1925315)) (node (lf 111830139851395718072385586) (lf 8707854071681992327180) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731956873) (lf 1116999920441557020) (lf 9731956873) (lf 9731956873)) (node (lf 106114751766673) (lf 8486313014205142695976) (lf 106114751766673) (lf 106114751766673)) (node (lf 136353804877976) (lf 999897535378866224) (lf 136353804877976) (lf 136353804877976)) (node (lf 70926889492541) (lf 6493992588950267789338) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6241361947) (lf 1117009268907638868) (lf 6241361947) (lf 6241361947)) (node (lf 12953526425) (lf 1080962874132201524) (lf 12953526425) (lf 12953526425)) (node (lf 1585337444088922204) (lf 7305541231908302716936) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3178765) (lf 8781713118765142343716) (lf 3178765) (lf 3178765))) (node (node (lf 29139809902627) (lf 9297861658262689251352) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575611) (lf 738665113665699848) (lf 12953575611) (lf 12953575611)) (node (lf 7449960547) (lf 8781641045777941495816) (lf 7449960547) (lf 7449960547)) (node (lf 3309885) (lf 8191345269503022563398) (lf 3309885) (lf 3309885)))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 8412580074508629049372) (lf 11611185293) (lf 11611185293)) (node (lf 16040845519) (lf 792718200235491354) (lf 16040845519) (lf 16040845519)) (node (lf 8121131109) (lf 8707556835206096961550) (lf 8121131109) (lf 8121131109))) (node (node (lf 679955) (lf 878300894926897196) (lf 679955) (lf 679955)) (node (lf 1466515) (lf 9298113868637915480104) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 1062952878165819452) (lf 14967070931) (lf 14967070931)) (node (lf 1139544861982818492) (lf 8707709964190497603610) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 14832607389) (lf 1117018065000661092) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026797) (lf 8412670166292385923136) (lf 35738222026797) (lf 35738222026797)) (node (lf 13134604257418382426148) (lf 639585922467348488) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490073) (lf 8117459201921619902512) (lf 3490073) (lf 3490073))) (node (node (lf 95119098552453) (lf 6862999526919656341528) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575601) (lf 1062924286836965384) (lf 12953575601) (lf 12953575601)) (node (lf 13429788193594314407980) (lf 8707502790911056789516) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342663) (lf 1071986462277091436) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195229) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 8486529178191163850776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125357547602052) (lf 999876089398845452) (lf 125357547602052) (lf 125357547602052)) (node (lf 110620845065368920025317422) (lf 738667313292935180) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 221195) (lf 107214464483380) (lf 221195) (lf 221195)) (node (lf 61026184060943) (lf 9372080982320913285148) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820741) (lf 846766893926080548) (lf 6241820741) (lf 6241820741)) (node (lf 974935) (lf 7231970431693979353102) (lf 974935) (lf 974935))) (node (node (lf 10671562903) (lf 1144021519816441908) (lf 10671562903) (lf 10671562903)) (node (lf 1564857) (lf 963864884700430380) (lf 1564857) (lf 1564857)) (node (lf 139103053766813) (lf 990900777659367494) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023743041) (lf 7305703376888051138596) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 14966579343) (lf 1026916382216585262) (lf 14966579343) (lf 14966579343)) (node (lf 106115557187741) (lf 1135039055815114824) (lf 106115557187741) (lf 106115557187741)) (node (lf 61029808365639) (lf 6936768480020026228744) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309861) (lf 8117459208518689669180) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 12416524425) (lf 7084306414808068325404) (lf 12416524425) (lf 12416524425)) (node (lf 1477220814650114056) (lf 806234502782550030) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 70926084202545) (lf 7305793435686459179020) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 9961593105863866925062) (lf 954870333587488792) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124826914795126824) (lf 9150620975343705309214) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967038163) (lf 846773490995847216) (lf 14967038163) (lf 14967038163)) (node (lf 16980599019) (lf 8781541969884674048014) (lf 16980599019) (lf 16980599019))) (node (node (lf 32437673631771) (lf 1135014321366990912) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 1080959575597514798) (lf 8120639541) (lf 8120639541)) (node (lf 105785658228184424664186958) (lf 1071986465699643500) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3195139) (lf 8781532974780047196196) (lf 3195139) (lf 3195139))) (node (node (lf 105563720712336) (lf 136349106503776) (lf 105563720712336) (lf 105563720712336)) (node (lf 9298023808194401697964) (lf 135799215906830) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16712081637) (lf 8117450172732132589576) (lf 16712081637) (lf 16712081637)) (node (lf 3408183) (lf 8707755023276515573828) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 59927477755949) (lf 7896017197248293535772) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989319) (lf 999877190588547086) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 8781650055176219508748) (lf 2007251) (lf 2007251))) (node (node (lf 97316510998665) (lf 954870333990141982) (lf 97316510998665) (lf 97316510998665)) (node (lf 7084346957107568115856) (lf 7084387486198430908456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376104027) (lf 1071955129416925232) (lf 6376104027) (lf 6376104027)) (node (lf 114852675792889672658288700) (lf 8781388854094412939290) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4093878285) (lf 1135024766928781398) (lf 4093878285) (lf 4093878285)) (node (lf 11585104751533025091634) (lf 9298185932829023305780) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6778806307) (lf 8781280757807751200776) (lf 6778806307) (lf 6778806307)) (node (lf 3293453) (lf 7305757426680649449520) (lf 3293453) (lf 3293453))) (node (node (lf 55528894275619) (lf 8412426949922274918424) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325103) (lf 846751500763291656) (lf 12819325103) (lf 12819325103)) (node (lf 16846266603) (lf 999873892657643528) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 8707863110767084290118) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218125) (lf 1080949679992668188) (lf 15906218125) (lf 15906218125)) (node (lf 1687696) (lf 846761396367941658) (lf 1687696) (lf 1687696)) (node (lf 8389566517) (lf 6936714440123032567822) (lf 8389566517) (lf 8389566517))) (node (node (lf 1946361875) (lf 1026927928967725100) (lf 1946361875) (lf 1946361875)) (node (lf 93091568025198314593337380) (lf 1080956277062631464) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846119067) (lf 1112519962461585468) (lf 16846119067) (lf 16846119067)) (node (lf 115457138711704186634747966) (lf 8707745992987516633114) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 17044242358287) (lf 1135033563021803622) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860085) (lf 1080969471202164800) (lf 68723570860085) (lf 68723570860085)) (node (lf 15369789605) (lf 7231817306008113594376) (lf 15369789605) (lf 15369789605)) (node (lf 3244315) (lf 891809491833110576) (lf 3244315) (lf 3244315))) (node (node (lf 8412490009117514285188) (lf 8486313005409049673752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 1071931486091722760) (lf 565315) (lf 565315)) (node (lf 139104127639781) (lf 6493947545257412608012) (lf 139104127639781) (lf 139104127639781)) (lf 3539273)))) (node (node (node (node (lf 1597573) (lf 3342685) (lf 1597573) (lf 1597573)) (node (lf 31339370061861) (lf 6641539521041959993372) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217821735768226848834) (lf 1062947927746248716) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 140203907735783) (lf 8117360102938608271372) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1206988891270258698) (lf 13087408224) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11879702695) (lf 7895981169550786134046) (lf 11879702695) (lf 11879702695)) (node (lf 14832804051) (lf 891811143516471332) (lf 14832804051) (lf 14832804051)) (node (lf 2023639) (lf 8707709957593427836942) (lf 2023639) (lf 2023639))) (node (node (lf 14429642887) (lf 1116999922454822970) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 810743595270570030) (lf 1564851) (lf 1564851)) (node (lf 138553297944732) (lf 108860241657907) (lf 138553297944732) (lf 138553297944732)) (node (lf 70926889590849) (lf 8781442902787499622436) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10671595665) (lf 1135006071808557108) (lf 10671595665) (lf 10671595665)) (node (lf 103916399599773) (lf 1144030862041153620) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911075) (lf 8191147077034557440008) (lf 16040911075) (lf 16040911075)) (node (lf 3457321) (lf 891816088902877244) (lf 3457321) (lf 3457321)))) (node (node (node (lf 303109) (lf 3408231) (lf 303109) (lf 303109)) (node (lf 12550774947) (lf 8412471988117571960860) (lf 12550774947) (lf 12550774947)) (node (lf 647179) (lf 846754799298174990) (lf 647179) (lf 647179)) (node (lf 1974511) (lf 8781532961585907662860) (lf 1974511) (lf 1974511))) (node (node (lf 783713206245908614) (lf 1135014318682636312) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751783085) (lf 6862972514117985091624) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430036119) (lf 882803945067020336) (lf 14430036119) (lf 14430036119)) (node (lf 17114816731) (lf 8781641049076476379150) (lf 17114816731) (lf 17114816731))) (node (node (lf 837756402579759250) (lf 125357412614216) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825541145) (lf 837768493180338228) (lf 3825541145) (lf 3825541145)) (node (lf 122610245099679) (lf 130850474541107) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326211) (lf 891802894763343908) (lf 3326211) (lf 3326211))) (node (node (lf 10699552943005363372067) (lf 1117018061578109028) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4362592315) (lf 806221308240166920) (lf 4362592315) (lf 4362592315)) (node (lf 131956832239784) (lf 882780302345797640) (lf 131956832239784) (lf 131956832239784)) (node (lf 3522871) (lf 8781641078763290329156) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617368583) (lf 3359091) (lf 2617368583) (lf 2617368583)) (node (lf 59926403915789) (lf 7822257242551085383708) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 1062927585371848718) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 1071933685718958092) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 878296496611885096) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 7822284270745919422504) (lf 1466419) (lf 1466419)) (node (lf 6376087635) (lf 135801498239024) (lf 6376087635) (lf 6376087635)) (node (lf 139104664527069) (lf 8117360110635189665818) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361549) (lf 131954482479200) (lf 10537361549) (lf 10537361549)) (node (lf 12685107355) (lf 864793389479493690) (lf 12685107355) (lf 12685107355)) (node (lf 15772459235) (lf 6493893499862860808200) (lf 15772459235) (lf 15772459235)) (node (lf 3244303) (lf 8781496952580097933360) (lf 3244303) (lf 3244303))) (node (node (lf 55528894341157) (lf 6862945483724127797272) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 882780301741817864) (lf 17114325151) (lf 17114325151)) (node (lf 2056427) (lf 5682236762817187397644) (lf 2056427) (lf 2056427)) (node (lf 3195205) (lf 1071965571556163654) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205152083657170950) (lf 3391869) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 130304812916909) (lf 9371909845535072895004) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107619411) (lf 882790197346467866) (lf 6107619411) (lf 6107619411)) (node (lf 16712114405) (lf 8191093037137563779086) (lf 16712114405) (lf 16712114405))) (node (node (lf 5704491033) (lf 1144021519279570988) (lf 5704491033) (lf 5704491033)) (node (lf 846777897163571364) (lf 9150611973642008690728) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332555816989) (lf 135802303545404) (lf 53332555816989) (lf 53332555816989)) (node (lf 1148555360443678910) (lf 8707755000186771390490) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 52231030431771) (lf 1144046255204073483) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723839311901) (lf 9298185939426093072448) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 8707556831907562078216) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 990888683635441712) (lf 3408159) (lf 3408159))) (node (node (lf 2751782947) (lf 7896044216647034552344) (lf 2751782947) (lf 2751782947)) (node (lf 1614019) (lf 74775381598216) (lf 1614019) (lf 1614019)) (node (lf 1135039063399416036) (lf 8117261023746805940236) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260747))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 286725) (lf 286725)) (node (lf 11745435815) (lf 9297996766251510611992) (lf 11745435815) (lf 11745435815)) (node (lf 55531042054213) (lf 1112479277309526028) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 6936714439023520940044) (lf 1957999) (lf 1957999))) (node (node (lf 684626317392527492) (lf 3539327) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304812884109) (lf 1144000075715575836) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134419) (lf 1112510064575086618) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 7231916388498450808846) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182981059645553180690) (lf 878307492533633076) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 466995) (lf 9298275998224501112872) (lf 466995) (lf 466995)) (node (lf 68725987057693) (lf 1112518863486812228) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023841393) (lf 8707863086577828479002) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10671579287) (lf 1116976280136253464) (lf 10671579287) (lf 10671579287)) (node (lf 95509714830349899919687724) (lf 9372081002112122585152) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15369543845) (lf 7231862342004387381256) (lf 15369543845) (lf 15369543845)) (node (lf 3391779) (lf 1062946277673500720) (lf 3391779) (lf 3391779)))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145800) (lf 8412426952121298173980) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1035945575865442498) (lf 1112519959240359948) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9372026984762366017742) (lf 7231970430594467725324) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 94567664820356) (lf 138551552508028) (lf 94567664820356) (lf 94567664820356)) (node (lf 26941189365801) (lf 8412526032412612132894) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443416773) (lf 999897534573559844) (lf 16443416773) (lf 16443416773)) (node (lf 2039993) (lf 8191237152325639897102) (lf 2039993) (lf 2039993))) (node (node (lf 1261038683667218440) (lf 963877535526600768) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2023615) (lf 8412553062806469427246) (lf 2023615) (lf 2023615)) (node (lf 69825498701911) (lf 1071977664975962163) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926621089857) (lf 8191201135623248773156) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 10537345169) (lf 105562780729408) (lf 10537345169) (lf 10537345169)) (node (lf 106115557073053) (lf 1135039055815114848) (lf 106115557073053) (lf 106115557073053)) (node (lf 9076870067985174806694) (lf 7305757404690416893960) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 8707863105269526151228) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (node (lf 128655344107682) (lf 774704904257503260) (lf 128655344107682) (lf 128655344107682)) (node (lf 1794255) (lf 1112496869630050318) (lf 1794255) (lf 1794255)) (node (lf 1007715) (lf 8781541968785162420236) (lf 1007715) (lf 1007715))) (node (node (lf 9731956877) (lf 954870333855924252) (lf 9731956877) (lf 9731956877)) (node (lf 106114751783057) (lf 7084360464600666636328) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711852185) (lf 990888681219186736) (lf 16711852185) (lf 16711852185)) (node (lf 68727732019293) (lf 8781713106670514438158) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1286173) (lf 139651063988296) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 7822284277342989189172) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530023070) (lf 6493884492663606050824) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211529) (lf 8707863092075386617892) (lf 3211529) (lf 3211529))) (node (node (lf 1859747) (lf 7895909108658213191704) (lf 1859747) (lf 1859747)) (node (lf 8523341883) (lf 1112473779482869768) (lf 8523341883) (lf 8523341883)) (node (lf 7449976939) (lf 891787501600555016) (lf 7449976939) (lf 7449976939)) (node (lf 3178813) (lf 8781713136357328388164) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13355786375) (lf 3539315) (lf 13355786375) (lf 13355786375)) (node (lf 11879686285) (lf 9297996768450533867548) (lf 11879686285) (lf 11879686285)) (node (lf 1695887) (lf 98415821193230) (lf 1695887) (lf 1695887)) (node (lf 9224480056518695862450) (lf 7305604285601620901902) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 1080971124227833896) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 1026913080728682536) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 990895278289027123) (lf 14832853203) (lf 14832853203)) (node (lf 1139548161054703804) (lf 7231970438291049119770) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 121508719730843) (lf 139646433230915) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 9298185936127558189114) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162520101) (lf 8190993954647226564616) (lf 59930162520101) (lf 59930162520101)) (node (lf 3227925) (lf 8707746005082144538672) (lf 3227925) (lf 3227925))) (node (node (lf 88255274414894044227608580) (lf 7084333434206809341976) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11806492703664705601592) (lf 999873892053663752) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68726792429613) (lf 7305550241306580729868) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162439) (lf 8781713150650979549278) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548871) (lf 3539287) (lf 548871) (lf 548871)) (node (lf 11745419399) (lf 7896161310237346398232) (lf 11745419399) (lf 11745419399)) (node (lf 11953940565910645915652) (lf 1112496869495832588) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826438291503) (lf 8191093036038052151308) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 756688309946753156) (lf 107212853870620) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 61026184060967) (lf 9372026939125384740892) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241820755) (lf 1112519960179884058) (lf 6241820755) (lf 6241820755)) (node (lf 991351) (lf 8707655914397899292686) (lf 991351) (lf 991351))) (node (node (lf 2080579607) (lf 1080971125033140276) (lf 2080579607) (lf 2080579607)) (node (lf 516119) (lf 8855247897879028072492) (lf 516119) (lf 516119)) (node (lf 12839492374438441861148) (lf 107764153057348) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023808609) (lf 1071941382300352538) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10671546511) (lf 1135001673762045996) (lf 10671546511) (lf 10671546511)) (node (lf 95509714830349899516968988) (lf 136347495694408) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134705543946405) (lf 8707601867903835865096) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195173) (lf 8707746011679214305340) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 12416524453) (lf 9371657643955939688476) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489704943750) (lf 806229005224329230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 8707709956493916209164) (lf 1974385) (lf 1974385))) (node (node (lf 25840603750407) (lf 878300893584719896) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737416605737) (lf 1144001175227007006) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 1071946878650048548) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523833435) (lf 8117459183229922230286) (lf 8523833435) (lf 8523833435))) (node (node (lf 1253513) (lf 1080971125838446656) (lf 1253513) (lf 1253513)) (node (lf 4362543157) (lf 95663954657326) (lf 4362543157) (lf 4362543157)) (node (lf 52232909938719) (lf 1071978764487606323) (lf 52232909938719) (lf 52232909938719)) (node (lf 116061638510497148122693696) (lf 8117450188125295378468) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 86871888822416) (lf 9664462920) (lf 86871888822416) (lf 86871888822416)) (node (lf 139100905971869) (lf 1144052852273938528) (lf 139100905971869) (lf 139100905971869)) (node (lf 16712081639) (lf 8781496930589865377800) (lf 16712081639) (lf 16712081639)) (node (lf 3473717) (lf 1062952874743267388) (lf 3473717) (lf 3473717)))) (node (node (node (lf 882795696314450053) (lf 3342701) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 26941055082509) (lf 8486285986010308657180) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925339) (lf 1112510063769780238) (lf 1925339) (lf 1925339)) (node (lf 2023669) (lf 8781641047976964751372) (lf 2023669) (lf 2023669))) (node (node (lf 1187983) (lf 1135014318951071772) (lf 1187983) (lf 1187983)) (node (lf 132504104607917) (lf 9150395800859894513704) (lf 132504104607917) (lf 132504104607917)) (node (lf 16644751512) (lf 999895882286219312) (lf 16644751512) (lf 16644751512)) (node (lf 70926889361469) (lf 6936714446720102334490) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537051025421) (lf 1135023667417153620) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711688377) (lf 1144013269854912564) (lf 16711688377) (lf 16711688377)) (node (lf 193522637217886) (lf 8117197971152999383048) (lf 193522637217886) (lf 193522637217886)) (node (lf 3195149) (lf 1062939680603734052) (lf 3195149) (lf 3195149))) (node (node (lf 55528088969251) (lf 6198817661073102192664) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575599) (lf 792708304630841352) (lf 12953575599) (lf 12953575599)) (node (lf 8255299691) (lf 990866693402886152) (lf 8255299691) (lf 8255299691)) (node (lf 3326269) (lf 8707854103567829532742) (lf 3326269) (lf 3326269)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218149) (lf 8855301932278463594524) (lf 15906218149) (lf 15906218149)) (node (lf 14966972559) (lf 806241100657721370) (lf 14966972559) (lf 14966972559)) (node (lf 8121131093) (lf 8781343811501069385742) (lf 8121131093) (lf 8121131093))) (node (node (lf 10403111059) (lf 878307491996762156) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 9371900844932887904296) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 1112518862949941308) (lf 16846151899) (lf 16846151899)) (node (lf 2089087) (lf 8781496940485470027802) (lf 2089087) (lf 2089087))) (node (node (lf 121508719730829) (lf 1135032463510175844) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 8855392024062220468288) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604253569890156580) (lf 6051225685288554807304) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522841) (lf 8191246178216592326704) (lf 3522841) (lf 3522841))) (node (node (lf 125905692598437) (lf 7896017195049270280216) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953559225) (lf 1112518859460280328) (lf 12953559225) (lf 12953559225)) (node (lf 13429788191944845590572) (lf 8781289767206029213708) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3375433)))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 9150620972045170425880) (lf 1384489) (lf 1384489)) (node (lf 1026937276495052932) (lf 999897532962947084) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110621361578709332567638062) (lf 6936768482219049484300) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1155085) (lf 107215269789760) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 6641584558137745408030) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852499029) (lf 882803944261713956) (lf 7852499029) (lf 7852499029)) (node (lf 2040055) (lf 7305757407988951777294) (lf 2040055) (lf 2040055))) (node (node (lf 14429659287) (lf 878307492936286266) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 9371909854331165917228) (lf 1515687) (lf 1515687)) (node (lf 139103053717661) (lf 1062958375723958342) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023611969) (lf 8117360116132747804708) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14966841503) (lf 1144009972528431150) (lf 14966841503) (lf 14966841503)) (node (lf 139101174472891) (lf 1144046255204073544) (lf 139101174472891) (lf 139101174472891)) (node (lf 13208400242012121219110) (lf 7231916385199915925512) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3326245) (lf 8191246184813662093372) (lf 3326245) (lf 3326245)))) (node (node (node (lf 106501) (lf 3457381) (lf 106501) (lf 106501)) (node (lf 6789194545579406164104) (lf 756690504137375772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 180324806459400) (lf 792711603165724686) (lf 180324806459400) (lf 180324806459400)) (node (lf 70926084186161) (lf 8117450174931155845132) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9961593105864873598986) (lf 107212585041944) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11216124835161333678124) (lf 9298194927933650157598) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134471) (lf 846775148047990832) (lf 14430134471) (lf 14430134471)) (node (lf 16980599003) (lf 891790800135438350) (lf 16980599003) (lf 16980599003))) (node (node (lf 85231410240267290920763402) (lf 1144021520621748288) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543145) (lf 8486529190285791756334) (lf 4362543145) (lf 4362543145)) (node (lf 105785658228184424664121374) (lf 1112519965682810988) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227907) (lf 882795695508586532) (lf 3227907) (lf 3227907))) (node (node (lf 105563586494608) (lf 138548129792096) (lf 105563586494608) (lf 105563586494608)) (node (lf 9298023808194401697948) (lf 98416626425882) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16175112361) (lf 8191237149027105013768) (lf 16175112361) (lf 16175112361)) (node (lf 3424567) (lf 891820486949388356) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 8486313007608072929308) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 1112511163281424398) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 999876091680899084) (lf 2007219) (lf 2007219))) (node (node (lf 9731940489) (lf 107212987695134) (lf 9731940489) (lf 9731940489)) (node (lf 8855234388183685070992) (lf 8412553059507934543912) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6241869907) (lf 96765613596720) (lf 6241869907) (lf 6241869907)) (node (lf 139105067180253) (lf 6936768489915630878746) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6241361933) (lf 1144031966183538774) (lf 6241361933) (lf 6241361933)) (node (lf 94905178124558541550665754) (lf 9150620987438333214772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7181492323) (lf 630578723212591112) (lf 7181492323) (lf 7181492323)) (node (lf 3326221) (lf 8117414165925346115632) (lf 3326221) (lf 3326221))) (node (node (lf 29140078370853) (lf 9150296712871999160344) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 846775145363636232) (lf 17114325179) (lf 17114325179)) (node (lf 1941739) (lf 8781713103371979554824) (lf 1941739) (lf 1941739)) (node (lf 3506497) (lf 8781650087062056714310) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061028098481635332) (lf 3539321) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103915728511141) (lf 1144000075715379228) (lf 103915728511141) (lf 103915728511141)) (node (lf 16107815056) (lf 846775146571595802) (lf 16107815056) (lf 16107815056)) (node (lf 7852564565) (lf 7231862345302922264590) (lf 7852564565) (lf 7852564565))) (node (node (lf 3556974611) (lf 1080971124496269356) (lf 3556974611) (lf 3556974611)) (node (lf 103916265447589) (lf 1116985074618466344) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 103362683437107) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 8781532969282489057306) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 52228882915351) (lf 1117024662070427760) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860061) (lf 1116998268757999680) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307497681093) (lf 7305604282303086018568) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277083) (lf 8191345257408394657840) (lf 3277083) (lf 3277083))) (node (node (lf 8412526037914533249156) (lf 9297969744653746339864) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 1112519958971924488) (lf 581699) (lf 581699)) (node (lf 139104396091621) (lf 6936669403027247153164) (lf 139104396091621) (lf 139104396091621)) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 6862900449926877265948) (lf 26940786647049) (lf 26940786647049)) (node (lf 98530627489893313900199942) (lf 1112518859728715788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192058031) (lf 8191147079233580695564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9887652997285959254020) (lf 125357412974692) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879702671) (lf 774706003769131038) (lf 11879702671) (lf 11879702671)) (node (lf 14295916741) (lf 990882084149420068) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 8781496933888400261134) (lf 2039929) (lf 2039929))) (node (node (lf 7895918115861830975622) (lf 1135014320964337722) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466535) (lf 7896017207143898185774) (lf 1466535) (lf 1466535)) (node (lf 1135028616763703452) (lf 135802974634054) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889525345) (lf 792723702961012772) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 12953313437) (lf 864793392700719162) (lf 12953313437) (lf 12953313437)) (node (lf 139100906021037) (lf 1117019159478976608) (lf 139100906021037) (lf 139100906021037)) (node (lf 15504007367) (lf 8707655911099364409352) (lf 15504007367) (lf 15504007367)) (node (lf 3522857) (lf 8191345264005464424508) (lf 3522857) (lf 3522857)))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 15772115117) (lf 8486258964412544385052) (lf 15772115117) (lf 15772115117)) (node (lf 876611) (lf 846775145766289422) (lf 876611) (lf 876611)) (node (lf 1974509) (lf 882782501369053196) (lf 1974509) (lf 1974509))) (node (node (lf 927828394321764486) (lf 878296495806578716) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132503030849709) (lf 7084333443002902364200) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798001593970114710) (lf 1112496871911751728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816699) (lf 990869991937769486) (lf 17114816699) (lf 17114816699))) (node (node (lf 981871590655615122) (lf 126456924258376) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639529) (lf 8412553066105004310580) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 130853897240686) (lf 140202699579551) (lf 140202699579551)) (node (lf 3514795) (lf 8191345250811324891172) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 1144039659342381156) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 806222407751811080) (lf 4362592303) (lf 4362592303)) (node (lf 136354878750888) (lf 8117459179931387346952) (lf 136354878750888) (lf 136354878750888)) (node (lf 3391803) (lf 990899678751719492) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3391859) (lf 4764852231) (lf 4764852231)) (node (lf 59927477723149) (lf 837755299040804892) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731087) (lf 1112518859862933518) (lf 7449731087) (lf 7449731087)) (node (lf 2056403) (lf 6051225688587089690638) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 878307491728326696) (lf 11879456905) (lf 11879456905)) (node (lf 434227) (lf 864783493874843688) (lf 434227) (lf 434227)) (node (lf 8255168603) (lf 882808893070671932) (lf 8255168603) (lf 8255168603)) (node (lf 139104664527037) (lf 8191147086930162090010) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12684861595) (lf 136352529055840) (lf 12684861595) (lf 12684861595)) (node (lf 16845873339) (lf 1116994970222919738) (lf 16845873339) (lf 16845873339)) (node (lf 15772475619) (lf 6936615357632695353352) (lf 15772475619) (lf 15772475619)) (node (lf 3260687) (lf 846773495559323696) (lf 3260687) (lf 3260687))) (node (node (lf 88253503491431971867082756) (lf 756688306724732952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581121) (lf 891787497708085256) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 6051171644292049518604) (lf 1941613) (lf 1941613)) (node (lf 3227973) (lf 8781650099156684619868) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205152083657170948) (lf 3416479) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130304007577741) (lf 1035913683048071196) (lf 130304007577741) (lf 130304007577741)) (node (lf 102157552558725185994768402) (lf 1112496870435356698) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114389) (lf 8707601871202370748430) (lf 16712114389) (lf 16712114389))) (node (node (lf 5704687641) (lf 878307492130979886) (lf 5704687641) (lf 5704687641)) (node (lf 9002857885867424759972) (lf 9298185926231953539112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725718605909) (lf 891820490371940420) (lf 68725718605909) (lf 68725718605909)) (node (lf 1148555360443547838) (lf 8781541976481743814682) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 52228882882575) (lf 1144046259834699888) (lf 52228882882575) (lf 52228882882575)) (node (lf 33538661785629) (lf 9150666030031676768320) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906676933) (lf 8781343808202534502408) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 8707863098672456384560) (lf 3440927) (lf 3440927))) (node (node (lf 3154452519) (lf 837753100017549336) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 135798813884424) (lf 1630403) (lf 1630403)) (node (lf 1080994218402152620) (lf 8707556834106585333772) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3293515))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 548869) (lf 548869)) (node (lf 15503532199) (lf 8855301930079440338968) (lf 15503532199) (lf 15503532199)) (node (lf 11953868501719538221060) (lf 806241099718197260) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129856929839) (lf 7231862344203410636812) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 756683911430455428) (lf 3178881) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8707709976289488437388) (lf 8486529180390187106332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8043744303020015894674) (lf 1062947928685772826) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443547861) (lf 7305703364793423233038) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981059645284696068) (lf 107214463893556) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 466967) (lf 9372062974519473537064) (lf 466967) (lf 466967)) (node (lf 68725718556701) (lf 1071964470836232243) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023841377) (lf 8781650062872800903194) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10671579279) (lf 756690508969213980) (lf 10671579279) (lf 10671579279)) (node (lf 95509714830349899919687708) (lf 1144030862041055304) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 134706081079493) (lf 7305649318299359805448) (lf 134706081079493) (lf 134706081079493)) (node (lf 3457315) (lf 1071953476928258096) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 8486213928416270598172) (lf 11342766245) (lf 11342766245)) (node (lf 963883583311200390) (lf 98415686975500) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8855513644349823500462) (lf 7305757406889440149516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 94568470151309) (lf 139651064135806) (lf 94568470151309) (lf 94568470151309)) (node (lf 35737416622121) (lf 8486313008707584557086) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 1112511164757819428) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 8707745986390446866446) (lf 2056315) (lf 2056315))) (node (node (lf 10268893321) (lf 107215269396544) (lf 10268893321) (lf 10268893321)) (node (lf 2023591) (lf 9150422825756193669166) (lf 2023591) (lf 2023591)) (node (lf 53332690001951) (lf 1071977669606621276) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926620958785) (lf 8707709969688055742500) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 12953297049) (lf 1116998270368809024) (lf 12953297049) (lf 12953297049)) (node (lf 139101174472877) (lf 1144046255204073568) (lf 139101174472877) (lf 139101174472877)) (node (lf 16175128805) (lf 8117414143935113560072) (lf 16175128805) (lf 16175128805)) (node (lf 3309873) (lf 8781650081564498575420) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 128655344124066) (lf 9150359765465805717532) (lf 128655344124066) (lf 128655344124066)) (node (lf 1925327) (lf 990869989521514510) (lf 1925327) (lf 1925327)) (node (lf 1007699) (lf 891789700623810572) (lf 1007699) (lf 1007699))) (node (node (lf 9731956877) (lf 107212853477404) (lf 9731956877) (lf 9731956877)) (node (lf 132504104607919) (lf 810740296735686696) (lf 132504104607919) (lf 132504104607919)) (node (lf 16644751572) (lf 1112510066051481648) (lf 16644751572) (lf 16644751572)) (node (lf 68727732019261) (lf 1062927585975828494) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1946378253) (lf 116561319559252) (lf 1946378253) (lf 1946378253)) (node (lf 16711622837) (lf 864790090944610356) (lf 16711622837) (lf 16711622837)) (node (lf 1144036915261587614) (lf 6936606350433440595976) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3227913) (lf 8781650068370359042084) (lf 3227913) (lf 3227913))) (node (node (lf 1351717) (lf 8486204919017992585240) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 738665109102297096) (lf 4228243487) (lf 4228243487)) (node (lf 7315742819) (lf 8191345235418162102280) (lf 7315742819) (lf 7315742819)) (node (lf 3195197) (lf 1062957272789778500) (lf 3195197) (lf 3195197)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 15906250925) (lf 864776895194464284) (lf 15906250925) (lf 15906250925)) (node (lf 14966972615) (lf 78073916481550) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 8117261024846317568014) (lf 2007157) (lf 2007157))) (node (node (lf 188435) (lf 1135014319756378152) (lf 188435) (lf 188435)) (node (lf 1532083) (lf 1144006672785145896) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 999902477677985843) (lf 16846135515) (lf 16846135515)) (node (lf 1139548161054572732) (lf 8117414153830718210074) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12684861581) (lf 139651063988320) (lf 12684861581) (lf 12684861581)) (node (lf 1548349) (lf 1080969471201968192) (lf 1548349) (lf 1548349)) (node (lf 64328745918533) (lf 8707502788712033533960) (lf 64328745918533) (lf 64328745918533)) (node (lf 3277077) (lf 8781532981377116962864) (lf 3277077) (lf 3277077))) (node (node (lf 95119098552483) (lf 783709904489005080) (lf 95119098552483) (lf 95119098552483)) (node (lf 11806492703664705568816) (lf 1062924286098300936) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 13429788193594314408036) (lf 8117206980551277395980) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 1062971566440939614) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 8412679151501408124952) (lf 15503581351) (lf 15503581351)) (node (lf 125358554259650) (lf 891811141905858572) (lf 125358554259650) (lf 125358554259650)) (node (lf 110621361578709332567834702) (lf 8707601870102859120652) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 106507) (lf 107213659177000) (lf 106507) (lf 106507)) (node (lf 34637904994319) (lf 9298275991627431346204) (lf 34637904994319) (lf 34637904994319)) (node (lf 5704933445) (lf 792723697793630244) (lf 5704933445) (lf 5704933445)) (node (lf 1040503) (lf 8781442890692871716878) (lf 1040503) (lf 1040503))) (node (node (lf 5838675991) (lf 1116999922052169780) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 864785692898099244) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492372788973043740) (lf 135802840416324) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023808577) (lf 6936768495413189017636) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 14966579351) (lf 95667175882798) (lf 14966579351) (lf 14966579351)) (node (lf 106115557187765) (lf 138546787385416) (lf 106115557187765) (lf 106115557187765)) (node (lf 9003074083391570215076) (lf 8781388844198808289288) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227941) (lf 8781532987974186729532) (lf 3227941) (lf 3227941)))) (node (node (node (lf 73733) (lf 3539297) (lf 73733) (lf 73733)) (node (lf 11342749833) (lf 6641584557038233780252) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 1112473779885522958) (lf 40136939708425) (lf 40136939708425)) (node (lf 70926084202605) (lf 8781496932788888633356) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 9961448981879698046982) (lf 878304192119652376) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62126769446957) (lf 1035914782559698974) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672278) (lf 1071955128611618852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523833403) (lf 8191246159524894654478) (lf 8523833403) (lf 8523833403))) (node (node (lf 1515673) (lf 1116998268757762112) (lf 1515673) (lf 1515673)) (node (lf 3825639465) (lf 1080959575597318190) (lf 3825639465) (lf 3825639465)) (node (lf 69825364451359) (lf 1071978769118249054) (lf 69825364451359) (lf 69825364451359)) (node (lf 116061638501487749844697152) (lf 8191237164420267802660) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 105563720745112) (lf 138548129792072) (lf 105563720745112) (lf 105563720745112)) (node (lf 139100905906333) (lf 9150621013826612281444) (lf 139100905906333) (lf 139100905906333)) (node (lf 16175128745) (lf 846751505326768136) (lf 16175128745) (lf 16175128745)) (node (lf 3522869) (lf 1071960073998024764) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1105927) (lf 3162479) (lf 1105927) (lf 1105927)) (node (lf 59926672416805) (lf 6862999529118679597084) (lf 59926672416805) (lf 59926672416805)) (node (lf 128657491869890) (lf 999877188910473230) (lf 128657491869890) (lf 128657491869890)) (node (lf 2056437) (lf 990868892426141708) (lf 2056437) (lf 2056437))) (node (node (lf 11879456911) (lf 1144021518205829148) (lf 11879456911) (lf 11879456911)) (node (lf 132504104607913) (lf 9297969753449839362088) (lf 132504104607913) (lf 132504104607913)) (node (lf 16644735128) (lf 1062947930162167856) (lf 16644735128) (lf 16644735128)) (node (lf 68727329366109) (lf 8117306067439661121562) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069837) (lf 1144030866671910996) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416524441) (lf 1135006070466150452) (lf 12416524441) (lf 12416524441)) (node (lf 1859683) (lf 8190984947447971807240) (lf 1859683) (lf 1859683)) (node (lf 3244301) (lf 1071946879858491428) (lf 3244301) (lf 3244301))) (node (node (lf 29140078338083) (lf 6862900447727854010392) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953575583) (lf 806241099449761800) (lf 12953575583) (lf 12953575583)) (node (lf 16040960235) (lf 8707863076682223829000) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 8781641079862801956934) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 12684992653) (lf 9371810766343270563868) (lf 12684992653) (lf 12684992653)) (node (lf 16174932113) (lf 792718204798894106) (lf 16174932113) (lf 16174932113)) (node (lf 8121131061) (lf 693632416530776078) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 107213927022636) (lf 14161240211) (lf 14161240211)) (node (lf 4094107701) (lf 1026913080728879144) (lf 4094107701) (lf 4094107701)) (node (lf 14967070875) (lf 1071960072789655603) (lf 14967070875) (lf 14967070875)) (node (lf 70927023726687) (lf 846761400931418138) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 990895282651873420) (lf 1144039662764933220) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 33539064504365) (lf 9150539929242110165056) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676963) (lf 6493947543058389352456) (lf 15906676963) (lf 15906676963)) (node (lf 3162395) (lf 8707755012281399296048) (lf 3162395) (lf 3162395))) (node (node (lf 6641602578041397330052) (lf 810731502253277208) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559217) (lf 1071931485487259656) (lf 12953559217) (lf 12953559217)) (node (lf 13429788193594314358828) (lf 639588121490604044) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 9298194924635115274264) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 1112511163147206668) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332299202606) (lf 7231916387398939181068) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1206980094170578948) (lf 13087408200) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 61027123585039) (lf 6862945487022662680606) (lf 61027123585039) (lf 61027123585039)) (node (lf 7852433477) (lf 1112496871106445348) (lf 7852433477) (lf 7852433477)) (node (lf 2089207) (lf 8117414147233648443406) (lf 2089207) (lf 2089207))) (node (node (lf 14429642899) (lf 107214866546746) (lf 14429642899) (lf 14429642899)) (node (lf 1515671) (lf 1135001672419639340) (lf 1515671) (lf 1515671)) (node (lf 138553297944788) (lf 1071965570347876403) (lf 138553297944788) (lf 138553297944788)) (node (lf 70926889590897) (lf 8191147092427720228900) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8191210140077751713934) (lf 864790094165835828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665309) (lf 1144052852273938504) (lf 103916399665309) (lf 103916399665309)) (node (lf 13208400238163494748198) (lf 7305703361494888349704) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375401) (lf 8707755018878469062716) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483134469) (lf 3539301) (lf 2483134469) (lf 2483134469)) (node (lf 12550791341) (lf 7822176177757792567324) (lf 12550791341) (lf 12550791341)) (node (lf 745551) (lf 806241099852414990) (lf 745551) (lf 745551)) (node (lf 16175194349) (lf 8191237151226128269324) (lf 16175194349) (lf 16175194349))) (node (node (lf 81605370723245044522893318) (lf 1080971123154092056) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11216124835161333678120) (lf 6641602578033813061672) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14967038151) (lf 846773494955343920) (lf 14967038151) (lf 14967038151)) (node (lf 16980598971) (lf 8191345238716696985614) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590831888008332066826) (lf 116561319460936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 9298194936729743179822) (lf 4362543129) (lf 4362543129)) (node (lf 105785658223678075989245982) (lf 129754385612908) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3252619) (lf 8707755005684329529380) (lf 3252619) (lf 3252619))) (node (node (lf 1335331) (lf 139647641436256) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 135802302988339) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16711983273) (lf 8707745983091911983112) (lf 16711983273) (lf 16711983273)) (node (lf 3473719) (lf 8191345268403510935620) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 9371756723147742019612) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 1062927584633184270) (lf 5302181903) (lf 5302181903)) (node (lf 2056439) (lf 8781713105571002810380) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 1116999920575774750) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 9150422822457658785832) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8255152219) (lf 98418102894640) (lf 8255152219) (lf 8255152219)) (node (lf 139105067180221) (lf 7231916395095520575514) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6241624093) (lf 125357412614240) (lf 6241624093) (lf 6241624093)) (node (lf 12819341499) (lf 9372026952319524274228) (lf 12819341499) (lf 12819341499)) (node (lf 6913024035) (lf 5682236760618164142088) (lf 6913024035) (lf 6913024035)) (node (lf 3162383) (lf 8191201142220318539824) (lf 3162383) (lf 3162383))) (node (node (lf 55528357437477) (lf 9297870665461944008728) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 882780298319126536) (lf 12819226783) (lf 12819226783)) (node (lf 1958123) (lf 1062924287440945160) (lf 1958123) (lf 1958123)) (node (lf 3547567) (lf 8781713137456840015942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 963856088607408156) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107815056) (lf 1112492472388780058) (lf 16107815056) (lf 16107815056)) (node (lf 7852564533) (lf 7305649321597894688782) (lf 7852564533) (lf 7852564533))) (node (node (lf 5704458259) (lf 1116999921515298860) (lf 5704458259) (lf 5704458259)) (node (lf 134702591025317) (lf 1134999473396383784) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332555817045) (lf 103366106546236) (lf 53332555817045) (lf 53332555817045)) (node (lf 140204578824415) (lf 882790197950447642) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 34636696870927) (lf 1135039055815114763) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221977645) (lf 1135012667535917120) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497681061) (lf 8117261021547782684680) (lf 130307497681061) (lf 130307497681061)) (node (lf 3293467) (lf 8707854091473201627184) (lf 3293467) (lf 3293467))) (node (node (lf 8412526040113556504708) (lf 837753098406936600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 74775381041160) (lf 680003) (lf 680003)) (node (lf 132507057823917) (lf 7231817308207136849932) (lf 132507057823917) (lf 132507057823917)) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 7084261378811794538524) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217785703672605851654) (lf 1071933684510515212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735759) (lf 8707655913298387664908) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 95117487743109) (lf 126456924602470) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 9371720695450234617886) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785989) (lf 990890335318802468) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259515448) (lf 846754803861651470) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1253401) (lf 1144021520219095098) (lf 1253401) (lf 1253401)) (node (lf 1466519) (lf 810743596881182766) (lf 1466519) (lf 1466519)) (node (lf 138553297895580) (lf 999920069864292403) (lf 138553297895580) (lf 138553297895580)) (node (lf 70926889525313) (lf 7231970443788607258660) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 10671562897) (lf 1026922979286351930) (lf 10671562897) (lf 10671562897)) (node (lf 139100906021021) (lf 1135033558256894048) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007335) (lf 8781442887394336833544) (lf 15504007335) (lf 15504007335)) (node (lf 3391789) (lf 8707854098070271393852) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3506535) (lf 4630814725) (lf 4630814725)) (node (lf 102266259734690) (lf 9150341751067296202780) (lf 102266259734690) (lf 102266259734690)) (node (lf 876635) (lf 882783596854009870) (lf 876635) (lf 876635)) (node (lf 16175177905) (lf 8117459182130410602508) (lf 16175177905) (lf 16175177905))) (node (node (lf 927837190414786694) (lf 878300893853155356) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 106114751783081) (lf 783718700582027304) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868629) (lf 891809487940640816) (lf 16711868629) (lf 16711868629)) (node (lf 16846119099) (lf 8707863079980758712334) (lf 16846119099) (lf 16846119099))) (node (node (lf 981886983952629915) (lf 131954482479176) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639513) (lf 8486340042399976734772) (lf 8120639513) (lf 8120639513)) (node (lf 1144036915530088654) (lf 5239505895649074839560) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3547567) (lf 8707854084876131860516) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 1144050654458658936) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 1112467182413004808) (lf 4362592287) (lf 4362592287)) (node (lf 136355549855912) (lf 8191246156226359771144) (lf 136355549855912) (lf 136355549855912)) (node (lf 3440955) (lf 8707863109667572662340) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 3424627) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865974057410596) (lf 8412553052910864777244) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1695943) (lf 1071955127135223822) (lf 1695943) (lf 1695943)) (node (lf 2056371) (lf 6493947546356924235790) (lf 2056371) (lf 2056371))) (node (node (lf 1187977) (lf 107213658587176) (lf 1187977) (lf 1187977)) (node (lf 483379) (lf 9150449844055423057960) (lf 483379) (lf 483379)) (node (lf 6376087579) (lf 1112496872717058108) (lf 6376087579) (lf 6376087579)) (node (lf 139104664395965) (lf 8707655920994969059354) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14832345243) (lf 138546787385411) (lf 14832345243) (lf 14832345243)) (node (lf 138001394393243) (lf 1144016568389795898) (lf 138001394393243) (lf 138001394393243)) (node (lf 8634112179769926238370) (lf 7231763262812585050120) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293455) (lf 7305793455477668479024) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414894044227608610) (lf 8486258962213521129496) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 70922862583857) (lf 990866690986631176) (lf 70922862583857) (lf 70922862583857)) (node (lf 68726792478821) (lf 6493893502061884063756) (lf 68726792478821) (lf 68726792478821)) (node (lf 3260741) (lf 8781713149551467921500) (lf 3260741) (lf 3260741)))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915460010125) (lf 1080949679992864796) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 1112497969947000858) (lf 14430150867) (lf 14430150867)) (node (lf 16712114357) (lf 8781388847497343172622) (lf 16712114357) (lf 16712114357))) (node (node (lf 5704687645) (lf 107214061240366) (lf 5704687645) (lf 5704687645)) (node (lf 1098981675520925874) (lf 9371972902526925963304) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718605853) (lf 990899676335603763) (lf 68725718605853) (lf 68725718605853)) (node (lf 1148553160883421374) (lf 8707854079378573721626) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 52231030431759) (lf 1135043458626453624) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570810909) (lf 9372026958916594040896) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676901) (lf 693629117995892744) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 8781650074967428808752) (lf 3490079) (lf 3490079))) (node (node (lf 6912548903) (lf 8412553050711841521688) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 806222408020246540) (lf 1728707) (lf 1728707)) (node (lf 1135039063399415980) (lf 8781343810401557757964) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342667))))))
set_option maxRecDepth 524288 in
private def p31817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1adc122515781221d143ac80770162047c0b881aca29f01848a751558ac2454e10a85910b75454606b816904ca029a8a3c0d1228d453e0318328a29b171430a5005a17201dc19d9004a2971b0c2688516a29341042f4514782d2451602080a2a287122489f47498f9e1d228a0c077227f12ac08f84c8811b057c375408b81160054046513d8d021b92208c3fb0942012c208429f8bae0a7c120513b80ae42e20fcc22d065107c60fc801903e144e62728664a26f08cc19447bb861e1f5c3dd477190f21dc287bc5d921ed17062e085bf0ab2169289ac6790dc942161fd8045210944ce1fd8410a2631d143a6c8790e9944be1ff844ea25b0fec0258412a2573e243648f90a253091c7f7c2e71fdd449e49389350e1a24c240bc81710a61f7a80fc4e30a311d563aa87cf1036407a892c62121ad448e00e80bca0671aec37e4b098da217aa582d033057126ae5828af70e1a2c224d3c0a1112926964d589a50e1a269a1b2c2e706c9448636586d11d79447e2ed8664847b08f4227511d825a06ca88dc3e1071144660df82448f531f3c3d4511788fe199242ec85d0c95445600f81f28eff20b43bf5113a20e19923b1c5610bd101f643c876280f701f4000807aa223035423947f190de1fc2887c63b08e14436084876590ce1d92885c86d1051201e4378806a21306fc0fa51078802176422751058bb61764332510389c6146a880c351048d43fe1fd8045082543f60c590c6a1f7009422750f989de04fa87bc1c5048d436e02390daa1eb100433250f385e20e32878c26b042543be0df823ea1db06fc0f750b386a242ca3e3c8790f8d43ae2a4850ca1d3005c0a050e7889a091a872c26b2085438e244850ea1c3017c0658ff0a1bf21241c487c990a61f22845c7cf0ea910ee21d8437211543762508518a1b709ac05450d98bae42ce12390b30485204e43c8812a1af175c1238027089d431606290c5002a02f286ac5d7089d434e13581eea1a3175c10950cf8356133a37bc16909c6151428c851b0dee433634186e4a197017c06480bca193175c12350c789de04f2862c0c5218705a405150c1805a026285fc439215d42f634d86970a7d42ee0b581b48edf02643a588770ede051c84550b9805a01e285bc35b027d42d60d284ce8eeb214c3ba50b3837e0a1a858c1bf048d42be8538098a15b1b4412e81590bd63fdc04d50ab8a8e2062854c2eb05d200a2853cff70bd5429610e81dca147168421447a790461e9a840c039210106460c68191065107ae0ff81eaa14300d404e884b9fee17a22a3c8231095150e2a384450a85427e223844d0a81187e30f8619089d415e34b83d520ad1bf634b86fca13b0e7435b86e4a1370b941a282fea13301dc3abc75710ee1d0a3ffc7ff0881425e1e883f08e8f219c3a350958eb2211643c8844a12716e4266435585be04cc1aa509185be0d52847c7d110ff220443f508d89be05e409b508b81d204da844d07f01311f6e43c87daa10f1b8428d508589421042841cffb0e95420604b840720ff1d543e787e2a0fb1fa4433875aa0f71a440f550798ade199283bc12d010941d616f83c302661a3419f810d207541ce25b8540a0e3126c332506f8d0217d4371505b8d1a0ccc82d506d87b2189a82ec68120b941ae1a483d1059e0fc2802c221061e40143cb50698d0a0c0281dc181061e40ec3be47af82ae37ea39fc73f0f5d419e34b86b10df1200e43e8802a0cb0b941d183410d0a0bfa3d8c30f0d421ec444088688f3721643cd50638fa621b6437886ca0c3049439e887286070b94181505f8d621b9282ec5f50dc9416e35082f310b71eac4354809901220f642c883c8e831d0442d864aa0b31b940b585188f5721f43d550578d7a1bf282ac7410f620c3a41cc8811071414e18790050ed1414632f8328a09f1a24180476b825a022239ec73d0ed5413617386970d7a199217ec2e505f90c06172830086a70b7c1a94ad38d621bea562c5d5042706fc12041bd837a084a3b3c8530ecd1bae274813c85f70b9417d46e98dd6193c3744a3394662b141b88ad295c70c3c80287d095bf2b8c56e870d15bd412e5bc8ba70e4a2eaa824c169208f01240515045896e109a141c2832087011c0525041908e1f7643387dca07f0c841f844b18d2612c281ec049082540ee43787b488530ff42145039809202921a7c349069e06ca13bc277014940de01b824d013240d615990338e9a21e43d2473781321d3c39b87dd081140c607e838ca05f1434816c7512057214c40b502987e615a401f8408a04f175422750258c8211da811c1e320431f843c9c8230f25407e249850ea03b13ac332501b8c72173c2fe501980ba405e149900aa02b13bc2274ff5806e3fd404c501388c618ec23a4099811e0262808c0db2011403e31e85fca01b00fc10e842f00ae01e2805c0910165402613280a4900b12bc325880510fa21723f2c8770fc9401e31885e8a00b22043d85003804e0064209500180ba02ca7ffc74b1ffb21dc3ab4127824e0ca27fdc8770edd3fe63b888790eb13fde42588230ea53fd60f08ff38e9e1e3e433878e9fe3119405f430d888e11ca183c307061a0f92415c82d1055081e34c820706513fbe1ea86bd06c9188e34b86231fdb083c2d24115897a04542674377865a0b740ed837705e507ae2a8859483cf112c0f381eb0051) (ReplayFast.packedGroup 6 0x1d34846525389be04da3cbd0550f2e08928b1c3fd22c549462be840ea49f01ac194443b887602c2926c0e90205492e2ea82670c7e17f2924c4b3090d491e0588fff012d49162e286090bd1490e0288076a483488c04b50158bae405291fc241048a081491ec3d3054148ee2a48508a473090400c80a8a46f010406880a284fb035c13e80a6a46b41fc8b75233812e1d9c3a852318b4610aa917c24d013148b60e2855e83a7074c084522b82f21dba910d221200148a622d81790169489e82a8769024948961e683f0a197064c23690caa44741fc20452218eb21d3404c521f8ba648762e88664a43703a40a3882ca43307bc0f9858905fd485e0b886eaa3eb10bc8fa52158ba61744095459b8c6e173c2bf859aa4271584204521187f6113a2bdc57b0bfd483e27983630281483622d8888a4170fcc8f55209842a01e22bdc57b0dcd481e8bc875700e947a622d91e8a40b07042ce855ea407008c0f951638b9e458a900c58b225944be1a382fea0fb41f4800459b8b3644ba8ffc4e709d20d928fec24d043a430489890b8a3f7092404c51f18b1215dc8f851f9849a43028fbc4f10cc944be2fd86db0daa44e48978664a3eb0fd48f551f38af615bc8f8d1390a36146436a9070a3df1d2c8b55183828e460a8f6c24d201a44c486051eb82aa124c42e51bba37643028f4c1790161479e13685fca3cb09cc05251e3890213b433242d58926040a118c267046218fc16a51b9837e08bc8dc51e18912477e25584c8a3bb3ffc80051db8e9a02728ecc74b0139475e05f819b018547561ea86bd0e0141e62bd9078a3a715ac41a87f6a3a3111c2fe51cf907a1eca8e6c78f0e9e02728bcc45d22f1472e3ba8440a3930fcc02b842f0e761f8c20351c7a2ce101a095c49d094a1992093c12b024d47163f191c3a116025a8e0c74b012d46fe20e8407237b1f943ec51bb807210bc89d81d7081146e6021857f03e546de31f857f0bf946d635b9118a3670a2456251b187a60d928d7c74d012d46b634186e6a357124c20351a98dd226328d3c0e9029604da8d2cffd0161468e3ba875d0161468636486350bdd467e2b1887aa33b124c01e87731ff61f7440885dfa2de177c287519b803a02128ccc5a10849465e3ec84d90f6946562099133093a1a1c2b88664a02b11ac80a5193a20204e28c8c12100e9463e01d81e5021215842448414a31b0194014518b8d9218d42f55189896e1092880c1b72201461e8b38408a30b1d643b8918381d204da37bc46b0ded460608f8102a2ff10bc203517d825a022a39ec73d024945ee1329038a2f3014480b459b8382166a8bbc0dd036545d6419883aa1c7134c871517389a61ffa442c7c3110945c62bc858d0cc945be249840ca2db2154309516b82aa026a869c4d9214703a409c50a18b221bb4307508d805a025a840c4df0edd416e02880b0a08b0954860500584aa21f22cdc5730b36157a0e9c1d30e612226028900a91031d3443ec035013121ee0dd87b290f30a4c800487782f220b400480b090df1714149861490cf01443a58ffd2015218e233886290cb06ec3fb486389c641ca430c02d2009217e02390d290bb023c8404859811e428208ac69b02291dbe01a876e909f19bc82d473787e61cda416c093211907ae34881ea8ff3119c82245978d22165a2ccc6910b3116563488594880f0fcc203440b87e6102a206c3f3081910261f98408895f1a4c257469f8d1a1a7a350c68d0d411bd634786f48de71a3c379442387ea108a09ac093026904e6049813888370fd420d442187ea108220fc3f5083d04de0498136816b024405a42f385ba0bca057c091015d02de04880b681630244058441d87ea107204bc08f012d026e047809a813b023c04e47d788d2428a3e1c7d70f851e763eb879c8f031f5c3c0476d8fae1db23e7c86f0ff11e2643787888e771f3c39d47cd8f9e1f323cac7cf0f291de63e787788ec31f3c3b047b990f21ee2399c8790e651e3643c878c89c320b4270480b905a202a0ddc859037520d642c8834906721f442e473990fa1ce2411c87d10f5207643e88328f7b21f43de479f90fa1e7a3c1c8810f05203e41188888f97208c3e5473590ce1cd23f4c8670fd11ed643b87b48e6321dc398480190ee213a3fec8771039192e432864a8ff7218c32547f990be192a3fbc8610c95138640784e088fb200423e44418ff611023fac7f908811ee63fb84408f6f1ff422047b58fea1102187c7b9061d1ece3db830e8f131ed418747878f660c3a0ddc78703751e163c481ba8f071e0c0dd47398f0a06ea009c73900251cce39980128e771cec00947358e6a004a398c7310025400622b809120012b4e34b8ad2885b0ff4216442587fa109237cc6970df11c0634b87008df71a5c37d448787fe121a37fc6970dfd03c617580f085ff0b9417f4fed8d323fb22d2c6990b490dde33b837688570ff4215442787fa109a2afc4010abd103e1fd840e882b0fec20a441387f6104a25ec69b097945a623290ca958b09b4562503d87f640f2429c4890a31208642988208edf023c3b751678fb61d128b2c4e921b9458e234844ea273139c89c516188ce41ca8afc4450a3121564118854a2bb15c42c08664a2b71bbc30a40b380ba02441fa87450eb21f9c03b8079016202cc20e810f078e07f480247378072096c2b48736a2b3)) (q (ReplayFast.packedGroup 6 0x2c2e988809a8f8b01ac918464d80d2493a041c6830cf21b7c34086db26ce020c207864d1616133c8eb83e1034a036406685191c5a3a6c27184e90f8a4b847d291991dd5475e01e8f59034a036406685191c3e3a3427184e90f8a4d747be8edf233321dc3a550c588be118425e4b0b8cf21b7c34086830db6103c32684cf034a2c2c28c87c509d203646fe81491c592c2e0d281ab14cd2946377860e8f8b05140a992bc8c9b4d9c04186850db61a0c34086df0d86194432a86530c9a3d947c683e10f8a025401a825102a602743a987a70f960e241c6835105e23cc452882b505720a2410a81f12212005400c90d9048e3f14223844d24fa0a4c8eb8ea694a318b43198fc51487118c23847c58d8638e43e28f31008e09ac8cc47c5961638e47c68f6504960bc41c687c51486028428c8a51088a138c27481a3218a4d12585cf8d02924db2521cb0b14854d9e32986790d06190c9b38470a6db38e4779936b89d24b6a585c1a916154af60a392bd0a31443e231910ea6d3053443b4415809210529b3c45f08c2045608a84c6a6ab015c217807680ab015482a534388aa10728ccc1bf03ed44268848286a1f712dc2634a6b8c8611c23d8c2190f6129a6234919894cf299c534840514d5287e87d814081071b6c33c86df0d021a0c342808326be287c9aa4fe788c211ca50fc0d91cb23eb49b381a50356067c50f80cd1d8d287e07185191f0a138c2748fe71e1605340bc8a1f14320a9c9a1535f8d064d7a9b3c24904ae07c47a6536589564d8622b930281071a0c041935f8cf2133a0c8c19122d14d5e074882c81071b7c36d86830d02020c9af93571f5a4d8406c81531cb14d8e0bc905aa6c3375c019811f26c21d143a6809701b239629b0c033042a01ec03a842f009e3f6422f84290b5e11c29afc6830cf24d563299354a6bb054c04b535b82a64d6612b809ca6af103c7e340838d0619e4329808326ab131c239846108be04529a9c169014d4d461ed86fea69f1a3419f810d0f114d3602892a500f14cf60748035267a04e29a5c2dd06e2213a9a4cfef0c51044e0898196a68f00e404c509980a2426480553459d4e3efc77988779ff63ff422d8876a043102481081e4a68748a498d87590006476a265c69b0d2a132a9a0c05100ba352a99fc0e91bb5490601c9240822f045c014533d8eea1d4404e533b84ba096c7875339a6723d6412b8f18a67309441268f26a66f01440575335894644e2999c05d08ae02da998c255049e094c702532f84aa4cb293fc66f24fd4cb601c9089080d4cae34c86970c494ca602e80511b2d4c9e0288078a64b1134054801904894c8e0348428910322043d2532181d24c6a98fca2b14360dcc50e531d81d2052498dd22926333fe4416411d802e005408e51a580a246943a5531784aa18c42f5531582e21502068c04101a20212989c15525d24c46816850aa61f1f6c8d5530d80ba107a985c085010e0814093530988ca11ca29ac6ef0a694c1e00b80a2a14f429c04e530587de0b5a981c05d08394c06277818b0a814bfe869810906e6143a97ec6d10a1d469e26c91a6a5f7175412252f9902e143a97bc7cd10354bd620392f3902e142a978c18701794bbe0168051111202c485c8077078e043415281fd10c14bb60a092eb80460912974c03525cf055404b52e580ae1072971c14f25c300e404b45df87e600e42498155012e1d2c3a787510f6a1f7481585dea5bf0d6c0a050a98b6607ca104c0292152082419446b58d661ad422752dd802a007c0fb47d780ca1f5a96dc1690a314b6635886e2a5af19bc35052d587960d92969c3d90c422b4a968c6850d6e0d9418983d3158a0bf2967c709259b0f041f252cb8c361bfa964c61f0df5418e1df871b06721a7c83183e4a58f1ac437e52c588be103c89985a7002a10a2875c63d08e11e7e26990ea8f3302440bc84df253202c206bc0d7014d097e110825f0f3e1e62961c0372583096c04c470187b61c0295fd1750b294af62748eeaa577146428f84d10d864ae63da88430bd509de0238276a56f111c95ad09f0a7e0f6c37d52b385c21cca943c05709a64a1a3cdc79b0f594ab611092ad0ad54ac60af92af89d21462956c81d0f314aae2268518a55313a40a052a7825e04a419452a5a34a1d0a951c14f09b2142a90ec44120561422301c6030bfa1acc90e446d8e6a1d3a0c9c46d032602f23cac79510994a8601685e91fee026294fc4d90f714a767fe87a2a5373ff494452998ec21ffa8b6d16d0f6d4a5e0058078a30f10bc0199186a52b15f481e5293a0420782948c74900f1461e8068569230d49ae276926aa51f1eec43a528d89da113a945c03f0ad21032944c05d08ae02c225dc4bb084d4a1e26b84d5006610bc20e8077021e101c204841d083e12442a88804a50b0a4c05a528380ca1fe2069c04101a5405e22e9016a503058c051527f86661a7a93ec51b0a321a0c35986648ff30ff43fc527b8a3249e62448406a4ef1af41ea86faa2cf459c8d5c03d235549d61279006a4e7176c09552718aea161c332526fa0561102936c759108a401a935c5db089d49a6309926790aa1d7a932c58503e9034e0699008a4c70124930c4a12265497e2b490078b8a401a89bc229226d49762719026a4b711643da5259a446027292bc40512510bb601180e503ea0bb408052558e8a) (ReplayFast.packedGroup 6 0x1f8a13bc8851b5e036413b8fa302d211cc23c93c908be190c31e80471f363d747d691871e5509de06c8fe71f52116c8098faf110a36bc24984d304ee3eb49f2c63d08f109de1f980910b8a1ffc3da87610fb245e49458f5d04ee3caa94cd3e51f464fcc7f38fa909a6116c8098faf01224fe4321863d1eba3eb42e2847308be3e6c1fa929920314fe623c93f381b2037c0718e311b5e3d749f9802d00a202643a58ffd202e4fde8878faea7cb4f949318e30a7cb00d467a8cf927ee18b4321863d0c763d747d68faf05264fcc9a285c508ba1d4c3a585470f4e21547fe931725e20ad44379017016a4b3c1df93e4a7ef00d423c847101be038c22284631b5e3d747d78051202e4fcc3ac874d013a051486e53f58c8611e292dc4d324b54fce12a824d1f5a48047955009849a0272442c0d50082402444253a581aa3f9a985c293277122167ae8cf719f6010406a88851d3e017c8b4930b274922168098faf052645140a291111fce3e6c7d4815b1dde03a49dc46f3878a1abc1a988850de5216e9f6885b24fd369e0aa81531b4d4fc625c8540a7df051c0a58e4aa1371a2c84d41978232065a839d0731f3508960398224a7db19bc17953eb86824fa634282fca7cf0f6437f46a98e121aa437a51a59d3e05e47d4508da34a4232411c69f0da71b4c411886aa7cb4f843e953b188ba4ec2960c039258241fc9454ff39fe6078a9f1c46d01314956016805124aa01e29eed3dd026d4f8602c805b0f114f7e1a3867f05f94f7621b80b0a7b71d1c03a53d98dc217fa843c16b210d48ce91981008feb1f743fa53d3913600a29e0c34d212d4c2e1eb930aa74703549d1405580aa36dc06f917d0c5a4f4c2328ea708be3ecc2318fc50c863d94149845120321d7c3d380551b6e037c10a822f05663cc49e090371c71083e10782a0a7af037c7f353d380aa36dc9e1c0df08e54efe3b08824a77305e44168ff926654ed61f086cd0e594bc615983350569445e0b693c49a0700dc91741bd844e168c0de419d89d24b7a057c6df0cc901563218f651f8e06741f08f8d00aa05ac31d8fc527a23a9c8bc87590e9a11741498051015e38e4016862d1a064ec42e1922f0132025c798824926e24ee20cec63b1f8a190c7b293d11d4e45e43ac874d08ba0a4c0288fc700aa4ed40578e39005a18b405e82b51e6209447c6819d2762493c681419d8c863d940578e3904a23e34124802d0b86025c9b8819d1de5340e6818d050dda1bbc7df84e308c214fc883851b0a321b7c36c9116a16f138c2308544833b02bc0a38e38818313a40b290b6817b087412682b880ab18b43218f65015e38e47dc80551f1a094405e8ea708ca05649da8fc70dd20f8436680cd056a262c4d48289033a030205ec0af1c72190c7b280551f1a0944860874b1ffa02f202ac0af1c723ee43218f6525d21d2c7fe80551d4e02f68bc93c280ab18ec2328fc500aa3bcc033801d030e05741ad813a80cf03349784055815e38e4974874b1ff6422c0aa91a709b2434c0b8835100aa119406680bc80ab4ed43218f65015e38e4047862d003e019c7d983f508aa1ffc2e18247048a09a41448249277d014e0298054a76b02bc71c87a50e9a4ed49e987a31ffa1e943a686431eca02bc71c802d0132025c1248251028a3e349eb81471de64dc41ad85d7027e3f140c391791d4d4f5e0578e39005a1e943a6809709d24ee29eac1f70b6a07ba9e9c7a50e9a190c7b280af1c7200b49178f30a7a3033498453c38c763f12057c0af1de6190c7b293c31d4e18b40ad80d92792029c02382491e6208748098fc5279f45e4149929c815f190c7b293c31d4e02bc7c6814901b24f3c8bc90131f894f3e07487590ee220b47f38fbea6c7116c9b14a69896e29a294ed29d056502be0578fb902da4f3606c826f014d4f1602393c4a79709bc05453c981b2028a057d3c31d4e02bc0bc8fbf247303647f340af8c863d949e18ea72792059c0289179015e48e47e253c98eb21dc48d35239851209bc2eb9238a78f011c13f80a48c57112c31553c584fe02a29cec3e127394f0e062930885f70d1417d53c18492092c05381671f194efe159821d1e614ef62339188a7634ec480553bb889600a29dcc1471de54ede0d88051023e05c4952d2a500ed4ed69748fb8a7671bbc4d85115802a44529d8c75f10aa18529d7c45526d94eb622e900aa757117c0328428a75308fc9d3c02302814e9602f8ff0a747010405253a185264e7e81a809aa73b1b341c4539b8eb21d3497450bb87de42ea9ccc16322894e5e076818502794e561348212a7270a042ea9370a7231b442e290a6a71f0b7c1e187baa71b07fc9c5c5510b2d4e261d386e8a70f0d6c1214a1f89e60d7c50f538587fe03bc278813d089e05c422880b0a6e7115c9b953838c7a11d289fc74f0e8e1d2c3f2805708aa01dc89f841ca7031b840b586010a3616242bb9138a23b037c88e537f84da44629bec5c50b9a474a142c285014d4dee06d8276a223117c8885379808244ca9bbc039080d4dd6250840ea2eb15442e4917520f54dce3f28ffd00ba4c0c05884ab26294dc60df835b04894dbe22f8472a6db015c20f53678d86179a9a2c25501314c4689c851690a7051442952bd84aa42fa927c145012d470e06c90e48a1b14348e1881aa463038c23c51d781de121a841d083012d))) (q (q (ReplayFast.packedGroup 6 0xd6c93e8483028134ee01a80969a5b34b45f7878b1a76307a696c78b183e024417182e105ba01440168d2d1a4a4ba40aa874b0e9e1cc43b283f50202042468b811f0912117c20784cf0b6611c2696c0510f16307c17182df1f22134427484e3191234b40a3813908b605e48d14f918f16307c01690dd028a05ac67784a10822103c656856104ae47340f14cd180720b8c16e92e9092633427aec039246a4ba20f1c2e105ba00dc0f14d3ba10a0114692913305c60b7424492e9006a33460aa885da21a1d3a429d37710a64b823e4c3f310b9004e3b380128f23124c945478b84c21e2c06c80a68f1709849d18bef005e0144048878b07e6341c06c90388f170b8c17087350ee60b7c0a2816902b63d72130c0910f1633443c88bef00a21f2412482e305c20b7401680990ea61d2c3c987cb0e620fcc683826104c6099c6568cef1a62078c7d1856126ea34923e4c265183d1e463c58cd10f22098465647918f1633443c8878b19a2099460f803704920b8416e87c90ea61e4c69d81e28f931e2c6688265183e00dc8fd479184ce34c23c5cf9104d632b401d8f9104e634c41358cad049209bc677878b17de34ec17082dd03c61e4436891471a491e463c887c905be0b741c58145246d34ee2b0856921fe341a3c5c09105c60b8402880311f521e2c3c78731108e0fcc21e8d07207a15842f486351a753e461248091183e3e445f780511f361d4c8604f9b805a09243c987cb1f5232b4134826d19de34c47d18f9b1a4a0fcc2088d069f530b8416e90a49f233e4460f4fa385be0b740ac86d107153e461248f91195a010c7d18d1700ca037c83b4fa384923e44656826d1a6202441fa805d006a3e6e17182e108da4d127c8c09105c60b8401b8f911a2e0fd402e93e29f23117c01b82e105ba02643a9879303c6158487f8d070ad243ac6984f5d9912434c6924f2b85c60b7401a92329ddf093c92f4e9f89c6145a718c18b09de057409e4daf8baa0d5c1214cf989a64c4a67bc81b21164ba213ec46108e103160628daf01be33dc7ae80c51b5e09f47188cf9042a08bc7959013261211e47d78e9f0c5a33ee149903699f303148be8dae99ef03146d780e127e9032683f916a80bf017c0649076910b117c213486d90da1efa359c06108ef4314266427d818a22146d74277804e0902062c27d1c62031474f805104ee05140ad8eef01d211dc7d4931927f111de23086b2818b09f471880c508ee3eb4232938288ef09f471880d908ee11ca359c27d1c62120606c847288ef12047c8827d1c620fcc228846508c6118474f8faf1f52014413b85c502b61e64777427d89023e44019827d085e3e6c22f90eb1f5a11dc06680e31d3e3d749a2874b1ffa45e49fb447789023e4413e842f26de3e6a13ec6b309023e4401984771f464f4474f8cf719f211847d4827d0eb21d343ed809904924a6267cc47119ef18f435944778d6611dc74f859b88ca03349c1447799ee166c79586b309023e44019863d24263d740718cf908ee1f6c93c915e99ef12047c8814502be4b84777874b1ffa3fec9e88e9f00a210ec9fc817108c2138c9b990728b3712047c883f30b363bbc0a392e110ba1d2c2448ffb0a321344271918327a246922cdc4811f2213a428c848926ee166c9e88e9e8b371f647fe87db0d6633ec67b8cf901c63d748bc8faf08c6166a67cc05109023e44019915708a211747f8847699eb01448ab46b389023e447d68737006633d467c86b325c21d2c3a78ffd0e8e443c9e88faf1d3e014422e8889016245e492a8077078e07f408688608d670fcc8f58fa31f5a1cdc7958145028e3bbc27485190a361224341932d0dca092435991b4a5c74b8c3a787dd2355500e33f912ea53312047c880330baa17f42b08409085e3e6c939c45f08e1462622790f587fe43d27f8c6391f5d08f611e814089033fc4024848120223d72240d1891fe20124a018fad0b0a40f48998f2b0ac216042b8824f043a443c7d7848108ca4f3c74f4481a8063eb4018821d090233ec67b9018890317141278cfb19ee1344240866509da13cc8038fa91dde211c2a3845901261e3c3db801103c14626a018fad0c624fda7f8cff1019a4a62850c467096e46248508542a0330fec227910724e53fc6718936f1f363fc479585858b0a44b27f8d0131f5e1154a018fad0b8a00b412d80990ea61d2c2a38ffd281611d431686430bd23d742b09019043a40dc2098e9f051200547f8540b88ca4a6694c8e9ea8130fd426984530f69501e2b0840ea80b13a40af90dca8070fec67d8cf70afa18f49ba840f207a3e8c24492151c6217f42fd82490d8646b40aa916b0d6a1d44230902b1f525006269850ea7ff122498953fd8afa104a949c5d50481459e2509250a1e303649a947a188be409a14cd293081109de9e4804904ee3e4213ecf9122ce134c22d8051201602c40be83c70a424fe47778f9100660fcc0488cf519f201e403b833b03fa1e243d091ab0fb21f8c3da908b25d238c40ad85c303fa0a248788f2b043a3d7414c827d0b8a3eb2981c42f26054fee8c485a708e14fe60558fa9234a4fce22d80b0a4270874019805100f21d143a187db1ffa40a48bc8fad1f5e173c31b93f30492484a9f9c033043a014403c87450fb640a47d687431ffa45e47d785cf0e9a430471882732427484c2fe5291a522) (ReplayFast.packedGroup 6 0x2dfa7d4c4e9027d099e0498266876f0d6c1db4fa38ad2093c2f44f9b8dde384a795cd790a321b7c89c4d798a364cd428f4cd1802e480a61dc04f2412445261ad02d01392ece22685fe8dd7124c97991aa8b13027483f8406885b13642698d78819303248d543858d3210b21c1c45525c9099e26f87b481bb0bac1738140817702ec124803904ce02643a987cb01ba4f4416f82dd04e230ec0a98f2b0705099e9e880bb01ba099c61a41e38baa17ea05dd3d101ba334462380bb186a1bac61d825117660b6c01c85d501321d4c3a787cb0fba0e14300856103c6103461884890b1215dc988438585be0b7436183851e570f8463146eb817603749e88c3517660b6c17082dd0072334462386e102d6146c28f844d09124e043008c310ac20934811840c830f057c0c391230dd5347e27991f69a3709148d882408f1707dc3c58600983f175460f413b804604ea42ec44d0c010bf6815879e817718fc05d80dd05fa30ec2ea85fd0ac221742bf8c3085fb18fc05d80dd0baa4f6468d42f58036009c0f742d785ea07c214ec68905f9033e34d8119065102ee2ea829d0482007c121863f019e02ec16b8d1f0bfe1adc0c392d49b5f1b840b591029a5b11648ad4d1f8baa0a742ff8243072a0b5a68dccd1188d0a6601f829899df09749c8479988b61e62672c0332391004e047801299c3137c9154cc5828e4cf265fc66920c532b621f919c90df18c44374c99811e42b2649c0311f51323e22b930290b70ccc42d4c81807a4d72634c66b0d412fbe12a933a83770b840dd478385c21e0a3c2c2e10f091ce6170873888fb0fdc23e4bd3807a45ba427c2dd109d2f061388dae976f0ccc9f646a987821aa23ebc45726191e8613493708f170e64968463786664b5a2b7c4eb249111b60a590d2870f4524204430987464faa182c5d526fd097e02491328463176491640e1888e17fa06ec0e104e2175416c825f01ba334401c83f3198a2f7c1188bef1a22041c31b927284bf038413885d5054618fc9ec80dd01c20d9c2ee8cd100720fcc04882e305c22f7c02887310e961d0c3ec90c104be49cc688425f80720c14184842f2376097c03c40dd81c209c42ea80dd05b31b8431e85fe83c700e467740dd81c209c48dc80dd19a200e466281e30462344403287d7020e327491782930e963ff491487f91a3d08c6668803907e6024417182e100ba115c3988bd30e960a24917856e83c703746688cc501c209c42ea803919024dc49c38c9d051248bc3a58ffd20021e2a06ec0e104e2175431f93d919a203743c5413587de0b6206ec03907e6017422b8bd30512037411840e198d2038409a803907e6024417182e1070e323c0f1824904da02645db874b07fa1cc40288bc109d21e820f1c5d518d211b405581e30afe2b149bf901b18e718041e986db05420c541138bcd85fe07c20f1c387191e1754634846d01c204d401c83f301220b8c1708bb718e602643a9874b0f4e1e4c3988051179a2f045e384e903c6458c2b081070bfa0a4c31682b507c22fda647c3870baa11b407080391926092413680990ea61e4c3e58d2d049232fc64c81e30ac218f416f82dd191e17ea649d1b9070e175423680e1007231cc04c87530f261f2c6968c7305be0b7465f8c9903c615843008c8f8d86346c1f0838498e7094412b8c8e98d311b40708cd100720fcc04882e305c2331412880990e961cc402e80511a2234b45ef4bd381220b8c17087350eb6402a236c26708d92ede01c83f301220b8c1708bdd1932014412b93e288db03845db846d070e18fc09a85d5236e17f42b0885d18d232642748c8888db33441f9809117be01440a9846c976f099c1c3863f01c217542fe91b70ac221746968c9890bb00e412b8cad01311e2e6968d10870f0e1c070456f958a32721c3c3f30072024417182e100ba1cc43a5935c81c30384659856f00a20e1c5e9456f80720fcc04882e305c21cc42b7874b23f50e1e02e83868adf00e41f9809105c60b84398878b0e96041c917901b0afe324a070c5d519a2339409a8c73176e00e41f9809105c60b6c17082670c7e17f42ff86810ade1b5433280e117a6014439a846d0eb605149c240e18c7e03821c3cd2d19c103860708478826b051c09a413981c6409209ac3f3012211b497080510e9621dc09a813904c22f8a09cccd11f364a0c5ef413581220fcc236805100ba33446708d1117ba0b8c16f92e10e963fec09c84d1026a05c43a987cb05ba21747958489023e145c361838b070e09441ee9177197d3e6e23383fd24b93e46274815f0a3534c60c480c090bb00e417182dd10ba4b82696c0df08be4e0a692c63d24e5345e1e682a09a0f1b843004cefa45e0934656c7530f26078a644c3fd0f411e2e04882e305c21e2a60fc35b25d604ea5f7c09105c60b8402891790e6a1d6a5dcc5490a691e2e39a875b202d11b617182e1007211b49704483a0da1892009c2e305c20b7401a815500260422083c78b183e024417182e11a5a341c1f98039020e4b843a5873100ba014468b8bef04c3117c9e14107828a1e2c60f8d2d1a0e00e41f9826101220b8c17082dd02aa054c0a38d2519de322427485190a3612243708d31090602643a5874f0e621d943ee804f00a2041c9458bef023e32b406f80430109120e274851b0dc234c428c8bb905b6096c65693710bb2)) (q (ReplayFast.packedGroup 6 0x405aa40c03907e6023c26c87b50e9651e2430c74b1ffa45e4430547f8b8a18c458452618ff20054930513f891244fa3cdc02d0139088e179879b044551f6a3e8251049a3c7aa3ecf5104ae3c425c1d47d17062dd43898baa97071c443948b82a8fb1c94391870b16f137d6714814b1be926de4d989b6a8f7171412a925e8d5f1abc1a95479829e025a9f9c05127e5478e953819523c64582a38c489021146be0a391ae95b313bc17382eb28e128d656c81a9146951de3709248a8d70a04a35428582ce0a12a3ac15f01b951b618e831b28d94c3e9878758a1930a2414990c8a8e7427c12354718316050aa37c5d5285551b62ea82a1285551ae17382e50dc205ac1dc5297843a4a5a864c2e905ce432469954698afa17eaa33c24925f5519613892fb85d20b9c97d49a984d6267618e831b05d20b9c11f82450bae0a824cbc2e705ca265c4ce83731351518e5f8821d195d4a6e21f850ea4cb3ffc97050e7a1ce050a5adc04116b5463694d874a9fef0ba4172926496c33fdc2f64b5b85d20bac1fe918c969f059406ec4e901b92d1e17382e5168e2d6c5b08369169d2d6e17382e506da0de459d4b4785ce0b945a38b5b06e62dda7cdcf9b1c19518600b8142a8bf1bbc7274487896a121a17bc2f70b0607c2a2ed02d0a214ad62ed92b4a327464c398448781de121aa2dc44709664ad2a29d4530e9d51660168077226221f2418c741106215b2a2bc5d5242115be00b856ea7531b249f6535989d205949d448258d0a0c0a3cac7950bd105360a6803726b11de63bc882499f3122467c48f391d6076447954558cba1b927f9c15305e23fcc04e54538fba1032a28c1471dcd513e8289446a88b0554a22544d9a6634d4194544ba09e0eca36cc6e125a102be36c80aea8930e540a0484f83b2213a828c65720a1511e222915f219a146a6b8c153028e35c2429d37d0e961f6442944878936121a2add3910ab61e829c8c1f119a24e42442c065110908360778140841308241068328a4630d6c1d8463f8c7e48c29d4c35b2751154e0e68552a88b054c7cf544382e20302a20c14f10ed50fe8ac8d1aa6fb11849be543d88c243aa61ac03902b230d4956c6cd0f3d154e0fd8553255950ee8af8470a873115c22d8f94826b038c09a54378dde2c0a8e3c0790912471a29ac45d09be05e429a4add95e62be43898adc8c530f4431445bf8d321a542df543585ca0ba40f7419d82ca0672a19d0010c121f5aa18c45f08514e9e1ad9387047e11349d3423d89d208f2a17c44708e14dfe3ed937ea85b1f943a549b38dda26943878715136550ae17382e9048d50a60b5851a8b131b0c2c454278d964ceaa12c3210b4941fe8b5907f17a5508e0c59160a843171492f484ba182171442542fd85fa1d42a0fc45b0f69487622c921ca83b1b2499d541ba1164302425c5691095506600f80190109505e2209415a056143a90ec6c90b8a023c1f9854909a6496c90e8843282710149f654118cba1b8aa07c57327f1503636c86df2272199424d84b522be502e243801d084d4fe62ce8230a7ef1b0c9245197a32e46aa9f6c5c50c5e179a9f5c6cb0bdd4a9602892a4a7c7038c9fa53c3880e03ec921539187320502352d2a7099a1a94326538380724e0a9c2c44d0bb23cac24d927ca5df1d143ac92eea707426444487590e9a1f6c04b937f81f6101a9bec4e326e54dc631785c526794d762b490df20514cf636590aea67718bc8bb533582a60272992d0c12262490a988c18b02ba0d6c87c486188ba01443a5874f1ffa1d1c058900b10c201da986c64d0ff113fe04787e10fb21f8c2a387b5211617b427f809ca607347c0a14cef82b233ba97ec17122c14bce0db824690c304341e3829510c14b5e3a687db10a541c625190708b1300e428b851b091205142c452d58d1e1a4430752d189d2059428d511f848e43dc88f52b9828e48b48ec5299a71a1aa43085297851240da7d4c15f1f5149e624984d325f921961708864a4bf055436490a6a2df137c662513b885e44ea3c1d16f00ed15ae2a98783106215aa2e6c84d2116340a26ec5cd09ba1ed208ec4b902394976340858ea06b40d49a244e181d603a4270524982d6147a91ac24d1e6d48ce2ed8240a45f1a94266522d88b2099a915c7a106b648a60ae844d027d45b62e2916ca42742ac2f7405f8082017a904c4d90926052c28552038d361a5c2a151fb8d86122428f51f78f7221428f5c2531c5d47362e5937ca393091c120828707220e6c0da51bb84a641ca8dcc695099946de2e2925a905f1b0c28f47818f0220ba8dac5c508aa1ed28d8c5c508aa1ee214cc033205215a4127821d0fc60a643a49296900b12442458804a34b094c3689072a3470f4437f47cd8f9a0e32270c4e10ff546762598664838307042af506d87c241b28bbc5c50bd545be07b8730a2c720f4438515b9072452643486a0a2471d0443450d38b8a18c486951158ac216f2886c3a903e9437e3f085470bdd0e1e2b48386a1a700fc2b4824f070d42b617282e903e942962e185eaa0ef008c0f74b0984a62c22839c5c50c624ae2836c2530c6a1b2c86f85ea8f9b1f344265025837e40920fcc22703f1418e0b184e90a3940961ad8269047d408e249850aa037151c2f64ff19fe20ae20b0c26f06b6058499290e901513fc642287a49f5f1ef43c34fad8dde) (ReplayFast.packedGroup 6 0x7c035859d0b5e16b40fa84c7099a426c17c91e28bbf023c269845b0bbd049e7c084d31c46023c0c680df08f24384748845b0c7a177c7c240878046050a031c08b010e018c0934ae387f64a348ca46b381be0114899849d025a11cc045949d0b6e1aca40cc4f309e245721f3c2731f0906e617880e90076024c40c8811102a1e4c3e58ffb0e621d941c5838d234e06e48c783c3066a0f9c0b98ae2953f11942384a9d86c6447a54dca9b16262a742988b1895372c5454d8525153d2c56293852916292e66069933117323852032c04500ca0222792c70f291d307e1388c1e90df11744374eeb81b211e2357c04b1fed0f161e286ae85ef08b417b448789e2121a059c45701651ec634687b083a700ec0e94e9b8ace45d2716c28127010bb600b82ec9b57113493e40d3a7a2034a675c6b9089d2cce59993e7174d034e74d80d327c63e940c38e2d1eb233ac7c68f25267236ac7cb805d1dd61d6480b91449dd700d43a68771013a486c7ce8eea9b5738b47ac81871e4a4ce4793845b24e64dbc31680df1b56014410e929d05264512792cceb1f1a012c20891331f3e1224269931319db15240624ceb88b602446768ceb07e600e47d592e11a0602640a28f27049245646d580511f163e5c792875924ea170c22685d90f721e642698eeb1f3e121c93e527588be0ff40df82450426113c1e991ff28893c968bc8f2511113e2e01c948b1f15456606f818d061a084a7d5c74b1ffa49d46d580df26de11cc7cb846310f23eaa7d2c0d31c5a3a6c9f18f591fce037c6d592871f1a49d42308ced19d64b847d290c1028a138c1248b992206146488381bf0d06126c332927d22b14a1e7f380df1b5600b47ac928725d23e7c27190dd0822051499c809ca50f3f9c06f8dab24eb1d2c7fe9179228b443c7d550d188c229aa069ce9b20763e5c0698f5921a236ac06a9145028a48e40c3948908e63bac23180e926163eaa069c0d321a349d47c6842f01b211cc2318fab250e3e7c8d587d91ffa45e4868528781b211cc2318fab088a49d47c6842f2472061c0b4851b018a419c9d95275a472061c9318f9f00925234775916582b64f22868ce991eb140ee22f84809feb117c9fd4fa7843a00b46818ff50e9e002c9ed4fa59f3e0554970455989da44cc2ac84129f3b05148b294449f2b138c96d4f8ba00221e4792c28921a23eaa069c0d31b553ba629381869d33190c06d84789c570fd48da4da98062087403c4ce9878e0cec0fe81212075339e23c85f72079263606c8474830f061c239898d01b238aa0c3c98d1c563ba40c38f9d19ce33a4228846508c6117c74c8fa71f2a024443c87590eb61d8442287db0e8e1fa47d28f8b24ea36a49d1928729423c92943c98d1c5633a467381871f3a3ba422884631f4e117c7ca84651d32024443c87610eb21f6c3ad87470fd221147d28f8b24ea36a413593a2a4eb0fd4019842f080e10248069287091612448e687fe9f4b3ba42c28049207a3c949fe856124ea3e924c6cee9030e3e744c68da9005a51ec23284631d323e9c8bc87590e9a4b9aa3dc0c5131a36a40168ee9030e3e7488790eb08e23e9c7d2862d28f52636a5594ad012a3ba415181870bba095406f80c50dd2404c31a898d1f4e0a1c2e28585215e00e47c553178b8a4c5a8eec29323b952b60c38f9d018a1b24a55cfa5295318f4a53c0df08f1529622385faa7eb127489953a18912103a7abc25b0c5e50820c3c1871dd34f8c7ab4187a74236a48a38e2b006a09847ca80df030e3ba423993d108c63a647d38879235e1d629d0d3a101c63d5c0668e99030e3ba401780d91c5646bc3ac9179221e3e9a9d0d3d11d32061c77490131f4e4fd47c58585209211e47928e2b0c5a190c31e81471eae2e6410e93a0a7eb404c7d393d11d32061c77494a51c56051c970874b1ffa45e49fa8f56a94b430c0238f2526a64f4474c94a504ca3d5aa52d1790eb22114a50ceef04e63e92942c45d25094bbe06a9398a2af49cc11ec4a12589061e0af916502be3e2ca508da9030e38ac06c93c9014e005c00d8047047a3c9422f826504e63e547ab91871f49061e0af94a11b52061c74c8f8b09d21464244851b0d06339c674915701c63d5ca518f95287210bc8f692d725de4cb2a51c3fd08be1ad487586e4a2af455c217847308be3e528abc051007a4b5c8ab936f2871061e23280cd030d52862748519272e098406f812d093611e4045949f897a424aa4ec0450109526e36486d1018948d612a9234a337005c8cd511984d24462a4cc25d04a23e12585c49302aa2c2a817c155205e45aaa4bc037013152561d283930489524e76b8f6302f23a12886d10d03e552463108bef87b21bea5cccbef2671044e1eb811285fb05548b586c905f92dbe12682551e7d2dae88e8054968b0f4c1224adb87ae0a82427c84f0e1e1c545cc484f95b62dac5b7884f1689523e381870d16ed514e15f83492449471601c94530139447612d82551e21432e01c91c508190b0e02a8e17049e381a0c6c12d01be022c23c82c3040a44742dc863b0b5e133426782a1275611fc8659169031a12f288ec3cd07ae447294ed29d201552360bc91a71ff24a22a45c75b0fd21d1c3ac87db085e323c9bb91432485032e0659308a913056c91b548782ae49e23c1c02f0f0515662ac812aa90b164411854839ffa)))) (q (q (q (ReplayFast.packedGroup 6 0x3dee74188531ef53e06741874b1ffa4d8c0c38f731ef71a947a94f73885e4df27b4c02d1d0651e40a7874b10ee061c35291f51ea533b63a8902b0e963da40a2815f1eaa482c2498f7309a213bc2858ced030d3da63a787dd0e963da47aa920b1ee6111427790eb221e061c06280d3243a3d6a7b9c3f31d0602442178f530be61a9488785c3030e496c7ad4f69a56213a47b44f5987e60f9c76a845b01223d643a5874f24b61ed43ee8f5509a24ac40af8f698a3612243418f6926ed3d661f983e71daa00b4028845b197232d497492e101323d540a28249256213a4244851b0d063da420392d70fb21d647ac900b0936008c1448b1504813da621794a31ea53d660488ffd24b64fcc90b8f548d4b117c94184b72602364c76a8fe708e2036470a86a5005a46bc42846a58c5a1fe425b8e8308be32e465a863b21d61a947ad80d3032a11742e290a09e4f06543524f1d81223ff43da80b109a24c52771c63d01a504860c384e3024210bc7f3827d1ea243749ba84a1034a3a462d984ce8243061c01784e308c21d8494481710a8212cc85b900105120f1c3a4908b07ea01440488cb9196e32d4659924300f2048409181fd0f121df40c0813101d23fbc39d81b71d22128c88f4e9189c63e5428c924f1c29214e27188529b434f940698da11fce061a6d0cd93085e3a443ec87e520263682748d1ab20523d54787804721853686217845325ca00cc23993d1088a3a0c0488da10fb2101c8d5848925b63d526d0cf5b018a1bbc2e284530a420fd471582672812148c76a8f551722058c833851a966313a42f94b2d8066488c8604b2996522cb438a8b308d4b1f143524cf5a54e48ba66dc6b90df13366249931299af18e42384cd5840a0a8258ac5d91b5507962ea824283bf00c403a400583ca00140ef46bf8d7e346a359d415109117ce1fe845f089d17c61908313046906e636a85f10db64622031c1b900c63da421bc6b321fd06e60dc8f7b00c63da425080631ed206e47bd93d11d2236841fd825f081e4ac47118ee307ce3e0423084e31d3e48442f986810d6a41621f3d21b1ff24d8a0dccda100c63da49e88e9100a206e47b9936f01b2388c974874b1ffa3fec21b8b1507ce460c9f98ee309de3e021f3c0631ed24f4474883e71dc62c54279927319ae336c962881927f204aa58ad27308be335c66d9019258910de21b84d109a602c497e8f80837336840318f6927a23a440288091005e0fec66b8cdb07ea115c0dc8e2325d21d2c7fe888901620a240b88b151dc6335426884d31f0211842a2844f08e21ae4964919507aa518266acda100c63da49e88e9100a20fd40dc8e2325d21d2c0488cd50912443c9288f87236a3e1266acda100c63da49e88e9100a20fd40dc8e2325d21d2c22b80910f6a170c3a8902b02aa143c36183f5221e3e1c8da8f850c7a51a258acffb09b203a423687b50e620d442adc5c325e506e60318f6927a23a4466c8cd50092097c06c80a5279245942448ce7049205140b38ee31f0a031426c85850da23c740dc850e8ab313bca1143e780c63da466b8cdb02e205e47c081278ff245849de80150ab10116022913280c7018c6d0855b1c46049c217903b1ee5049e0938f7b0ab6388c0318da127a23a4401e816901b24f2405380471e3a0f9c67a84571e4d0f9e3ed902907cd156e0318da127a23a4402881271ef6156c77180e9028e4b843a58ffd1ff621dc9ee8f8102e2138c8b08f73085e214a2adc1271ef6156c24492b08ab7049c7bd80631b423d640af84e927a23a440288091007a0fcc66b8cdb0a364ac4341849b162a4ddc3e4932d25ae1f640a980f304921d1439880c5264e072405782150ab63c7258accd719b610bc58a8f729eb3049c7bd815f09d2018c6d093d11d22014401e8cd719b6146c9588683162610bc7b9849b162b0ff422f94a3089e17640574b1380ee4b5c3a2428381d2052408141e9868607a4834414d825a06b2031c26100c64f5c7c04063829a018c7fd852101963a4414193571dc50a0e0938f7b09d2037c0af812d256211e49cb808b0936527a0a6c1271ef6051491b8e2302a6051c06f80c51dc64b44274812d036a466ca244063824e3dec66b8cdb0fb205340a292371c46054c0a380df018a3b8c95886d91a6213a42448f85272e4a2c78e91370086018a0a6c74b024e3dec01e8cd719b6053477184e925de388c04e80df02be4e5c23c863d025a526404581b5018a0fa489b414d81d2137c0a68f59026d053626f80930e96049c7bd803d07e61dd41418e23013a098406f82491ee6114c22085c3029a031416c8f850b8a404c7c3414d8492053478e818d04250a0e09391471ef5049e01e8493162a3e040938e231626010406a9237028a45940b38ee3018a03a47c587731ff61d94408810924f20bc47c282831e393e2e07491a71eb320b40b891691d212c4e58a8f81024e388c6d084d3092600f41f980d91eb246ac3ec87df20563e2c9048b1325e93e2e3f28ffd27a211cc748845108c6117c04893290f6a3e1c7b9841d083e182c29380b69eb310bc793d36f1ee52c5691c81271c452c4e0ab8ee302c20312093c095024e2c4c6d04127962a02547f38126962b025458980df1b412c4e7118cd719b6482c7ae842f0ac23dcc22f90eb1f0a15a478e936f019a3a442ef8f810ff212dc9de8471002a) (ReplayFast.packedGroup 6 0x146c01690af0d923122036c63b00da117c214801501420c7418d82a11331028631d8c5f0c7a31642e28bbd18ca0c6c32f86fb00fe18b417382e5133a21b4619821d006202841378bff215e1b0c36483b502d63122050c2e705ca0a1c61e80a107c228ca436d0ad04d216cc436409f9652027c03989e913ca1c544f3409f95822af438a8abe80db18ec31e831b063a0a84316831f00da50ac62f8c590b8a319417482eb089a4eec4ce830d0056027c5ff90af0d861b243658c49285230f24cfc07f1337037c8be4999861a50aa0f3c1ff044501fe31d85af0c5a197c32a831d06360c4418f85b50b7218f437d807f03ce51346698d3d13260fc43728cf107c21b2c5c28f251701264e134899c845f0f843658b2a83cf18b431d85af0b6a16e431e807f045e161417281e708be10a496e899319762f3c0198269199e1714031862d196a1b2c85789a9180d264e316863b0b5e16d42dc863d00fe0b940f3845f08524b74027831b0cbe1bec10a8311078a09a41f8886d98ca316432f86550dca30f41f086cb168e2e143868b80878b0a4c22e929c83cf18b431d85af0b6a16e431e807f045e0c7418d82a1063e01b417482e705d626740f382468103309c8608bf880ff0c6c18e82a106220ba41758235078a020403f93bb28550f1618e8311046a4eac87f831b0cbe1bec10a82a1063e0b9c17289b91326513469e8caf1a1215a44cf8999137626f45a983330cde21b41e24993932632cc65b85691866266c64d4cb79882266c67e4cb398b2266c68a49b999a6324465d8ccf0ad2264e4dc89930c1a26f2656c87d226244ea5cccc331dde31025bdc043215920762a8883b103a15b25b7c3e105692bfe7fe9178959f0bc45674afb8ac22682577ce2b0e951b4e93f85050da5266e02e845705264a724cbc0630cbe195418d831105ce0b941f886e5196a1b2c4cd89968de72bec5778aff0e1a1bca5a9c65f0caa0c6c18882e705ca0d9c36583f10dca2dec5a9836916c92c4e0b3904695ef1b2c1f08ae09343011c85646af98821abc619499b93360da44d0482f8ea62a4c2a38489105e17ba29ec53d07b6046437e865d09792bae1e3810d20a91ebe0318fbd1b763cd410e87ae90db21b43504ae99b3205546a24a93807242242064a9187fe0fec28d84a88d831b0487a433d867a1a823dec6bb20391df66fb814b1c691dee71186c91c3d191e088852703021df43bd88070f7a12bc323835490e3052c6f9480394f63c5224cc87110d620d4401856d0c92126251bd3ef1dfd1ebe54887af0a0a140451b4a9195d62bdc2818a4094f72dbc725824f1c151ebe3d78a3894ef052c0a38e4e945b112c300435587860d522a5d10b0a95288646180288c57110c31549ad8e321c1c548482d8046091a3d7cae90a0e2bda3bac375086d1a963868a9288ef2a04541870315090a6e14d81c32776091a21bc719018908a6114843702aa514221bc2291be908ce119912b01a508ce36686cb1f7108a60a981490f5d06e63818af88323009c12341858a0e14144a340e581ca04860908a770a622a12090c5290a4e29ea072ca231442149451640b9840a02e456d4041824203947a88041208e056c76a80e9012606e40c390491eaa134c0a2903908e64f44228845f08c63a0c6738f531eb620b406983f50b8a472a020c0e51ea206147aa8e150372061c0208d93280a4f4476a83e71d05061670a81851ea60fd40dc818709a6023c090847308c611e47ad92e90e9646d4771418582424dba072c0411b260484072842f030903960dc818701ca3d5409080c50a9226b2072c0410242039470a8da1030b4dbc7a940e5812a01046c980e502424c22020d3d7008204848be4041845e0102030c4e906c204fa020ccb9196a08cc11484371ea201040c88e828083010470a8f0f030e048409686a52336034c5cc856919c241fc76a8f5508e602340af8189030a513a02fc4cd0b7211e2020c12108e601047a88121025a022c81e949d0b6e01849bc849d08ed0106020805f1d0501068a38f5507e601040908091246e45940a28ed501d213648888fe728721a940c380d3105a1dd465684408d4b04849f241b99fce048606f80cd02423d5406c8e1502aa4ba43a8902b03723d4c35281871a4a034c43dc0c50a9f1b243cf41b982423d5406c8e1503723d44974874b0fca3ff46c980cd1d060144016808f08ae4a24800910f1eb621ec0c384d3281238ac30580d308464944244854e90f71614230943d08e2034c5cc862d284203122a7c4d30a4e4c4a0dccd9301b238540908f55019a3da476a8ced25d1048609080d91c29048606f8d930a9e3d440668e8310f63d4ca028ed5012a32e465a83e7030e0484271846104fa213431684a122663a7c207804b0d8606e42b08b990bde034a43dc0cd1d06153c7a883fb1b2632e465a845f10f6061c1f38ed509d2057c958844f093e07ea43dc54f24c23d422a7cd93012a033407241fba20e36aa0e4c4b70ff23c9c8b040e59c2a03946768f811da9039670a8e8301ca10bc7a9845f0d4a43ac887818701a63d6c2e28f5881cb00cc9708e831ef6061c07287430fb24f0a072d2e1028a00cc04c83f300a2024465c8cb7196a32cc7fe936327e63b540b8817d02fe4ac4274808d1f52146c96b8b1301ca03bc35b86830e8a1cc43328123264e07240fd854f10f5)) (q (ReplayFast.packedGroup 6 0x1d3c3c98ffd0fba212c7708f09049a08742b4928b01fe0012425c051202e3b7c12d884a99373b3464d93e31d95326e16c8c9b1da10b662ea827105b1326e02893450e963ff488790171da5324677a842f1df931b63708e2d089a146a632c69b0d32109261ec4e509ce49c42fd4c3782aa051c61b93d11ccd30de0a3815527c63b6c01a809500a230dc51b93450e963ff480b910f1e0130de0aa814727c63b6c04a822921d6111c61b821d1d9e0a042bf900e986f05540a393e31db6014461b910f1e02405c3ad874724e63be48758447012a08a489d8ef10afa09c48074c3780a2051c0aa93e31db6055401a8147012a18f431d8a371e0230ce9a28c279ffe405a603d15d26e92f6627284e722ba103c25384289757138c0e44429888a113489c859d0abe007c2144b7997562eb438d8b7897ab0d041a481f4979f0e5c1224bc9a2461a7a5cacb95050228b25ccc40512412e5636b86dd21e92e1626986c924752e0610e80310ead2dee07484d9092646ac3ec87df1ff61d9c81592fe96b71ad4866449f893e103a3e0c3c3212206043bf87c096a70f8412582b49353134c4d44b4f8912501a5a3c255200e210c4268ffd2116405c0009344965f093c0204b2b849e08744de4b29a87e17fa583c44d02850d56355835495f711842274af9a6324d8a57bd36302f2137c8c24ae18956109256fc489237d090e1208243038a0d740954ad58bb60d7488c4ac188c213ac2274abd8d0a0bfa521c5d5201d28ce57f87d88f17175418281bf0b16012c3c549e9965e4f9c5ca49e788b60a4c377861693cb0c4c150475780a24c9c3ab9016937b18c49e749bb9f4e03f400249b984b643024d4c091283d268619f86691045267e0878124823719fc1a38300822f046c08b499b802e04f24ccc6c30a19265e2b08a92932710bc9b649918b8a11743ff46558caa0baa436cfff27e5219e039800490bf05c485046f382d6437232ac0e30ca91abe15082468cab01b423c45cd89121f2218fc06d08e10c762318cd685d701b4521806d063a0c6c17582a1285e50aa175c06d153d0ba62be85ba80db190c036824927a22672036c64300d909fe43390c0845f0a2412340a189f238aa04fcadf13561c2438d872117550206016842f227e4cb203fc549136901b69e8863b0cbe0c7418d82e905ce0bac150807f00da334c61b845d0102267c5e78051013e028460390c10e963ff40588171048e111c226814318da4d8c66586fb0a8902862b08ccf134232442b4903d1975027e036862d0102333c31d8cd30b8a267c5e792a1180e267413780d9132d020631d946c80db01b403f831d063618ec31686630cbe16942d685a70c7a1bec0408c5f18ca316404f8bbd0caa317c2e282e905ca2ffc01690c1215e1d4c3a586c90d961e9c6248c3d169e30b40508c330d5e07d41f98015245a1fe462840a1843a02f4384871b160d027e5ad8b7b21fe2ffc61985cd1731020603f899b0c7618f42d3859100fe0c7418d82a10c5a02045f88bf917d20a4c22e85c5013e184c1178851177621144d0903d17923bbc5ec40818636197c31d86fb0c7a01fc18e82a10c5a0c44174831f05ce0204a268d3d014230844ce824704fe170c67883e1133109fe86087530f4e0c7418d82a105d20b9c4ce824704d2170ca31899910da0aca050cd3d063618f418f831d0622513432f86fb0b4e16b417389a1207a518c6578d090ad22d4c3798ad48103014414983c501420ad410e808080db267c03f863b0c5a01b413f8c5f18ca2ef431e8c590b8a217c5ff802d013242bc3a986c30d921b2c2a38c49187a17a42b085bd098a492242fcbbd0cab3164632865f0caa0c6c188899d135209bc61983f10dca30f410e8af684ff0c6c32f863b0df6267c03f831d054218b432a831105d20c7c173827f05262674a37824717e2513469e85c310da266461089a9137109fe4cf831d063618ec150862d04fe2fc45fc863d17d2027c1178bbb0ec7059c9e6422f8b8a264c117427f80da047c4cf807f063a0c6c31d82a10c5a014431e80a1056a0acc10e80811a7a518c1f0858519e23424019827f18424304992874b085e3ff468c900b277a116c697427f81b24f1a040d1790eb21d7c3a6884510aa43040408cb11952300c437871501b22642040c0810b8a21bc13f8c270ec6268213fc7092675020669b8c1b07c2011c069827f286901b64cf831b0cbe18ec37d807f063a0a84316865506220ba417382e50c7a01b44ce82470b86020414990c917e234f443689991842217c4dcc26f28c60fc43728cf10d962b824cccbf1005a42bc04c86cb0ea633c43d3826928c60ae2436c2a707c233c41378c21005a42bc384872115f1020617382e9063a0c6c31d82a1048e170c4ce863d00fe18b40408bf117f22fa404f826f04d22eec117cbc9006e42bca4b87530f4e215415a870910dd027e5f48bf90cbe195418d831117aa0fc4372822e810318f418d865f0c761bec31680a1056a0acc1ee821d10da45e43ac874d108a027c69b8cb1200e2bec040486d8c5a0ad41ee831b0cbe18ec37d809f1a790286028831b0cbe1bec18e8311063e1e943d188451ffa45e499b900b289a34f40b8843908b6462c69790b71a4d01b631e831b0c760c74150862d0622317c62c8c65177a171403683f105d20b9c4ce824704de0e9c1d2844d17fe) (ReplayFast.packedGroup 6 0x2aec33782dd04062bac8a4430f85a20f441a7906b035206ac0d183a129221bec30d86050dfa14841f8832b27821a5c03683dd086e1f5c23585f7061e43d430f82310f790c3e37e83a129221bec30284370c32091c2fb85f903fe181429080270c3e14e44258875061d11ae1ee82d107a20d3c9e0906b035206ac1f8832b29221bec37e852103460e8430d8605086e11ac3eb46498b062f521bfc71906fe0312187c30f13e111ae0ff83c30c0a11ac29083d107e20cac9e0834f0d2e01b487b90d921ae1bdc29c87bd2712212c43a830f13da27bc4e089f502660dd4323430f87860b7c348810d0f760c3c420880d0efe16540c08649026612bc529487587860b7c3488995021a1eec1878789108221d43bf87bf0b2a0604322813306a60dcc31b8a8e932b0f0c16f8691132a04443dd830f0f1221043bf87bf0b2a0604322813306a60dcc4e54995941e271434380ff1419212e0ff869103d621049c7810d022227b40f5883910d220ec3d581d90cee0bcc1b8863713911f5e3eb911510951f5e51789d9159a1f5c55c484b8eea212c51f80f913c1212e3318a3913ba2afc3ebc20320e91dd61b883731482417451d4663849218b406280410e320ae43d288450bde034c2fc85f715f910de21b8a19152a03e44e644378cc61dd421b89d501f228a221bc437144603e44e844378fae289482e8a2b263e10da3ebc371018a1c6407c89d320ba275a3bacaa915462a9450d905d0eea2aaa331c1eb107620e43d588690cc631a455446638cee076417983710c6e28a2328c6fb0c361bf429094910b1619445598a99154e289c55881d9269519463288a3d159603e44ef46518ca2198c5d78a13166a17f454346638cc61e5e54480f91429198e0ec86632696271a331c68d07860b7c086934b149a07f494786368ca32c845aa8a5513e617f60fe90748b172cfc500842981f229821d0c6bd20ae3fbc37d85d7218e13bc0128afa869f0d041d083f084c3162c2fe4229806e4d6a0dad26b222506361de81fd066a1e5a096c4cf09921a8c8ce40d1a2f20a4c22e9268811707b410940858d9241ca02fc4d91db9010e09680df031a065c045941908f20c34036805f03660d3c1678261036a453c04280d1008618f48e4405f81be04b4045805f0232037c23c812d011616e4267847f218a11ca0dac14d08f20c8c0d983d1212606b423f85b9099d06b625e90c50a89065e34d91b8829b1114239414780724d12065c569251617bc24493f6816712244cb40818102051c0aa8095028a02cc1148d7701be3214641812d011606b40da8479042a0f741f783ed079e18b476d914f010a010c767824d160a340a059c081028e00d40a280b30852032c5e18d71178a31ac0a680cd268a355c3a98855032e443c6be41978b8a18c41498b4708ba184c2b09484829b4dbc6ba93d108e6355c231934523ba35f2065c0df025a05340658fe7011606d423c83cf032e424a214c1470102054c0a286550852037c9f1804118e204b4635808b28320c3423c85af0b6a157a214d3e31add0b6e7fe85c50f6a003480b40b38166051c0a282db01be404c7f3847308f2111431e86430a363c2c7848f051dbe419c0c686ef0526265216dc147010205145e18d71178a35ec3708c6b0c7a47cc2e885fa816702040a380b3153e032c31e8d7a8167355ca548e6a8103051c01a8153028a30dc059808127a23982040c2db27a230bc6168e6b18d602049f18e5e8103196c3288661268a1d4c2a38255185a30bc603910f1cc639b498b8081200e1b0c73285610852146a16dc6e10a36044e22290ea8167054c059811305a74f8c0204113828e05140a98035186e212c0598c7518ee01448878eed202e1d643a693452182034c12491f1148502ce16980b3028a051c01a8c37109610440e3910f0226198c6368c6b05b62ed464587d7184d31b634d869518fe323426684570526047c84c4c6b9af23cac24d80ae8cc7014464890170eb21d349a28c270cc610bc63e8c6d1de5198e6138c7f18da3bea089cc37028e443c16980b3028a00d4425841100a219643318c6d0226324480b87590e9a4d1477d842f1de5044e0a28147186e212c331865918da15cc88780b3006a10440e3811318f231ec7798ef50faf21849a24113828a051c61b884b0cc6196463682d30166014401a8c6b038216443eb874d0fb64b5c9a2937709c63c2407d8113052642623ebc7590fce405c3eb8efc98d7113495592d709121d64996901704aa3c22169c145186e117c632927300da32bca07884a8227117464340b3828a051c01a8c371096104432a80b3196201440558c9b18d6038c13a83ef21763f9c0d8811f02e2044c05882d30eb608549ed4c6b9dae10bc76c40b3838e023c8878cb1193632a476b8c6f18d631c476c8ee107e631b40598edf25ae13448d84cb188be3194a078cafa81a35e2654c0e307de4edc85d4c9b88a2115c23980e31db1321e22d8f06984f51ac643484b986e051442590dd09421394273943b081e01b460385b30d36131a425c153028e00d461b8c9b27c6212c7728ed7049a0874613910f1de9309e9e789bd0c5a3bcc2ea827127b1212e0a98147006a30dc64d884b221e309c0208ed9085e1cdc16c8ede984f01448f68d03184e3bf2425c14724e618b422f910f21d6212c4dc8d031dbd212e0a387530e96))) (q (q (ReplayFast.packedGroup 6 0x1a3688793d11f9221e475541b381c60fbc0d942ef80ce0fec7de815500860fec6dd802d012e22343a580cd01c63ff4755806322f2443c7e44067812a122402184490042110c01283fd05de051434681551fa210bc9bb87d91ffa29dc781813d00ce05c49448ebc8d1b05546e642ef8272122402182ef02ba1a346e686a71afd1a362e68669a7c6018a2e6c3fd0f924b84217910f0e964f447ed8aff1d690bbe01c81390912010c22183fd0b9a4f44239847101c601b497080630e9e1a343ee8255049a10342b082ef085e43ac7ec42ef97fa375c5ca8d908273031409c93d10cd104e606280950912010c225844907f60ffc0108443004a0ff40a284a902de199c34386830d1619f403382ef1f6a36ec7de8eab00ae00b422b92e9248e1d4c3a581710f963ff40a1900106a21a7c7e381390bf6018c31c90171f911a7e12e86d10da60e24452843f01c63264155806285df031402180390d3e37345fb8bfb1ad61bdc6eb825d29361b4c8e2891112fe135c26a856305de2f2237bc04307fa371401c844b088604e42fd80630bfa18e491082931bb11b4e12e86d1013a40b428746a780860ff46e2844327a211c46b5863b21d6115ca408dd90b8a375a34fc03908860ff43e4842f221e11c47e88fdb21d618b46778fd88cdf00f45bd466982a619a40a98367089611241fd8027088600941fe80630bfa19bc04d874b1ffa1a347558fb52512400443c817105123f24123813d0c764d22346c3fd0d1a3ad46b5842f11851a3604d874b1ffa0ff43468dc522f2443c7ed468d81361d2c7fe844310f2230c21784710c763762337c15301be2232334c0e31119198e32994548ca30d6c13892ec8c8f062c87c464599ee143a30fcdef1c8e355483e8c8e8c331a5426345fd818a09440314501875e14022fcc82d028117de12f903d09121584909850e800318c412a83c50526000481a458b8d6244d22a5c08110e2386a280c51523590dd61ba850120ca2d32280c501141626c40d480f914e90dd62808a0b1362068c5568b91035229d41a68b9701f22d341ba854b071e2d7c1e181330c8e03ec5c484bf170d152e4d881a914ea140450580f928062d321bac36707020dd45888b5f05960f2c1f84501835626c2235c1a90346039221bc4191b7910a61e882dd0d7618ec37d43c799d64b2219fc0811bf50cce19f8c6883cf076403981e685bb0b741d283a705a20f441a7836707220ccc0d183c70c3e468c21b86fa878f0f440d5842923461bec32786a71522148423583c711a622cc187c133061d11ae45488bf01fa2312214c44322490f1e07f80fb11590e8607c88ca86ff19dc0ec82228667068c16e83a507220b441e8834f06660dfc1e383a116810f1e1bf82d107a20b741d383a507220d9c1a783c70852043455080f9143910a62dc85b307a210a4561890316722cf419d8073024a1da441c81eb0c0a468c37d86bb086f1ae457d4429886e11ac21486770ce62d92235c0f914b110de07c8a3088530cc40ff80730446076407c8a5e878f16b42148b3e86ff0ccc0d582dd0722280c1bf85ad14010dfe16e839105a20f440d58333140627f41a789eb139e0e944e183c70a4e27ec25f837e878f0b741c882d107a206ac1a789cf0666280c1d289f7086e12fc2fc83c6886f270c1bf89ea878f12fc2d985b913f627fc4ed8419271a2024258437f81fe27e2199c2d107a206ac16e83a7074a0e441b3834f078e1bf4a4886fb0a42181430d837f13d6270c50289e3140227f41998719040610dc2c5437f8d1a0cfc2358a4f14c228741bf8a4a88d70cfc07c8b43167619a438c85050a961a7a21bc64524fe458c2ca43c785ba0e4416883d1069e0f1c199833f13d50f1e16e8391074a0e9c16883d1069e0f7421b83c7042a1aec09f86a70c9e19741b382490c5a11ac53289c30e32018c4d082b909ea140427c87a514b61d343b8809b2146380425485b5207911ae353846b13d6281433787190da510de35382dd074e0e941c8836705a20f441a78619086e162c5278a65138628c43378719021a018c34f885b10e6087439e458b88d627ac502866f0e321414411446b81f22d0c38c8505134110de16e83a507220b441e8834f078f2cec52e80f913f90e8607c8a62861f04343e042dd85a20b7435d86b90d62193c0d481ab278211bc2278a91099d0b7616883d1069e41ac0d481ab03460e841f8832b27820f7437e94910df6148487c861b05ba162c32885610bee4174881830f078e1e5c5aa43c7878e10dc1ba837314a910de06280d30d921c647738aaf026629f21e3ca8b156a2cdc2fe8a16861f2bc45658b010eea198a16ec2d107a20d3c83581a90356068c1d094910df61bf41f8832b27821a44187843720ba0b7454b89db15ae2b0c55d837f840611aa16ec69103fe18641bf8b5d1682280c593807305ba04341e3922686ff07fc348837f167227ac5a18073021a19a483086a086ff11ac4fe89c306fe2812235c2dd0c6e21a407c8aeb149510de21b846b0c332a8450e80f9139d11ae0ff86910c0a11ac5b18b4114062c9c0f582dd021a1bda235c60508d62cf40f5866b22b511ae30282dd08d6186237bc3c7239d18660ff86910c0a27fc4f188af03d60f1c30f88410a721eec2fcc11113f511ae16e81ff0d2218dc434883915d607ac59244378d222a5c4ed8ad71586) (ReplayFast.packedGroup 6 0x75230fc3fb00ce22bc119844b004e006c30f83fb00ce22bc119844b004e006c33785b7179e07da337c0670e361b0c05f844b004e1b4c47788728333112c0cc889103e722bc37483af004e19ba0ccc19903e523be12088bf8896009ca4886bd048907ce45f80668333224447781f3055e066447cc3a927bd06661578067033216e44e04199922222bc2f1896d07f6239c0ec8f2d11f2019c22483fb0886258426185491e5e06642a048f987f60ffc47c89a18cfa12a247cc8bb01fa25322f1c40107f62682157c0671386009c00d82af03ea0dde4b080670e5216e44bc42af8752500a0f9c8ef115e0fec013801b11f20ddc4e3896d03e616e41158979055e178c7b249c780ce270e2d989c192f21ca44b04377912222bc20083fb0c3a0ddc4d0c67b0b1d18762258027179e4f7a1bbc8ef12da23e4457844b07f6009c488867706ee076c3d68f31106a178c4bc82410c3a25cc47bc5510ad923be44888af0896009c37486790dc61adc45ec3af048922ae1fd80551e62076c47a4891817e22bc03388c1112222ac46588c70e421c5446688cf0cf24b62455c0bf118222ac0334891817e23040338891119622ae39388c6912302fc460869f115e019c20083ff0d2a231c39487151192233c446c06d015e162a406c70d12e902fe05f82768c93112433e8a908c53112c0138394879b112c22183cd0c510b1e013829e84ef110c2384193916e03e448640bf888611cc06c8193017e0d3416680c30c5a019c01283a508920e440a083a70a3609dc1fd877d138109de22483a5074e146c012839102820fec44641938896009c4e188af017e16e40c98027069a112c91282408327029422483fb0036008401283ef058e236c47788910352068c0d588bd027a22ac04480730102352205fc8af00da064c05280bf13420fbc13b82c787f6112c013801b058644641c793d484ef0fa4052806708020fec1ff802511ee23c445e870d0e3223ec47c8697258e02bc718877c817f064c05288af00ce0fec13b80bf058e0f34a29922506820bd416188f711e21c34324862111f509de0c9844b004e270c13b46498e1a1c6447d8ad311f109de0c980a5115e019c1fd801b101a09dca2992251a2e0d0431090ed058623dc47d870d11e109de0c9844b04ed029600d80a4832722bc00d82cd138e20340c986e90c764f4468b86490d5f036486146498896009c00d8287048e0f2c84e864907e1064e4e3863b059a2034033844b004e00844cb83d108521bec8d186bd03261aba4e3c449004a0e941c883a70282019c22483fb00360bbc28d877d119a232c38c88c6911b1df444642c396d60b0a4e2c2cd0896009c4e1c2c70481270622488c9118e233416e8707119d1df6040877c9343112c0139494932f265c4d089670e0625824d0c70d0e32260a4cbc97f13021c1c4ae490b871e0912187c8d5118e246418788b49117224c44580f9111902a638b8066814b02a40d480a491e71a0c254461d88020ff430e8fec83ab23cc0ea81d7121526569128246926f24cc0338903925a1c744934797927e16cc3cb46f78dee250a475c8c511a7260c38a8960918b1c8438489669187208c45fc97f0e4e25823b5c01b00421daa459c97d0e2a256a457c44321d522b6394871511ca4b4c47448a9926a1c34493487588322492439c9810e1225fa1edc3db15a521c6499885b92621c64493484b87e20e561ca882d874e0912411c71b0e422572061c44b004e489441183f0817f008422180bf0346030a411c3cb048d203618a903e90131a5c35890f48faf514c835862a8f8351f47128e170496381a3d2c5b703dd1e5e49089410e36250a3bac449098a145a369c6d312f225d438d892c8e2f1dd44ae89610e2e256a3bac77512f21c8c4bf47758e3a1c644ba473d92121c5448946f780e622ea369c6d312661c5c49846d38e4a1c7c4bf46a78e4a257234fc4490a351a367fe87e5286511d622182cb08e919be1cf82448c3f2f3c0f745fd81fe248a2e6c68b06050dbe92b892286d70dac476836f12090dae1b5836911d5140e00d93ca80ef003c0ee4067888611cc2e6806700860ff406680e301b2018c03b803d0a06443c72d45039aaa391c21780571bde45e4149875b0c3e1d1c8a040778086019c2e680cd01c6443c031844308e218f401c83fd0bfa19bc02b842f126e24e428187450fce01dc08f84c909564d841c18ec88cdf3ad47ec8fdb04aa02647ff91788bfb00e46e28d6b1bae376412a82932441140e01c84490e9a4b5c9a292e10a063f822e6c04307f636ec22193e300c64f44239910f21d63aac06c8fc91f8e38f48bc825502733ffc86040678cd2010c0338139007a122422183fd221e4f4423980d91c8e355472d8def085e28cc20342ef82ce4f220d9c1490cdd04e603383fb0886120471e40678912019c09c80c5036619a402183fb1b760ff47da815304a21e6c3a58ffd0d1906ce09c80c502a6010c1fe803927c6018c2fe85cd013a37143a58ffd27a235ac88788791bb104e6334844902d6146c09c86e1008610041ff83fd036602bc68e8bfd1a7210bc99741b3889205ac28d8139008603745fc80810b9904e620083fb07fe343468780ae80cf122402183fb07fa04e40338fb51b763ef4016815505de057477b84d901d24ba43a5874f1ffa3fec3b29183020605c408f81b300c6)) (q (ReplayFast.packedGroup 6 0x9433f904d0282146c3be81990116051419c90db27bd0ce604581450a050cbe19789c08443046c9e2940283db08848934199817e019c0cc887100ce230c0ccc067033207b41728685101208841728685101202fc4548066857b1a5c358806d21e907b605f81ed120a019c05f808b0caa22a4358869721ea1a0c2fe41ed80ce10041fd83ff0e4e1c940f68683095208844ad86970d6201b483841ed83da07ba111c08b028a11240128223028238c482b41ef915e1ba4045814507f6006c0f788af0dd2022c0a28449004a4b7a111c3fb028a006c0f7d3cb0ef907b60458145089214620ccc08b017e019c0cc893083af1a1435b83990dc907561d58244833308844ae86970d620da403690f50d061a144a580ff121d022e033844b0802009c1ff88910332022c0eb88c30a2a088434b81d512ba0da403692d3015e07b20eac0671122066404581d503ae230c11086b10d2e14540e384f508020ffc19c87270e4a256c4a3806d0cda02bc82e82bd09321a820f6d2b12251075e0ea80270036075c0f782230b6607b2111c1d7011622bc03382230b160abe45987290e26259a111c1ef03aa071c0458199112202fc033802700360dac19e81f5055e16a438f877512e2243445b88e50f2e07fc19683790ce601cc111436b83ae500a0f7c5b904ed075e0ea88911046022c033889103ae07540f7833d065e0aba19ec02700361e940fb41ef9122075422581ee83ab075408d81d501162244457806706d60cf4342905f04410dae22580270c390cf603388c301150756045806703aa230c0ea808b00ce0cf41b486a712b50da6394872712e90cf604581d500ce088431d92d30896009c56982f387aa091a110c22112ce1c3c4ae42218e4e1c544c041d5811622bc033822103aa075c2c582770b72238438a88e883af1a540cc840107fe110c18f80ae83ab088433c88910332075c2b0808b115e019c1fd82c90cbe325437283af03a90b2633c869508020fec1ff80af21ea162c35b873d03b23c7c1b489190e2a247a110c1d70116019c1648911065a19dc19e88e703b227042d6897303fe15442b688370e7e1e7417983e104410cf61bb808a8593075c0458199112222bc03383fb0e420b2419780550d9624241fd81d902d63c7a197c7210e3e256a164c08b00ce1c8438f895b0116019c39085b911c1075e0458199115e019c0eb840107f607cc92e82bd92ae1c9c4b541f388020ffc34a85e312ae1ca438a8969111a25ba0ebc08b00ce075c4b6872112ad075e0cc88af089210041fd81f30b1d022e0cc88af089210041fd808b03ae163c34081f38d0e145a0ebc08b033213d444880bf115e019c20083ff1252075c03681f31266145449389230cea0af446e85af0b7224ac498870d126a1a5c96980af11fa0cbc10189050c6e21a424c883903b641ec476860505922b4c8338287274a17c215ec0bf125207cc49988af07f6075c02a806d01160664448840107fe0af41d78397015e075464b42bd817e22440cc81f3126614544918675124e022c27a832f120a076415e833d12610af61fd808b017e07cc4998891124e0cbc48281d91e3e075c457844b004e19e437286b7122a0dac12382bd134e0a1a197c0bf115e019c34293df0dca24c4358870d126907ce05f806710b602fc45783fb03ae015403386cb0116066444881f30b7223720f9c16b07f63c7c9ef81d91209075e0458891017e22bc03383fb125a07cc49986d30bc23cc419788dd03b2075c48288f911d90cbe05f88db00cd07ce2258401004e0ffc49387110e4624d449886790b16413445e408b9122009c00d808b065e0e7c0f983ad075e07da1cfc89101160cbc1b380bf125222bc1fd8055072e241433b839f104624c21cbc3ad075224cc2f288ec865f02fc033832f12660e5c42d439f9252071c013801b120a07d45db85af0f5a24ac41a88f6872f0cbc0f9808b03321124013801b0a2e19f489785b903e90cbe045819909ea224405f88af00ce14544938923065e24b43888723126a162c498433d893218da197c0bf125219d40e388af00ce0cbc498870d126a126435886370dca1a14482432f804e006c2dc81eda80607d2045c0bf115e019c04581ed0d021b9449386b1126a1c44386892d0b6624c20f6c0bf126e02fc49980670b66216a045c1c7112202fc1b3808b075e0ea40f68933120a2374339832f05e61eac43581f310460cf449841f3817e24da045c891017e112c0f9808b03df0e5c88c408b9266019c2258027003607bc2db89310da61c0c49a88bf011507ce225839f223106664488199089602fc30f81f31265187e1fd8067115e187c38d8233017e22ac2f1892911b623740ec81d710e5236e2dc8902915702fc42d806690e723b41d489048c3f019c05f885b07f6019c45782330c3e208e013801b0b6616e4886461f80ce02fc481461d87522f3a0ccc89107f6019c4578199046618741d4882304d2187a411c82300cd187e03387210e3e187c4ad471b9e621b24796466f87f60ff47d986c91f61187e45785e300ce1c841fd80550d923cb42dc895712120764470461d80ce1c7c457861f0cde1c6c2dc85e311ea25a430e85e51156243238dc8af0bc60fec38d88e511ea25a42f281d71e611c6e45785e300ce0fec02a86c91e5a1c6c30e85e503aa238a38dc3fb1e5a22bc2f188db0236) (q (ReplayFast.packedGroup 6 0x7be01d81ee865f113495b41e784ba079a18fc5d50ca10c6e0199354861f0ffc56042e98c7a0ba2172c6970f79068601a81a085bf00e420442cb8ae64812160c26d0f1502e616080b8837b01ac0de42c987a22b4a051c6c301450b1e00c91e4857700b4430429f843e1ec214dc0352571089617184e08447171474d41f38cba516a0f7c2571fe5079e01a933c83b700d492f41d78b7e17020d0c25d26e1066622c84dc83270fd48d84191814622920c2c44b004e0b2c12040ff811602fe44e8897080a2262052c1d7128d028e044818d00ce11241fe80a3014a24d4493871d125a16b44958191116202fc46081af0a36141429e89250b721dac46e892100e610da05fc18d014a028c03389270e3a24b42d98929011602fc0c980fe817f063405180a5124e241405f8184832316cc494808b098a03fa0c2c0670e3a24b42d98929011604cc07fcb99124502fe0c680a50146019c493871d125a16cc4948671011224d42d6892b0892145c0b5815f098a3fbc45885b91242245419888dd06e6079a052c0a3011211241ff844307fa0294191831b07a20f3c1e5819907d2259c48f88d90a8a19fc25e891312aa0dcc77440a58322028c1a683f1017e02941d280a30c9216cc044808b088608842148472814b028c0c880a501fd04ce1fd83ff134103fe2d98a2d0112112c2248027048a02a41c98223067a146c467896711f6244c4b7850503b6200a05fc19101460d341f8844b0892009c05f82450726146c22580271216112c2ff80a500ce022409980a3004a0ee419e90570bc6192471880ff0e3a23d44648969030a179451b40bf8322028c1a683f1074a0d3c3248067034202fc46441a18e3a03fe07f88c6832306840338089138a04cc1f580a3069a006c010802503221bec37f81ef053641420f7c4490886069e0c793f08323112c16382bb032206860338089138a04cc013927708ea0a7a099c97d0e3a259a051c06701461c640c6892700ce028c38c8449004e006c0108025034205144cb871727a60f4421481a3035623c446a813d116a0e04099891905be1aac1e18355061e1efc290934f23464b2c3108959040624020d0c0270036008401288c703524f4a099c2231fdd02a61e58341071e0fc2051c089031a112c013893113020f44051834101520d3c48583f08153063405489308147063449880a3015307bc05440a3831a24c448780a303e622e2051c0670e2e25740c68931011226041e88449003600941a581ab0342069c1f888d7027a232c28d80a30a0a088c48d8133067d088e22580270d7a0e44a48824083e7228c0d483a08113019c3768089132d07be16888a283ab03ec46641998896112419283cb0d810226033808903321c14383895a833325e43888960811316cc0cc896d0dda022c224801b0042110c1fe8943080a25342d685b9098a12fc4b0897311ce022437b89530a7e149420c8dbe833316cc033870712ae019c38386ed0d1e112400d802108860ff40cc8939128e131425f88b50b72254429f85ad11c20224087895900e60cec20c81ff271a2f746df88410de21eea0ccc0670e0e022c2028938831b019c1ee818d0dda06620c6c0671186019c0c685b3065d0636033832f031a260c2d6897312da022c20083ff0b72239c4a18405129a19f4826891d03fe1a441dd82df098a22ec19b8073097e254c0879053133d064e33e81f2831b019c20083fd0e42064c0ea818d118e23ac1978623292216cc4ac864f0d7a255c2dc891911c20db419a81ff127207bc26288b500e60dfc48481f3868e0bfc4118300831b07540f9818c844325144b78405129d07ce033872107fa23ac19789010a7a25442dc8067065e238419a81fd054e16b42d9895912ae24e40f78419098a4e2c45a88410f3a08920c6c1d500ce1c84197890111aa16e447082a700ce0cbc475840107fe16b44ac89390d2207bc262867d116a4134086807312320b7c0c641ef8116019c19789470b66075e20289568327051403387210116112c22183fd03260b940ea86950d3e192433f9403044243d450f8081065e06142dc8e3f0ed624e42178d4c83ab230c0334193828a019c39088c30c9203fe48480ff128d02fe4a480ff1219022e03380bf0326022c0ccc8eb0445022e0ea819303321a540458145017e22bc033844b0892009c00d867903de14640eb84c50caa43d435b82330b7216cc0fa8247063e07cc16488ac863f241407c88b084670abc49a87111259075e0f781d50332022c0a284490a32242426280f911690756457844b004e08cc0eb831f03aa1ba218fc23303320b9434a840107fe02bca0142338326019c11988c500ce064c4698233832602fc0338223926a24cc3838926832706640458145017e22bc033844908020fec1ff802507fa088c0c98933046619fc8268141122a249c28d871d0a0a19bc778892d026616b44688921125614f443a4233817e088c0c98905126606640458145115e019c20083fb07fe1a7c11983b5209a19f42fe42238332110c33c831f1011064e0cc808b028a22bc033844907f6064c262851d06721c7c11180551f72141c4a4433981160ce40cc8193098a244407f894c83270da4045814506721a7c457806707f61c7c11180550325088e045837b07f6088c895436981160ce445d80f912210ce60cc808b028a112420083fb07fe) (ReplayFast.packedGroup 6 0x9862e7828104c10ebe12e825500810eb68128080805300a42d243ab82d60fa40d743a98d96446a1d2c5c306a20a2485843a3931e0a9c4d143a189c6006a1cfc15d06be04fa1ccc30918e50e5e2e881c0872b17541ca40a589060294312439584e24e1a0c7c01922650476094818f02390e4e9ba83918ae20e3e0b58c6a871b1a4c211427b84f64c121c5d31101010e06040885886ff1b64020434386a20d0a1bbc35106ed0dee0ac92ac86ef0bc41c54373836e03fa1b8c3e121e50dbe2a084cd0d460b921b6c12b24a10dae095812c86d31b448d443558376048c3d9434f9b6a36bc6d1434d8076055c12582f100ee092c178918e86970c0c252868908290d262ea943e83ab01740ea43438d860e2a163c2730baa0b1c594434182b643f219fc24f0496034a188c4d91dad045632984a302290c262ea82711a0d0bee274823285eb128c88242e789a6064a171c1611ce50b8613780d285bb448474b42d18d221a4c20d42cf8d9a26d2067c545019e14fa166c24b05e21b341c642c581264a7a0dac35d0489006e00d81b4857f006c1e342af80362d6a13bc01b15f5045e00d81168467006c86a422180364052108c01b0d69082e00d92c88413006c93541ed8036409a0f0c01b089d028685780a10e95075e144929c83ab4c648f4419186064f7c17d84a3099d0046008843d0f2a07820c6c2530da217da09dc6bf048904ce0a48af68217506c40d4105a3ee34b207fc5d5048d03e617082e30e61019644293ab21fe01142d584c100c90346019840c817f09bc02040af8b8a18c406840038216000c08240298036082c10880288153006c1ec8208814b006c8198ceb0df9028e01a80810139022e2b093a10a1d022600d8461089e441c85e8daa80cf0d6c0ae80278276091a012c259165d008634d86188037022c00d818d0146006c012897f04ee006c010867d069a1a5405f844900da0b4487a8089067e1af416e81a901520ee2012c69d01f1008600d80a3129a02fc0d581a903aa22ea00dc0f9017e112c200802707fe1a5407f801b069a09dc03682d1004202bc4ca4021803603fc457844b004e4e24122401b8886006c01284708037019c119806700361a5420083ff00da16cc0578133014a008200dc8af00ce06442c580ff017e08cc2dc85b328060364013801b089644241224191888629aa07fc2e70d6e1a5433c90f4814b02941b78715044103e607c806701fe075c07c80890d0217d42da819100ce190c0f682c5055e0c6419283f1074e0afa162c6e927120afe1d182f4857b0a4c0fbc0392441075e05f80df088611c40eb80f9017e009c00d8067011207b416882af0d320c6419283270b7a0fc411a83a7074607da157c0f900ce07b404480bf055e06ac26641d783ae03e41fd83ff11e60222157c067055e03fe1b4898101fe25f2157c0bf089210041ff844307fa01b416880af0346151425e831706460fc20ebc02101f2088415f80670e1a029207cc0f904ed061618a834303ad03e60c280a3017e06ac15788bb0152244407c81a9119902a605f842905a2112c01380a904890abe05f81850852112c01392d30481076694590411f4506160368185057a06320c2c185004201b4494840503b2248a0c2c06d00420614157806711860af63408808855f01b44ab8405128e07661a0818c830b01b403388c30e4e20243418681057d009603682ae804300940368021030a0764157c35503190766010892112720abc4a04185924224e44a2871500cd0096010892112720af449f4021817e110c1668021035611c4036935f101100860c282cd127210041ff8945058a01b4033870d12821a542dc834d0b6619e42d686650d6e419448b893b11be112c013801b120e07d40ec882d127a251405f80270036008401281a9244a288447f862b06e2183479442c5928a24e41a5893e830b02fc1628185017d0b360518942857f252c4a0840512d50af63948066855f1c9c03340bf817e019a0c8c40107f617d42c740bf817e064444a82bf113506460c88679057a226a119c233055e249a15ec0bf112a0644394871511420af445342bf8e4e228a061c63d0dd102fe16682bf0036009c010802527a602fc18980c2817f0b340c880bf11321a0c15f806707e20c441a6880911461c3445342cd8c52064215fc1910caa0d243418809114e226c1a782cf059a06441a4806700360afc013870d11461314854830911150da61b487110e1625721b4c80d12b50d3e1b48067069e226a1b4c65503220d243418809114d0d5633c8808869f1c44450434b8e22019a1a4c0bf11310afe05f819111321a0c15f43418d06202215fc3fb07fe145425440ff8e161c8c4b340bf81fe0644200802700360ffc010802500ce02fc34b86b105924f4c15f88a10caa1c8c332867911450afe30281910d621a5c20083ff00da186c332889f0d0219e4342889d1146224c0f591630c6d02fe24488a71136022c033870d0e22228c45085b3017d03fe2448191111e0afc16488a701fe2284033808b0e16228c2db80be81ff16d407f42bf911e06442258027057e16bc1ca87d6857f223c24483cd057e0d240c8844b004e212a15fc44b08860b3c15f86270b5603fa19fd09701110cf601c925886730f4c1824205840a2b6a19ac2050be20a820c6c18d014624ca044c0a30112260a0f9c4e503e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9a32bd3450ea61d2c42a8ffd08ba21bc29792850dda1c0c32b470b8c662d4a384cd811b1a2f2c5e38650839700dc0e5441b88361d62383c03100a20874903470586061a1434590628e0705c485b43db80ba0f6c80045c19ec23ddc02086750b811bf680f82af2205076631881d88def4aa41ce81628de30f8431982b48a5745e43af88550ada14ac43746eb8c621714149805d10f20f6e9d8875b0dda1fa49b2853e8363146c1ed82c903611b9628d906717211b765c89067171d1b4e71e86d31c2d1b0601991790eb21f6c360856c8da70f8471246c189a249ea33cd1050be507be8a390c3008e36320f6c4e308c207b2080c6ef1e69000e0a982f10072000c0808405001e07ba33ac0410cea018a0b1c4e902c5096612c849302ae19e235fc4e3217a31aa35ecddf04a6378235ac24f04a63ca20b1c1630a35179e2f391fb08191ac673a82f11d2519b612c866c816b059405a46a782ba48c21d9cdf9262239021aec1b506ba090c0e18d170765195e5f28d6517c6195a297cffd0a5d129e6ae82931b59127e36190a483ff127c25381fe8d4b087470846a189b245b224ac20909291a7e40e938a8bc31784822469789de078233fc67f1a9d180613685d50612180436d8bcc885716b425f842a8b1f163c90c46959c52092c705469389be35b2347c16309d2266c940467f9a8e350433f932080474e4c01146898baa007c0358245247a4a4a343c305158a07b41e991fe840f17c410346158d0e47343dc86150c261ab42a891d28d0f1a3c348861686df0dbc2a14681a4ce453233fcd71029235022e0c25926b9165e01285690b81160641d85968adf138c23390bd175502a634b80a883ff31945ec81fe8a9705ac80f425d84ba0f3224ac4a1232a15bc60343efa45a210a1dbc495215d0ec68ae840e84c713d42a5413782ba0fbc131835b076e0ec434286e30bb604da227c58122ba206488283630bf10ede0ae83b6824f119c3fc84b718ca01ac0938195064b33d422743139bfe155457b412f825e48ba011d46504e217541ca835b048a008c0e181c50542345c192831307ae4c0c36e944b0c0119e63688569251619e43f0843f203519e697c928a8003000475646778da21d4c3a8854720564a6c58446758d961b347bb462184b6188227fc4ff251514d60a4817901d214d43bc92528ce7094412a80d28cdf11fc28b466d8ad24faa0e5c2f102a6040209bd2eb241d02b60748093021204dc0e580ad0e7519ae20c85328caf178480240019f9a4d143a58ffd0ea621543d38d1100023f32328c255013217863a985e10e9519362b090ca8c93057c8f8463787c2094444082b48c57134c817462987360902313c8450fb6032a312c1550d9245ac0ed8751087e5052311c16b09d20d6c1068b150f4102d627480b5018118862b485e287fb02041fe40b582e20d6c05a82890bf10fb619c820e8003344c00043e987da0fa4194400180023f3a30fd08b0931187637693b08c370fd42d44619806e40222fecea91f82338477a409ba31a026a2fac81927f105860b080408bc720bc9a345e18f4e21547fe80008ba729fc53c8525151907662e281d88ba3122436185c1a1be4a2a2dfc561046116aea438817235515b61f9856d22f116a62b688788a5f14bc16d433f80a2087419f83c48b430944860452f90de14bc942458f862a0a822c5c35b027d15de144911e892b1b0c7c844699c5647ba08bc023022d0f2624a8740814b168423485d7014907fe88292108003095431885c5052611745a38001202e21bc43c928525e2184c0ff938d00b20f248e7456d8ec212621b6c5d10ba60db22aac0811c9a052c6ff453d99b61be435d81e084374c0c01184ba842f054c546410589a6041205dc2930c66116437780bb049a340c67d81f70ea61d2c10d82170f4e21547fe82b50952185494283df0d2215542cb817d239d147620080408a0f21b486041598d9a0562282c229205a0dea281d363277e14d221bcb83086e140c39387151761140e21b8b8316fe1c345be4385870a113a106c15d0419131625a8424827f057409f43a9867233521a3c253075102262718088830b0d1c0c244bb8cba1312142c0930975045e00b811684e70a14139413b889a04ea0dac5db03690e5e2bb83968997147c3d7412d899604b216dc09105b5090ea15824289c31a4c402429f8cd60a7a26ec03f2041131632b8a9c89770fcc8cb42238d22088a254c63313cd12660488990891f0624981415982b21432242cb19161e1c2458b4117890a045a241cb91171e1c0c5c64117822e12f223bcc65089d11d64d289b3136e1c9c4df444f8c9a12ec194444b802e41da224ca49148e1c345224429885203120dcc9ab03722bd2221c477135a1a94547443d96f23c945d4870916e90e1634d8384886f2e0c8258ba30e1e2dca214c15302ae393a20dc15323b5105678b8251030d102e1f081868803055c95643ff8d8640ba1fed19925c10fee1ec8e7304a239c21f8c3d91e2a094479143eb89a6152466c407785e2054c03b43d984ae093402043d58a92134c37541b584e206d203bc07702110b1e0d9804084e709cc163815b014d0f462b0840a879f055c1f086cd0f3e4bdc16643cd806a4cd2059c5fb0166145a1e5c48f092e20ca1e3c54900c50c7e0ae831e87771b0ca0043b9885e0ed601992910811) (ReplayFast.packedGroup 6 0x460218059004e367400887250081004602c80431b3a2f44013803500221d2c96192e925c204946c0401180b2010c6ce80270b8a2f4432a845d07e600d40488ffd0f6a13440088d9b0bbe099c3898d6f02d64e1405a40119b3a171432a845d08c20044a40871300b705ac88386be80b3010c0138035015601642ee934504aa1d4c3a586570a8e1e9c42a87130a5e51fc37e405980b6016405d910f01562b1413683ed0d1250c202dc0590176009c021910f0156030415e93470ea61d2c182805b0f963ff41a882791b4a4a1400b815302e2072c6de939d1b89072e0f6808d0f650306128824900b202ec0218027221e02ac2ea81bf158a4bec91f833905420c9c18a805b1b4a03040a28da723e2180202dc30506a2010c0139393010203049708d750e963fec3d9846d1b5e36f202cc0bb004e010c01a8bed00b2370406082bd02aa020433984150e25016601a802700862fb405d882f00b219cc02d87590e9a4ba497081258e261054040405b804e010c149845d20164a1402781710ff248ac1fe8dce80b32fac5f3829308ba0fcc01a8091268e1d4c3a5874f0f4e21547fe8765056a4bc48059285077e4f84027800900b601643e994310ff21e1c82a85911b9e1da43098617033212a409285cb259a0f2c0a981028177009c149804308ba02ec5f38beb1b1a093468182bd0ea61d2c3a78dc10f4e21547fe8765105e402c94282b525e2013c004805b00b20efc9f0905528621fe43e987690b22373c09286170952072c96640bb8086009c6928309057a361ca1e8dbf01763712184d10f015609441268d831b0e008c04080c1a4ca21e2013c043004e443c9f18d9e804f009c88788350086372c0608dad0db251dc18481f78102122432640c1a21e20d402180271b9607b46e885d504a23204670874b1afa3ff45988dc3018207da013c035221e20d40218dd5268a1d2c7fd8dcb17e22fd4013845f1756374490d8d7d1f2213a40af92b1055e441c6354027a21e20d402180351baa4d143a58ffd04aa372c5f88bf51b8601740fb9289051205c401380c11ba2118427182090a82078488384b320e204b40d28daa8183370c944817100ba02ac29091e91afa057c04680c11f52045c25391d502a60392013c4731fce05341868dd123d235f47c8815f02ca009c35b9446906b443c9748751205620d40218837287a374241bc155221e134c81185491bb120d68878493008637543128dd8905f18b4939433180120164081810906620492416c4d113322eca354c631056a1aa48a648238dde295a1b9c2b103ba0a241b94607843a093405e8607056120768b587530ea2151c815808b811617ba40cc197033e480a21cd2a1087209fa0fec25503fa09fa375c4b50dd5205e0b8908c901b095412d8f1290133dac76c94411ed91f5e3eb85ba900b0fcc8b947b39b7e21dc6ba472da5d24d147b04355822e04f2168c42f08b600cc02887e10fb21f8c4078ffd0fca1d249f9900b191e4c9c293853105520a9c39641fd8872462a0ddc0332582432c081856306a905de244812c807710bc8d587d90fca323c255845705a21f8c3a487df0ece00cc028809107e603e47fd8ffd092614849b9928920020c6c99388031e3a13440bb817303fa048c074814b0b8e00ec3d981bb19c9200e9449001248633a499347d78b22264a312c2550c491efe3b181868f7b094c5b7411180664d143a787470e961f947fe825500a2024422b81f72512323c147828b022200cc1f980f90fca095421791ed195a2cb499682d10f06087c8cf462782d2436a111c24f0c4d07562178457006603a49b1817903aa1d649bf92a482c710bc22b803307e60144048936b02c6122436184070fc21f643f185471ffa1f9407c87492016264c647932705160a9425685eb044617ba3d8c76301a5060606c901281cf039c0c0416582ca0d6c2fc40a58c7629a405243fd87fa35ea312c6350c491ebe06c80df1aa51eb6882878a891f0d8424747ab9b96363c12c8dac8def03640ad80a722ca005c37b47a58ca65042056c02d015a1c723cec63b294d1e5e76c921b1ed91e569b491d88f1713a40f0477d88de14f23bcc53d08851dd67ef8e4d028e3eea3b5cfdf04aa393217dc46305f5083e5a2820e8d2f118434b473f8c5a17da39ec45f18ca347c33c41ff88be07fc20746f1a2e244b2104c461041109ce06c863d04e5163e12886f0883736c46d1803510f2094420d42798baa09b41828ac5037e48fc1e9858e81af059c13c80d68ca333fc68086511ec11c3601a870c8e4f3d8c7e1825503b51c960d080628e473b940d08ef68e3f0d4488c46b3a8fe1b4435946fd85261714318886f0bd64bc415a92cf211e1aa232fc63d071715fc2ea91e6815b0e2c04b403b807602b2311c4610df914be22e852e80ef095c03b44f1806e3d5a20ad4750c450f661ec8414859b0f8416644bb8cbe12ea106c4f10419098631c82608dd713c48eb4077806a01da166c15705990b6e22e82da8b530fd42d484d10dd51c761d790c08dc7084437146bba0ce1be435d851689e7020404b439f89e60e7a38bc03716561c5a27fc3f3006e171412d856909fd1c6e83c900e80234c446b74007800e004238bcf5700c51c4e6cc8dc917c22f7c32845e19e7e3c546508c9d0bc23622388d0ab17091c366ca8bd717b619446db4703a5ae)) (q (ReplayFast.packedGroup 6 0x400408a80dd0cba139428b86c3024b025405d85fd0822103c89982870ac200642f685c31a3504562509071041217f206ec289221e02ac04a80bb0bfa10442079133050e006491986650cf6045205dc46104fa138c74f81e10c5a127a041d10f002201446998d3501ba034c33981530b421d2c7fe8ffb01763c241f3843b1fca05c42308fe709c608242a09107096641c433280830a2d02ee8878d351a66057c95894050176122424d8fc51b564cb4598842f1fad03768878d351a6600440b58c6b01ba02ec12684151e9503768878d351a6605ac635866100223c241f380891fc902ee88792b1280a12247e28a93265a158421793f91fad00060088051006a1174619901705261d643a687db000202ec06e90c102d60a8c8878011006a02ac124824d024a4e0c970842f010251d47c892b11a621b7c244849b081a158409c8cab246a4414598413989d24e4466a9358824b04e4008812500aa3cc420a827d1de60f9c7df41398022501425084110a963d141f38ed0824b3414250802081bb02ec0088051202e1d643a680350db213ca05dc01100a2405c3ac874d0b421f6c149803518661174151910f0156034c09281cb027202ec9708cdd19be07b41828ac5030e0f4c1d482a107ce0c5477286490c0102ee124910f002200d40558145010203747c892b10db61b54244849b01764e0c206842f0ac2073432c873d19c5073631e860281770a8c66f907101762b1209cc0510272405a0e5c01100a2405c3ac874d006a30cc2d080d3024a0a4c22e90c10b420a8c126947d27064b842ea842f01022cc47904125a80a1284040840f004244cc3cd85870aea0064124946722720d2428b40018022000402890170eb21d340408d3a800300d40088051186604940e580011f723484691809506b608341988f3f14f608749e786331fc1000601a801100a230cc0e58d211a46049480b87590e9a0a4c22e910f012a02ac9c190c1085e092453d835b000248ac3d0820d26de068c88282f90d4d072e09282a30387443c0558022824b004402890170eb21d342d08293006a30cc22e82a3012a034c0928f8924023c8c1f8821d0f364f3c3198428824b4e0c2178d251f25019e1ad922900cd02763a5874f039a1d1c3c1409ba3664e0a008c043013618fc0088125013602740e181cb221e48046cf8d8f04521d4c3e582cd22ce372a0e5c09d221e37620e2c077169e00120e1d10f1b59027609281c50386031401a815300c6094404e874b1ffa21e46e241c38022049404d81c305120a4c56280411b0250f40f241c3838a0044092809b006a070c6d28041240221e46c18759049a1d3404e91671b4d070e04d80110396083c04d8011240250f40e1420fa4023604316827d03cb366c8b385051b31072e3198636838b349404d41c3802200d40a986371b02366c12b87950a0a35bca028d9880230494008910f1b4636e49f18d950526106c9398dbb0c5a18da092d3e303860a240088125221e026c0558023010235cc074931b287a36d20e1c09b04e20044092910f1b720d9c01a81e5158a0e540e183511b0a02046b98d95049a027407482930e964c6c7fd834f08da36ca0e1c0e30c8209ea092c09b24a2026c88792010c7e04940558120836b055432241258d320c64193823505d10486a3282710baa12740608121025649c411881c5041d048613885d5094a1b5c0da835d0386279418040c184e217549498243031d026e9f18309221e004415e80431b72072c01a8d9f04aa026c0609405094235f4133840e813700d49a2875120561d2c12a910f0022010c6dc8bf102aa049404d8dc3024e49cc13c92c4813705543f28ffd006a0fd422b805d013640049b08289095604846e884d30a4e1432090c09108c2048478e4309857a010c02c42bd857a1174008803500862fa46db830927c603046ce815505264ba43a9874b0ea221547fe902b10f2405c9428dc1009e049c93994311b9e18b42c884d30c2e14a428585a727410af601a804327c60c2415e80c08397010c0e5433195aa1bc20e5c01103960c2402c910f1b72501420884a11afa363c207825b04cf33841338dd08613004401a80ab0612195c2e293e30e1a501420884a1010235bc384840f04b6158467088591b3618b413e4309802236dca0280811af603a418493e31b390c26250840f280a35ec149931b1b9e099e2a58e9f041244f20e5c011006a02449f180c102aa099c38682bd1b3a2f9c5f58be9012e1d2c3a78ffd0eca21e480b8dc10866003409387ed0fe6373c3b689a903320cc42e581ca857b00443868155006a1614384825b013a1d4c3a585470f4e2154a0e82bd0da2018c29786fc857b507498b806284cf00d49f180c102aa004402c910f020e36e45f98d9f268a09543a987510a8e40ac21a87ed024a099c85785ed0c5a158413e840f04f3438c6e84267887e171c2e4850f039712341e441258d923762090cffb087e170c34b8d7d01d2464a060c713221e372a02cd10f1ba9009e896804b15aa15e4095913280234f8c021809500b200440138d9915d2124c9708f5d0ea2158481590eb088e50f431e8d9b077617ea013c059002202d401340bb87da0e5a05ac08102a60dfa013d2e10e963fec7fe80590022010c88785d503da366c90d8d6f09d2057c59892af272e3e443c58d970936431483381212511) (ReplayFast.packedGroup 6 0x1284208840f010200842b0809b1efe34bc7a3824d043a1e6c3a98793000a0bc41c881868137020c2508021081e4f8c09284f5000219548b385711efa0e3c39281868107016c9f1812509ea443c7b180011f81016e27a805b013602d40008d25010502d604d9273013a016c9f181251a4a3df204ec06d0add026e02d93e3024a004404d809d1ede07b47b6409d87e601440488457085e072c9c18f7d236602d478b92e124aa1f2404e92408137016c09284f5221e0044000808301ba115c8f6842f0396026c7a340dda21e07b47ea405b89ea443c00880dd022a118413e84e30c5a01b40e5819100023f6c02d8f9903ce07362e1827680b7138c02d4191802204540e580dd27c6443c0c88f70839710bc4294191822a11849f1806304fa01b427190bd034201040b2d107071d045606e93e3024a443c00881151efe33347b68cc908ba10bc39b93831e2e0aec144871d075a4b8208ac0dd024a13d48878011000204447ea40dd8bba4f8c09284f5221e117c939936f18ca18b40368bab02ca00048028fe90ea6151c0c8816b02be06940c3811501ba079c33684cf0b3a170c7a385b30381064609293e308be3194939862d00da059412a84f5000217742f1856127f20e3c6bc866301ba36ac3c541659756443c7bf8725030e05ac1c78621281e3c5a092c19103960494958849b094613a40af9397280a51d49f18cbd02ca43143d6416583220494a02910f03964f8c7b3815f1f2214840b2863d27ca02d4833806308d6174c3778a6f0e522a120b2c1cb024a50140c893e3197a443c7b392b10936128ca3a80111eca44142e284e900a2018c39286ef0c5e01049d8828902c906460c881cb824a51d427a800103990646092815f09d214848878011032210bc96b87590fce4fcc64785310a4e1b920c8c12509d2057c9cb92b10936148409d84bd27c6443c0c881711f524754072815306b601020c8ccc308b60044846850702a602d40208f6f082a203209dd2b10936128ca3a845f16623194882412580220f9c04081250912128c24d84a1027619540c887c9219610bc2b093e318e23b6422f910527f244e40f04191a7c63b5a09dc4f5221e000464581ca824b00441f384f5221e008409d800119160794092851f249211140a684e709ca069426484cf095606446038ef48323004427a8001221e3bb42d0874b0fca11c46458c8f1dfa43ac06e85b327f104ee040801107ce1484887820f02764b843a58ffd241a0a2411a82570a32145c0b586c3048618fc02080630d762b1464486ef1d96064476c82f1085e2d3212bc445029a038c8758ede846b0044040813b25c2422c1f9910f07ce083c11a914b093104ee887801107ce083c04a82670bba090c12b86c308224f8c899851724920a1c00c813a84cf4f8c76f91671dad090e887801107ce083c121825708224f8c2078ecb1dbe158412d89b90b8a2d8212bcef31dae038c239872302d6457a121c01107ce08d49f18ede846b004404092e10e961f947fd908b08b642341f9910f07ce083c290803527c6171424c84d10a5a1464647816b0f2e0ebc939862d215d083e9f18ee083cb1b0c010801107ce116c27a910f00020494222844d0a2611c431690eb0106401412a827f0ea60a242a385ef0ac2103c77a81110c423bf476982cb042609a406e41cd8a42443c008803509d23e440af92b1280a1b0c9cb84890946126c0e680830db21b5437c81e502a616843a58ffd27e605c4046811701c907966798f8f018a487c5988f9905a245fa0e6d2b10936128c274815f272e50147c88521221e004480282550e963ff49f981711f5202348ea86b7022e039454d8153073a33cc7c78111220a2cc47cc4117803a126c34d90c5022e41c43c5855d2861049600883e70546443c05580810396146428b816b0d863bb412885a10ea61d2c2a387cb1ffa483414481cd0106037432d85d9024a17cc0888efc839b2b1478683711da5072e040910f0022122425081151dea1f242178d251df904562448081221e00d404190050e9e1d9408a81cb071e065c646811f2499072e08a8011010640143a787650e963fec7fe825509421224040910f00a200d405586590cb607941f380e90876040c0b8811f07561bec85b85fd039a4b040e541e581061284244910f041e004208ac011010640143a78765094212248878035022a03740f2820f9dea04449608efd281e3b4a0f2d0050e963fec7fe84a10102443c02883e7087605c40f28f8f030e044427191611f3107960408051200a1d2c7fd8ffd087605c43a78765091200d4074810907ce128424d84a3221e0bc40e581cd08c20e820e6c25501563f5408885fc8397126c251910f10c63d1c88282ca822b33cc0cb8021191a047c244828281bb020c00880dd022a128c24d91390cf104e67f483e71e190456008808301ba045427385db0be504560418255002240143a985470176037422f811524e618b49b780810e9e1d1c3a58ffd221e014401a80ab0cca301c35184cf027217f408f81a5035648342f180750ac20a9c5334139810240143a58ffb0ea61e9c78381870272113426890a306a23fa431b83e1051202f48588f46827317cc2e181e71fd1045625a84e52815037680287530a8e095488780dd1dfa0f9c7ea820920e202ea06ed0050e963ff43a9854704aa0a8c88780ab0222))) (q (q (ReplayFast.packedGroup 6 0x18c0aa83670e4a1b347be8ac501fe3c5c1ec8376823b193c25d41158b1a12ea056c06308021524377804102ba0e7c37c8a84804721ec0c3401ba7c61174008801b20b605c444482890002016c7ba83e71db6019c02080230e4a3dda001c2f1205215a44338002804701040a98ac51e2a0fc411482f10ea61d2c3e580231ec201362ea857d21d618f480194a50686091a011c7e50c7a34947b5842f191e1a342938b8a803702ac008805b0eb21d3400d93e31ec2320402092e101020514860824907e6331c3b08655221e0d6c01193a7041a3ddc4dc84991e2a1344915911902820814882858319a1006e3ac874d0caa000402d801127c63dd466383e71db634ec0a9804103863ddc4dc80271e29000600880ad08ba006c40b846121d60002009c04d00210006009827d00da3f9c40c8461221e020c0008541096602d6230820920320ec2000c0130b0a118413e806d024e3f9c40c80e3015a016c008806f089a134427584ed15c645741d88019023a1224095855f0b5a167c05a80011ed63ddc2f083f50c3e26e205ac45d0022014401a809125d206d4989874b0e9e3ff47fd90171112018c33a82890d921c8438c83e91dbe24bc078408384fa01b40938fe71032118498084ef0d2e12cc25c81ad0d72465493b9460803709f47f380e3015a11840a281550102054c3238001031613bc020835f06b2082c2a24013a7c6020c0098cbd0035020e056801305460a4c04140ad8026443c05682a3016a342c00dc01b04f903c6074846d22021cd205ac011006a016c00980ad016a0554887827d0c5a01b40938115287a16147eb923501e23f6a08ac46121d60452092c04b27ea1bc208ac27d0c5a004401a805b002602b405a92e90ea6151c0aa910f0b0a04547a78f4b0d920954073918a822b004401a805b002602b405a92e90e963ff4944817120020a2413e806d0c5a3f9c40c874f0e8e1d4c3d38051012a087405e80dd80ea0f7408f80dd035d03c636481db01cf10fc40e40dd88c208248ca836b0032441c2ec90f709de09041cd816e816b443c02880951f7634ac693812704fa3f3c3168457287a3f7c3b5904504fe1d4c3a5874f05121e9c7fe87470b0a08249448fe31e8246540b8821d017a006403a83dd07c2047c7d081af06d6176431490f6815b016c88780ad21a23de2056c46121d6443c009801125d21d2c7fd80ad1ffa1d3c028803527c63d9c7c18f71200209f4144862d016a161477080631e361a5c364825b0b8642ba05ac45707ea3fec01a809101d2136423683510e6a156c3da40ad8caa15640938ef51ece469c0718171029a4582009c013015a09f2026c001273645e2009c46121d64f8c00993e300b601340008f76809b11749f184610022014401a815525d2124c7ae920b211a1d2c3a78561085e05c47fe8765202e19547b78559096e4fe405a8ede802711741f984610a4200440288035012230cc2e2804d02aa4ba42498f5d002600eca40908d0e961d3c27f85630ace3ff43da8f1d1112135c26a84b7052e0a5466088650ff61cd43bf80e6809b09f4008805b006a014461985c508ba0fcc230862d00c60684020931101024b843a9874b10aa1f9478e804d0956323c7b540ad80b6443c00880ad27c60372056c403054650f40568011221e016c06e828b051e0a24887810707e6016c0088051006a025404880f11fbe34a43ba81110e961d3c7e78ffd1ff61d942ac93bd01023c042d680e927ba05cc87d8735091206ea078c62d006a0554974849324161d3c217876501e2189433b92c11fb603147a784b715aa0cbc9ca40f19fae15649de84b71e1216b40749181099903767bc8493241610bc7b88559287a3b847c1806309b21b240da40ad80da18b402d910f002200d404a80ad0c6e03747ef876b0eea3e84088843904fe1d4c3a58fcf0ac215a485f87a71ffa15649de87f91e820ad499b80810b5a16bc00a801f221a1c8465f8a8081bb11848878011006a0554974849324161d2c3a78625085e3ff43b28fd7266e15649de84b702e23c242ce80b581d246041b740ad88c2016c8878011006a3f8c7f5815525d200ec249920b04aa1d3c7ed939f0eca1564039924d1e19006e02d910f0022006c0418f671f764ba43a98547287a3f140fe8fc88107016c008845d11121d643a692e900023d8200dc46121d6443c144862d00b6004401a80550e5a1d4c3a588551ff600a40aa801b0ab21fe425b801f009a3bd423691a706a205c4a39404d88ba171442f908c803700d4887805b00aa00a4008872d0e960a2431680510122006c244804d18661c5c6778f5f1e2201047159025062101367b386251f9100a63288fba8037016c008803500aa1cb43a787470ea6151c887828900a202547f382090036113426884ef0102020c01490f706a233147788ef7283a3bd2014c4ef09d61134036806f025a199408f8129034a1a8c03a80f1098e085429c80ad009a00a42de906f0886132a056d0b10b064e541b294250b79020e12482130585006e1048fe700da18b4230910f00a2069c88381e1025a170c197811f0986067c25981ad00ea006c15f8215064216942de85610b064474950405b80224f8c02d808308c209f427190bd00da026ca1e8055015a1d4c2a38209220e0e3c83883af0175026e13e806d08c21252041d3e3024a443c0088083280a) (ReplayFast.packedGroup 6 0x469a095d1790eb2211422e83f3000204ac2178e430b8a51fc16283b31c4d04ae98791788077443c000803b287a395a01dc11d0002443c6128c2101ba00cc028846109ea00ec72284b70ab24ef43e285551bfe1674249812b2516103470885610272065467a930c82734ef42ce87f9003e005425b91610a860b9493986a30b5e43ec34581f4825703a43ec87df1ffa3fec3b393dd0207040c0b8811f06dd00ee01d80dc823b4f8c000910f0086354c22e80dd07e602446a28293287a3544318811d0ab24ef46a085910d4104760008d532682352c30d80011aa618c42e2829308c2134426c8d41031618742a240dda21e000408e93d704fa3f9c91c806d01c6049c9a0808301ba352c3d78d411a8a0fd426c90170ec21264a1e8d5081bb443c08e8083247200049eb827d00da049c9a08fe701c618b440c84f5027200c4095943d027a39147108dff0aaa395c72d8457043a136412786c9253a0a2406e884d1036022a06ecfe704fa01b4316881924721ea43a480dd057104f6a1e803109ea0004048845d027a38646f98e1f00c603a41fa84d90b8a12643db873b0a8e4ea40e8941c827b50f4018827d00da18b4000809116561c1c10e83c522f2390c6fe93ef023e1d6407483f5041205bc03e87330762073ca38412b823a09f40368fe7103211840cf813d099213340b9844d09da04ac2d985ad2006157a09ecfe7033e09f4036881908c214ec80c81908273047491c827d00da049c7f380e31032118409e8139033e06140c8ce91081d0616036901882e701b480c84c882df127425984c8827311842a084b3027104f613e806d221e000426884ed024a38447048e0307ea45e43b0943d0932383a09cc27d00da3f9c40c80b48107062c04140b788ba1a0405b413180a20a4c9d8411d8002443c91c8e3b287a38e42e280431a920144230847304fa038c3168e17052604749d884d109b21bb42a2818b1bed04a60ad93070681047600080af0c3616449de8e32822b06149f4829d03c504461d78675215d03d60ae922b204a0d6c13487a1040a0834226910502820be422540ef82424942073c15d183e04da068c4d31771026e1668186810f135426b87f680cf00d40aa82d480b71224a3486c30369013623084e3217a026a00dc6910719004e2e385c9257d00463178d2c800708744dd40018006006c009800100b6443c00890eb08a2111402688890eb21d3497485a11fba3e841f3831f1e0101360338289000643ac2228d250c7a006c009800100b6443c0088fdd1f9e0e2c1f38f411e0209348f6831f1f763e840a985a105e21d4c3e5804c80cf0a2400892e90ea61f2c00190eb08a205548468171088e349431e801b0026000402d910f0716019c0688ed31dfa021c8f6900f0afa3bd2068d2e90e963fec3a78051006a02441f380f107ea3f52043c271049218f41c58d251da63bf477691ed05e2013477a40678c7a0e2c0aa90eb088e111469293e5063e019c8ea8363010e4a4c068813d01ce005c7ea8f4727fa47b47e040d1a5d21d4c3e580d11e8e061c1668fe881cf0d5407240d1a5d21d448158447034a0344a3494a50ac23d747c784011f91034628086e70d46133a043c31f0c7a08ec2bd900e80cf021c07f40298c9e196c1b1821a8007006c009805b221e0044073845b07ce000c7ef8f0902aa4ba4846874b0ea205c47fe902b241a0a2403380d308023faa001c01101ce443c00d8013208a1d448158115000605542ef854f1f91000e08a80e70022006c822874b1ffa4fcc0be817108b6095413f828b051e0a243a787dd0eca1d1c3a9879307ce443c00981070546016c0288035012234a46958d271e0200a403383f302223e847e7815300063d040df81bd281e047409480ef0ca6199c3518131099e1224479868b01a24ddc2b1813900ea048c575878710d21ce4199873501d603d441986c716b104e61538073053e26144e481a9141104c60df811f254e01d41b08215048e0bb458340ef88be199407784b5091e0c92094c5610b06432c33284890dd5045600880e7003641143a58ffd27e605c422d825504fe0a241f3801300b6443c0948d2b1a4e3c040338fa1025a3d048968125037e0452096d0450e9e1d943a9879304aa087417881c48253039c008801b208a1d2c7fe93f302e2116c12a827f05121d4481580130002443c0aa854f0252031403381388253134c0aa90450ea240ac3a787470ea61f2c22d825504fe014401a86d10252500415482ab206201d2094c2550da22072073d10f0036004c0008fe5221e006c009800100b63f7497487530a8e05540738fc1092618947f440e7a21e3fa412a863523161b24073401ba7c60044000801b221e3dfc22d805b1ef24ba43a58ffd11120a240aa908d02e20f9c770806725d21d4481580410802018a056c42f2355006e000805b0022117400d92e90e963ff4444828927c6018c0568129025a3df42e287170c5e520478b85850e4d04b609892e90e963fec3a78051006a02442ea8d2501e20fd440441298002006c9f180ad19923334008845d25d21d2c7fe888905121d3c3a387530f9605548468171006a3b7403380410e4a04a47be80191a4a4ff47b68f63085e200a056c01b27c6018c00892e90ea240ac22e8155211a05c4000910f07ce02b42a784010f3e3b7c02086c321d618f413880e08253)) (q (ReplayFast.packedGroup 6 0x6b48878105042a004c00d80f9838a06f4421401b835a0004019801b0fb2021e08181c31c31006e0009341221e3ff41dc81e2802708541f98001268206b488780910ace158c0e5803303ae3ff43f280f903c6115c217801b13260794710932720021d1414587db0b2a101c41e848b010e004c3da41e59ffa06b400080910b8a45e492d803b1c39078e0008e4522f238620ebd10f0002075c2178e451c3206ec72341d78e8600cc99341bb8b8a1f643d18293037604c438782b6839700046aa81bd102206b40008493170a07420dec001221e354ca418d44820b18b41f98001268206b488780910b7a1a740de81050fc21f643f185471ffa1d240e581cf1aa6171492d81d18076353a0e7c7e51ffa0fcc0008091006645e407c8c231c8a115c2178c8f13260c6c8009327021e07ac19d828f0516473a0e5c1ad221e00040e291791c8a396c217900123420a9457241c59aa64ea46aa4105837a0fcc00081ad221e024408281c31aa635542e293a90076210c92d8d4e8387443c0008033020639147239179212a4ea20dec3f3035a003c88780011c42018c3bd85c50076387437785491352221c3954105815a117408240ad8002443c6a980ad1c8904161f98001035a02442e282930376355401d81051a9d06ee000856d0066134c0dd8407085e00ec72041bba2f21d7c4078759108a15b426980330002101427e84f70eae45dc156872f1caa391c23085a8835b02e4007910f0002024472b8c191aa238e422e83f300664f8c70f829322f21d643af875b0fb621543a387e9035a390c2178103201a264c3ab84070ac2164410a8491091616ec3168614835b003c0008d51221e395c9f18e1f22f21d74410875f10aa00ec7288e5901c7134c22f845d0dde12a42a4859115c214ca05cc03b035a003c00080b91aa2306c60e80e3037649ca071c001001e443c72b8e510386038c70f91790eba20843af88551c8616147078b811cb2134c22e81bc8387134c0078001221e395c22e936f1c864f8c70f91790ebe1d7442a88210b0a383c72c8b81037b1bbc2a4866b095106b600780010172354427a8dfd01d24fbc01d8af91ca102e688784f5000202e46a9803b1ca60c4c05c910f0002354c01d81ad24e6309461081bb88be4b1424e84a5203217d439e41ad8002443c0288e5327c6388422d8c2518423914a468dff035a11c431685851c22396c127821d079e4a74717828906b60574106844f2006103c252911e835b443c0008e5327c63914a468dff088e1114000800f221e0144710845b184a308427a8e5b0d92152431a81bb08de2e943d286e9066206b20ddd10f0002388472d86350d92111c222805109ea11e44da80c30b0a06b61ad815d1c2217e4127821d03ad02e601d81bb08be29ac05c84d3000206f46a282db035906f60dd80b9037a1714007910f00020244031877b0dde15240cf80ef24b506f622f8c6509a617140008631165602bc09882db0b221bbc42184c528fe49cc0368f9b066203120ddc0b909a600049f181bb1a96303c6088e1916560b6c7048843024a2b54a3f8e2683774f8c05c84d30b8a0244a048193033e1d640008d5522f2018a0d6cd55033f204442193a9169e2e12077c96520ce257a05cc0011a9e02e49f18e1c8173000459585851c19026e9369178801f443c9f18001001e50f470e80b90086353c8bc875b0fd21d643ed845d0c7a3494720809b1c6e00cc2178103132645543ab409ba87a003c00093e30086353c70e80b922f21d643e38c17015648049288e0d1caa048404d400f801e03bc14081858c7a43ac2bf91d08213000471e8d490dde04c2077c0b902120a4c9f18043001e0004055863d02e630a403e80ef1c7905ce29086ef0a9218cc5994109a7c6010c00780b900023514031854921d61114281831f1be5003e9f1817300c605cc05c800f0cbe010c03ec0011aaa384c5c0842f1a4a391a007c04302e602e427a8001018a355471e917924021d64214802f1c2601f43c682f1043a092c0ee8005001e15849d0810882e702e40b986330526152437785210c7a2cca0b9c54901721bbc29093e3000201040b98e1708020fcc9f180010086351405c845d012220447fe87e524b6349470c90010c16264a0b9c04118120bac9008e0305e24804692863d0afa0db408a85fb20ce2d420b7c3e1025718cc7d640b9800205bc71d857d0c7a00040b78e3b0826005c20784a5093a30846129215200600ec72993e31cb6152471080431aa64804708821d09ea11e493984710bf63914222948d1bfe0c7c0958e2f0606447c0a182f101722b220b7c0010076394c22d93e31c42010c6a98173030a1b0c0b785491cb5061600081851c22064631e857f03c5061600093e31c42010c6a98051043a18f469290eb1c8a52942178561076905ce0288001102220547fe874720160a245628e11201a3494722416f800200ec72984d3027b124c284412b8d6e0d6c37340118b8a004208ec4d307e617149379486820710bc20440dd88ce3194986403ba472118406e8001023a4f8c01d845d287a040c70f85c50256386421782851be64c0425591ab237a323a095c0011c3e171406e845d07e602442ac8df304c6136424987b510221dec287410381ba00cc290800122f21d6403e8771025612dc2ac93bd0b2216740578c1b1bfa124c074814b0206) (ReplayFast.packedGroup 6 0x21e0f9830e80bf470c02f401b8eb61fa402e8457085e107c6478591095600cc3ac875b0fb61d1c9218079023e006a02fc0010cbe017c9f18e1e80bf197c0008e590002197c8878e570526003c72584111c7218cc02f80431aa201cc728846109c60274721842f039a0f6a039c001221e395c8bc875d10421d6c3f487470ebe21543ac87db006618cc14986ef095234b42c8843f0b8601cc721807f885e0c6c6479143080d01ce000910f1cae11740078e4b08be109459884ab1bfa05e429b405f8002443c72b8633052649cc721827d1ca21bbc4f4842f0077010c6a840258baa09b4109830524960e62011c00f0002008c0128e0f03da382a012d239004700040118e0f1c1a00049f18e030002010c6a1802f221e384422d800f1c16301460191790eb61fa48b3863d1a4a0b647038e091c0a10bc4c981330eae16446f882150b76057c8f94023801e4f8c1398f191e7e3d1488792631e963cc414980d9207607bc79b842f131e3d349f393b28037132410a848907a216ea007c00f2076036401d8043221e024400d8023004a36fc6e883f508ae4f940a68dcf1ba61efc2e28157234a41b4216835122ca056c8744025801e09cc02f8367004a008c00780d90076443c27a805908f2030c6eb86ef0a920f843668bad23462dda02fc025001e03649f287b0804b008c22d800f2076036401d910f012211e40a6862d004a017c3b18dac80bf134c22d80910526171402f8dc50d921bbc2a48d2d01de47da02fc4d3001e02440c9875910a24ccc008817102f203146bf82ef02ce266a012c2530da20d9c26984f502ae17dc0128db921ca1eaa012c4d3234a04741fa8db080474f8c007903b0076443c0488d9b1b3e365c26980731b3a018c71587631022147200dc01b00e6008c00780d9007613d49f184790c5a018c364876321ca030c03f80411e2e055c01282591ec601242fb916500bd008e00780d90076443c9f184791f063df43b180630a92003c27a80d3018619d40ab85351506056c76f401b803601cc01191790ebe203c00780d90076021c06990e508f218b419f8f451e9a1bbc2a493b4810f1d8c0074023801e036401d910f00e6008c3d8407384e6003a011c36709ea3f9423c80c31fd61524167401b801e40ec06c803b221e13d42ee801b0046410c053816702b61ad41b480ad010d008e007903b0076443c0118073010e1d8c7cc80ad230e4594024809a815b3e64a468eec81371d8c7c740878f7e003a039c0230492003c06c803b221e1b44043815704b201cc7838fc108f2136439f4073a21e04cc03940878da2087406c815b02ae0bc44c5898703d22622039c3cf1e19008e007803b221e008c368807304d60d9c00780d9221e13d4099815708f23b4c061815b131501ce1358f468047003c13587631e51006e007803b0122117405791790b8a18c459587590ebe1d8440988450f4e2154a3f801b049226f404d85eb0dfa086436784d3100a186c34f401b81b2029c0a281670045004e0cf87fd01a1003e02193e3002600040078d4503a2000405c8d4907e606b48878d530b8a117404884d308821edc410885501c63552007c013035a02e48878001001e38ec70b85c5015e18c42c893bd021238da007c1ad000202441f9801b001e11742e280af0076387426987b710aa018c3178a50801f004c035845f221e000461080690076003a034c317064601a41c2406b80d6168ca18400f801e443c00081ad0036004c22f8c65010e16747298e21184213d472d86c90c6a152405685a70b5a16bc079853d01f206ac1f486e90372120c0398a1081f3396c27a843d0dd21b8c1b386830d0a124c4278b9a81e726d4374906707d211d2056ce5b18422e943d286e920ce0fa421b86a30b62199456e8ad50d49021e000800f221e06b47298c210026396c22f8c6509ea1b242a48b9f0dd2419c1f48ba10dc62dc4351870f1739006e009845f18ca105c0d6910f000216449de94312646007400f806b0036394c26980870eb2204c72d86c90a9204f2043c45b00023084083869100a2416c9b1900b02e205fc0be8dff0512080c2cc88410f760cac194836121cd006e2c8845f084a12ac9de83f300a20004048845d0b8a006c70e84d3100a11043b08821275a18341e38532803717142c893bd0d2200cc1f98051082e00040489179052618c42b681310eb21d7c3ad84d309aa135c40987db0f4e1d1c609849317a6159c2b187f70f9e20f4441938b271a0c2c10093cf056e01d437a87330bca1c540798510802706b488780010036004c2c880871aa6352c6a2845d0b8a18c4149861310ae1d8443c40878036004c2c881ad221e021c0008e45015e3862043c01b0026164422b89930fce1fac3ed8761015a021c80040ad835a443c00080911c4200ec1738e1c810f0a4c056401b800206b405c910f1c76385c719861b09a600ec71b401380024d040e5801300024d040d6803300361d0c3ec80870ac216ec10a80f9085e01e207cc7d9010e443c0008e451c8e386431781ba8037004c8878ffd03c610bc7fe83f3035a003c88784f5000207947108e5b05321b2431a90011c222e4c14486e9285e4e52009c3f300024d040d6910f0026158407c801b010e1f843ec85471ffa078c0f28e211cb646841529000810f00cc000808681f306b4887800101f1004e31680012682)))) (q (q (q (ReplayFast.packedGroup 6 0x10bc95d86e5091200a202fc059006240ec00d85c500aa00bc0b486270c622cac3608131085e1bbc79d40598036171402a8031005e189c06c904900b218c4595810102610166018802f22a2195401880ab00aa014406c802f2186006400b816920924d4c290801b0bba018c65e86ef0c5e11cc0a6915f0a36126c251909d2552524c2bb80b680ab00bc01880d926a609240b48627228e412402a805900be45446ca405f80be4f8c6c0405f803617142b4847308f2457c316805d891217a4820928a80b3451c88791511b3d0156018802f228e40ec06c93530492430c00b81690c4e412400d910f0bba0a8c2398479029a457c316851b0912128c361909d255201546dc8d8f0ec6165a02ac45b00360244149805507e60764349907280ab006c6dd8d731b621bbc0bc805d016d00ee8bb9041080d00be018876300764f8c0078059061a006c8878f7900c618bc377803120763dac1fa85c500aa00bc028845b0a42177404886750dd2017c0a2815b1db605e426f80e926ae02dc3bb87730ee20a2442a8735103e183c0db8537048e10648ea8b9680bf006c887800f1ef2018c31785dd21b6411c78a8f61085e170202cc055006240ec01d801b221e177400780591fc63f3c3b186e91f421b2c09989af1e0210bc0ad90471f75016601d80310036003c2e2863105262cac09886ef1e86011c9e39165018a4c747814055806240ec021803b27c6006c887800f1b9637346cc8dbd0dde18bc149805d029a02dc0b881791aee056c4cd916480770364018c05527c600c4290910f0002010c9a0803b1c4230846128d5300b238ec250940500be0e3c2b8840e80b300bc000801b221e3914612845b085e461c0ea8e111bfe4ac47c8841509121b0c717840704a61f843ec87e30a8e3ff43a4900b039e4c9c15485ee8077000402a93e300864d04018801b0b8a01646048e191a8a0fd401d8e1700da380c03987991be501ce217802f0036171422d852109d2057c9588f91272e1054244849b09461b0c0208407005212f43f087d914e204bc2a38ffd0fca0bfc9d68993169218241be917680db010c0008d45085e006c01883f50b8a116c2b490290fc21f642a38ffd0fca48b49d689931be618249b38f908077010c0008d4505d630240189375280a15c46f9838f007501660218031003618c414985c500024d0422d900b27621d6c37787e90002391c00d86310b8a00046aa8b2b1c261044084852b191d01569f1803124e601b4316845f18ca148400d910f0002010c11e805507e601646a98e210276017c6ff838f26c6503c3ac82231c210166021803124e601b422f8c65003600042e280591a8a01443cc8df309d2057c24381fb1661016600d85c524e618b422d800101220a4c02c8d550022214442b87b90f521d8426f87bd250a3504a218d4680b3006c2e2927300da18b422f8c650002014405781310f3216443778e01098a4ac417a8b3080ab006c88780011c76385c2e28108807704cc02040318036443c00780011c9a171470d863100863534a2f813080530fcc22d8091237e101c29187f480471044250811b081e133c1a2904e8037008c139801a8047003c9f1910f00463ddc7ef804300623722011c01b20764f8c014802300863672011c0290036443c01181c70076010c06c92390d5e05a49a980591b9e005c14980551af613a437b92b10d1e4e5c954920f01a61c1424d8701097a08dc1788b1d1646149458f4055803603a49dc814905c100ee014910f00363f5c6e0829301aa48dc9d29399028a3f4c9908efa8053443c9f180291ede3f5c018c01b004603643b184790c5a0cfa014c01b24c64f8c0188f65085e00ec7be8029088a006c96d84a301b24d4c357801702d2146c9f1910f1f06018c0d8909d0dde050453a8edf029202fa01dd239003500c600d9263004600a42308031170210bc02a8eea8063008c10e84570062006c931910f1f8a3f94217934d02e205e406c868f1e1100a6240801ba7c6000400d800f1c96306c0148e43007615bc728403b803600040078e4b0052390c939823d1c72396470f8073007500a6000801b1c3e00ec000801b001e392c8878e57004608743838b81023e10bc71c804d09424dd472884cf1cb21aec2db85b30c6650da00dd3e300520b64014801b0086443c011800f000239346a68b810baa09c400780011a4a403c71f857d085e38d2014c01b0086443c01181c7001e00040148e4d0d2a353410e93cf0c66393a014c01b0086443c01181c7000200a4a1e91671a4a017c149867f170201f43e0824b085e389a03ec043004608748b393cf0c66008c0e3800100fa38f202fc0011c5e354c6ff81331ca500a6274815f272e4ac424d8023038e3e4441286d5280a51d400d8043221e0004a1e863d1a4a11c425e8447025e00a46128e2f1aa638ec722907120f20874178842f158e081c11840298002010c69293410036008c14990170ebe1e9c0148d470e163552014c001008634949a0801b202e1d7c3d382930046071c10e8707023e065c38d824905660ac4319807d0da5006e021910f0046071c00780011c4230241758e1b1a8a1174028805f1c3a18f48b38d2505b2385c70c8041022a006c21780b123d2402c17881711be60a245a4808d1f5200a495885290a4e03b408b91d51711017e000800f03da386a011c05f0045) (ReplayFast.packedGroup 6 0x1e4214cc29702ee03441f9845f00a2443c9f190eb035a064c0b685c51dde15bc4218165027648b40fd4297a2ae117c068820f14d6117c02881931a4a05b40cb8127049e05948878471035a4b14a0e84890e210726028817f085e07240e84295820e153c03142938ea240ac2a7811c851f134c359400180021ac2145c0010d790a0e00082dc850300041fd427f80020b8a13dc001267d09e60008c2a84ef000462d426d8002315a135c00118b1099e0008c5c84c7000462242578002313a125c00118a1090e0008e6e848300046b3423d800235a211dc0011d7108de0008e66846b000462941838002060a117c0011d6108a60008ea6844b0004746422380023a2210dc0011ab5084e0008c38841f00046f3420d8002312a105c0011885081e0008c40840b0004759420380023a72100c0011cc107f60008e6283f700046ed41f3800239b20f7c0011cbd07ae0008d5683d3000473241e5800239720f1c0011cd1075e0008de083ab000474b41d1800237920e7c0011ac107360008eac8397000473841c58002358a0e1c0011ab906f60008bbe8377000473a41b9800239ca0dbc0011ab106b60008dec834f000469f4197800237ba0c9c0011bbd05fe0008c0082fb0004735417980023af20bbc0011bc505b60008dea82cb00046f4416380023b020afc0011d1d05060008ec8827b000475d413380023a52098c0011d2504760008eaa8237000475441198002357a08bc0011d0904260008eae820f0004745410580023592080c0011d4903e60008eb681e7000475f40ef80023b0a076c0011d0d038e0008ea081c3000475a40d580023b12068c0011bb902fe0008e7e8173000473e40b780023a02059c0011ced02c60008e78815f00046b540ad80023a8a055c0011cf502760008bbc8137000462640918002319a046c00118c101fe0008c5480fb0004623405f8002312202cc001187d01560008c3080a300045ff40318002318a017c00118bd00ae0008ec68053111c22280e1049202ca00dc04300024f446b1400f845a0b5a000c00f005200ac0008043003648e46e3401b8056003c887801b000200a491c8fdc803700bc000802b0052006c0078b2b0062014479e8f2d193e328c0248209232901460188001005600a4007858524723eda018c001207600c4000802b0052003c91c8fca8063006c2e2802f0c6204c42b686ad00660fcc8bc875b0fd21d1c3ac87db015e1a440288029001e024418d8c8f085e164c23d810f095e10244058567044a4acc3fd4001808600ac007802900023924230801b221e39340178d4d015e2cac2c88e0b277a38fc2c28e35085e16a2015c02f0036443c000802b00b200c402f804300aa01f46a98e45006610bc7b988430fb2101c24480bb0a9647aa02ac05500bd01f60178293003618c42e2805f09c6118485e804300b200c4015800126824ec480b807d0dda1d646078d4b216e14fc42287db006602bc59581191fce1644704819b032a407c2f381f9097e445203ec02b0002010c9a0802f0526006c31885c500be138c230805900624ec42d486ed085e42dc29f8fe7177612cc0cd808880e712fc2de405f808600a4000802b221e394c01780590062353c01991790eb21d6c3ed87470fd2017c03f8e4080bf00a4000802b0036443c729802f1a9e45e43af87a700b200c42b684d1052618c460b8c1508be39543de8165030d0166015802f0052006c8878001210a01347298d4f08222cac7064031800200ac0148e3708c2138c017801b221e38ec31885c5181630342ee8043034e35240578b2b0262164470386ed216e14fc0ca81f91fce066c80f86230d7e12fc2b985bc805748e4014910f006200ac0218dd0805700c40178029003611742e2863124c601640c3816d222e48dc6c58db5049e00aa02cd263006200a402c80431b690166017801b04a600bc00d86310b8a11740188029228e05a4313802b1b1500c601780590526006c0148031030e18c48bc875f0f4e1ef459586271e910166017801b0052443c9318fc120763f548c386271e8d00c601780290036443c88b80311e8e498c7e0918720763f52018d11702da00bc014801b0b8a18c48bc80af16561d642c88ca7194a21143ed92631e5e31ac01985bf0bcd00be017803121e201640148073006200bc9318f630036092403e862701b211e402f8f1680fb00c40b4802e80e73a64018406da56a078202cd239006300bc014800127c638740188e1900ab0274939403180024f8c01780291c3a013470b803d08c2138c17580431a8a10bc7b987430fb20c6c2038209220e047c0bb402f801e00040178e1b001e000401490d11c9100be9f18029001e48e47ba4029805e00c422d801b221e177406c90c326a6412431381690032092402a80510052016479984790c5a4f8c7b38473061a053410e915f0a364a74251909d045d016601880d908f2015402c8031005e189c014801b221e40ec79c862d27c63c6c0b181d51da50166017803101b24d4c12481690036016402fc62d0ad211cc0a6915f0ba2146a02cceeb006100a6017803101b24d4c124816908b6006c2e28059005200ac02ec62d08f100ae00d856907e6024402e92ba8053017c02a8091006200bc0b4801b08b601641f9903b0b8a014406c93530492430c01586270a42443c9f1847900c63c4c316814d0dde)) (q (ReplayFast.packedGroup 6 0x18401d824921e10186931800121b606ea01dc03b0c5a3baa01dd0db00c200cc00080d9207611cc0a680b322be146c21784890d8600ea030c0430002189c0db403fa076038a000ce99007e000400d80ad04460124209821d04be071c06c847905de030c2da81d5050617345674001838e010c2ee860524c6045c08c8263040e087406c86af21e205a491c8473029a06c400c851b020204748af8683213a1bbc24d8763223e1734000833515a100fe74c80610902010c222803f04364b6c24481d8807f117c230803f0b8a01c4076842f01b243c423c82490c5a0e1a038c3f30b8a18c40ec90d31f461224217884326d6042491681e880c33a6400d822321a610bc81d81cc80a3136435940138b8a06e412791652472401c10083ef030d004688781ad00a2074422a802302da1714008820f0026010c0d3805700c216140bb842f006601c414281fa80e3118488781ad00a2074422a8011041e4c042558493237d018602181a700a20744009858502ee10bc0384051802601442c2817680a3018425b805100e3059488781ad004605b4008820f032e1b2437785490db901860288885034e117c011816d0022083c0cb86c9221e06b43178033084e004c030840700761f843f182490a8e1d249f68561187501860088493041d01460cb845f00c210942c88427003e0054887801300a205fc038816504fa01b427684eb1fea16742d785ad03ea199434590fa80e3008c0b68011041e1b2488781ad0c5e171422c86ef0c1e21444008813108a067c5c293ed080a05da030c0610b0a004a030c4b702ca004410784ab00c215240cb4061a21e06b4011816d02ee0594008820f032e116426986c90dde14cc40f8813108a504c5c240238cbe004a008c0130b0a05dc88781ad00221184868943d09c605b403684ab096e074422a84e31fce037c0d3803d0392015c1c191bf0fce1224422854b051602ea008d3e3002616140bb8043034e00cc88781ad02ca11640c9806100220b240cb86ef00e6074402b842f13620dd45c881a303562ab4267852715bd00460cb80130b0a05dc1f9819102da443c0d684591f2207ec04985c509be1edc2a387b910a218c4011805102fe1bbc008860f054a164492294270ac2075c118838e80c3010c01181a703260864009858502ee00cc88781ad02ca11641f981c700c2065c03c86330dde10bc03881d11a4a05b42e280731f2207ec13d809309be1ee43ff88510e76183c2ab87390b0101ce88781ad1a4a05b42e280130b0a05dc22f86ef0c661164011821507e601440bf86c3042201cc95881fb0126137c3dc907310a20a948a64073a0e215cc2ce8073084901e60c98165035a004c0cb86330dde01e41f082a7055a075c4f4846f0a7a09a4588407996ce1df45b440618086064c0d38165221e06b401180130b0a05dc9b781d1032e10bc37789b127ce0e8a011c29900a205fc88781ad004605ac1c780130b0a05dc2b9803300c2074402b842f08aa01e43a287430fb61f94203936d0912164495581c080c3503c0094023a21e06b49f1819303ae008c0e88d2524e605b4316819704a60452011c0130046075c2c281770066015c21791c727c6064c95880d103f6065c0a483e11469008e0eb910f035a4f8c0c980130b0a05dc0198023091201849b7847927ca0744316819702da10bc365825300750186011910f035a075c9f18193002601440bf81a5010a05240fd84e9272e07e40c48060834b075c0098515032205b41298631032e04561f08ff1284d0216042910f035a4f8c0c980130b0a05dc2dc819724e618cc08a40858046443c0d693e30326004c2c28177032e18cc0429273022b29cc21781d0810b18f42378623055e1de2011c013045a075c88781ad27c6064c95881fb0292065c31983e1010a008c0688115203e457c0b286bb08e21bbc53785b9219d04560d281a9099e16e450380fd16d9034695881fb0126443c0d693e30326004c2c2817707e63f9c239814d27ca0594228851702da137c36191ba810b500c55e84cf0a3e145c0d2814c8047443c042802304fa3f9c2dc90b48047443c0d693e30326065c31981650d761bbc5ab863d004605b2042c197035a407c0b286bb1045008e12986cb07c21f34a13401380a205fc068811502ee010c0d393e303260874009820f004612842079167221e15c40b681ad071e093c31881d7050e0bc455b85b51619004e14b81d1022a05dc88781ad08aa4f8c0c983f501a2065c0098165010650f40fd816d0126136412780848027010c0d3811502ee443c0d680d100264f8c0c981970c66087414b81d10a421524377829d02da43ac31e857d15e62e9ca5285f1258d0a7637785490a4217140cf829d281211bc29e896280274f8c0c9811502ee0a5c0e883f501a211cc23c8fe7029a11442318165035a18f40b681970b8a004c0cf83cf245a05c40eb858b03f50a7631786ef09a61b240cf8e2b12ee419c4bd4115a7c6045418e80d10326010c0d3829703a2461c0b6411583260a5c0e880d1035a04540b690d3085e0a6602181a6822b0a5c0e8819301a2010c0d38057085e36a43a287db235618f410780d10326010c0d3821d052e074402b81ad05b236a40eb81150e861f9417893af158e2d2c304833516350a5e6928299041e0a5c0bb80d102da065c9f185690326093c8d088470fba) (ReplayFast.packedGroup 6 0x18b411784d907ea015c22a87b50b86161407892970171022e0aa804c8077024c02693d10076020c0f984d9029e4f8c9e8815f208a1d4481587530a8e0954026827d0c5a022c36481408077024c041803a816b031493b813e807700b4026808f27c64f4432a827d024e18b401d81ef01da13645779478807717140168255208a42bc3a987510d92151c81590070ac2103c244824301c200ec9514093a7ae4f8c02693d104360274120823d0106049c0f584d904aa023c23481ce8113010c1204087885e32b48a993ae80db04340c14063807200b403c405f84aa1624857404d80be02d4049846109c608cc03684ab03c2170c10490bd220e07b49e880870caa010c1c79071009a12dc0448517028a1b0c0318241045208bc02b842f0e064d0a031c0c1023a4f8c05d863100c5030631780bb034204c205dc03927c60ebc85340b5a7a202a2049c46109c607842e18233220e07b49e8814101aa024c054d2390021024e9e8802f08c2138c85e93e302be18d40f3838f0405017e9e88179287a08ec04990d100be006a049d3d1046e0884988813d03aa001c0d0801080bf4f44111943d04761184054910f00be13ac259806c80bf04f4003801104aa41143a98547200e15842e2802d02f218d485782830126082404d805f08c202ec2269105016a02b47d180b104d243bc17b82f906ae49dc067822703e102d604d805f016902ee09e80070022095482287530a8e401c2b087a70b8a00b40bc8635215e0a0c361874b0136017c0f084d11c564e540e680b127f215a405e84710cca02b41ee8721258a400c33e824724ee10f2054d3d1015202eca1e823a8177443c9e880a902f20824144813d17de006c2e2862f000e004405d90d1044502ee0168179208a09543a990af0f4e1b0c14182b505660f74390821d090a09a405840a9841211849e884e303da08cc0f0806d047243444ce8bef017611fc2a580a88177022485b819b1fcd02a6331866e814302bc08286ef0479021613980d302ae08ea034d3d101dd011e3218062806f00dc003823c806f09cc1204023a7a2008ca1e81048047008c9e88037280a071201bd3d121d611140348023240218fc0db80470a0a0c7c0e14023a7a2008c8b381c4804701a401181c3058206dc28280ae8047008c9e8863f0435008e089802308ca515a011c03703d6137c1519295004606f490081b7049a33141a885d504e20914090818e806f028401b808500d102862e78463242100de23186390b9e4cac01b8085013a07143708c3c806f020404280af04c206dc01b86390a9209c44164085819a404a03cd3d1023101a613981a6806315249ff9250803f2634008401d8062007400f910f02c5007e00990eb0062013c021801d020a41143a9854704aa5074077401d802601ac03487f9096e007400a801f025e03740ca909f0a8602a4179404f811e03cc3fc8559096e049c027817d025e08a40aa92e91eba124c07480dd07e61d2c3a78561032a1d9409c81d3017100c600990eb0a9200ac2a484170086023c12a8091006202bc82287530e96151c8878141262e46dc80386c50d9e0fcc1fc800d07ee1584419811d225a1fbc05b843123f901ce9f180630d92010c10d802d042619542ee84f5221e057c2e2862f09e204440e5858501ea045c0f784d9029e1d54a3c407182aa022a009c01300a201849f1804788ca134c22f844704e6004403180e1008602bc31e838b016e47b4023811c80c3117c231846500264f8c031814101c200ac0218007015e00ec008405d8086086c12a916a80b7010c0e7405188ca118400980ee8077095431885c5011e00b401d404780b6494201dc0a12089004e230854908c600ec223844508ca117c0b181090086041401f8011005a004c26c84f709f6078c02380f327c6041c04b863d0ea61d3c3e587dd22fe04042c2857d28d24ff4055900f002e0b340a1839d030d011e27a862f19de18940c380e7020d00ee2a4846108c611940b1803b002200fe139800701e500ee230854908ca010c082846302c613d40168013087e136427c84fb03c600ec079862f19de429c0c38255026e041a01dc16326a24f8c083863327ca18f40cd81a3151a1c54536401388ca010c082845f0212118c0b1803b01e6004c232845f021201fc23181630c6618f41c580ab1a0608748f68753206e04043d382890182102c05e403b811e1b247158843262e004e9f18106800f001c009804922c9004e00380d902b6029c132800722ca011c06c81290002004c08b81bb02021d8c09883cf0239004e8b2804701b204a4000801302c200042499165008e076413f40138926055c12c81cb051e02aa003c0010b8a001c009809309b200ec06c803f0da205449f1811707e6124ca0b845108e500fe3b182d280770004003801301b200ec58980d922f6010201dc0010da2171406c9039049200ec02e85ea807700040a886d100921364424902b0a1e1224899401383de036c9bd80d703ca080412c917b03f9001e00091c30ec600ec3188051000e51fc423878f0eca010c01f81fd03d6012410e834c800f093c3188043038604c410e8049082615840038012807f00040a584d90126093c31886d128fe210c71585f7007d01460f281bb0372054426c818c80771d8c8e18001092607640f281b902a20142000c0010076470c058403b82d2))) (q (q (ReplayFast.packedGroup 6 0x2e401f801104d600cc939801d01e633e4962403f9a061d3c3a3874b0ffa0874117805708aa077c08f803301e600ac26985490dde4c4c8f08532801f00fc01b8011002e00bc2c28229001e034c339803b006e0124008400f8b0a08a4049858504520fcc0df826b011e117c9748f5d0e961584007806b08ee0d5c88c823f0b8611341eb925b22c203ca01fc269002e00dc008802d049202643a8902b007d012661a802a807f034c015837b007700cc0794037806e00ec02493c8807709cc01780070452005c01b800704e613d401980d9207600fc053822f085e09bc04283d5005500de017800704e6005c0b380d302b605f401b8229036610bc81d822e806f09cc017800701b2005c0b380d30092404411290e501720d2c178821d207a11e423985b500c22b22017c031027a00bc0088017007600dc08d827301aa00cc0b3903b02c6080c102842f0b5500de0248585017e00cc9f182ef02c6057c01b8202807700c4017801100764f34101403b827a09cc06a803b02be036c9bd9047017e096408d403b827a00cc86d8163017e00de1e781408063005c01780110062189c05f403180621d8c101403184e60354931811b0ad23a640af824f043a0bc426e842f20760812017c02327c6057a011c017004600c406a90450ea61d3c2a387cb0fba050406a863505460254017820302a6013431b83470b860a24859402f8236022c09e81410c6a0954046802f00660e3c065865b017e1be420a816b04aa00cc0b181f30102137c3b78cc502e20d4407280372556446201bc4c1097e06bc22183a7089100c60a08017006204f401b82d9040500de0198163005a09441f08153079a1d4c3d387930f9600dc1a883890d863e448b781f2806f0c1405f821d05e20dca018c0230236050401983eb02c5008e0a08017004618f40a080230c5a00cc0b1808d005e035482282550b0a1d4c3a880bf0a8e40ac096803104060e4c09e40238066058c23884450046035482282550c6a1d4c3a885472056161405f812d040600c4379813c8063134c3648070804700cc0b19167027a134c0184017a7a200dc008802304824f8c10d825500660414057801705fa071200bd3d1009e070c01d802327c6086c01b8011002e01e4057805d05f607ac92486c308c608cc26885d7048218d412a80a3198a1d4c1a88547223217bc2b481b680bb005c03c83f327a2013c0e1802304824f8c10d80af0c6a00dc0088255011e00cc082803b047a171422c816b2575005e01193d10482443c11e85c5009e070c9f1821b015e18d401b801104aa00ec899840f03b6005c2b081c5033a0e02027d3d100460904057804f0b8a443c11e404f80464f4412093e3043618d401b81e70021013631a81e68077013c01d805d04aa019c031804d00da0fd4887803327a2041411e85c50c620a6c1db81ea80bb008c02e406d80da4f440e7406d809a117c027803b221e00cc01193d108e20904082823d0c5a171412a806d00f2018c1f98147215e1d2c361922d1f2207aa036c04f0076008c02693d104820954887823d0b8a117c238862d013a40143a985470bd215840ff406789420132027c037009d013601b804d009f4f44008404d8036013c9e8804c809f008c027805da7a20902027c04f0036023c01d848900664f8c9e88655020a0174269874b0ea238ac81581cf003a142a027d10f27a208f2026c03702aa004201dd3e327a2086a011d3e3006e008c31e8a9f0021008ea1e863d0076008c54f8079020a02bc18e8039047a0284319804d038a1524269817302b22e9c14481c317821bfa026c63d153e02bc18e823d0c6611c4a1e80a127ca008c03c82d90052070c83383e116fe06a410b403b8b36086a01bc037018e00ea01bd10f006d00ee9849013006d00cea1e93d100664f8c01d80ed207600441128073009900ee01993e327a2010c10d804f03de00ec08b804d085e019c0088763058d019e01993e327a2010c10d803b022e10bc026804f25c607ba027c04d27c64f4401982250076045c0368011092600f4027916b0e9e1f740218559043645fc076404fa7a201b400893e326220eba019d3d1006601b40088ad90076013429080670452013c0448093a3ea08ba036c0d90251019e0268033012a0954033916b0ea6151c0364067809a4f44033808b0f3a095402693d10926032431280af085e1564070408b8282124c31240678072095402686050b8a18c467784ef08c2062c2a2804d03b602d2019d3d100ce05f4019804303d500ce9e8803b03fa00cc02682790a42024c0088255208a1d4c3a785470e8e1f7405481f314d2090c0f486c92342462c8bf831b0116158c2e4810f09c102a69e8804d0126004482282550ea6151ca0e824281274f4477580070c7607ca045d0450e9e1f743a3874b0fca00b402b842f020644ec20e84210ac2085495e85910c5a16ea041c0430231019e9e880a927a2019c290804d007608a4044826b23ea013c1174067809a13649e88521010603a491c8011208a0954662876f0ea61d3c1e185470eca019c036d3d10022095401d804d023a5074887811a80cf124c66c80670c4a01b43c0854c8107013401d804300f2124c021804d27a248e40088625015d00ee9e880a9287a443c026808f27c64f44049802d007609ac11280d50116025c3a5874f010609f40938ffb02fa) (ReplayFast.packedGroup 6 0x4c88780430072023c0198017006241142e286310ea61d2c85785470d863bbc00c8049004a04242178e2b09a20022012c07f049603bc0d0818702d60e3c28d844d0595006601c86310b8a42bc3618f91208a1d2c04783f308b248b43da84d10a3605ac10081a10485004e0068033221e03540798089005643043a787dd0e8e1d4c3d3801301721d2c13b826704d60fcc319801d003208bca07813b071e05f4069916f05360e9431b4019811e0fcc0cc87e508b200e402b842f25ca4db48bf8783095a164c24b8864802709dc136808f07e643048f687530e9608bc3d3819908be11c4316802b027602f400e817d07c60f7c1f0908122de0d4c0ba8fae801f002c0198011001e03cc135826721e21abc06c914702d2189c00c8017017208740c080d5207608bc217802b08e60534377915f0a3606c424d84a3213a2b9c19a911e801f001c8a38181005d0036124800d21e20042006c00d07e600cc12a8673049a03cc13380b9082a05f404084df001e0354970874b1ff648b485185c30e3d003e1338415010205f401c85d722320d4484190a2801b09241f980330426089408390f1007a00441d7825b0396105404081ef2382137c7fd90a306a244642e185d7245a057a005c273002252a400b800b001e092400682810082004c640846308be1d3c01280ed0fba158421782de802709cc00886870501003e13980110bba003c69280ec801f10bc02b8039011e0fcc43e8cad28b24cb43a5812301f603dc24b833d0aa61cc2005d4a9002e09cc0088039011e17741f9800b00ae10bc8f6800f218232b4a2c932d165a1d2c10c80f7092e15ac398400f84e60044124800d030a0a02006d0870dc251dc36c81f710b9002ea5480331a4a09cc00881090c7a43ac9f2910f00520b64018906701c204cc31986ef02a60f8454681a9025500262e2805e8007002c0068003006603ba001c009001a000c00b8037002200b4017862f19de00cc0c380ab020e08ac32182750269002e0178003006e0044278800d0012011c13e80ee8013003401780030b8a00dc0088017005a411412a8631193242bc3a9874f0d921e9c3c98747003a002464980bd043a0acc1488091001e077400590450ea61e9c31880bd043a1d3c3a3802d00ea0cdc85c825505660a442e285470bd215943c98eef215e1b2436286cf0e96326404783e500261f4c26a87f11c5610c2007c02d065a0f943e987d1001e1e2402991908013000c0178631006e004412a85c5002e41143a985470bd21d2c7fd88550f4e00b485786c919320a8c006800f0012154405b81bf007e09a401d8289047e0d4402a84d9029e428a01dc6310b8a4bc415a803b0c221f44966400f806608d2004c02f006e003400880170006095431890450ea61d2c00787a7005a023c02883f700120ae415a821f052203ac026873100a6013a026c017006e0044001802f0c62095482287530f4e00740268784807720e443f803a801300dc008808f0006005c822874b005e014426a8e2b04aa18c43a987a70b8a151c2f4885500120ef41e082b30c224e3441f804d9056013200ec28d04320aca004c051005e000c0068037002218c42e280090faa20ac0248c99003a00fa02ac03300fe092c07a81e28013003401780030b8a18c401b8011002e3264822874b011e135471582550e9e1d1c01690af0d92422c1f28307066e087c03a807b0012013441487f1100e12c423e848b086101460178037001a004400b800304aa1714318800f005a42bc36286cf0e82013e413804d806e0044001802f0c62171464c800d007e0074024c033015500fe0198186807718c42e286a9056a0acc22a9298803b000c0178631006e004412a85c5002e41143a8902b005a42bc36482a3001a09a456a899d0066153403f812501ea040490481e2801f00cc12b400d805e000c2e280370022005c016808f09a61164007904504aa18c485787530e96422c36786c50a8e2154715925b100a17a496a83f9001a0fdc2b0801d106201648968054803b41143a9879304aa324c00e91fc802700b464980bd043a1d0403a82b30fa20cdc14883e4801f00bc01b80030022003c9f18012803b1d0400e402782660684070401d8fda10c2009c521022e0554009875120560a52009c21305d609748b5804104b6009c0e5400f811e0fcc8db87d9235648743344003801e43ac007863f002e00bc01b8011001e0074269803b007e18f400191d10afe004c2498117049a06ea009c63d088e000c2ff86c3002618aa001c4d3007e117c009863d0492430400183ff2949000e3a787dd0ea61e4c3d3874b0492134c2b0857f205e09240168049020602cc00180ec8093092404780e30376045ca04821d0c0e00141388379026100fe009863d0c7e00fc12490c10ea240ac0aa850a807f111c01691d10bfe15842bf86c30a12205440d87dd211610340dd91f9022d00ee009863d0022005c2be9251091243aca5291d10d86092408585088027004c875401d801e00dc008802f002e007401d863d007e18fc08390eb088e0124080920124a251a405584890d86340c0aa945c809318fc083803f0c7a10bc5c5863300d100fe02890ea807750f4007401da87a3494084400f801e4f8c112400f806e00440178017001e02e40248229007600fc12684d3161609ac00e4049802e00bc01b8011001e)) (q (ReplayFast.packedGroup 5 0x10bc9f18223208a09543a58cad165a1f9410a85610fad00060018005000e002c056801b027a000400893e304460024058800d039a10bc02b800f0476411412a874b265a51643f28489023e477c1c1400f8c7a15fc0c2824910fa50b4043400d882e088c05680010022023c00d813d08b20fcc03e820d1a4a08ec82285c50c6209543a9874b0f6a151c3d388550332136c803801d0ace158c419883b2716183c37781788013088c00891ed1a0607343a9845f0a8e3bbc875823a800f001400580f88007001400180f9221e002a001c0070012443c001806f00ca016a004c007000a073422f92732076010c5358011002e088c8878023001218f411d4009806a18b422f85c504aa401485787530d86151c3d390070ac2103c89684130162005410e80bd085650c429e83dd02f216bc04f4007a21e001c32a800900220014000800b8086000a000c273027a000411d4009893a12940028043002e000c017809b0b0a02c49f18223043a002411d857d0c7a0db4a34900f2006419c0bc86ef0c662c0c13883350dce1adc07f4009843a093404d808f08a60fd42e292c30c6204b414d874b206e075411b87b5051205741ad84d1220a17e2003c005008a443c001813d081e097c89985610022012c05892510476171412d92c30ea6151c2f4862f02f100168878007000a002401780650409002600280070caa498c25080110042103c00492510ae208bc1c780268013455c003400580124f8c00380330942103c2b0908524c600440478017005a501404080050b8a025c3a9874b0a8e38ac26890dd0a2e05ac36183af0bd900169318011280a020484284a1081e005c208800b000a4944112400ba4a202e2002c56100ae00b422a824d043a18643a9874b0e9e1e9c3c987e50e8e001403a82f1023e03f426484cf0956108c00582b30c1a1aec2db8aec801718b4319847122be05ac0624009808600ba003d3e30066002408b80070022002c114800d2952005c16c813104a21e6c887811b2952005c16c813127ca43ac31e81170ea61e9c00791b30b1e0472007c74f0eca1d4c3c9811b0202045c0dd821d00ee12248af86bb023a06a40b7400d8102054c36c8130801700240198101000e00448878117001601bc041400b823618c42e28255006a01641058017208a42bc3a986c30a8e3e4480381fd0ce242048b7829b02f61aac1fc83f70c961f0c08e81a106a5001e1398229000e060408d400980160024112800d0022001c0c0815e801b0024006910f02bd00360058009044a00f40198107001a0fcc2e2829b03de4ac47c884890d86010c00b90af265a18b4217927301d90026005800d001e) (q (ReplayFast.packedGroup 2 0x4401a8293012d00360aa80d9002100268098000800f0024002800d09a6002c00880070002124c8fa81b5063a08bc36480e0801b002c0088007000a042402191f5002d002e0c08000800f029400040058002029400281cd000602b400080070013010c00b4007800e0c7411d40078c7603e42298463003e) (ReplayFast.packedGroup 1 0x27a200cc001800108c6001c00290eb045100160018005000e002400681010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31817 : (runProg 6 (evenMask 217) (s31817,get4 s31817 0) p31817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h74 h80 h85 h102 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u104 (R u80 Z2479 80) 104) 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s31817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3706,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z951 27),Z4997,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6032,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2804 u102 102),(R Z6931 u128 128),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z179,Z3881,Z179,Z179⟩,⟨Z1139,(R Z5175 u112 112),Z1139,Z1139⟩,⟨(R u121 Z2096 121),Z6269,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2977 121),(R Z7094 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z480 10),(R Z4396 u112 112),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R Z1357 u74 74),Z5409,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2341,Z6547,Z2341,Z2341⟩,⟨Z3263,Z7386,Z3263,Z3263⟩⟩,⟨⟨(R Z747 u16 16),Z4728,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1520,Z5750,Z1520,Z1520⟩,⟨(R u116 Z2581 116),Z6794,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3467,(R Z7681 u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1011 u52 52),Z5065,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1789,Z6094,Z1789,Z1789⟩,⟨Z2841,Z6980,Z2841,Z2841⟩⟩,⟨⟨Z287,(R Z4036 u8 8),Z287,Z287⟩,⟨Z1199,Z5235,Z1199,Z1199⟩,⟨(R u108 Z2154 108),Z6379,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7128,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u10 Z567 10),(R Z4516 u100 100),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1387 91),Z5516,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2382,Z6662,Z2382,Z2382⟩,⟨Z3280,Z7513,Z3280,Z3280⟩⟩,⟨⟨(R u80 Z809 80),(R Z4847 u8 8),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1537,(R Z5846 u112 112),Z1537,Z1537⟩,⟨(R u116 Z2626 116),(R Z6828 u128 128),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3539,Z7721,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5086,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6130,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u104 Z2901 104),Z7004,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z350 u69 69),Z4148,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1233,Z5339,Z1233,Z1233⟩,⟨(R u108 Z2253 108),Z6459,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3155,Z7165,Z3155,Z3155⟩⟩,⟨⟨(R Z669 u69 69),(R Z4580 u100 100),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1421 91),Z5595,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2430 u112 112),Z6715,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3341,Z7555,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z866 65),Z4908,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1560 27),Z5965,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6853,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3595,Z7761,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3839,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1122 85),Z5133,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6164,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2942 121),Z7057,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u104 Z398 104),(R Z4288 u112 112),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5371,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2299,Z6497,Z2299,Z2299⟩,⟨Z3204,Z7341,Z3204,Z3204⟩⟩,⟨⟨Z705,(R Z4668 u112 112),Z705,Z705⟩,⟨(R u85 Z1487 85),(R Z5691 u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2541,Z6739,Z2541,Z2541⟩,⟨Z3390,Z7646,Z3390,Z3390⟩⟩,⟨⟨Z906,Z4949,Z906,Z906⟩,⟨Z1621,Z6007,Z1621,Z1621⟩,⟨Z2764,Z6890,Z2764,Z2764⟩,⟨Z3639,(R Z7841 u128 128),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3721,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z973 91),Z5009,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1735 u38 38),Z6056,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2813,Z6950,Z2813,Z2813⟩⟩,⟨⟨(R Z191 u100 100),Z3891,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1148,Z5184,Z1148,Z1148⟩,⟨Z2117,Z6285,Z2117,Z2117⟩,⟨(R u121 Z2981 121),Z7112,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z484 10),(R Z4444 u112 112),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1368 27),Z5417,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2350 u38 38),Z6562,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3268,Z7395,Z3268,Z3268⟩⟩,⟨⟨(R u80 Z753 80),(R Z4755 u8 8),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1524,(R Z5767 u100 100),Z1524,Z1524⟩,⟨Z2585,Z6800,Z2585,Z2585⟩,⟨Z3485,Z7691,Z3485,Z3485⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3760,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u116 Z1025 116),Z5070,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1814 u100 100),(R Z6100 u128 128),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2856,Z6986,Z2856,Z2856⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4052,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1208,Z5244,Z1208,Z1208⟩,⟨(R Z2168 u74 74),Z6390,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z3106 57),Z7135,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4532,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1393 91),(R Z5532 u100 100),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2392,Z6667,Z2392,Z2392⟩,⟨Z3284,Z7520,Z3284,Z3284⟩⟩,⟨⟨(R u80 Z817 80),(R Z4857 u8 8),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1543,(R Z5850 u112 112),Z1543,Z1543⟩,⟨(R u116 Z2675 116),Z6834,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3551,(R Z7726 u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3814,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z5101,Z1095,Z1095⟩,⟨(R u101 Z1898 101),Z6146,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2926 57),Z7022,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u80 Z384 80),Z4176,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1240,(R Z5345 u112 112),Z1240,Z1240⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z6473,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,⟨Z3172,(R Z7172 u128 128),Z3172,Z3172⟩⟩,⟨⟨(R u10 Z677 10),Z4608,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1425 91),(R (R Z5610 u100 100) u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,Z6721,Z2438,Z2438⟩,⟨Z3359,(R Z7560 u128 128),Z3359,Z3359⟩⟩,⟨⟨Z884,Z4918,Z884,Z884⟩,⟨(R u27 Z1572 27),Z5974,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2708 37),Z6871,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3602,(R Z7768 u128 128),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1126 85),Z5139,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1996 101),Z6237,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2947 57),Z7063,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4312,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5383 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),Z6515,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3208 u128 128),Z7348,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z712 80),Z4680,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1501,(R Z5716 u100 100),Z1501,Z1501⟩,⟨Z2560,Z6746,Z2560,Z2560⟩,⟨Z3432,(R Z7651 u128 128),Z3432,Z3432⟩⟩,⟨⟨Z920,Z4978,Z920,Z920⟩,⟨(R u80 Z1635 80),Z6018,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2776 u38 38),Z6896,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3645,(R Z7848 u128 128),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3742,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z982 91),(R Z5040 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6068,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2828,Z6957,Z2828,Z2828⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3992 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1157,Z5191,Z1157,Z1157⟩,⟨Z2134,Z6354,Z2134,Z2134⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7117 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4464,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),(R Z5472 u100 100),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2355 u38 38),Z6577,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3272,Z7502,Z3272,Z3272⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4819 u8 8) u112 112),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1528,(R (R Z5773 u100 100) u112 112),Z1528,Z1528⟩,⟨Z2594,(R Z6805 u128 128),Z2594,Z2594⟩,⟨Z3493,(R Z7696 u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1034 116),Z5076,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6113,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨Z2863,(R Z6991 u128 128),Z2863,Z2863⟩⟩,⟨⟨(R Z322 u8 8),Z4080,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1222 u8 8),Z5298,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2195 u44 44),(R Z6398 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z3132 121),Z7142,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z618,Z4544,Z618,Z618⟩,⟨(R u27 Z1397 27),(R Z5550 u100 100),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2401,Z6701,Z2401,Z2401⟩,⟨Z3317,Z7528,Z3317,Z3317⟩⟩,⟨⟨(R (R u80 Z827 80) u112 112),(R (R Z4867 u8 8) u100 100),(R (R u80 Z827 80) u112 112),(R (R u80 Z827 80) u112 112)⟩,⟨Z1547,Z5870,Z1547,Z1547⟩,⟨(R u116 Z2682 116),Z6839,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3572,Z7735,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3820,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1109,Z5116,Z1109,Z1109⟩,⟨Z1958,Z6150,Z1958,Z1958⟩,⟨(R u121 Z2932 121),Z7028,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z390 80),Z4212,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1247,Z5351,Z1247,Z1247⟩,⟨Z2276,Z6485,Z2276,Z2276⟩,⟨Z3178,Z7317,Z3178,Z3178⟩⟩,⟨⟨Z681,(R Z4624 u112 112),Z681,Z681⟩,⟨Z1447,(R Z5637 u112 112),Z1447,Z1447⟩,⟨(R u57 Z2490 57),Z6728,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3376,Z7633,Z3376,Z3376⟩⟩,⟨⟨Z890,(R Z4930 u112 112),Z890,Z890⟩,⟨(R u91 Z1586 91),Z5984,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2732 101),Z6876,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3614,(R Z7786 u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z151,Z3862,Z151,Z151⟩,⟨(R u85 Z1130 85),(R (R Z5150 u100 100) u112 112),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112),Z6248,(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u112 112)⟩,⟨(R u57 Z2951 57),Z7083,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4344 u112 112),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u10 Z1324 10),(R Z5398 u112 112),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2320 101),Z6526,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3221,Z7356,Z3221,Z3221⟩⟩,⟨⟨Z724,Z4696,Z724,Z724⟩,⟨Z1506,(R Z5733 u112 112),Z1506,Z1506⟩,⟨(R u116 Z2570 116),Z6768,(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3443,Z7658,Z3443,Z3443⟩⟩,⟨⟨Z931,Z4985,Z931,Z931⟩,⟨(R Z1654 u128 128),Z6022,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2781,Z6918,Z2781,Z2781⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3747,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,Z5057,Z995,Z995⟩,⟨Z1773,Z6089,Z1773,Z1773⟩,⟨Z2834,Z6973,Z2834,Z2834⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4016 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1170 u21 21),Z5203,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2138 u44 44),Z6365,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7123,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4488 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),(R Z5493 u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2377 u102 102) u112 112),Z6594,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3276,Z7509,Z3276,Z3276⟩⟩,⟨⟨(R u80 Z804 80),(R Z4832 u8 8),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1533,(R Z5799 u112 112),Z1533,Z1533⟩,⟨(R Z2619 u52 52),Z6823,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3509,Z7703,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1072 85),(R Z5081 u112 112),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1880 37),Z6124,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u104 Z2888 104),Z6998,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z334,Z4112,Z334,Z334⟩,⟨(R Z1227 u8 8),Z5327,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2203 108),Z6452,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3142 121),Z7160,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z643,(R (R Z4564 u100 100) u112 112),Z643,Z643⟩,⟨(R u27 Z1401 27),(R Z5588 u100 100),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2420,(R Z6708 u128 128),Z2420,Z2420⟩,⟨Z3323,Z7537,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z833 1),(R Z4889 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1551,Z5946,Z1551,Z1551⟩,⟨(R u116 Z2691 116),Z6846,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3578,Z7756,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1113,(R Z5128 u100 100),Z1113,Z1113⟩,⟨(R u37 Z1972 37),Z6158,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2936 121),(R Z7035 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z4252,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1253,(R Z5363 u100 100),Z1253,Z1253⟩,⟨(R u37 Z2285 37),(R Z6491 u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3194,Z7334,Z3194,Z3194⟩⟩,⟨⟨Z691,(R Z4656 u112 112),Z691,Z691⟩,⟨Z1476,Z5650,Z1476,Z1476⟩,⟨(R u121 Z2516 121),Z6734,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3384,Z7640,Z3384,Z3384⟩⟩,⟨⟨Z898,Z4939,Z898,Z898⟩,⟨(R u91 Z1597 91),Z5990,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6883 u128 128),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3632,(R Z7795 u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3868,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1135,Z5168,Z1135,Z1135⟩,⟨(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112),Z6253,(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u112 112)⟩,⟨(R u121 Z2973 121),Z7089,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4364,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1351,(R Z5402 u112 112),Z1351,Z1351⟩,⟨Z2332,(R Z6531 u128 128),Z2332,Z2332⟩,⟨(R Z3258 u128 128),Z7364,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z739,Z4716,Z739,Z739⟩,⟨Z1513,(R Z5737 u112 112),Z1513,Z1513⟩,⟨Z2577,Z6774,Z2577,Z2577⟩,⟨Z3449,Z7676,Z3449,Z3449⟩⟩,⟨⟨Z935,Z4993,Z935,Z935⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6026 u128 128),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2794,Z6923,Z2794,Z2794⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z4999,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨(R Z2805 u102 102),Z6947,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z184,Z3883,Z184,Z184⟩,⟨Z1140,(R Z5176 u112 112),Z1140,Z1140⟩,⟨(R u121 Z2100 121),Z6270,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2978 121),Z7107,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z481 10),Z4424,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R Z1358 u74 74),Z5414,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2342,Z6558,Z2342,Z2342⟩,⟨Z3265,(R Z7387 u128 128),Z3265,Z3265⟩⟩,⟨⟨(R Z749 u16 16),Z4732,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1521,Z5751,Z1521,Z1521⟩,⟨(R u116 Z2582 116),Z6795,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3477,Z7685,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1013 u52 52),(R Z5066 u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1791,Z6095,Z1791,Z1791⟩,⟨Z2850,(R Z6981 u128 128),Z2850,Z2850⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4040 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1201,(R Z5240 u112 112),Z1201,Z1201⟩,⟨(R u108 Z2155 108),Z6380,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7131,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u10 Z579 10),Z4520,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1388 91),Z5520,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2383,Z6664,Z2383,Z2383⟩,⟨Z3281,Z7516,Z3281,Z3281⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z4849 u8 8) u100 100),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1539,(R Z5847 u112 112),Z1539,Z1539⟩,⟨(R u116 Z2630 116),Z6829,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3545,(R Z7722 u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5089,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1894 101),Z6131,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u116 (R u104 Z2904 104) 116),Z7006,(R u116 (R u104 Z2904 104) 116),(R u116 (R u104 Z2904 104) 116)⟩⟩,⟨⟨(R Z352 u69 69),(R Z4152 u100 100),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1234,Z5340,Z1234,Z1234⟩,⟨(R u108 Z2259 108),Z6460,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3158,(R Z7166 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z670 u69 69),(R Z4584 u100 100),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1422 91),Z5596,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2431 u112 112),Z6717,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3351,(R Z7556 u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4909,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1565 27),Z5966,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2700,Z6854,Z2700,Z2700⟩,⟨Z3596,(R Z7762 u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3840,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1123 85),Z5135,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6165 u128 128),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2943 121),Z7058,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z4292,(R u104 (R u80 Z399 80) 104),(R u104 (R u80 Z399 80) 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5372,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2304 101),Z6500,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3205 u128 128),(R Z7342 u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z706,(R Z4669 u112 112),Z706,Z706⟩,⟨(R u85 Z1493 85),Z5695,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2547,Z6742,Z2547,Z2547⟩,⟨Z3413,Z7647,Z3413,Z3413⟩⟩,⟨⟨Z908,Z4967,Z908,Z908⟩,⟨Z1624,Z6009,Z1624,Z1624⟩,⟨Z2766,Z6891,Z2766,Z2766⟩,⟨Z3641,(R Z7842 u128 128),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z977 91),(R Z5020 u100 100),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1736,Z6062,Z1736,Z1736⟩,⟨Z2819,Z6953,Z2819,Z2819⟩⟩,⟨⟨(R Z192 u100 100),(R Z3976 u8 8),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1154,Z5185,Z1154,Z1154⟩,⟨Z2122,Z6286,Z2122,Z2122⟩,⟨(R u121 Z2982 121),Z7113,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z485 10),Z4448,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u27 Z1371 27),Z5432,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2351 u38 38),Z6564,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3269,(R Z7396 u128 128),Z3269,Z3269⟩⟩,⟨⟨(R u80 Z754 80),(R Z4766 u8 8),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1525,(R (R Z5770 u100 100) u112 112),Z1525,Z1525⟩,⟨Z2586,Z6801,Z2586,Z2586⟩,⟨Z3488,Z7692,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨(R u116 Z1028 116),Z5071,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1815 u100 100),Z6105,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2858,Z6987,Z2858,Z2858⟩⟩,⟨⟨Z300,Z4064,Z300,Z300⟩,⟨Z1210,Z5245,Z1210,Z1210⟩,⟨Z2170,Z6392,Z2170,Z2170⟩,⟨(R u57 Z3112 57),(R Z7136 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4536,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1394,Z5540,Z1394,Z1394⟩,⟨Z2394,Z6668,Z2394,Z2394⟩,⟨Z3285,(R Z7521 u128 128),Z3285,Z3285⟩⟩,⟨⟨(R u80 Z820 80),(R Z4858 u8 8),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1544,(R Z5851 u112 112),Z1544,Z1544⟩,⟨(R u116 Z2677 116),Z6836,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3564,Z7730,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,Z5103,Z1106,Z1106⟩,⟨(R u101 Z1899 101),Z6147,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2929 57),Z7024,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u104 Z386 104),Z4180,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1241,Z5347,Z1241,Z1241⟩,⟨(R (R u108 Z2272 108) u112 112),Z6474,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3173,Z7308,Z3173,Z3173⟩⟩,⟨⟨(R u10 Z678 10),Z4612,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1426 91),(R Z5613 u100 100),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6722,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3372,Z7564,Z3372,Z3372⟩⟩,⟨⟨Z885,Z4919,Z885,Z885⟩,⟨(R u91 Z1580 91),Z5975,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2712 37),Z6872,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3603,Z7782,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1127 85),Z5142,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1998 101),Z6245,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2948 57),Z7065,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4320,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5388,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),Z6522,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3210 u128 128),Z7350,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u80 Z713 80),Z4684,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1502,Z5719,Z1502,Z1502⟩,⟨(R Z2563 u52 52),(R Z6747 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3437,Z7654,Z3437,Z3437⟩⟩,⟨⟨Z921,Z4979,Z921,Z921⟩,⟨(R u80 Z1640 80),Z6019,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2777 u38 38),Z6898,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3651,(R Z7852 u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3743,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,Z5042,Z985,Z985⟩,⟨(R (R Z1761 u100 100) u102 102),Z6081,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2829,(R Z6958 u128 128),Z2829,Z2829⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4000 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1158,Z5192,Z1158,Z1158⟩,⟨(R u10 Z2135 10),Z6357,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7118,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4468,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1379 91),(R Z5481 u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2365,Z6579,Z2365,Z2365⟩,⟨Z3273,Z7503,Z3273,Z3273⟩⟩,⟨⟨(R u80 Z759 80),(R Z4820 u8 8),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1529,(R Z5784 u100 100),Z1529,Z1529⟩,⟨Z2606,Z6818,Z2606,Z2606⟩,⟨Z3495,Z7699,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1035 116),Z5077,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6114,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2868,Z6992,Z2868,Z2868⟩⟩,⟨⟨(R Z323 u8 8),Z4088,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1224 u8 8),Z5304,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u108 Z2197 108),Z6449,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3136 121),Z7143,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z621,Z4548,Z621,Z621⟩,⟨(R u27 Z1398 27),(R Z5568 u112 112),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2403,Z6702,Z2403,Z2403⟩,⟨Z3319,Z7529,Z3319,Z3319⟩⟩,⟨⟨(R (R u80 Z828 80) u112 112),(R (R Z4886 u8 8) u112 112),(R (R u80 Z828 80) u112 112),(R (R u80 Z828 80) u112 112)⟩,⟨Z1548,Z5882,Z1548,Z1548⟩,⟨(R u116 Z2684 116),Z6842,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3574,Z7738,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1110,Z5119,Z1110,Z1110⟩,⟨(R u37 Z1969 37),Z6151,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2933 121),Z7029,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z391,Z4220,Z391,Z391⟩,⟨Z1248,Z5352,Z1248,Z1248⟩,⟨(R u37 Z2278 37),Z6486,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3181,Z7318,Z3181,Z3181⟩⟩,⟨⟨(R u10 Z688 10),Z4644,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R Z1469 u21 21),Z5641,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u57 Z2497 57),Z6729,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3378,Z7634,Z3378,Z3378⟩⟩,⟨⟨Z892,Z4931,Z892,Z892⟩,⟨(R u91 Z1590 91),Z5985,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2734 101),(R Z6877 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3616,Z7788,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z161,Z3863,Z161,Z161⟩,⟨(R u85 Z1131 85),(R Z5153 u100 100),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u104 (R (R Z2059 u100 100) u102 102) 104) u112 112),Z6249,(R (R u104 (R (R Z2059 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2059 u100 100) u102 102) 104) u112 112)⟩,⟨(R u57 Z2953 57),Z7084,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u10 Z460 10),Z4348,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1329,(R Z5399 u112 112),Z1329,Z1329⟩,⟨(R u101 Z2322 101),Z6528,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3233,Z7359,Z3233,Z3233⟩⟩,⟨⟨Z735,Z4704,Z735,Z735⟩,⟨Z1507,(R Z5734 u112 112),Z1507,Z1507⟩,⟨(R u116 Z2571 116),Z6769,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3445,(R Z7659 u128 128),Z3445,Z3445⟩⟩,⟨⟨Z932,Z4986,Z932,Z932⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6023,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2784,Z6920,Z2784,Z2784⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3749,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1000,Z5060,Z1000,Z1000⟩,⟨Z1786,Z6090,Z1786,Z1786⟩,⟨Z2837,Z6976,Z2837,Z2837⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4024 u8 8) u112 112),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1175 85),Z5214,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2144 108),Z6366,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7125,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4504,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),(R Z5511 u100 100),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2379 u102 102) u112 112),(R Z6597 u128 128),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3277,Z7510,Z3277,Z3277⟩⟩,⟨⟨(R u80 Z805 80),(R Z4836 u8 8),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1534,(R Z5801 u112 112),Z1534,Z1534⟩,⟨(R u116 Z2621 116),Z6824,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3512,(R Z7704 u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3786,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u85 Z1073 85),Z5082,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1881 37),Z6125,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u116 (R u104 Z2891 104) 116),Z6999,(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R Z347 u69 69),Z4116,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1229,Z5328,Z1229,Z1229⟩,⟨(R u108 Z2205 108),Z6454,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3143 121),Z7161,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4568 u100 100),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1402 27),(R Z5591 u112 112),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2421,(R Z6709 u128 128),Z2421,Z2421⟩,⟨Z3327,(R Z7538 u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z852 u21 21),(R Z4891 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1554 27),Z5954,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6847 u128 128),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3579,Z7757,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3833,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1114,Z5129,Z1114,Z1114⟩,⟨(R u37 Z1973 37),Z6159,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),(R Z7036 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u104 Z395 104),Z4256,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1254,Z5364,Z1254,Z1254⟩,⟨(R u37 Z2287 37),(R Z6492 u128 128),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3201,Z7337,Z3201,Z3201⟩⟩,⟨⟨(R u80 Z699 80),(R Z4660 u112 112),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u85 Z1481 85),(R Z5656 u112 112),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u121 Z2519 121),Z6736,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3385,Z7641,Z3385,Z3385⟩⟩,⟨⟨Z901,Z4940,Z901,Z901⟩,⟨(R u91 Z1598 91),Z5991,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6885,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3633,(R Z7796 u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3874,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1136,Z5171,Z1136,Z1136⟩,⟨(R u57 Z2076 57),Z6255,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2974 121),Z7090,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4368,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1354 u74 74),Z5405,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2333,(R Z6532 u128 128),Z2333,Z2333⟩,⟨(R Z3259 u128 128),Z7367,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z740,Z4717,Z740,Z740⟩,⟨Z1516,Z5741,Z1516,Z1516⟩,⟨(R u116 Z2578 116),Z6776,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3462,(R Z7677 u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u27 Z938 27),Z4994,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6027 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2800 u102 102),Z6926,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z967 91),Z5000,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1726,Z6048,Z1726,Z1726⟩,⟨Z2806,Z6948,Z2806,Z2806⟩⟩,⟨⟨(R Z189 u100 100),Z3886,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1141,(R Z5177 u112 112),Z1141,Z1141⟩,⟨(R u121 Z2106 121),Z6272,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2979 121),Z7108,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z482 10),Z4428,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u27 Z1362 27),Z5415,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2345,Z6560,Z2345,Z2345⟩,⟨Z3266,Z7389,Z3266,Z3266⟩⟩,⟨⟨(R u80 Z751 80),(R Z4748 u8 8),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1522,Z5752,Z1522,Z1522⟩,⟨(R u116 Z2583 116),Z6796,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3479,(R Z7686 u128 128),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1014 u52 52),Z5067,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1812 u100 100),Z6096,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2853,Z6982,Z2853,Z2853⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4044 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1202,Z5241,Z1202,Z1202⟩,⟨(R u108 Z2157 108),Z6382,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7132,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4524,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1389 91),Z5526,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2388,Z6665,Z2388,Z2388⟩,⟨Z3282,Z7517,Z3282,Z3282⟩⟩,⟨⟨(R u80 Z814 80),(R (R Z4852 u8 8) u112 112),(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1540,(R Z5848 u112 112),Z1540,Z1540⟩,⟨Z2646,Z6830,Z2646,Z2646⟩,⟨Z3546,Z7724,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5095 u112 112),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1895 101),Z6132,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2923 57),Z7007,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u80 Z381 80),Z4156,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1235,Z5341,Z1235,Z1235⟩,⟨(R u108 Z2265 108),Z6469,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3166,Z7170,Z3166,Z3166⟩⟩,⟨⟨Z671,(R Z4588 u100 100),Z671,Z671⟩,⟨(R u91 Z1423 91),Z5599,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2432 u112 112),Z6719,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3352,Z7558,Z3352,Z3352⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4913,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1566 27),Z5968,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2703 37),(R Z6855 u128 128),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3598,Z7766,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3841,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1124 85),Z5136,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z6166 u128 128),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2945 121),Z7059,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z406,Z4300,Z406,Z406⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5376 u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),Z6509,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3206 u128 128),Z7343,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z707,(R Z4671 u112 112),Z707,Z707⟩,⟨Z1496,Z5696,Z1496,Z1496⟩,⟨Z2548,Z6743,Z2548,Z2548⟩,⟨Z3415,Z7649,Z3415,Z3415⟩⟩,⟨⟨Z909,Z4968,Z909,Z909⟩,⟨(R Z1629 u16 16),Z6011,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2771,Z6892,Z2771,Z2771⟩,⟨Z3642,Z7846,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3724,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z979 91),Z5021,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1737 u38 38),Z6064,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2824,Z6954,Z2824,Z2824⟩⟩,⟨⟨(R Z193 u100 100),(R Z3980 u8 8),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1155,Z5189,Z1155,Z1155⟩,⟨(R u10 Z2124 10),Z6288,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7115,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4456,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1372 27),Z5439,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2353 u38 38),(R Z6566 u128 128),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3270,(R Z7397 u128 128),Z3270,Z3270⟩⟩,⟨⟨(R u80 Z755 80),(R Z4811 u8 8),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1526,(R (R Z5771 u100 100) u112 112),Z1526,Z1526⟩,⟨Z2587,Z6803,Z2587,Z2587⟩,⟨Z3489,Z7694,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1030 116),Z5072,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1817,Z6106,Z1817,Z1817⟩,⟨Z2859,Z6989,Z2859,Z2859⟩⟩,⟨⟨Z317,Z4072,Z317,Z317⟩,⟨Z1212,(R Z5276 u100 100),Z1212,Z1212⟩,⟨Z2181,Z6393,Z2181,Z2181⟩,⟨(R u57 Z3117 57),Z7139,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4540,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1395 27),(R (R Z5544 u100 100) u112 112),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2395,Z6681,Z2395,Z2395⟩,⟨Z3288,Z7525,Z3288,Z3288⟩⟩,⟨⟨(R (R u80 Z825 80) u112 112),(R (R (R Z4861 u8 8) u100 100) u112 112),(R (R u80 Z825 80) u112 112),(R (R u80 Z825 80) u112 112)⟩,⟨Z1545,(R Z5852 u112 112),Z1545,Z1545⟩,⟨(R u116 Z2678 116),Z6837,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3568,(R Z7731 u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3817,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1107,Z5110,Z1107,Z1107⟩,⟨(R u101 Z1901 101),Z6148,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2930 121),Z7025,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z4184,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1242,Z5349,Z1242,Z1242⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),Z6475,(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,⟨Z3174,Z7309,Z3174,Z3174⟩⟩,⟨⟨Z679,Z4616,Z679,Z679⟩,⟨(R u91 Z1427 91),(R Z5616 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z6725,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3373,(R Z7565 u128 128),Z3373,Z3373⟩⟩,⟨⟨Z887,Z4921,Z887,Z887⟩,⟨(R u91 Z1584 91),Z5981,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2714 37),(R Z6873 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3604,Z7784,Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z139,Z3860,Z139,Z139⟩,⟨(R u85 Z1128 85),Z5144,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1999 101),Z6246,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2949 57),Z7066,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4328,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,Z5389,Z1307,Z1307⟩,⟨(R u101 Z2316 101),Z6524,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3211,Z7351,Z3211,Z3211⟩⟩,⟨⟨Z717,Z4688,Z717,Z717⟩,⟨Z1504,Z5721,Z1504,Z1504⟩,⟨(R Z2565 u52 52),Z6765,(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3439,Z7655,Z3439,Z3439⟩⟩,⟨⟨Z922,Z4983,Z922,Z922⟩,⟨(R u80 Z1644 80),Z6020,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2778 u38 38),Z6899,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,Z5048,Z989,Z989⟩,⟨(R Z1762 u100 100),Z6082,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2830,Z6971,Z2830,Z2830⟩⟩,⟨⟨Z247,(R Z4008 u8 8),Z247,Z247⟩,⟨Z1167,Z5195,Z1167,Z1167⟩,⟨(R u10 Z2136 10),Z6362,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7119,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4472,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),Z5487,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2374,Z6590,Z2374,Z2374⟩,⟨Z3274,Z7506,Z3274,Z3274⟩⟩,⟨⟨(R u80 Z760 80),(R Z4825 u8 8),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1530,(R Z5785 u100 100),Z1530,Z1530⟩,⟨(R Z2616 u52 52),Z6819,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3496,Z7700,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3780,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1036,(R Z5078 u100 100),Z1036,Z1036⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z6121,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨Z2874,Z6995,Z2874,Z2874⟩⟩,⟨⟨(R Z324 u8 8),(R Z4096 u112 112),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1225 u8 8),Z5305,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2198 108),Z6450,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z3137 121),(R Z7144 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z639,Z4552,Z639,Z639⟩,⟨(R u27 Z1399 27),Z5572,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2406,Z6704,Z2406,Z2406⟩,⟨Z3321,(R Z7530 u128 128),Z3321,Z3321⟩⟩,⟨⟨(R (R u80 Z829 80) u112 112),(R (R Z4887 u8 8) u112 112),(R (R u80 Z829 80) u112 112),(R (R u80 Z829 80) u112 112)⟩,⟨Z1549,Z5891,Z1549,Z1549⟩,⟨(R u116 Z2686 116),Z6843,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3575,(R Z7740 u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,Z5122,Z1111,Z1111⟩,⟨(R u37 Z1970 37),Z6152,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2934 121),(R Z7030 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4228 u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1250,Z5357,Z1250,Z1250⟩,⟨(R u37 Z2281 37),(R Z6489 u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3192,Z7332,Z3192,Z3192⟩⟩,⟨⟨(R u10 Z689 10),Z4648,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1470,Z5644,Z1470,Z1470⟩,⟨(R u57 Z2499 57),(R Z6730 u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3380,Z7637,Z3380,Z3380⟩⟩,⟨⟨Z894,Z4934,Z894,Z894⟩,⟨(R u91 Z1592 91),Z5986,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6881,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3618,Z7789,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3864,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1132,(R Z5156 u100 100),Z1132,Z1132⟩,⟨(R u104 (R (R Z2060 u100 100) u102 102) 104),Z6250,(R u104 (R (R Z2060 u100 100) u102 102) 104),(R u104 (R (R Z2060 u100 100) u102 102) 104)⟩,⟨(R u57 Z2954 57),Z7085,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u10 Z462 10),Z4356,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1344,(R Z5400 u112 112),Z1344,Z1344⟩,⟨Z2329,(R Z6529 u128 128),Z2329,Z2329⟩,⟨Z3234,Z7360,Z3234,Z3234⟩⟩,⟨⟨Z737,Z4712,Z737,Z737⟩,⟨Z1510,(R Z5735 u112 112),Z1510,Z1510⟩,⟨Z2573,Z6770,Z2573,Z2573⟩,⟨Z3446,Z7673,Z3446,Z3446⟩⟩,⟨⟨Z933,Z4989,Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6024,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2790,Z6921,Z2790,Z2790⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,Z5061,Z1001,Z1001⟩,⟨Z1787,Z6092,Z1787,Z1787⟩,⟨Z2839,Z6977,Z2839,Z2839⟩⟩,⟨⟨(R Z272 u38 38),(R Z4028 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1177 85),(R Z5215 u112 112),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2145 108),Z6377,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3052,Z7126,Z3052,Z3052⟩⟩,⟨⟨Z560,Z4508,Z560,Z560⟩,⟨(R u91 Z1384 91),Z5513,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2380 u102 102),(R Z6600 u128 128),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3278,(R Z7511 u128 128),Z3278,Z3278⟩⟩,⟨⟨(R u80 Z806 80),(R Z4838 u8 8),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1535,(R Z5844 u112 112),Z1535,Z1535⟩,⟨(R u116 Z2623 116),Z6826,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3515,Z7718,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3789,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u85 Z1077 85),Z5083,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1883 37),Z6126,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u116 (R u104 Z2897 104) 116),(R Z7000 u128 128),(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨(R Z348 u69 69),Z4132,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1231,Z5329,Z1231,Z1231⟩,⟨Z2222,Z6456,Z2222,Z2222⟩,⟨(R u121 Z3144 121),(R Z7162 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4572 u100 100),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1403 27),Z5592,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,(R Z6710 u128 128),Z2427,Z2427⟩,⟨Z3337,Z7552,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z859 65),(R Z4893 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),Z5958,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6850,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3591,(R Z7758 u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3835,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1115,(R Z5131 u112 112),Z1115,Z1115⟩,⟨(R u37 Z1974 37),Z6160,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2940 121),Z7054,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z396 80),Z4272,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5366 u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2290 37),Z6494,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3202,Z7338,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z700 80),(R Z4664 u112 112),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u85 Z1482 85),(R Z5669 u100 100),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2525 121),Z6737,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3386,(R Z7642 u128 128),Z3386,Z3386⟩⟩,⟨⟨Z904,(R Z4945 u112 112),Z904,Z904⟩,⟨Z1606,Z5993,Z1606,Z1606⟩,⟨Z2753,Z6887,Z2753,Z2753⟩,⟨Z3635,Z7835,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3875,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1137,(R Z5173 u112 112),Z1137,Z1137⟩,⟨Z2086,Z6256,Z2086,Z2086⟩,⟨(R u121 Z2975 121),Z7092,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4380,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1355,Z5406,Z1355,Z1355⟩,⟨Z2335,Z6534,Z2335,Z2335⟩,⟨(R Z3260 u128 128),Z7368,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z742,Z4720,Z742,Z742⟩,⟨Z1517,Z5747,Z1517,Z1517⟩,⟨(R u116 Z2579 116),Z6777,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3463,Z7679,Z3463,Z3463⟩⟩,⟨⟨(R u27 Z941 27),(R Z4995 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6028 u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2802 u102 102),Z6929,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z971 91),Z5008,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1734 u38 38),Z6054,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2810,Z6949,Z2810,Z2810⟩⟩,⟨⟨(R Z190 u100 100),Z3887,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1147,Z5178,Z1147,Z1147⟩,⟨Z2112,Z6282,Z2112,Z2112⟩,⟨(R u121 Z2980 121),Z7109,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z483 10),(R Z4432 u100 100),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u27 Z1365 27),Z5416,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2348,Z6561,Z2348,Z2348⟩,⟨Z3267,Z7390,Z3267,Z3267⟩⟩,⟨⟨(R u80 Z752 80),(R Z4752 u8 8),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1523,(R Z5760 u100 100),Z1523,Z1523⟩,⟨Z2584,Z6797,Z2584,Z2584⟩,⟨Z3483,(R Z7687 u128 128),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1019 116),Z5068,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1813 u100 100),(R Z6098 u128 128),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2855,Z6983,Z2855,Z2855⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4048 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1206,Z5242,Z1206,Z1206⟩,⟨Z2160,Z6384,Z2160,Z2160⟩,⟨Z3105,Z7134,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z596 80),(R Z4528 u112 112),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1391 91),Z5529,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2389,Z6666,Z2389,Z2389⟩,⟨Z3283,Z7519,Z3283,Z3283⟩⟩,⟨⟨(R u80 Z815 80),(R Z4856 u8 8),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1541,(R Z5849 u112 112),Z1541,Z1541⟩,⟨(R u116 Z2674 116),Z6833,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3550,Z7725,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5099,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z6145,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2924 57),(R Z7008 u128 128),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4164 u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1236,(R Z5342 u100 100),Z1236,Z1236⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),Z6472,(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,⟨Z3167,(R Z7171 u128 128),Z3167,Z3167⟩⟩,⟨⟨(R u10 Z676 10),(R Z4596 u112 112),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1424 91),(R Z5601 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2433 u112 112),Z6720,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3353,Z7559,Z3353,Z3353⟩⟩,⟨⟨Z883,Z4916,Z883,Z883⟩,⟨(R u27 Z1570 27),Z5973,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2706 37),Z6869,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3599,(R Z7767 u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1125 85),(R Z5138 u100 100),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1995 101),(R Z6167 u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2946,Z7062,Z2946,Z2946⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4308,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5381 u100 100),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),Z6513,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3207 u128 128),Z7347,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4672 u112 112),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1500,(R Z5713 u100 100),Z1500,Z1500⟩,⟨Z2558,Z6745,Z2558,Z2558⟩,⟨Z3417,Z7650,Z3417,Z3417⟩⟩,⟨⟨Z910,(R Z4972 u112 112),Z910,Z910⟩,⟨(R Z1631 u16 16),Z6017,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2774 u38 38),Z6895,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3644,(R Z7847 u128 128),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),Z5030,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6066,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2827,Z6956,Z2827,Z2827⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z3988 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1156,Z5190,Z1156,Z1156⟩,⟨(R u10 Z2126 10),Z6353,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7116,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4460,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),(R Z5457 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2354 u38 38),(R Z6568 u128 128),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3271,Z7501,Z3271,Z3271⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4816 u8 8) u100 100),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1527,(R (R Z5772 u100 100) u112 112),Z1527,Z1527⟩,⟨Z2592,Z6804,Z2592,Z2592⟩,⟨Z3491,Z7695,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3764,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u116 Z1031 116),Z5075,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1822,Z6108,Z1822,Z1822⟩,⟨Z2861,Z6990,Z2861,Z2861⟩⟩,⟨⟨(R Z321 u8 8),Z4076,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1216,(R Z5293 u112 112),Z1216,Z1216⟩,⟨(R Z2193 u44 44),Z6394,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3118 57),Z7140,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4543,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1396 27),(R Z5547 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2398,Z6682,Z2398,Z2398⟩,⟨Z3290,Z7526,Z3290,Z3290⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R (R Z4866 u8 8) u100 100),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1546,Z5854,Z1546,Z1546⟩,⟨(R u116 Z2680 116),(R Z6838 u128 128),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3570,(R Z7732 u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z88,Z3818,Z88,Z88⟩,⟨Z1108,Z5115,Z1108,Z1108⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),Z6149,(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u121 Z2931 121),(R Z7026 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u104 Z389 104),Z4188,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1245,Z5350,Z1245,Z1245⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),Z6482,(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,⟨Z3175,Z7314,Z3175,Z3175⟩⟩,⟨⟨Z680,Z4620,Z680,Z680⟩,⟨(R u91 Z1428 91),(R Z5636 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2488,Z6726,Z2488,Z2488⟩,⟨Z3375,(R Z7566 u128 128),Z3375,Z3375⟩⟩,⟨⟨Z888,Z4925,Z888,Z888⟩,⟨(R u91 Z1585 91),Z5982,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2729 101),Z6875,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3613,Z7785,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R u85 Z1129 85),Z5147,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 Z2047 104),Z6247,(R u104 Z2047 104),(R u104 Z2047 104)⟩,⟨(R u57 Z2950 57),(R Z7067 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4332 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u10 Z1319 10),(R Z5397 u112 112),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u101 Z2317 101),Z6525,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3219,(R Z7352 u128 128),Z3219,Z3219⟩⟩,⟨⟨(R Z722 u74 74),Z4692,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1505,Z5722,Z1505,Z1505⟩,⟨(R u116 Z2568 116),Z6767,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3441,Z7657,Z3441,Z3441⟩⟩,⟨⟨Z930,(R Z4984 u112 112),Z930,Z930⟩,⟨(R u80 Z1646 80),Z6021,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2779 u38 38),(R Z6900 u128 128),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,Z5049,Z990,Z990⟩,⟨Z1765,Z6084,Z1765,Z1765⟩,⟨Z2831,Z6972,Z2831,Z2831⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4012 u8 8) u100 100),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1168,Z5196,Z1168,Z1168⟩,⟨(R u10 Z2137 10),Z6364,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7122,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4476 u100 100),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1381 91),(R Z5492 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2376 u102 102) u112 112),Z6593,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3275,Z7507,Z3275,Z3275⟩⟩,⟨⟨Z776,(R Z4827 u8 8),Z776,Z776⟩,⟨Z1532,(R Z5788 u100 100),Z1532,Z1532⟩,⟨(R Z2618 u52 52),Z6820,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3508,Z7702,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3783,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1070 85),Z5079,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1879 37),Z6122,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u116 Z2886 116),Z6996,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z326,Z4108,Z326,Z326⟩,⟨(R Z1226 u8 8),Z5314,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u108 Z2201 108),Z6451,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3138 121),Z7158,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z640,(R Z4556 u100 100),Z640,Z640⟩,⟨(R u27 Z1400 27),Z5579,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2408,(R Z6706 u128 128),Z2408,Z2408⟩,⟨Z3322,Z7536,Z3322,Z3322⟩⟩,⟨⟨Z830,(R (R Z4888 u8 8) u112 112),Z830,Z830⟩,⟨Z1550,Z5910,Z1550,Z1550⟩,⟨(R u116 Z2688 116),Z6845,(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3577,Z7754,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,Z5126,Z1112,Z1112⟩,⟨(R u37 Z1971 37),Z6157,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2935 121),Z7034,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z393 80),Z4244,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1251,Z5360,Z1251,Z1251⟩,⟨(R u37 Z2284 37),(R Z6490 u128 128),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3193,Z7333,Z3193,Z3193⟩⟩,⟨⟨(R u10 Z690 10),(R Z4652 u112 112),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u85 Z1475 85),Z5649,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2503 57),Z6732,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3382,Z7638,Z3382,Z3382⟩⟩,⟨⟨Z896,Z4935,Z896,Z896⟩,⟨(R u91 Z1596 91),Z5989,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6882 u128 128),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3620,Z7794,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3866,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1133,(R Z5165 u112 112),Z1133,Z1133⟩,⟨(R (R u104 (R Z2061 u102 102) 104) u112 112),Z6252,(R (R u104 (R Z2061 u102 102) 104) u112 112),(R (R u104 (R Z2061 u102 102) 104) u112 112)⟩,⟨(R u57 Z2955 57),Z7086,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z463 10),Z4360,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1348,(R Z5401 u112 112),Z1348,Z1348⟩,⟨Z2330,(R Z6530 u128 128),Z2330,Z2330⟩,⟨Z3251,(R Z7361 u128 128),Z3251,Z3251⟩⟩,⟨⟨Z738,Z4713,Z738,Z738⟩,⟨Z1511,(R Z5736 u112 112),Z1511,Z1511⟩,⟨Z2574,Z6773,Z2574,Z2574⟩,⟨Z3447,Z7675,Z3447,Z3447⟩⟩,⟨⟨Z934,(R Z4992 u100 100),Z934,Z934⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6025 u128 128),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2792,Z6922,Z2792,Z2792⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1006,Z5062,Z1006,Z1006⟩,⟨Z1788,Z6093,Z1788,Z1788⟩,⟨Z2840,Z6979,Z2840,Z2840⟩⟩,⟨⟨Z285,(R Z4032 u8 8),Z285,Z285⟩,⟨(R u85 Z1178 85),Z5221,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2148,Z6378,Z2148,Z2148⟩,⟨(R Z3074 u52 52),(R Z7127 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z565,Z4512,Z565,Z565⟩,⟨(R u91 Z1385 91),(R Z5514 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2381 u102 102) u112 112),Z6653,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3279,Z7512,Z3279,Z3279⟩⟩,⟨⟨(R u80 Z808 80),(R Z4843 u8 8),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1536,(R Z5845 u112 112),Z1536,Z1536⟩,⟨(R u116 Z2624 116),Z6827,(R u116 Z2624 116),(R u116 Z2624 116)⟩,⟨Z3528,Z7720,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3791,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5085,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1885 37),Z6129,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 Z2898 116),Z7003,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z349 u69 69),Z4140,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1232,(R Z5333 u112 112),Z1232,Z1232⟩,⟨(R u108 Z2252 108),Z6457,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3150 121),Z7164,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4576 u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1404 27),Z5593,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2429 u112 112),Z6713,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3339,Z7554,Z3339,Z3339⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4902 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1559 27),Z5960,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6851,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3593,Z7760,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3837,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1117 u21 21),Z5132,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6162,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u121 Z2941 121),Z7056,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R Z4276 u100 100),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5370,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2291 37),Z6496,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3203,Z7340,Z3203,Z3203⟩⟩,⟨⟨(R u80 Z701 80),(R Z4667 u112 112),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1483,(R Z5671 u100 100),Z1483,Z1483⟩,⟨Z2537,Z6738,Z2537,Z2537⟩,⟨Z3388,Z7643,Z3388,Z3388⟩⟩,⟨⟨Z905,Z4947,Z905,Z905⟩,⟨Z1615,Z6005,Z1615,Z1615⟩,⟨Z2758,Z6889,Z2758,Z2758⟩,⟨Z3637,Z7840,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z173,Z3880,Z173,Z173⟩,⟨Z1138,(R Z5174 u112 112),Z1138,Z1138⟩,⟨(R u121 Z2093 121),Z6260,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2976 121),Z7093,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z478 10),(R Z4384 u100 100),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1356 u74 74),Z5407,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2339,Z6545,Z2339,Z2339⟩,⟨(R Z3262 u128 128),Z7385,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z744,Z4724,Z744,Z744⟩,⟨Z1519,Z5749,Z1519,Z1519⟩,⟨(R u116 Z2580 116),(R Z6778 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3465,Z7680,Z3465,Z3465⟩⟩,⟨⟨(R u27 Z945 27),Z4996,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6030,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2803 u102 102),Z6930,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31817 ok31817)
