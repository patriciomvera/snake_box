import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s38831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 8265006124671624741008) (lf 1026938375871692886) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575599) (lf 1112511163147206668) (lf 12953575599) (lf 12953575599)) (node (lf 15369789605) (lf 8707754992490189996044) (lf 15369789605) (lf 15369789605))) (node (node (lf 7379454317793767399558) (lf 3342673) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128655344124066) (lf 1135023663994601556) (lf 128655344124066) (lf 128655344124066)) (node (lf 40136939708425) (lf 1112497971423395888) (lf 40136939708425) (lf 40136939708425)) (node (lf 200119438647396) (lf 8117414157129253093408) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 1261038684137005078) (lf 107212585435160) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8855301943827497287824) (lf 9371846796239801221150) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 52232641372183) (lf 130849870561360) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114389) (lf 882802289357127728) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730829) (lf 1135014319756378152) (lf 121508719730829) (lf 121508719730829)) (node (lf 16711622825) (lf 1135039060378615872) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218701) (lf 8117450172732132589576) (lf 139103322218701) (lf 139103322218701)) (node (lf 70927023726655) (lf 1071964472044535876) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1597603) (lf 3408169) (lf 1597603) (lf 1597603)) (node (lf 10773348927599102173188) (lf 131956831969382) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 35738221944865) (lf 999883785980239898) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208400242012121219110) (lf 6936696432321592819738) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 10604380294) (lf 3318163) (lf 10604380294) (lf 10604380294)) (node (lf 15906250893) (lf 7895918118056491204636) (lf 15906250893) (lf 15906250893)) (node (lf 1925325) (lf 1112497972228702268) (lf 1925325) (lf 1925325)) (node (lf 132507192058031) (lf 1062937480238071840) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 101715631349897) (lf 138551552508028) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685090997) (lf 1135039058768003112) (lf 12685090997) (lf 12685090997)) (node (lf 16711950551) (lf 8117197971152999383048) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 8191345257408394657840) (lf 2039929) (lf 2039929))) (node (node (lf 14966595743) (lf 954870335466537012) (lf 14966595743) (lf 14966595743)) (node (lf 9224227824150620029082) (lf 1117024664016584800) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364418591) (lf 8781641045777941495816) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841345) (lf 999920069864292432) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1351813) (lf 3522869) (lf 1351813) (lf 1351813)) (node (lf 11745419427) (lf 864776900026302492) (lf 11745419427) (lf 11745419427)) (node (lf 869299194305118384) (lf 135800424103968) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16175128745) (lf 8707709964190497603610) (lf 16175128745) (lf 16175128745))) (node (node (lf 1237139) (lf 3178861) (lf 1237139) (lf 1237139)) (node (lf 1433767) (lf 7379562406379015110684) (lf 1433767) (lf 1433767)) (node (lf 909383) (lf 1062957276212330564) (lf 909383) (lf 909383)) (node (lf 1007733) (lf 7231970443788607258660) (lf 1007733) (lf 1007733))) (node (node (lf 981886983952629915) (lf 878300893853155356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515699) (lf 1080987067951611956) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227672) (lf 693629117995892744) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816747) (lf 8707755018878469062716) (lf 17114816747) (lf 17114816747))) (node (node (lf 35736342732825) (lf 131954483085370) (lf 35736342732825) (lf 35736342732825)) (node (lf 11658900736126696718364) (lf 806241099449761800) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 70925010329693) (lf 7231844329804901122060) (lf 70925010329693) (lf 70925010329693)) (node (lf 3547567) (lf 1071978765695696990) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (node (lf 97318121824393) (lf 954862086713409588) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 1112496871106445348) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1117024664419893416) (lf 84670985928730) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 16174686383) (lf 9150593952646429409308) (lf 16174686383) (lf 16174686383)) (node (lf 1531287651155091524) (lf 1112519963132674118) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1859795) (lf 990882084149657636) (lf 1859795) (lf 1859795))) (node (node (lf 88521223397517) (lf 1026927928028200990) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639449) (lf 8265042170506912530496) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767837) (lf 8191093033839028895752) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852565098911132447113276) (lf 8707755023276515573828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123705863954577) (lf 1008916280780783688) (lf 123705863954577) (lf 123705863954577)) (node (lf 12685058205) (lf 1071955126732570632) (lf 12685058205) (lf 12685058205)) (node (lf 6778806307) (lf 8191147079233580695564) (lf 6778806307) (lf 6778806307)) (lf 3358995)))) (node (node (node (node (lf 286727) (lf 3178785) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 1144031966183538774) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 806232304564568090) (lf 12819325087) (lf 12819325087)) (node (lf 16443613413) (lf 999876089399083020) (lf 16443613413) (lf 16443613413))) (node (node (lf 17985282052) (lf 3490133) (lf 17985282052) (lf 17985282052)) (node (lf 1941681) (lf 1144037460319125600) (lf 1941681) (lf 1941681)) (node (lf 13490512069) (lf 135801497845808) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091597) (lf 8117450185926272122912) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10805780631) (lf 107214061830190) (lf 10805780631) (lf 10805780631)) (node (lf 417827) (lf 1080966176425066536) (lf 417827) (lf 417827)) (node (lf 14967038163) (lf 8590909520) (lf 14967038163) (lf 14967038163)) (node (lf 16980549813) (lf 8781532981377116962864) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636831121435) (lf 900827139535339566) (lf 34636831121435) (lf 34636831121435)) (node (lf 67624193466427) (lf 9372081002112122585152) (lf 67624193466427) (lf 67624193466427)) (node (lf 139103053717661) (lf 891787498379329544) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457101795695841518534718) (lf 1071965570347958342) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483101701) (lf 3440943) (lf 2483101701) (lf 2483101701)) (node (lf 15369314469) (lf 136355549569144) (lf 15369314469) (lf 15369314469)) (node (lf 70922862534689) (lf 792721498770374688) (lf 70922862534689) (lf 70922862534689)) (node (lf 15504007367) (lf 8117288053041151606810) (lf 15504007367) (lf 15504007367))) (node (node (lf 9731940489) (lf 3514795) (lf 9731940489) (lf 9731940489)) (node (lf 15906349197) (lf 7379454319987958022172) (lf 15906349197) (lf 15906349197)) (node (lf 128657491853506) (lf 135802303152188) (lf 128657491853506) (lf 128657491853506)) (node (lf 140203773452463) (lf 990879887542419488) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 878297595049787416) (lf 1269787) (lf 1269787)) (node (lf 12685058213) (lf 8265006131814288850990) (lf 12685058213) (lf 12685058213)) (node (lf 16711868569) (lf 630578723212591112) (lf 16711868569) (lf 16711868569)) (node (lf 2040053) (lf 999895882890199088) (lf 2040053) (lf 2040053))) (node (node (lf 14966579355) (lf 1035935128759353396) (lf 14966579355) (lf 14966579355)) (node (lf 68723839311931) (lf 9372063005305799114848) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862815) (lf 999873892657643528) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590881) (lf 1062971565098647632) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1543577607) (lf 3473719) (lf 1543577607) (lf 1543577607)) (node (lf 15503515783) (lf 1026906486611935260) (lf 15503515783) (lf 15503515783)) (node (lf 869298094524989600) (lf 999897534305124384) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16175112393) (lf 8707745992987516633114) (lf 16175112393) (lf 16175112393))) (node (node (lf 14161240211) (lf 3309933) (lf 14161240211) (lf 14161240211)) (node (lf 1958063) (lf 8412580074508629049372) (lf 1958063) (lf 1958063)) (node (lf 5839167571) (lf 108863664291910) (lf 5839167571) (lf 5839167571)) (node (lf 1007735) (lf 7305793448880598712356) (lf 1007735) (lf 1007735))) (node (node (lf 18143888236557) (lf 963877533110681628) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023609) (lf 8265006138411358617658) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 720650712538939400) (lf 14967087323) (lf 14967087323)) (node (lf 16846119099) (lf 999902477678149692) (lf 16846119099) (lf 16846119099))) (node (node (lf 10625612834976808796184) (lf 900827140743299136) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139101174472891) (lf 882780298319126536) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329633) (lf 8191075021639542636556) (lf 70925010329633) (lf 70925010329633)) (lf 3490055))) (node (node (node (lf 9740205152082650513412) (lf 3195205) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416524453) (lf 1144013271063314484) (lf 12416524453) (lf 12416524453)) (node (lf 1630279) (lf 990882084149420068) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 7231862355198526914592) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080563219) (lf 3187075) (lf 2080563219) (lf 2080563219)) (node (lf 132504104607919) (lf 9298185919634883772444) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330785989) (lf 120952453726259) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389599349) (lf 90168544067620) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684861595) (lf 1144021518340046878) (lf 12684861595) (lf 12684861595)) (node (lf 8120705081) (lf 9298113881832055013440) (lf 8120705081) (lf 8120705081)) (node (lf 1567305453124878364) (lf 7305703361494888349704) (lf 1567305453124878364) (lf 1567305453124878364)) (node (lf 139104664527069) (lf 999906875724660804) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 123705863938201) (lf 1117002671837872200) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697948) (lf 806232303625043980) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 59930162520133) (lf 846753701128798220) (lf 59930162520133) (lf 59930162520133)) (lf 3408153)))) (node (node (node (node (lf 1204357) (lf 3293473) (lf 1204357) (lf 1204357)) (node (lf 1859747) (lf 1117015865977405536) (lf 1859747) (lf 1859747)) (node (lf 17114325151) (lf 806241100657721370) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 8191345237617185357836) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537279629) (lf 3424599) (lf 10537279629) (lf 10537279629)) (node (lf 1548429) (lf 139654084034686) (lf 1548429) (lf 1548429)) (node (lf 13490512009) (lf 999897535378866224) (lf 13490512009) (lf 13490512009)) (node (lf 16980484301) (lf 891800692518862880) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805780631) (lf 109964250185800) (lf 10805780631) (lf 10805780631)) (node (lf 1466531) (lf 1080973873006575656) (lf 1466531) (lf 1466531)) (node (lf 14430036119) (lf 1071986465699643500) (lf 14430036119) (lf 14430036119)) (node (lf 991351) (lf 8707755012281399296048) (lf 991351) (lf 991351))) (node (node (lf 52228882915351) (lf 1026927929101942830) (lf 52228882915351) (lf 52228882915351)) (node (lf 94905178124558541550665754) (lf 9371954905720602493000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 8781541966586139164680) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140203773386943) (lf 8781641079862801956934) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630814725) (lf 3260721) (lf 4630814725) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 1144050657881211000) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691421873) (lf 1112492472791433248) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 7305649328194964455450) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456905) (lf 3506533) (lf 11879456905) (lf 11879456905)) (node (lf 1360147564766552102) (lf 1080956280014962716) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 15906611405) (lf 999902477677985843) (lf 15906611405) (lf 15906611405)) (node (lf 1144046262788341934) (lf 8781713116566119088160) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1270046982769180699) (lf 1008913529116033048) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 466995) (lf 8264979113515059462196) (lf 466995) (lf 466995)) (node (lf 16711852233) (lf 6936669400828223897608) (lf 16711852233) (lf 16711852233)) (node (lf 2056315) (lf 882808886426894396) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104918) (lf 1144021519816441908) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221977629) (lf 1144052859924365436) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579551) (lf 6936669403027247153164) (lf 140202699579551) (lf 140202699579551)) (node (lf 14167680482238421467200) (lf 129750962896976) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 1122439) (lf 3440955) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 810740301567524904) (lf 26940786663433) (lf 26940786663433)) (node (lf 1859779) (lf 1112518861070893088) (lf 1859779) (lf 1859779)) (node (lf 16712081609) (lf 8191246166121964421146) (lf 16712081609) (lf 16712081609))) (node (node (lf 14295670937) (lf 3482023) (lf 14295670937) (lf 14295670937)) (node (lf 35737416622121) (lf 8265042150715703230492) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 999907980940656710) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 8707745998485074772004) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069837) (lf 1116999920441557020) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564839) (lf 9150449853951027707962) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 8781370829800298774536) (lf 14967070931) (lf 14967070931)) (node (lf 70926889607261) (lf 8707863105269526151228) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10625756967207516209176) (lf 1026927930309902400) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16980091067) (lf 891811141637423112) (lf 16980091067) (lf 16980091067)) (node (lf 70925010214945) (lf 738667310071709708) (lf 70925010214945) (lf 70925010214945)) (lf 3293449))) (node (node (node (lf 92918464454789) (lf 3342661) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879653513) (lf 1008911879311720512) (lf 11879653513) (lf 11879653513)) (node (lf 127008023060679) (lf 1071955128611618852) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958123) (lf 8781388857392947822624) (lf 1958123) (lf 1958123))) (node (node (lf 14429708439) (lf 3473789) (lf 14429708439) (lf 14429708439)) (node (lf 16174686377) (lf 7084360459103108497438) (lf 16174686377) (lf 16174686377)) (node (lf 1810645) (lf 122057803939920) (lf 1810645) (lf 1810645)) (node (lf 8389566565) (lf 1062939680603734052) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805813389) (lf 900827139132686376) (lf 10805813389) (lf 10805813389)) (node (lf 12953526453) (lf 9371909865326282195008) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441811996) (lf 8781442887394336833544) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1139548161054703836) (lf 8191345268403510935620) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 106113677861009) (lf 1008922877850550356) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592287) (lf 1112492471449255948) (lf 4362592287) (lf 4362592287)) (node (lf 64328208785445) (lf 882782498147827724) (lf 64328208785445) (lf 64328208785445)) (lf 3522841)))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 1335431) (lf 1335431)) (node (lf 10773132748219717271556) (lf 131956697751652) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 35738356162593) (lf 84667764465690) (lf 35738356162593) (lf 35738356162593)) (node (lf 134705543946405) (lf 1062926486464200716) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 10671497351) (lf 3195229) (lf 10671497351) (lf 10671497351)) (node (lf 11879620749) (lf 8265006119719660945432) (lf 11879620749) (lf 11879620749)) (node (lf 13490495625) (lf 882808893070671932) (lf 13490495625) (lf 13490495625)) (node (lf 1648386740300070958) (lf 8781541979780278698016) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1319065) (lf 125357412974692) (lf 1319065) (lf 1319065)) (node (lf 93091568025198314593337380) (lf 8412724196293774934056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150857) (lf 6936606350433440595976) (lf 14430150857) (lf 14430150857)) (node (lf 2040055) (lf 999895880608383024) (lf 2040055) (lf 2040055))) (node (node (lf 10805829787) (lf 1135014320159031342) (lf 10805829787) (lf 10805829787)) (node (lf 12685107355) (lf 9372081006510169096264) (lf 12685107355) (lf 12685107355)) (node (lf 1826911) (lf 1062924286098538504) (lf 1826911) (lf 1826911)) (node (lf 1148553160883421374) (lf 999907977518104646) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 13221568645) (lf 13221568645)) (node (lf 6912548903) (lf 131951597060120) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171361) (lf 1112497970349654048) (lf 106115557171361) (lf 106115557171361)) (node (lf 16711999717) (lf 7231970438291049119770) (lf 16711999717) (lf 16711999717))) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (node (lf 131403519221927) (lf 8264952078723155656732) (lf 131403519221927) (lf 131403519221927)) (node (lf 663623) (lf 1112497972765573188) (lf 663623) (lf 663623)) (node (lf 16175194289) (lf 7305703376888051138596) (lf 16175194289) (lf 16175194289))) (node (node (lf 102815008776339) (lf 1135014318682636312) (lf 102815008776339) (lf 102815008776339)) (node (lf 417815) (lf 9150449850652492824628) (lf 417815) (lf 417815)) (node (lf 15101141145) (lf 8117261021547782684680) (lf 15101141145) (lf 15101141145)) (node (lf 17114833147) (lf 882808889648119868) (lf 17114833147) (lf 17114833147))) (node (node (lf 53328528793629) (lf 963877535123947578) (lf 53328528793629) (lf 53328528793629)) (node (lf 11658630518499585720348) (lf 720650710592782344) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1144037465621446814) (lf 8117261023746805940236) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227907) (lf 999920072146010204) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1368199) (lf 3277117) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145828) (lf 131952670801960) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1459221259681832964) (lf 806241101328810020) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1117024664420122824) (lf 990876586591518746) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 954862087519273106) (lf 3252619) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 167130062790702) (lf 1080981568782778396) (lf 167130062790702) (lf 167130062790702)) (node (lf 12544308438262509879364) (lf 1112518863621029958) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056439) (lf 8191246171619522560036) (lf 2056439) (lf 2056439))) (node (node (lf 51131384602653) (lf 878307491057238046) (lf 51131384602653) (lf 51131384602653)) (node (lf 9076653869361316282518) (lf 9298167921729048674362) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 7231862342004387381256) (lf 16846119067) (lf 16846119067)) (node (lf 70926889361469) (lf 1062952874743267388) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88521357598865) (lf 1135014321366990912) (lf 88521357598865) (lf 88521357598865)) (node (lf 139101174472885) (lf 135798813491208) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101321377) (lf 7231916387398939181068) (lf 15101321377) (lf 15101321377)) (lf 3244301))) (node (node (node (lf 6198790635083801870468) (lf 3211601) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1532079) (lf 1008916277358231624) (lf 1532079) (lf 1532079)) (node (lf 8486466154191170060422) (lf 882803945067020336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 200119438647396) (lf 8707655924293503942688) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 18143619768329) (lf 3441023) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751733905) (lf 1080969474288910366) (lf 106114751733905) (lf 106114751733905)) (node (lf 134705007206597) (lf 129750358917200) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564533) (lf 8191201142220318539824) (lf 7852564533) (lf 7852564533))) (node (node (lf 121508719763613) (lf 1026927928699289640) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526441) (lf 9298167925027583557696) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766813) (lf 8707709954294892953608) (lf 139103053766813) (lf 139103053766813)) (node (lf 9335178535360133824700) (lf 8707863109667572662340) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7084274890716363292816) (lf 1117009268907638868) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523341883) (lf 76973800554508) (lf 8523341883) (lf 8523341883)) (node (lf 13134604253569890156580) (lf 882782501369053196) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3277083))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 155653) (lf 155653)) (node (lf 8265006124671490523280) (lf 131955758227542) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575583) (lf 1062947927746248716) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 8781541968785162420236) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 7379454317793767399556) (lf 3375445) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1450149) (lf 1026943870007279712) (lf 1450149) (lf 1450149)) (node (lf 44535120453641) (lf 96762392371248) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484331) (lf 8707709967489032486944) (lf 16980484331) (lf 16980484331))) (node (node (lf 1261038683667218440) (lf 107212853870620) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466419) (lf 7084360464600666636328) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 135805658841168) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114357) (lf 8117450194722365145136) (lf 16712114357) (lf 16712114357))) (node (node (lf 8117414157133615939724) (lf 1144021519011135528) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9150449853405299277976) (lf 1144046259633373248) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890863261) (lf 8191237149027105013768) (lf 123709890863261) (lf 123709890863261)) (node (lf 70927023595583) (lf 990900775847329862) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 873787397950718084) (lf 3457321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056227) (lf 1117019164512288870) (lf 12148056227) (lf 12148056227)) (node (lf 70922862567473) (lf 84670985691162) (lf 70922862567473) (lf 70922862567473)) (node (lf 13208400238163494748198) (lf 7231844337501482516506) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 11678122118) (lf 3375457) (lf 11678122118) (lf 11678122118)) (node (lf 12684927117) (lf 8264852999531353325596) (lf 12684927117) (lf 12684927117)) (node (lf 1794243) (lf 103359462211635) (lf 1794243) (lf 1794243)) (node (lf 140203907735727) (lf 1071944679627030560) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805780617) (lf 139651064135806) (lf 10805780617) (lf 10805780617)) (node (lf 12416622757) (lf 1144046258022760488) (lf 12416622757) (lf 12416622757)) (node (lf 15101255833) (lf 8190984947447971807240) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515448) (lf 8707854091473201627184) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 122608365609119) (lf 963877534721294388) (lf 122608365609119) (lf 122608365609119)) (node (lf 1548349) (lf 1135039062526099552) (lf 1548349) (lf 1548349)) (node (lf 140202833862875) (lf 990866693402886152) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023808609) (lf 1062970465587003472) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1613957) (lf 3359031) (lf 1613957) (lf 1613957)) (node (lf 15503515811) (lf 900805697045331996) (lf 15503515811) (lf 15503515811)) (node (lf 869299194305118368) (lf 990879885126164512) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16711999689) (lf 7305793443383040573466) (lf 16711999689) (lf 16711999689))) (node (node (lf 1269907) (lf 3195245) (lf 1269907) (lf 1269907)) (node (lf 16040452263) (lf 7822284264148849655836) (lf 16040452263) (lf 16040452263)) (node (lf 909407) (lf 1071964475467087940) (lf 909407) (lf 909407)) (node (lf 958563) (lf 7305757420083579682852) (lf 958563) (lf 958563))) (node (node (lf 981886983818403986) (lf 878307490923020316) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564857) (lf 9298167918430513791028) (lf 1564857) (lf 1564857)) (node (lf 1117010369560772760) (lf 6051252706886319079432) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816731) (lf 8781541995173441486908) (lf 17114816731) (lf 17114816731))) (node (node (lf 53328528777241) (lf 1116999922454822970) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557187765) (lf 1112485874110955528) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051105) (lf 7305631306099873546252) (lf 53332690051105) (lf 53332690051105)) (node (lf 3383707) (lf 1071986462277091436) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653543) (lf 1008905282241953844) (lf 11879653543) (lf 11879653543)) (node (lf 8412634141899923931268) (lf 891811143516471332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117024664285675688) (lf 8191345245313766752282) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 1677910035) (lf 3473785) (lf 1677910035) (lf 1677910035)) (node (lf 106114751783081) (lf 9371954881531346681884) (lf 106114751783081) (lf 106114751783081)) (node (lf 14832804051) (lf 108863664685126) (lf 14832804051) (lf 14832804051)) (node (lf 1859763) (lf 999889283538616356) (lf 1859763) (lf 1859763))) (node (node (lf 103914654638235) (lf 131954482855966) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639541) (lf 9150485886046581620800) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 8707601867903835865096) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 8781541999571487998020) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123708011454623) (lf 1026930679290298440) (lf 123708011454623) (lf 123708011454623)) (node (lf 16980091061) (lf 74775381041160) (lf 16980091061) (lf 16980091061)) (node (lf 15504023779) (lf 8781442889593360089100) (lf 15504023779) (lf 15504023779)) (lf 3391763)))) (node (node (node (node (lf 286739) (lf 3211553) (lf 286739) (lf 286739)) (node (lf 1351843) (lf 1026943873429831776) (lf 1351843) (lf 1351843)) (node (lf 17114325179) (lf 1112477079225761818) (lf 17114325179) (lf 17114325179)) (node (lf 15906676933) (lf 1062926485121794060) (lf 15906676933) (lf 15906676933))) (node (node (lf 17985404941) (lf 3539285) (lf 17985404941) (lf 17985404941)) (node (lf 1548453) (lf 131956831551590) (lf 1548453) (lf 1548453)) (node (lf 13490512069) (lf 990888681219186736) (lf 13490512069) (lf 13490512069)) (node (lf 16980517101) (lf 8191237162221244547104) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268893321) (lf 107214464483380) (lf 10268893321) (lf 10268893321)) (node (lf 417811) (lf 8265006128515753967656) (lf 417811) (lf 417811)) (node (lf 14430134471) (lf 16576938064) (lf 14430134471) (lf 14430134471)) (node (lf 16443547861) (lf 891809488611885104) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165851) (lf 954870335063883822) (lf 52229017165851) (lf 52229017165851)) (node (lf 67624059232283) (lf 9371900862525073948744) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103053652125) (lf 8117459179931387346952) (lf 139103053652125) (lf 139103053652125)) (node (lf 140204578824415) (lf 108860241739846) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 4630585349) (lf 4630585349)) (node (lf 125906229469349) (lf 138554572824700) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862469153) (lf 806241101060374560) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040911047) (lf 8191075029336124031002) (lf 16040911047) (lf 16040911047))) (node (node (lf 10805715085) (lf 3375461) (lf 10805715085) (lf 10805715085)) (node (lf 1062952877964951692) (lf 7822176177757792567324) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14832738501) (lf 990895278289027123) (lf 14832738501) (lf 14832738501)) (node (lf 1144046262788374758) (lf 8707863089876363362336) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 32437673631771) (lf 878307490654584856) (lf 32437673631771) (lf 32437673631771)) (node (lf 16443220149) (lf 9371846805035894243374) (lf 16443220149) (lf 16443220149)) (node (lf 15101239497) (lf 5903651732698609958920) (lf 15101239497) (lf 15101239497)) (node (lf 16712114361) (lf 1062946277673500720) (lf 16712114361) (lf 16712114361))) (node (node (lf 122608365592731) (lf 131954483036212) (lf 122608365592731) (lf 122608365592731)) (node (lf 33539064504349) (lf 9372081019704308629600) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699612375) (lf 8781713103371979554824) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889590849) (lf 1071978764487606352) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 131951865495580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 1062937480237834272) (lf 1614019) (lf 1614019)) (node (lf 16175112361) (lf 882790197950447642) (lf 16175112361) (lf 16175112361))) (node (node (lf 12147957907) (lf 3342701) (lf 12147957907) (lf 12147957907)) (node (lf 16040452263) (lf 1080969474154692636) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 135802974240838) (lf 5704933395) (lf 5704933395)) (node (lf 1007667) (lf 882795692287361060) (lf 1007667) (lf 1007667))) (node (node (lf 33537319477275) (lf 1008913529384468508) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564851) (lf 8412580091001303466042) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 8117288043145546956808) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034554964132026) (lf 1062952873400860732) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625756950164884652056) (lf 954870336271843392) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12685107381) (lf 882803942382665736) (lf 12685107381) (lf 12685107381)) (node (lf 70925010313297) (lf 8707583855704349605900) (lf 70925010313297) (lf 70925010313297)) (lf 3211529))) (node (node (node (lf 9740205152083657170950) (lf 3227973) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11342749833) (lf 864793392700719162) (lf 11342749833) (lf 11342749833)) (node (lf 6912811079) (lf 999889283538378788) (lf 6912811079) (lf 6912811079)) (node (lf 1941739) (lf 7305649331493499338784) (lf 1941739) (lf 1941739))) (node (node (lf 5838725143) (lf 3219847) (lf 5838725143) (lf 5838725143)) (node (lf 132503030849681) (lf 1117024659453181980) (lf 132503030849681) (lf 132503030849681)) (node (lf 14832804051) (lf 120958292295760) (lf 14832804051) (lf 14832804051)) (node (lf 8121131109) (lf 8781641061171104284708) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832345243) (lf 878300894658461736) (lf 14832345243) (lf 14832345243)) (node (lf 3825541145) (lf 9371900858127027437632) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441811996) (lf 792708306576998408) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527037) (lf 1062957271447371844) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 106113677893777) (lf 1135017070347386952) (lf 106113677893777) (lf 106113677893777)) (node (lf 1564735) (lf 1112477078286237708) (lf 1564735) (lf 1564735)) (node (lf 59930162520101) (lf 8117414146134136815628) (lf 59930162520101) (lf 59930162520101)) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3326241) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 1135030264486920288) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 846761396367941658) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 8707863078881247084556) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758505101) (lf 3490135) (lf 13758505101) (lf 13758505101)) (node (lf 1941693) (lf 1144052853481914492) (lf 1941693) (lf 1941693)) (node (lf 13490512009) (lf 1062947930162167856) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007368016167116) (lf 8117459193125526880288) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893321) (lf 116561319952468) (lf 10268893321) (lf 10268893321)) (node (lf 1466515) (lf 9371846801737359360040) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 5903588682303826657288) (lf 122609976631495) (lf 122609976631495)) (node (lf 1040503) (lf 8781541988576371720240) (lf 1040503) (lf 1040503))) (node (node (lf 86441664369572614550798358) (lf 1035935128356700206) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11585104751532957909018) (lf 9371972920119112007752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9298167940976811278492) (lf 891787501600555016) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1148555360443678942) (lf 990900778263347270) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 106115691421857) (lf 882803943993278496) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143297191) (lf 738675006653104154) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879587985) (lf 3539301) (lf 11879587985) (lf 11879587985)) (node (lf 1450159) (lf 9150341751067296202780) (lf 1450159) (lf 1450159)) (node (lf 14832738445) (lf 1062952878165819452) (lf 14832738445) (lf 14832738445)) (node (lf 1144045712696983726) (lf 1062937481580478496) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1270046982634954770) (lf 1026927927625547800) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 466967) (lf 7379562419573154644020) (lf 466967) (lf 466967)) (node (lf 14295834777) (lf 7231817306008113594376) (lf 14295834777) (lf 14295834777)) (node (lf 8523849851) (lf 8117450201319434911804) (lf 8523849851) (lf 8523849851))) (node (node (lf 1318945) (lf 878307492936286266) (lf 1318945) (lf 1318945)) (node (lf 68723839311925) (lf 9372081032898448162936) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144037465621479638) (lf 7231817308207136849932) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14167680482238421270592) (lf 130850474541136) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 10134560903) (lf 3506491) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 837761899331797032) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 87969520574496) (lf 1613893) (lf 1613893)) (node (lf 16712081577) (lf 8707755000186771390490) (lf 16712081577) (lf 16712081577))) (node (node (lf 14295670941) (lf 3359091) (lf 14295670941) (lf 14295670941)) (node (lf 1369129474381430824) (lf 9371846795140289593372) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1744981) (lf 1062958370958917683) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 8781532974780047196196) (lf 2007267) (lf 2007267))) (node (node (lf 51131384569883) (lf 1135014318951071772) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564823) (lf 9371810782835944980538) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 720650715760164872) (lf 16846151899) (lf 16846151899)) (node (lf 70926889558125) (lf 8781650081564498575420) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88521357631641) (lf 1035935129564659776) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021021) (lf 1112497968739041288) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450596896) (lf 8191093036038052151308) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326217))) (node (node (node (lf 92919001391241) (lf 3162439) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416524425) (lf 1026926277821235264) (lf 12416524425) (lf 12416524425)) (node (lf 1035945575462789314) (lf 1112519960850972708) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925347) (lf 7231916398394055458848) (lf 1925347) (lf 1925347))) (node (node (lf 14429642887) (lf 3539325) (lf 14429642887) (lf 14429642887)) (node (lf 12953460881) (lf 7379508364282998194206) (lf 12953460881) (lf 12953460881)) (node (lf 16443416773) (lf 135804584968272) (lf 16443416773) (lf 16443416773)) (node (lf 8389566549) (lf 7231970450385677025328) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684894365) (lf 954870334661230632) (lf 12684894365) (lf 12684894365)) (node (lf 12416622761) (lf 8412724209487914467392) (lf 12416622761) (lf 12416622761)) (node (lf 123709890978005) (lf 7231970428395444469768) (lf 123709890978005) (lf 123709890978005)) (node (lf 1139548161054703804) (lf 8707854102468317904964) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 123705863905425) (lf 1026937276360065108) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523358271) (lf 891811141905858572) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418382426180) (lf 8191237151226128269324) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162395)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 10773348927599102173218) (lf 1117018065000661092) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 70922862583857) (lf 98416626106394) (lf 70922862583857) (lf 70922862583857)) (node (lf 9003074083391570215076) (lf 1071933685718958092) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11745353873) (lf 3277149) (lf 11745353873) (lf 11745353873)) (node (lf 15906250917) (lf 9298023787849274884120) (lf 15906250917) (lf 15906250917)) (node (lf 1646729) (lf 882808889044140092) (lf 1646729) (lf 1646729)) (node (lf 140203907735787) (lf 891800695740088352) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12416393353) (lf 126456924602470) (lf 12416393353) (lf 12416393353)) (node (lf 11363716799950966136882) (lf 1080987067146305576) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711868629) (lf 7231754255613330292744) (lf 16711868629) (lf 16711868629)) (node (lf 2089207) (lf 1062946276331094064) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326811) (lf 1144021519413788718) (lf 122606352326811) (lf 122606352326811)) (node (lf 138001394393243) (lf 9298167937122211463254) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701911) (lf 1071931485487497224) (lf 69825498701911) (lf 69825498701911)) (node (lf 9408965512754617893054) (lf 8781713137456840015942) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1155205) (lf 3424565) (lf 1155205) (lf 1155205)) (node (lf 6912598055) (lf 756690508969213980) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 87966299349024) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023721) (lf 7305757414586021543962) (lf 15504023721) (lf 15504023721))) (node (node (lf 1812127763) (lf 3457383) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 1080962877084827676) (lf 12819243183) (lf 12819243183)) (node (lf 778321) (lf 107764152664132) (lf 778321) (lf 778321)) (node (lf 16175177905) (lf 792723699739787300) (lf 16175177905) (lf 16175177905))) (node (node (lf 120409073901723) (lf 1144021517937393688) (lf 120409073901723) (lf 120409073901723)) (node (lf 516119) (lf 9298023803242437673012) (lf 516119) (lf 516119)) (node (lf 16711950489) (lf 8191047997842755108872) (lf 16711950489) (lf 16711950489)) (node (lf 16980599019) (lf 891816085681651772) (lf 16980599019) (lf 16980599019))) (node (node (lf 35736342749209) (lf 1008913531397734458) (lf 35736342749209) (lf 35736342749209)) (node (lf 11658900736126696767540) (lf 806232303356608520) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1144036915530088606) (lf 8191048000041778364428) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3252619) (lf 1071977666184069212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 3309885) (lf 1630343) (lf 1630343)) (node (lf 10920724715757726105608) (lf 837768496401563700) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1459221260487139332) (lf 846766893926080548) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1117024664420122792) (lf 999883785980477466) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 954862087250788484) (lf 3375481) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 167130062790696) (lf 9371909845535072895004) (lf 167130062790696) (lf 167130062790696)) (node (lf 1531274456545771588) (lf 1071965570347876403) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2056419) (lf 8707755005684329529380) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569869) (lf 954870333990141982) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515577) (lf 1144046259230720058) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 7305649318299359805448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 891820483728162884) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 106113677910169) (lf 1144021520621748288) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953559197) (lf 990866690986631176) (lf 12953559197) (lf 12953559197)) (node (lf 15101304993) (lf 7305703363693911605260) (lf 15101304993) (lf 15101304993)) (lf 3260685))) (node (node (node (lf 7379382255801213173892) (lf 3244369) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1925295) (lf 131954818285640) (lf 1925295) (lf 1925295)) (node (lf 1035945575395639430) (lf 1112496871911751728) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 24428519524) (lf 7231970441589584003104) (lf 24428519524) (lf 24428519524))) (node (node (lf 31338296188937) (lf 3211649) (lf 31338296188937) (lf 31338296188937)) (node (lf 132504104607913) (lf 9150449838557864919070) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832804037) (lf 135805524607056) (lf 14832804037) (lf 14832804037)) (node (lf 7852433461) (lf 8707709976285125509168) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684861581) (lf 1035935127954047016) (lf 12684861581) (lf 12684861581)) (node (lf 12953526425) (lf 9371954901322555981888) (lf 12953526425) (lf 12953526425)) (node (lf 123709890928845) (lf 8781496930589865377800) (lf 123709890928845) (lf 123709890928845)) (node (lf 1139544861982818492) (lf 8781650085962545086532) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8264866511433774596240) (lf 1135023667417153620) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4228243487) (lf 135799081926668) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418382180388) (lf 891789697402585100) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3293467))))) (node (node (node (node (node (lf 286725) (lf 3473695) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1117010368419266646) (lf 1335331) (lf 1335331)) (node (lf 17114341567) (lf 1071955127001006092) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 891789700623810572) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 1548465) (lf 131956428898400) (lf 1548465) (lf 1548465)) (node (lf 44535120437257) (lf 98418102501424) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091621) (lf 7305793446681575456800) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10330428900450345598984) (lf 107212988088350) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 434227) (lf 1080962877890134056) (lf 434227) (lf 434227)) (node (lf 12618104419007622332438) (lf 8590590003) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 8191237171017337569328) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 878304193596047406) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 9298276011418640646208) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 8781532959386884407304) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138711704186634616894) (lf 999907975236288582) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1089541) (lf 3506473) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 1135033563021803622) (lf 125906229436579) (lf 125906229436579)) (node (lf 70922862567457) (lf 738678303241830432) (lf 70922862567457) (lf 70922862567457)) (node (lf 13208400242012120989734) (lf 7305631313796454940698) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 11678236816) (lf 3440993) (lf 11678236816) (lf 11678236816)) (node (lf 15906349221) (lf 9371657643955939688476) (lf 15906349221) (lf 15906349221)) (node (lf 1925315) (lf 103366106153020) (lf 1925315) (lf 1925315)) (node (lf 140203773485287) (lf 87969520812064) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12416458905) (lf 878287699444989976) (lf 12416458905) (lf 12416458905)) (node (lf 134702591025317) (lf 7084387489496965791790) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711868617) (lf 8707493781512778776584) (lf 16711868617) (lf 16711868617)) (node (lf 1693419988264583224) (lf 8707863098672456384560) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10671579287) (lf 1008913530995081268) (lf 10671579287) (lf 10671579287)) (node (lf 35738222026805) (lf 1144046261780856928) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202833862871) (lf 8707863076682223829000) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023808577) (lf 1071977664975962192) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 13221798021) (lf 13221798021)) (node (lf 11745419399) (lf 954848892573876252) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305052832) (lf 990890335050367008) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16711999657) (lf 882790194729222170) (lf 16711999657) (lf 16711999657))) (node (node (lf 1728659) (lf 3244397) (lf 1728659) (lf 1728659)) (node (lf 1564847) (lf 7896071240443822080028) (lf 1564847) (lf 1564847)) (node (lf 6510223433) (lf 107764153057348) (lf 6510223433) (lf 6510223433)) (node (lf 958547) (lf 846766895268331556) (lf 958547) (lf 958547))) (node (node (lf 981886983952621714) (lf 900827138327379996) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515687) (lf 1117024661063794740) (lf 1515687) (lf 1515687)) (node (lf 1117015867253129368) (lf 7231844327605877866504) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816699) (lf 891816088902877244) (lf 17114816699) (lf 17114816699))) (node (node (lf 53330676293661) (lf 1135014320964337722) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953559227) (lf 846751500763291656) (lf 12953559227) (lf 12953559227)) (node (lf 70925010329681) (lf 720652911562194956) (lf 70925010329681) (lf 70925010329681)) (lf 3424519))) (node (node (node (lf 9740061028098481635332) (lf 3547567) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342766217) (lf 131953476108340) (lf 11342766217) (lf 11342766217)) (node (lf 8412670170696942895236) (lf 98417297195044) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 8781650062872800903194) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080579607) (lf 3506553) (lf 2080579607) (lf 2080579607)) (node (lf 97318524493969) (lf 1080989265364287516) (lf 97318524493969) (lf 97318524493969)) (node (lf 14295916741) (lf 108860242059334) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056518695862450) (lf 1062939679261327396) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506840682651) (lf 1116999920575774750) (lf 121506840682651) (lf 121506840682651)) (node (lf 4362543145) (lf 9371846814931498893376) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 738665114269679624) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 891820486949388356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521223381137) (lf 1035937878545055816) (lf 88521223381137) (lf 88521223381137)) (node (lf 139100905971869) (lf 98415418540040) (lf 139100905971869) (lf 139100905971869)) (node (lf 8634112179769926238370) (lf 7231970430594467725324) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490067)))) (node (node (node (node (lf 1161947396767268868) (lf 3244321) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 15235063971) (lf 1035951072684589152) (lf 15235063971) (lf 15235063971)) (node (lf 12819226783) (lf 738675004706947098) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 1071933684510752780) (lf 15906676901) (lf 15906676901))) (node (node (lf 147336437276676) (lf 3359063) (lf 147336437276676) (lf 147336437276676)) (node (lf 1351821) (lf 1135033559599251558) (lf 1351821) (lf 1351821)) (node (lf 110514274869385) (lf 990890336124108848) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177933) (lf 8707745996286051516448) (lf 16175177933) (lf 16175177933))) (node (node (lf 1253527) (lf 107214867136570) (lf 1253527) (lf 1253527)) (node (lf 1482931) (lf 1080969474959999016) (lf 1482931) (lf 1482931)) (node (lf 14967038151) (lf 1062971569863491678) (lf 14967038151) (lf 14967038151)) (node (lf 16443547829) (lf 8117459201921619902512) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165847) (lf 963877534318641198) (lf 52229017165847) (lf 52229017165847)) (node (lf 67624193450011) (lf 9371909869724328706120) (lf 67624193450011) (lf 67624193450011)) (node (lf 9298167940976811344076) (lf 8191246156226359771144) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 140204578824383) (lf 8191345269503022563398) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 139654084452478) (lf 15369412773) (lf 15369412773)) (node (lf 96718788228421268288241712) (lf 846764694902824992) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040911015) (lf 8707583863400931000346) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879456909) (lf 3391845) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 7895963154052764991516) (lf 1433647) (lf 1433647)) (node (lf 15906480325) (lf 990895280101228604) (lf 15906480325) (lf 15906480325)) (node (lf 1080995317913796782) (lf 8781650066171335786528) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10404224882845128286226) (lf 900827138058944536) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16443154597) (lf 9298167915131978907694) (lf 16443154597) (lf 16443154597)) (node (lf 16711950549) (lf 6051225685288554807304) (lf 16711950549) (lf 16711950549)) (node (lf 16712114361) (lf 1071953476928258096) (lf 16712114361) (lf 16712114361))) (node (node (lf 14966579351) (lf 1116999922052169780) (lf 14966579351) (lf 14966579351)) (node (lf 68723570860085) (lf 1135043461646352504) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245099679) (lf 1062924287440945160) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889394241) (lf 122054381387856) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764803079) (lf 3522871) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 1134992877669023772) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 1062947929088426016) (lf 1630403) (lf 1630403)) (node (lf 16711983305) (lf 891797393983979546) (lf 16711983305) (lf 16711983305))) (node (node (lf 12147990681) (lf 3285391) (lf 12147990681) (lf 12147990681)) (node (lf 16040583343) (lf 9150449837458353291292) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 990900781685899334) (lf 14430150867) (lf 14430150867)) (node (lf 811091) (lf 8117450188125295378468) (lf 811091) (lf 811091))) (node (node (lf 51129505521691) (lf 1026927927893983260) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466535) (lf 8486367067296275890234) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 8191075019440519381000) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 1071960072789819452) (lf 2072701) (lf 2072701))) (node (node (lf 10625756967207516225564) (lf 963877535526600768) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021045) (lf 1112496869227397128) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555735073) (lf 8781370831999322030092) (lf 53332555735073) (lf 53332555735073)) (lf 3227913))) (node (node (node (lf 9740205152083657170948) (lf 3260741) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 101716705222793) (lf 1008908580776837178) (lf 101716705222793) (lf 101716705222793)) (node (lf 56630687899719) (lf 999897534573559844) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943843) (lf 738678305187987488) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (node (lf 12953460905) (lf 1144046257217454108) (lf 12953460905) (lf 12953460905)) (node (lf 14832804037) (lf 120954265763920) (lf 14832804037) (lf 14832804037)) (node (lf 8121131093) (lf 8707863092075386617892) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506572230797) (lf 878304193193394216) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120639529) (lf 8265105220901695832128) (lf 8120639529) (lf 8120639529)) (node (lf 1567320846489067548) (lf 8117360100739585015816) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 139104664395965) (lf 1071964470836330564) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 123705863938193) (lf 1144024269602144328) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592315) (lf 806241099718197260) (lf 4362592315) (lf 4362592315)) (node (lf 55531981545509) (lf 8707709956493916209164) (lf 55531981545509) (lf 55531981545509)) (lf 3473689)))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 1144037463741677664) (lf 55528088969251) (lf 55528088969251)) (node (lf 35738356260913) (lf 882803943590625306) (lf 35738356260913) (lf 35738356260913)) (node (lf 134706081079493) (lf 8781650055176219508748) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 13758603405) (lf 3539287) (lf 13758603405) (lf 13758603405)) (node (lf 1941645) (lf 6641530511643681980440) (lf 1941645) (lf 1941645)) (node (lf 1646789) (lf 1071955129416925232) (lf 1646789) (lf 1646789)) (node (lf 1957999) (lf 8191246169420499304480) (lf 1957999) (lf 1957999))) (node (node (lf 10805780617) (lf 117660831580246) (lf 10805780617) (lf 10805780617)) (node (lf 1482805) (lf 8265096200508301541416) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 6051162634893771505672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974951) (lf 891809491833110576) (lf 974951) (lf 974951))) (node (node (lf 10551960982613844549654) (lf 131954482987054) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819341499) (lf 9371981927318366765128) (lf 12819341499) (lf 12819341499)) (node (lf 9298154428528259072156) (lf 990866690986868744) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1148555360443678910) (lf 8707863110767084290118) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1122437) (lf 3326257) (lf 1122437) (lf 1122437)) (node (lf 2751782947) (lf 702645114417414168) (lf 2751782947) (lf 2751782947)) (node (lf 106115691323553) (lf 1112496870838009888) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 7305703371390492999706) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 97317584773257) (lf 3359079) (lf 97317584773257) (lf 97317584773257)) (node (lf 16040468655) (lf 9297915703657241051164) (lf 16040468655) (lf 16040468655)) (node (lf 15906480269) (lf 1112518862949941308) (lf 15906480269) (lf 15906480269)) (node (lf 16175194349) (lf 1071944680835235872) (lf 16175194349) (lf 16175194349))) (node (node (lf 102815008792731) (lf 131954482806808) (lf 102815008792731) (lf 102815008792731)) (node (lf 516147) (lf 8265006135112823734324) (lf 516147) (lf 516147)) (node (lf 16711852185) (lf 7305604282303086018568) (lf 16711852185) (lf 16711852185)) (node (lf 8389615675) (lf 8707746011679214305340) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022470681) (lf 900827140340645946) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723839311901) (lf 135800423866400) (lf 68723839311901) (lf 68723839311901)) (node (lf 1008928926708973726) (lf 7305604284502109274124) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 14167680481138641207360) (lf 8707863122861712195676) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 13355786375) (lf 3178813) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 864783497096069160) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042054213) (lf 98417029152800) (lf 55531042054213) (lf 55531042054213)) (node (lf 16174882985) (lf 8781541976481743814682) (lf 16174882985) (lf 16174882985))) (node (node (lf 810733705035399300) (lf 3391859) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1369129474381430824) (lf 8265096193911231774748) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 51132995625029) (lf 1062958375723958342) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007251) (lf 891802891542118436) (lf 2007251) (lf 2007251))) (node (node (lf 33537319477261) (lf 1144021518205829148) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023615) (lf 9371846811632964010042) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 6493992579054663139336) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492573) (lf 999902479959965756) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521357631633) (lf 131954483134528) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953559221) (lf 98415418146824) (lf 12953559221) (lf 12953559221)) (node (lf 15101321437) (lf 8781388846397831544844) (lf 15101321437) (lf 15101321437)) (lf 3178765))) (node (node (node (lf 110511187435657) (lf 3211591) (lf 110511187435657) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 131954281414720) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 963880284776317062) (lf 846773490995847216) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056427) (lf 7305703374689027883040) (lf 2056427) (lf 2056427))) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174817457) (lf 7084387480700872769566) (lf 16174817457) (lf 16174817457)) (node (lf 1745093) (lf 129749620490291) (lf 1745093) (lf 1745093)) (node (lf 8389566517) (lf 7305757426680649449520) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832378013) (lf 963877533915988008) (lf 14832378013) (lf 14832378013)) (node (lf 12416622745) (lf 1080987068756918336) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766869) (lf 7305757404690416893960) (lf 139103053766869) (lf 139103053766869)) (node (lf 1139548161054572732) (lf 8781641078763290329156) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 123708011454617) (lf 1035944475614822484) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341807) (lf 1112497969007476748) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382426148) (lf 8707745985290935238668) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195163)))) (node (node (node (node (lf 1335443) (lf 3326245) (lf 1335443) (lf 1335443)) (node (lf 10773348921001831055364) (lf 1135032463510175844) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738222010417) (lf 135800021450778) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892455) (lf 6051252716781923729434) (lf 1892455) (lf 1892455))) (node (node (lf 11745353863) (lf 3293533) (lf 11745353863) (lf 11745353863)) (node (lf 12685025421) (lf 9371846792941266337816) (lf 12685025421) (lf 12685025421)) (node (lf 1679555) (lf 1112496872717058108) (lf 1679555) (lf 1679555)) (node (lf 132507192090799) (lf 990879885126402080) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1253513) (lf 16107724944) (lf 1253513) (lf 1253513)) (node (lf 11363716797751741530148) (lf 9298167911833444024360) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430150809) (lf 7305541231908302716936) (lf 14430150809) (lf 14430150809)) (node (lf 2023655) (lf 1071953475720052784) (lf 2023655) (lf 2023655))) (node (node (lf 10805829783) (lf 878307492533633076) (lf 10805829783) (lf 10805829783)) (node (lf 12819325083) (lf 9150621006130030886998) (lf 12819325083) (lf 12819325083)) (node (lf 53332690001951) (lf 74775381278728) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841401) (lf 1062958372301406278) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074117765) (lf 3473717) (lf 11074117765) (lf 11074117765)) (node (lf 11745435815) (lf 810733704497758236) (lf 11745435815) (lf 11745435815)) (node (lf 106115288670369) (lf 98417028759584) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712081639) (lf 846761397710192666) (lf 16712081639) (lf 16712081639))) (node (node (lf 5570256915) (lf 3506535) (lf 5570256915) (lf 5570256915)) (node (lf 131404458762415) (lf 9150395794262824747036) (lf 131404458762415) (lf 131404458762415)) (node (lf 909393) (lf 135802840023108) (lf 909393) (lf 909393)) (node (lf 132507124990128) (lf 8117360116132747804708) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 837756402579759250) (lf 878288799225069596) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 319511) (lf 9371810779537410097204) (lf 319511) (lf 319511)) (node (lf 16711753881) (lf 8707556831907562078216) (lf 16711753881) (lf 16711753881)) (node (lf 16980599003) (lf 8117459208518689669180) (lf 16980599003) (lf 16980599003))) (node (node (lf 53328528793625) (lf 1026927929907249210) (lf 53328528793625) (lf 53328528793625)) (node (lf 11658900736126696767516) (lf 1112477078017802248) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1843297) (lf 8707556834106585333772) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 8781713150650979549278) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 3326269) (lf 13355901063) (lf 13355901063)) (node (lf 10920724719606218145800) (lf 864790094165835828) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125908377247941) (lf 846775147242684452) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080990369708572840) (lf 1062934181703188506) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 954862087519223940) (lf 3408249) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12953460911) (lf 8412724189696705167388) (lf 12953460911) (lf 12953460911)) (node (lf 1531287651155091538) (lf 1071965574978715718) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2056403) (lf 8781541981979301953572) (lf 2056403) (lf 2056403))) (node (node (lf 10478164998020239958042) (lf 963877533244899358) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4362543157) (lf 7822320312737077985344) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 738665111048454152) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 8117459212916736180292) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 123705863954585) (lf 954873085252239432) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980123837) (lf 999897532694511624) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095008) (lf 792710505600253964) (lf 123709958095008) (lf 123709958095008)) (lf 3293453))) (node (node (node (lf 7379454313395251101828) (lf 3260753) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1532067) (lf 1144024266179592264) (lf 1532067) (lf 1532067)) (node (lf 1646665) (lf 891809487940640816) (lf 1646665) (lf 1646665)) (node (lf 24428642413) (lf 7305757417884556427296) (lf 24428642413) (lf 24428642413))) (node (node (lf 10330428900450345598984) (lf 3244417) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132503030800529) (lf 9298023791147809767454) (lf 132503030800529) (lf 132503030800529)) (node (lf 16443482325) (lf 130849266335795) (lf 16443482325) (lf 16443482325)) (node (lf 16980582645) (lf 8781496952580097933360) (lf 16980582645) (lf 16980582645))) (node (node (lf 14832345229) (lf 131954482937896) (lf 14832345229) (lf 14832345229)) (node (lf 16711688377) (lf 9371972915721065496640) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 7305793433487435923464) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089087) (lf 999906878006476868) (lf 2089087) (lf 2089087))) (node (node (lf 8265006124671624773784) (lf 1144030866671910996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341855) (lf 1112510063635562508) (lf 8523341855) (lf 8523341855)) (node (lf 15906676963) (lf 8117459182130410602508) (lf 15906676963) (lf 15906676963)) (lf 3391773))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 1135024766928781398) (lf 2617548835) (lf 2617548835)) (node (lf 12819325103) (lf 720660606197432346) (lf 12819325103) (lf 12819325103)) (node (lf 125909316706469) (lf 990868890010124300) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 147336437276676) (lf 3473749) (lf 147336437276676) (lf 147336437276676)) (node (lf 1450125) (lf 1135030261064368224) (lf 1450125) (lf 1450125)) (node (lf 1477224663142154308) (lf 96765009854512) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175177957) (lf 882793493264105504) (lf 16175177957) (lf 16175177957))) (node (node (lf 1261038684137005064) (lf 107213659177000) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 483379) (lf 7084387486198430908456) (lf 483379) (lf 483379)) (node (lf 12618104422856248573974) (lf 12013535312) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549845) (lf 8707746005082144538672) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022454295) (lf 878307492130979886) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638710399003) (lf 9372062987713613070400) (lf 34638710399003) (lf 34638710399003)) (node (lf 121510330736797) (lf 882780302345797640) (lf 121510330736797) (lf 121510330736797)) (node (lf 115457138711701987074490430) (lf 1062958370958999622) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 872488965) (lf 3522857) (lf 872488965) (lf 872488965)) (node (lf 12148088997) (lf 1144040762276560998) (lf 12148088997) (lf 12148088997)) (node (lf 35737953509409) (lf 806234503990509600) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040911075) (lf 720660608143589402) (lf 16040911075) (lf 16040911075))) (node (node (lf 11678236806) (lf 3490145) (lf 11678236806) (lf 11678236806)) (node (lf 15906152589) (lf 7084306414808068325404) (lf 15906152589) (lf 15906152589)) (node (lf 1925339) (lf 103362079621180) (lf 1925339) (lf 1925339)) (node (lf 140203773485231) (lf 8191345248612301635616) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12416393353) (lf 878294296514854936) (lf 12416393353) (lf 12416393353)) (node (lf 16443187381) (lf 9150422825756193669166) (lf 16443187381) (lf 16443187381)) (node (lf 14430052505) (lf 8781280757807751200776) (lf 14430052505) (lf 14430052505)) (node (lf 1693423836756623416) (lf 8781650074967428808752) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 12819095707) (lf 1026927929504596020) (lf 12819095707) (lf 12819095707)) (node (lf 35738222026781) (lf 9298276029010826690656) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025162911) (lf 8781650052977196253192) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023611969) (lf 120954869743696) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 1008892088102420508) (lf 15503581351) (lf 15503581351)) (node (lf 869299194036617376) (lf 1112510064977739808) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16712081637) (lf 8117450182627737239578) (lf 16712081637) (lf 16712081637))) (node (node (lf 10403111059) (lf 3260781) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 8265006121918684200988) (lf 16040583343) (lf 16040583343)) (node (lf 184724396580936) (lf 135802840416324) (lf 184724396580936) (lf 184724396580936)) (node (lf 958515) (lf 8781496945983028166692) (lf 958515) (lf 958515))) (node (node (lf 1286173) (lf 954870333855924252) (lf 1286173) (lf 1286173)) (node (lf 1515671) (lf 1144046258828066868) (lf 1515671) (lf 1515671)) (node (lf 1117015867118911640) (lf 7305631303900850290696) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16846250171) (lf 990895278289190972) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293657) (lf 1144021520219095098) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187741) (lf 846775145363636232) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332689952801) (lf 8117288045344570212364) (lf 53332689952801) (lf 53332689952801)) (lf 3457287))) (node (node (node (lf 9740205143286557491204) (lf 3178821) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879653541) (lf 1116991673299042356) (lf 11879653541) (lf 11879653541)) (node (lf 8412670172895966150788) (lf 135800692539428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906726115) (lf 1062934183045595162) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838675991) (lf 3539321) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783057) (lf 9150611967044938924060) (lf 106114751783057) (lf 106114751783057)) (node (lf 1745107) (lf 135802974634054) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 1071946878650286116) (lf 2007157) (lf 2007157))) (node (node (lf 10537361549) (lf 1135014319085289502) (lf 10537361549) (lf 10537361549)) (node (lf 4362543129) (lf 8265096213702441074752) (lf 4362543129) (lf 4362543129)) (node (lf 1567320846489067604) (lf 7231916385199915925512) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 139105067049149) (lf 990899676335702084) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 106113677893785) (lf 131954818703432) (lf 106113677893785) (lf 106113677893785)) (node (lf 16980091037) (lf 135798813884424) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 7305757406889440149516) (lf 1876069) (lf 1876069)) (lf 3375385)))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 131956429316192) (lf 1368227) (lf 1368227)) (node (lf 17114325167) (lf 792718200235491354) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 76974404534284) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731940485) (lf 3408215) (lf 9731940485) (lf 9731940485)) (node (lf 1941669) (lf 138554572406908) (lf 1941669) (lf 1941669)) (node (lf 1646791) (lf 999895880608145456) (lf 1646791) (lf 1646791)) (node (lf 16980484325) (lf 882793496485330976) (lf 16980484325) (lf 16980484325))) (node (node (lf 88520954929289) (lf 107215269789760) (lf 88520954929289) (lf 88520954929289)) (node (lf 1532083) (lf 9298023796645367906344) (lf 1532083) (lf 1532083)) (node (lf 14967038103) (lf 1112519964743286878) (lf 14967038103) (lf 14967038103)) (node (lf 16443416757) (lf 8191246178216592326704) (lf 16443416757) (lf 16443416757))) (node (node (lf 52231030448159) (lf 1008913530592428078) (lf 52231030448159) (lf 52231030448159)) (node (lf 11585104751533025091634) (lf 9298167929425630068808) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8265136760400524181660) (lf 8707754990291166740488) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 140204578693311) (lf 8707854103567829532742) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 1135043458626453624) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241696) (lf 846775146974248992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 8781370839695903424538) (lf 15503777959) (lf 15503777959))) (node (node (lf 10805715081) (lf 3457381) (lf 10805715081) (lf 10805715081)) (node (lf 11142328850567662002214) (lf 8264898035527627112476) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 13758931085) (lf 1112510066856788028) (lf 13758931085) (lf 13758931085)) (node (lf 1144046262788374702) (lf 999887086797176864) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1270031589472165906) (lf 954870333587488792) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 9002857885867424759972) (lf 7084387492795500675124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101239449) (lf 6493947543058389352456) (lf 15101239449) (lf 15101239449)) (node (lf 2039993) (lf 7305793462074738245692) (lf 2039993) (lf 2039993))) (node (node (lf 14966841503) (lf 1135014320561684532) (lf 14966841503) (lf 14966841503)) (node (lf 68723570860061) (lf 1144050660901109880) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612319) (lf 5903651734897633214476) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926620958785) (lf 1071986461069115472) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9666409167489918369799) (lf 3359035) (lf 9666409167489918369799) (lf 9666409167489918369799)) (node (lf 22542605918217) (lf 810734804009386014) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 1062937480976498720) (lf 1728707) (lf 1728707)) (node (lf 16711983273) (lf 8117459189826991996954) (lf 16711983273) (lf 16711983273))) (node (node (lf 12147957893) (lf 3309935) (lf 12147957893) (lf 12147957893)) (node (lf 1450033) (lf 9298023790048298139676) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1112510067527876678) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 8191237164420267802660) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537051025421) (lf 131954482839580) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466519) (lf 1080969476167958586) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 8707583853505326350344) (lf 14832853147) (lf 14832853147)) (node (lf 70926889607277) (lf 103362683600956) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10625756967207516225560) (lf 1008913531800387648) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12685107357) (lf 891787497708085256) (lf 12685107357) (lf 12685107357)) (node (lf 70925010313249) (lf 7305649320498383061004) (lf 70925010313249) (lf 70925010313249)) (lf 3260681))) (node (node (node (lf 84122371432583) (lf 3293509) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416589993) (lf 131953878761530) (lf 12416589993) (lf 12416589993)) (node (lf 12027736550504451858438) (lf 1112511164757819428) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16846282987) (lf 8707601881097975398432) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429642899) (lf 3441021) (lf 14429642899) (lf 14429642899)) (node (lf 11879653521) (lf 1080956280149180446) (lf 11879653521) (lf 11879653521)) (node (lf 16443482325) (lf 135804450734160) (lf 16443482325) (lf 16443482325)) (node (lf 8121131061) (lf 8781650068370359042084) (lf 8121131061) (lf 8121131061))) (node (node (lf 121508719730843) (lf 878307491728326696) (lf 121508719730843) (lf 121508719730843)) (node (lf 8120639513) (lf 9298122889031309770816) (lf 8120639513) (lf 8120639513)) (node (lf 1567320846287667228) (lf 8707655911099364409352) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 139104127525053) (lf 107760730112068) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123708011454621) (lf 963886881576763476) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592303) (lf 846775145632071692) (lf 4362592303) (lf 4362592303)) (node (lf 59930162274341) (lf 7305793435686459179020) (lf 59930162274341) (lf 59930162274341)) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 1035953271707844708) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862583869) (lf 891811142845382682) (lf 70922862583869) (lf 70922862583869)) (node (lf 130307497435301) (lf 8781713105571002810380) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 918820095555379332) (lf 3178845) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12685025445) (lf 7084252369413516525592) (lf 12685025445) (lf 12685025445)) (node (lf 13490495625) (lf 98418102894640) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291503) (lf 8707755003485306273824) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12416458905) (lf 123158389719136) (lf 12416458905) (lf 12416458905)) (node (lf 33538930286629) (lf 9298113868637915480104) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101255893) (lf 6493884492663606050824) (lf 15101255893) (lf 15101255893)) (node (lf 974935) (lf 990888681219424304) (lf 974935) (lf 974935))) (node (node (lf 10551960982613777399830) (lf 1116999921649516590) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001528627387) (lf 1144046260170244168) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298167940976408625308) (lf 999873890375827464) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1148555360443547838) (lf 8781650087062056714310) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074084997) (lf 3375413) (lf 11074084997) (lf 11074084997)) (node (lf 3154452519) (lf 810731505474502680) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 891811143248035872) (lf 106115557171377) (lf 106115557171377)) (node (lf 16175128805) (lf 792718202181648410) (lf 16175128805) (lf 16175128805))) (node (node (lf 792721505079361672) (lf 3408231) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879702695) (lf 7084360458003596869660) (lf 11879702695) (lf 11879702695)) (node (lf 1062970472097415308) (lf 891820490371940420) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107185) (lf 7231916400593078714404) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120407194837147) (lf 1116999920173121560) (lf 120407194837147) (lf 120407194837147)) (node (lf 417831) (lf 1080969475765305396) (lf 417831) (lf 417831)) (node (lf 16711950537) (lf 693629114774667272) (lf 16711950537) (lf 16711950537)) (node (lf 8523833403) (lf 8781532987974186729532) (lf 8523833403) (lf 8523833403))) (node (node (lf 35736342749213) (lf 954870335869190202) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570810909) (lf 693629112828510216) (lf 68723570810909) (lf 68723570810909)) (node (lf 1144037465621479582) (lf 693631313797922828) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162371) (lf 8781650099156684619868) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3195197) (lf 1237127) (lf 1237127)) (node (lf 31339370061833) (lf 900812294115098664) (lf 31339370061833) (lf 31339370061833)) (node (lf 1459212463588810756) (lf 792723697793630244) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 16711753897) (lf 891797397205205018) (lf 16711753897) (lf 16711753897))) (node (node (lf 954848893111255172) (lf 3539315) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 167129056133160) (lf 8265105201110486532124) (lf 167129056133160) (lf 167129056133160)) (node (lf 64327672045637) (lf 1062958371697426502) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007219) (lf 8117459195324550135844) (lf 2007219) (lf 2007219))) (node (node (lf 51129505521677) (lf 878294296917508126) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023575) (lf 1080987068354265146) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 6936714436824497684488) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492541) (lf 8781713131959281877052) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123705863954589) (lf 1116999922857476160) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138589) (lf 74774777298952) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025212065) (lf 738667313292935180) (lf 123710025212065) (lf 123710025212065)) (lf 3195149))) (node (node (node (lf 110512261177481) (lf 3457353) (lf 110512261177481) (lf 110512261177481)) (node (lf 1433763) (lf 1135012668878323776) (lf 1433763) (lf 1433763)) (node (lf 1035937878814244998) (lf 846775148047990832) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 792721500716531744) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 16174686353) (lf 8265006123018195828766) (lf 16174686353) (lf 16174686353)) (node (lf 2007253) (lf 129754385449040) (lf 2007253) (lf 2007253)) (node (lf 7852564565) (lf 846773492338098224) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506840682637) (lf 1008913530189774888) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622837) (lf 9150593972437638709312) (lf 16711622837) (lf 16711622837)) (node (lf 121510733455517) (lf 846751502105542664) (lf 121510733455517) (lf 121510733455517)) (node (lf 1139548160517701820) (lf 990899678751719492) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 123708011454609) (lf 131955624009812) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228341791) (lf 98415686582284) (lf 4228341791) (lf 4228341791)) (node (lf 13134568224772871192612) (lf 8781532961585907662860) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244315)))) (node (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 1144039662764933220) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 70922862567481) (lf 990876586591281178) (lf 70922862567481) (lf 70922862567481)) (node (lf 13208400242012121219142) (lf 6493974574551758274586) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 95668115996806) (lf 3342685) (lf 95668115996806) (lf 95668115996806)) (node (lf 15906349233) (lf 1080987066072563736) (lf 15906349233) (lf 15906349233)) (node (lf 1794253) (lf 891816092325429308) (lf 1794253) (lf 1794253)) (node (lf 140203907735783) (lf 999887084515360800) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1515673) (lf 136352529252472) (lf 1515673) (lf 1515673)) (node (lf 103916265447589) (lf 1117024660258488360) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101255881) (lf 630578719991365640) (lf 15101255881) (lf 15101255881)) (node (lf 2023639) (lf 96765613834288) (lf 2023639) (lf 2023639))) (node (node (lf 12819112095) (lf 900827139937992756) (lf 12819112095) (lf 12819112095)) (node (lf 16845856923) (lf 9298194964217533874272) (lf 16845856923) (lf 16845856923)) (node (lf 69825498701855) (lf 8707854069482969071624) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841377) (lf 1071965571556163654) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221601413) (lf 3506485) (lf 13221601413) (lf 13221601413)) (node (lf 15503532199) (lf 837755302262030364) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 87968916832288) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175128777) (lf 8117414153830718210074) (lf 16175128777) (lf 16175128777))) (node (node (lf 10109185075051814371347) (lf 3539303) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 16040468655) (lf 8264979100320919928860) (lf 16040468655) (lf 16040468655)) (node (lf 778311) (lf 999906881429028932) (lf 778311) (lf 778311)) (node (lf 974965) (lf 8191147092427720228900) (lf 974965) (lf 974965))) (node (node (lf 981871590655615122) (lf 878294296783290396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 93696104730989123072213014) (lf 9371846808334429126708) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008923978503880856) (lf 8781343808202534502408) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980598971) (lf 8191246184813662093372) (lf 16980598971) (lf 16980598971))) (node (node (lf 53330676293663) (lf 1035935129162006586) (lf 53330676293663) (lf 53330676293663)) (node (lf 11658900734477227950108) (lf 806234502379896840) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 53332690051153) (lf 6936696424625011425292) (lf 53332690051153) (lf 53332690051153)) (node (lf 3514795) (lf 1062971566440939614) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (node (lf 11342766245) (lf 900818891184865332) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172896167502018) (lf 882803944261713956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1117019166727536808) (lf 1071941381092147226) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 954862087519273092) (lf 3424633) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11879702673) (lf 1080987066340999196) (lf 11879702673) (lf 11879702673)) (node (lf 1531287650685304900) (lf 1071965570952183878) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056371) (lf 891802894763343908) (lf 2056371) (lf 2056371))) (node (node (lf 10805813403) (lf 1008913529518686238) (lf 10805813403) (lf 10805813403)) (node (lf 3825639465) (lf 7896107289032050409536) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 8117306057544056471560) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 8191246189211708604484) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 106113677910161) (lf 963880284506996808) (lf 106113677910161) (lf 106113677910161)) (node (lf 139101174472861) (lf 1062947927477813256) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 8117360102938608271372) (lf 6913040483) (lf 6913040483)) (lf 3326221))) (node (node (node (lf 7379454317793297612932) (lf 3293521) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550791331) (lf 1008922874427998292) (lf 12550791331) (lf 12550791331)) (node (lf 44535120453701) (lf 891811144321777712) (lf 44535120453701) (lf 44535120453701)) (node (lf 200119438647396) (lf 846764696245076000) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 1261025489527685128) (lf 3309953) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 132504104607889) (lf 9371810767442782191646) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761367) (lf 130853897093200) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 7305793455477668479024) (lf 16712114405) (lf 16712114405))) (node (node (lf 14832607389) (lf 1116999921246863400) (lf 14832607389) (lf 14832607389)) (node (lf 12416524441) (lf 1117024661869101120) (lf 12416524441) (lf 12416524441)) (node (lf 123709890928797) (lf 882780299124572168) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023726687) (lf 1062957272789778500) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8265006124671624773776) (lf 1008923977362178134) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575611) (lf 999897532962947084) (lf 12953575611) (lf 12953575611)) (node (lf 15369789637) (lf 8191246158425383026700) (lf 15369789637) (lf 15369789637)) (lf 3490077))))))
set_option maxRecDepth 524288 in
private def p38831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a6c25781a11c0a16dc2da90ff0f22143c7a2911b00b20d64092843902e607f288dcce319ce029c16586a90d460d640929119892a1cbc2a3845d0cb10c7e87384b90976131425e85bd093e44647b08f5f1ec63d947ae85d109663a146f781a10b6e16d43c8850f063e028405380b3015e0ab477f8d7d004e02243ee88a1119220cc33e87ad05b10c7e65b8cb9001e0064023805100b235f41ac8125063e3bfc059843d04010c7e01380890fba1f5c45088eb11921f2c33e867b00d21d5c2f3824d04a63cbc18f8ec8a233439c25c84bb098a12f42de849f095e12ac7c68f8f1f22333c6fe8ccd1f26174474981a10b6e16d43c8850f22323cf488d808b0fba1f5c45088eb119220cc3e5867d0cf61eb42f3911d001e0064023805100b2362c1ac8125087208040598f0d223e44860138068a23f09341298ed7063f0c7c118511d8142029c05982ad05b23c3288dc4ab1f1e12bc6fe8f9322323cf424e8147223602243ee88a1119219ec2f384f500861254232511b804a00b40138ed71b160ca409184f501bd446624f87570cfa232445087dd0116051c0a7902b1c9d445e0d081a91c49445606b83d701b51fe646687f8a22713c40bf8590a223082c155510f864a08c2074c131026603a4401c803032944361058280a21700e403f510980aa123423b5107891e407a854c8c1119223a445087f30fba42a2882d0f70111440e08c910189ea035a87fc75b02b643f633e8fdd011543ee866889ca1f30c4c1888022a1ef3f7433e50f584a60862879c05b21dd43c605186a114f543be315848b08ed43b616480a6a1d703dc0e3807f049a0b6a874c2c90145439e25884ad097212ec2de849f21c643947bb8f5d0ba2437474450e5897216f424f85cb0b9a3d9486e8e8ea1c73df42e58f70a1c3228441950df833204fa86ec50d21b706842da50d9805e428a86bd0d504ca0d6286ac273023601fa869c0430956429a7fdc4b11ff543460ce819f06b13f1611c8fc4a19f173426350cd91422322865c04508c9432625385b4a18f1a6c25450538e36102c82947978e361e5a862c3d10e7e1dca861c039092e1192860c5d70b2542fe4348878a17b1f7c42f8880a177101422050b980d242de46c87cca16b23ac4615057a0ae0c6a859c6530a890e46183812b072142c6183839091eb23dc47a50af86a6111a856c1ef088942ae0f58444a143428404450a9810e000c097486991d621a2853c4ed08c142967ef87d4a147021c22b90a18fbe217c438509f8e2a3f1284ec11d00f5426e470883a909f23dc427509982a234aa41cd05906351ef63de88390635425e2fe86e4a12b03ac2648504a12741b418d50918e3616943cb83530a29417e82f831aa11f048c03d4841860e0fdc095871106de0394420508d8a1a16d2845c4e30dc942262018446a0df1c441b1906ea10f046406a5085881e1ab283dc379080a0bec22050138e221bb47eb8725111b41ec44648418326200e19f901310051f063e0884086370c1418d50838e361ce43c9508189ba41fe46e907d91da221283bd0770205210e19f8725108641ee47b88daa0e70db438890729047234441150798d161dda431c86311bf238446f50778f7e239283ac7390ee541ce12e872520e3208c46888e2a0df1c9418c906da0aa2372835c4f101b941a60e590678fae4196475880aa0c71c243ba5061880a111a3f5c8e10fd522ee46888baa0bf4164080505d91da1fa2469c7e702011f0e3e188d30d9d416e81d87e6a0b341543f4505790c241564768838a0a71d143cb50518f86210c19f48b591ee22d2827c1011fcb0cfc7f287e68fdb208c46887eca09b1c6c20787970f321b7c15c8358a097126c091807ea09311fc5e847ef8e721dc414f87748f7f1efc3f74d599aba11fc6ac5047861e1c6c3a286e4865f0c341974f079e0e1d547815045823a01fa821c3f520831cd41c7c307071d40fe2368d7ca07b22d447b881ea07723dc44650398e721e5268dcd1f1a3611fc68e50378bb604640ba8202a06b0824125477b8a9e04fa3bbc77b0da21dda224caa716060eac583444588920d0c222503396fe2eb43d08baea06305d4817c4fb0b1d40b60cd902b818604fa814c03f012d409e2028796a04b05c4811c03b012d4086226901f8a1a11d280ec8c520372364435501986a21102283c7170a0d405e259803b02fa025a7e7c03f1f9d0abe157833f202b20a4809c8e1108d11de2268476a0230de41bf820090572344415500f805a022416b900d8fae23ac4164fd38142028c03e807b01e210341bf8fd2a0170ad4356500981121eee3ec87bb10d61162803c08b0ada40163ed9003919a226a800c5ef08b13ffe2f7803108b13ff638286e49ff719ac2544ff98cca12a27fbc86f1037228440d4ff58aa21b927f9c55509513f6e0168fdb01113fc63ad867e9fdf00c41298481009a01a27f6c2b301453fae1bd84469fd3140c367888f1fcf23b446a487391d221ca7f2c8f710853f8e135807c9fc3104439c8fd4821f043c1ac4fdf91d21fca7eec8c911421f727edc21d0fb23f6646c8816914f22a44534fd78992140a7eac71b0b521e5a7e9c71d047e0d627e8c40b0e8a0e827e7c4af08c53f3638d86a91f97091c31a4fc981220aaa131c26f04c60d625cec7150e2e2e72593c3ed07de2c9a7e3c35d074a10b27e2c5df0c41) (ReplayFast.packedGroup 6 0x14405488c3014623ac1569175905a0b62803d0070cfa363c8b9c05122df02a48745007884212f446088c3118e23a447588cd0fe6202c4168859026204bc0e482d905b60f041c380bb046e0d7c15881030fd620a2727c4210f0e0614167917122de401c33e916d1b6a43fc72750079c023e3c2e69006a2e305540a58db4a2df45bc6da90fd1ca545be8b6867d1c02363c04587dd0faa1f5c01a88a111d223ac42d87f310160f0409781c9062a02e407b84f101b545b6460916b91d21fcc09882c922d30e14888c67122220a028b3c787030a06a43da91331a8e445c02882c9014602a46e19165829e42a28b1c8eb113145863c3818503521ed489991171d26230446188c702a623a447588cd0fe61f2c44d8131025e0b242b683850006001c26280690ce20a04129820b1cd5457e33886aea2bb20ec4708829056120ee423883b067e1afc18e514b89e2163a896c38515fb19c4140802109512a4e0308787030a1ed4167912d016e23ac4168a931d2e3804210815505b2022c15687dd0146228400c885b22912a4e33e9151118e370c6da88cd0842052c42c82c901462a3e00c91488f6b12f47cd8e9922ba395433e8421029642a446088c31c0623a447587f3101604bc0e480b901ee05f401d91528f0f1ed47a287b515fa453c6c9878715f92a3605588b9859202923c3c4bd09761ed48af8f9f1f3a33943bb914b0cfa02ac46180a5151e23ac15686a10d4620b45468a9305b20b5c11c862507e61e1c45c88f991c223e28afd13b22973e748a88e04a27702ac89a800f01412bf63da84bb1f32452c21087b515fa44ec33e88c7119a226c8af8f92a2773e3c2e6913aa2bf17345b4513ba2763e3a8aec4bd1f363e4433e85cd02b2231c8acd0030ad92bf68a58421097a1ed457e84b30a923e7c7ce867d118623ac41682d9055a4556053801b229b19c4254514b8f6a3a6a8a2c5490b6d2bf61678e9b08422bf4475882d05b2450e15690a7814a029c02880b695fb230c33e91448f6b452c8a1867d118e233444d88c311d620b416787b516de35d421182d9055a0294055844515f92dbe02880a901412bf641682cf08460b6415680a5014e02a400b801b1a8e174457e8d8b16d305642b64afd9a8e174425d8d8d0baa45323dad14b228619f446188eb105a12ec3da80ab0142029400782ad226a0b643bb84231e7e3cf42ec85cb150d1ed68a591430cfa230c4758879105a1ed473e85d10856131c16d847d090a094c7978ec31537112c257803f22a91ed61678445228619f446188eb10f2452c47d882d0976108c16d82d9049a095c15680a5014e005c007801b214e1ddc57e9159098e1ed45bc8063153614bc2918b6916de456e0759012a2b317442e58e92a14f23ec43c84bb097a12cc8ac84c708fa12148a685d5214e3d7a8a6c4b301222b1c3bd914d1d2a052c72851598b7a174474a8c3718723a642a484a90b6e16d4337866d0efa431c35285090f622e0437287210e0a196a8aac61308c5452e8a1867d119222843ee88c311d620b48aa914b229e34746ba808b21fe053c0a38d8b1a6a455e061877aa29f014405780a0a297453c028914b014d45568a1867d118e233442c88c311d620b425d84bd00c2453c8a88e031bce37fc21182d9055a029c00b800f0032016402b9149028e45546fe8153227a36d28aac1470bb22fd45f985490b6e1e441ac812522a713c406b5151804e44128a7c2cf016e02948a5c2ad05b2108c2158e7ca28712f47cd8f410846452c8a180ab0142003c89a8f8f0b9644ea8a1c4bd1f363d04211914b228612ec7ca82cf088a3a5c2e8913b14e2273c7c78093229b1524898514b9e8238048a288eb105a0b6415680a7002e00640288d8f004e02243ee88a110b645240a3815b029e3e3c3bd8e52a2930ef41c291478ce20a028a2ce010fae44b4045805102aa02840578e96a2873d0421184bb1f2a16f489d85d51f1d45060aa808aa2773d0425d8f952276051c0a98e53227f030c89ec555027d44ee7a090071c0215b444e889b1132228446688eb119220cc43e880b05b20b6c26382ad014a02a40558d8f2266018c0e8500782b6401a89cc09114ed44de33e8f94a26b12cc0558177012d44ce33e8e96a26316dc5ba912fa18e1af2896c7d7118619f46c78e012257009c0445129890a094c26382db21c221fa893c71f0e3616ea892c4c50b7a164c2c8831f09a64362891c49f223f1c7c38d85b2a1cf06bc20780a6a1c7124480f50dd893a04bc05c8e8b8416008a319c6b90d5918c60038068863f18cc318831f00b6127488d46338c6212ac86e831f097612f48798fb68c630c7c87384bb097a16f431885d10c66438c7bd8e8b00b643b47bc90e9096637cc24f80af03aa360c01380890fba2284464867d0e9a3e0627885909bf302cc663c2bf014518ce02d849d220d18c686e831f097612f42de849f093a3ddc6628cc71f023df4259805b1bf24474747850d203e16d42d9847b092206140d681af03521e2c31886331b0e0d6472580270292021c3ea84f1023e23a42a087f30e5a04bc37280b909a1447602d90e5834243b286ec31f097612f42ae85cb0b9a437487290e2a1bb016c86e849d1d5e446e244901ea1bb016c2de90dd21de3f0286ec49f21b90c7e87384b9097612f42de849f063e172c2e68f651f3a3e7c6738f9919c6)) (q (ReplayFast.packedGroup 6 0x20cc33d82d905b6179c2f782ad049a3b5405280a3035e06b4007801900b246641185123a22e128425e91231c023e6c04588b90faa06140d488e91ca61fcc164813101460e1400c8280a24707fc3ab91231d360b3c2109137888a2902891c5832246161c0ff8757097a12ac1678e9b0842464c45c8185035e06a40d691370cf6179c16480a3002e003c00c80592332036c07b81c91016204447588a10fae20cc04582db1bde09342f782311b9d4666186835906460aaa8c9ce0319ba3d8c04587dd11422324419867b05b20b6c2f385ef055a093476e80a5014606bc0d6800f00320164875c23106460d62262c4ab059e02dc26291931f0e37ec748815521d5464e25d8e951bfe3e540aa9192898b07fc26290dd9f0e1d5c7c544c5859e445c26280b700a2127c0ff874d21ba3a5c7008421011644943ee87d7114223ac419880b232f0b640e6918f855a061405350dd897a0b3c88b80b700a212ac0ff875721ba43b40c28e9b231e00dc155518f884201448c744c58956051c26290eb1f0e465625d8f94a1d70b3c05b8051232637ec7488f5b011610843ee87d7114223ac4648833101619ec16c85ef055a43ac76a519380a212ec74a8dff1ebe108404587dd0fae228447588c91066202c33d82d90bde0ab476c90eb814e00dc0c290eaa32341747c4918d89863e1282ec4bd09763e5a262c147059e02dc0288061095615740ff918d1f0e3a5c7008f610842022c3ee87d50fae228447488eb10661fcc40582d905b60ab40538185035207240e68e5306d6131409790d9017602f437984dd0206221682e8884a31b051c16780b7095612848c690dd03fe1d5c0a3805121da061401a8e9b0842463e702808b0fba1f5c45088eb1066202c875c1c9039a126c875518d859e02dc02884bd1bf63a447ad808b08421f743ea88a111d2232441987f30cf60b642f782ad1daa029c0c281a9041639348c5c281070a04c286ec2cf016e014474c8e031ec610848a087dd0faa228447488c910661fcc33d82d90bde0ab476e80a7006e06140d490dd1ca946262a490750b6d461e37291858aa619bc254518381ee035a8c0c211050145fe3c885b6a2fb38147ce90ff1f2540c62559030a2f712a48bcc4510dc945c66c78253051a3b6a8b0c16122c2025a8b3c5c10ad942a606d9007862a088271dc37908810e1e19180da83ff401c71d90a9070e07fc0559167033239340a990171f05459e0a380ab227602847c18017001e054c04b8e4d22c3127c09f41ff870e42a471d80ab03fe06140d081991f0e3e14726867d098623047c4878991d21fcc3c4813083ff0e1c8548e3b227602ac7c391611f0619f420988c7119a226c2b685bd02e207fa854c3871e7638ec1c390a91bf6459c0a7914f033239328b6c41305b1459e7c38dfb22a236228b2c019228d44de464916d114236d43ee808a9c770e1c79d9165070e38ec748842102b2051c7c391671f0619f401d80c30a9e231c0a188cd070a21641dd831520d544ce00790e89c770e1c8b28e3b226645c40c284211f0a3e1c33e88c3226e23ac726880b039a16f42e18f83096605b42a7914aa2e344cc210838722c245961c38f3b070e42a40a38e91084245c40aa81591c0237f433e80c30a9e230c463814311d623341c2882d10b20eec16d831520d600d40208d1d04a6373a71dc3871e7638ec1c391650352459e748814b1c9938ee71d9007870e3cea71dce3b070e45940c281a9226639341c39007226f108446088c3118e23a447588cd0fe6202c4168859113604bc0e482d905b60f0405c80f7055a0c5489b825322ce028c0078051202e036c6c5917789a615ba8b3c0a91b11459671d913308420e1c8b0d16116de36228b0d007118623ac41682db04a644de1468ed4a2670e1c7484e3ba152051c88b8e7d1bce05240ab8e3b1e7a44b60d49156a22f445c0d491711c4a053c6e15117828e445c6e1913f22e1445e0a3815502b6053c74991571c4942a61c38dfb070e022c3ee88a11192401e33e8f869ca3233442c4e4f90be1f7a549c48511f300ac22b485781ee019a41dc14f01151e1e07b80d4870f1e1c0c284bb097a0e1c0d081991f2e3cfc89b8e51118223a43f9883b22ca37fa41dc0ab0f1204c40a990171f191e261c282c90ce20a0400c80a2870f1e1c0c284bb070e3cfc7a08e7d035219f471d88c311d6202c3c48d7510ae379c01980a91076051c0a6809709663cf242bc14921511e2633e88c311d621e4416880b1e8a1744215878890773d142e8842b03990e1e25d83871d2a44dc21088c3119223ac450882d0fba0b64156883b1b1a014405180a9228237fa41dc38709763a5489b8421118623ac41682db1f2a45441298dff0f6b0a3476c43878f0e06140d48e4f15261ed421083870296394c72b867d0ba2230c475880b105a21e43c4c1cf05b6018c263438788420e1c7298e570cfa174446381cd07172334407438788420e1c33e88c311d6202c41681cd05b61744129828d1dbd0e1e21084bb097a3e7466b8cd30ba20734405881111d622843fa8857106623fc098812f07820b6416d87b3070e0e2c05d823704ae094c3c488f910751ed6727878703522a4c0c287b52266445c8b088c10a9212cc47487f3059244b409885d5028e452a727c787030a06a43da91670842393c8bb814b200d45de7298d350cfa) (q (ReplayFast.packedGroup 6 0xb3c22284b90f623a8421084b909823ebc2a484b310d606140d48e5d029623e43a688fb15f30ef409888559fbe215247dc385234d23e625988fa90d716dc57c86a30d4e275425447b18a9201b425982cf088a12e43d88421187e19f446188c511d62364416886b19ea06a467c81470296163c80b84d309f602a472288f91a6d44be240845699f3108425982cf19f21af40be8acf1286163c25487070cde1dca67cd1a514e933d6167882f15f316dc05280a7003644c48978af8987f12cc3a688fb82fa164a3d8c54900da0b3c22284c109723a947518757084619f446088c3118a231c47488eb11b223343f9882d11f621ac42c87b1030a06a471384b9187e12cc16d82d9055a405440881471a92163c26984fb1d0e23e624088f88f63152425985b70efa1ec439085490b6e0b6c16c824d055a029c00d84a9218e1a945c0865b0e0a4622036c06d097e12e47d68fa90eae43dc8d0406d898212e41678549235e10840368bf999ea33e470591410fba228441982d9055a429c0c281a923563972036c421098212e40368185035245d43ab867d1182230c46388c911d223ac46688a10fe620b442c87dd22820b6c16c8bf91b6e052c80ac23709820ef41e0830706be0fd409780bb202945d67078d091a0a46ac730406d88420b3c26084b9214e16dc156806d0eae19f446188eb22e901b67d98d070d4601b28d7cea11d4a37143ab867d119222843ee808b028e053c8968e26a35b112c24c90d2a357052c21091410fba1f543eb88a111d223ac41987f310160b6416d812f0262072411b83f501760dac80ac33f202a0ac286ed0dd0dc946a62108b6f1b2e0b6c129828d1dc5469e1648afc95f32be40dc91a581222b2a8d0c4bf097238248a08e9e9e7b45046db814b025e0f040e480b9062a03dc06c4ca18bce19ea262c1470296164c2a78e5a83ff23343e7406b898a3d040ff806b1e7a1d547a24c9f835244fa417c2ad05b101ae2628f3b09763cfc25e8f4303fe1d3403591230baa39f42598549059e164c7a28445085617440488a7080d7131479d84bb1e7e17540354325889612ac8a6406d85560b24338820b0502429c35781a91fa101ae2628f3b1bce12ec79f8549097a3d0c64f8ca11e8207fc3a68f4500d606848a785b722fe16d46ba878b004e02243ee87df1142217c4648833110219ec2f385090a1e1cac79785ef090a01b476184c721461a6c351869f0f5a127405382db001e006402c824d046217941ac83250dc91cae25591a080db12ec79f8549034216d43a684bd1e863d148a78d75004e02243ef885f1102143c28488710fba228441985b70f1645fc64f8ca1090a131c85184570f5a1ea425084d305b2164415686ad014a189c31681eb0dca0d643958b7e80d73d1479d8c9f059e39f4222842b0ba22dd415582c90ce2082c853828103523f445bd86b30f3a18f45bb400180da000403547cd85b61f3446c882ea343112c8d0858ca14700bc2c9858d028e134c85151a3870a0ee28d0c4f909d2464a448c8e11121467e1058230a1bb114433984a89cab19d433986e4898b07fc26290dc9023014405480a2898b07fc2628e5510223e728b8c2c922bd20463ad8f92898b13140ff874d096620440bb90c12322448e89a80ab226543062a490c0902312ec0ff8811224545560288033015201f2409c85f1025204625e84c503fe1d348aa81850352467c3ab84231d2e394c2e8814b19b62044450883305b6405c0549170a33f152425982cf1f3e111474d8ce319ce395c210814b233b05f42ca894309fa13ac8c9c4a922fb19bc33686e4a2ab07fc26284bd22fa1d5c7cd854922a945f62a4917d22ab12cc1649154a2fb12f47cf44c583fe13148be8e558eae1d647c74cdb88420732262c1ff098a336c72a919321b946661408019014d39563a685490bae05d42c94cdb83fe466426281ff21ba12f472a8cdb1f3644960d088b899b707fc3ab8e550bae06848a78e0519b6051c7c0c11903f539562eb84ab093e07fc3a68e551c023d840d080af005e363c0448f9d090a1f743ef84231142217c419885b10e20b6416d845708b20ab4126825309a6179c0538edb0b22003c00c814719bd39560ff87570bae127c3a680af1c0a336c0a38f8099b707fc3ab81a11b26022c3ee88a1119220cc42d867b0bce336c16c82db055a093412980a7001e006476f8cdf894208c418a83b9070a0a0266dc08b0fbe217c44085d7093e06842db81ff0eae12ac250874d083a0ea420a8cdb014e00646718f65090a131c89281651fa20a0266dc08b0faa23a43f987df10be22043ee88a11066166415682d704a20b2425e84ab093e06cc66d8cdf1ec603a42428e55098e059489244c583fe13148cc5117889600e424b8462898b07fc86e84c5059e12f488b91a11d2e38047cd842122821f5c475880b233e02dc8ce88b90ba206140e6519f9d2e38040ff874d00a2467a8d0c4c503fe1d5c8d0919da22e15240ff874d1d36381421091410fba1f5c45088eb1066202c16c82ad233a02928d0c1ff0eae13143a682cf016e014474d8e05233f108488b854922821f743eb88a111d620cc40582d9055a029c8cec185039a16f48cdc4f10b1913160ff84c5233343740ff91938976448e7ca87571f31131626284ab059e445c8918ccb1f0e37ec7488f5b011610843ee88a11192) (ReplayFast.packedGroup 6 0x53c8ab8e5c8fe71d5c33e915111961fcc419c85f10691fce5fb8147059e0b6415680a7002e04fc7e887b08bd3051c707814f187d10768a784231b3a0ed42118e0f22a23ec2074c003229e01ac25c80e91a3e36648a78d9d0eae43f2074c06b000603a42f484b9017a10747d18e0b01161f74450883310b60b6415680a70032205c8a4441d80d6000c07485e9017a1fcc3ab841c8bd312e425f85e91c123ea48a887571f5917a625c80bd0bae152489385e919ee382c013808b0fba1f7c450885f1066216c43882d905b60ab41268253014e3b94007801922921d343958f6b0902116485185e719bd17a62f487f38cfa230c46388eb119a20b442c82d9055a2a3c05345e9809a12e43a687571c1e341c013808b0e561f743eb8f6f114223ac240883310b61f2c851900900d20b647f785e7049a0ab477480a7001e006466f40e98006453c03584b9017a03a42f48d1f1b2a43fc6cc45e980d6000c05e84b9229e03a4211841d1f6201ac25c91511c1d107625c841d0eb63ec220ec4b91f4d03a621184b91b3a108c25f84b91f5a013420a841d084606cc25f84b90bae15248938fb11c1e34246828d0722a2009c045874d07521f7c3ea87d70e56217c47488eb1ede21c43f987cb0902115c03484d304a2164407481651cc102f625c84c11f5e383425f8fab0342453c6cd91510eae3eca001c0bd00d612e40018e7f097e3d242f4814710d63d1c2a484b3119317548a5486b828e053464f8e3c8bd301ac25c80031cfe3d2c2f48f47119212e47a384b911aa3d2a2f4c00300d612e425f8f490bd206a471e8185017a13047a68f4b0a9212cc435874d0cfa230447487f311f604c2435c0bd00d612fc25c80031e92152473f84c11e9a32a465282cf1e9e111421588f88bd302f403584b900063d2c2f48f47097239fc43588c98cfa231c466889b0ada173c7a7486b897223522f4c4b91cfe13047a684bf1e920b3c2a484b31e9e111421585d510d502f603584b9000639fc25f8f491bd202f40a3814902ae38f48968f46817b01ac25c80031bd23d2c2608f4d097e3d2404587dd0faa228447488c90fe619f48ba8185035238f40978131017602f42f48af99e8e23563aa8f4e8f630aac1648671221917a673f808b0fba2284464867d0e6a19ec378874d0fae23ac40588331946329c6548ca50a923d3c21582d905b607340e4823707ea16f41b5833f0e56211479888ed0bd201b646a86ce800701ac26084bf097201b43d880031f423eac7d48e9f0eb60564210867d1182230c46388e911d623343f9880b105a216444d83c1077a15bc18a84d32262061467c8bd680071ec4036806b098212e416780031f463ebc7508159084240540c281a91cba457457c8385059219c41408811051a00646cc8ee50146094c0488093234e16bc35986af088a1904553515d80d612e4001806d102e3e8a80ac4b9202a3e8a89cd139159d405625c84c11f5e44c4750842102b240541de885d10be227c2b685cf1f61405625c88178eb23ec2001c7b100da01ac40b800299f300ec0b380c301b9205e40b84b9035233e40a581591cb133e640b81a9030a12e467c867d1182230c46388e911d623343f9880b105a21645ebc42107820ef426084b905b20b6c0e482ad102245745eb90151a6d45761af83f5046e0c1407c825322b90b5612682d4902f12e440b8147029605648bbd13f1cb133b600b8144902f108426084b919da205c25c8cf98eae1d6c7d34ced96de10847d28d9b0eb619f446188eb105a0b6c129828d1dcd205e33e88c7119a21648bb40038f6201b403584c109723a74751875b0cfa230446288c711d2236446687f3102e216444d8ced030a06a47138153026204bc2b783850172002c00184d300760b24338828110220a3400c8d491cda028c129809104320c5406e4ced80d612e42608ea300da3a7467c8ced22ef0ef4898c3851e7b0b24338919899f3051c0a9913f1c4d33b603584b917f3108c75247b180da01ac25f84b90f623e8470490ff1f511ec603584b900da1ec421084c1059e2fe403584b900da1ec48988421098233e40c281a9030633b43ad867d1182230c46388c911d223ac46688a10fe6202c42c889b0fba45dc79e4ced99da33a470391ab1cb133e603584b9098201b467c9175859e450616490a6900f22a4403513182aa05647034cf99f4a43fc70647b19d423a7487f8dc480db01ac25f84b900da16f43d884b319f23eb47d48e9f0eae108c33e88c311d6202c41691a9030a07340a3814b1cb6153c061803b09e2050c2ca80dd218b1c248624cf98baa01b261fd1571cc123e6259919c8f6316f447c84b9059e46bc2108c3f1c1605543d89140987f12e426085bd11f246bc21082cf187e06140d491750eae19f446188c911d6228440587dd2282336c67ac14b1b6d30fe22290a7187e051c0aa814b22ae36da61fc2c91f661af43ab8acb0b0a2e0247cc4bf09720b3c7048e9f02aa10848d087b18fba1f5c45088eb1066202c16c81cd098b0ab40c290a680db01ac03684b3059e111425f84b90f623eb47d48e9f0eae108c33e88c11186231c47488eb119a1fcc41688592352061447c81470296131472d854f0186163c0a18707218923e625f84c109723eac1de83c1062a23e42a78e5b025e02e401d817d01ba15d456748f9870a12cc8d347b180da)))) (q (q (ReplayFast.packedGroup 6 0x6847a44601841a18028dfc2b50d5d45a60af902aa0cb17642da48d5a0ca3d1c04288d5034206647a48e3d098612fc0a88f4d1e76016c04581991c7a06143ea8fdf02620b246fc916891ab41947a38f4b229e35dc46a9150a37b0acc05251bb8c5a1ab230cc15f21a9181e30386190dc946e63139046a36f125422f51b5801608728cec041233946ce013808691f3045447c5065a36606847a484c3097e41947a651818956010c8c051b397ae3bdc001805b014e46d42eb91b2a36b016c05388f723673d2426182c91e9946c61318300822f18ac35641098212045c1ac46018c02189c2f251af816646ae15f80a4a353016c87450d780b6029a86ac0c301ad092e316824aa12b09ac03f506f8bae4512832cf3b20bb016c804c62b1faf123c23b426d8c5611da130c26104da0d627e9c05b01413f1e25591a89f8b21dc26c4bd78166029405082bf00b623fe7a684c11e7523de2a4908c91db016c15980a691d70c3c86e48e9806a435a470c0511fa523660179008908306d442048d78dde41ba468c03521a922be38b9094915b1c547e246238e2a188a312c7150c49187e38a861e8c431c543104393860e0e4a281c7170a0522a638b8fd68e4f1c4439347238e221c8a392c7110e49141638b85048f0b1c4c3c24319860a0c6218ec305063922861f68fc69127057c5eb4865a0ca217e25c905c904f219441347f190ca1fc23f1c8e10fc51f1647087c490bb217c42e481d90be207240ac8eb10291f2645487c88f7322a43dc48899152224a43bc8a911111ffe45487fe809f2344027485b91a222ba425c8d110ed01b6476806c8f8f23b43e3484991da22b23fec8ed0ff902fe47b80be900323dc4004847914223fa422c8a110b5003646c800c8f6f23a43db46cf91ae1b3a19fc84b067d1f96424833e8fc7211c19f47e1908a0cfa05fc7e1017d1f263f280be8f8f1f8c05f404f8f8e013a3e2c7c5009d1ee63e4804e801b1ee400647b78f6e00328d4c03908c5430e22590c2a0731c6c81c50cb8896432a813c71b204d11ee226847a88e7113423947938e361e4a3cdc71b0f351e5638d879489a3113c2684461889611823ccc71b0f313f2e38e8fca8c6b1c7431a4479889a11e223ac44d08e9179622885e488bf112c22f44678896119a232c44b08c9118e22584628a2b1c7c28a4b9d8e222e727e7c44b1f9d469e05982b3033202928d2c0b32343016c7f6427d803a09f40a1519d86b2045c19180d4a33321a43e550a38a9a428a869c44d0912434a817c4ab205d464615b8358919f228446751898bfe183c3725181889613b423350db8a92175c86d517788961254869515d816a126c8ae5175805e17bc804503da07a096280ec459203a19ea3e9c85f0fa545b622590d2a2d705943bd515d8246020e13880818102003c041514b8e0a1dca8a4c44b095613b40228460a27f1d6c2b65131809a44827f3c33f0d9e3f9c422426984d20d62897c0590596028a896c37101a9448e1bd80d4a1ff06941ac50a38a961b92832d191097e13047d55015893601ea67ac27306b12136426815519e921366e2814f1c4d203e19f886510991fd647587f483ff074400081ff101d3f461bc843e9d0319cc8c04e3f86b2016416080a69c43074444cd065113137ae33186610bc618d26dfc6fd0ee536c67108dbf1b6205346f54e219c4205240ab8e3e9c433a040a88e209f031f2c3ebc8eb0fad3ce6215875514ed3cce22784a89cc7112c02284629c533ccc3aa8f389b8f152427d858c9b770a046dcc30f1fa123364e789db0f46275a44dc89b119a21b2684c75722a1337e00b80a0987f30fc70881531b7530fe0a7815b1cc52f5e0cc915695f31d6c33e4a8fa01a0b62546c2c506b123ee02888f9806a01e21d0c30f08120e82461c8c302aa052c0ac8db89187230c0ad81531b5d230e6e3814f1c5121ae3ad8a7690b302444874835814a1a8c2db47f38b9e15b23efc30f07411e262e78b788bd30c5406d40bd88420b62035c6750dc9000e03584c1097e12e400180bd1e923d2c7a681a10bd21e240a384b9097e3d240d0914f1aee009c8a880890e9a1f7c42f88710fe63d1c0a8913f1c791fce25c84bf1e9206848a78d7709823d346548ca50bae152439585911e62134c89745e980d612e405e8003097e3d240d084c11e9a3d2c2f48789951a37a22f4c4b9097e3d240d0914f1aee454457c874d097212fc7a481a1229e35dc2608f4d195232942eb85490e563cc424090d909a605d42c8441d82e23e02074c423077902f6001806b098212fc25c80bd01d210740d081991f56396c89181531f41107603584b9000602f4055913b098203a4050800f002e458445c8fa502a6397a074c003017a02ac03584c1097e12e40748185034206647d58fa91cb6448c7d0875b0cfa1e2446040e9800602f4055806b098212e405282c90156028405282ad00ae016489d8faf19fe340c7d2875b0cfa230c46388eb119a20b444d856d0b7a0b141ac916d024a080205ec00300d612fc25c80bd01d206140d081991cb638240a782cf011645ac3ea40e980d6000c05e84bf0972453c07481470bd2107468f814f22ae34da2f4c5e91f42056c70445e9828e17a47038153227e36da2f4c147029e056c8bb441d883a051c2f48e09029e455c72d45e9906a175c2a485b70fe617a241ac1471c16) (ReplayFast.packedGroup 6 0x47a2929c26d09863d32927c343036148f60c5812ea3ef3d1c8fb8481249d47de7a38de922da3cc48fb91fd22ea3bdc1448f4aa3ef3d1c6f48ca519523b148fb8e3d0a9e48f40a384f10082030c81580d7028603740d381a5023e0cb41ac80590412008c2278451093a1b9439f8594a47b013401390d9010e134c3ec90b700ce03dc0209252a3ef37a40268027010639fc0a490d9010e1f543ec8873216e406c898806708b20dac07c86f723ee49c205fc0bf247940f61ac88bd823e0e1a05fc0bf1aee1254798847d010639fc6f4815721b2135401380870fb2406c22c90b70faa21cc651804d2262019c07c88eb025240f410a87b70f921f1c45e888f23ae130445651d788de12fc28150ff897e3d2281ec47d017e12547988ec5051e0e32475c38d1aee37a44758ec523fa0a2477b48eb9c7a15740418183071a35dc6f480271cfe055c04387d9216e013403380f721b2134c3ea8fdf00820a6c06b80b7002e02e4097818501410e366bb8de9004e020c73f8157010e1f6485b804d00ce03dc898836b08d24364269901b08b21f544398ca519523d2c8ba8ec5207a010427f824f0186036c19184bf1e9206a42aa85bb028a0e3420584cb80ae01641ac438d9aee37a401380831cfe055c04387d9216e019c07b80f5028a475c6528ca924ce0adc053424f9bd2020c73f8f4b22ea3b14020802702ae021c3ec90b7009a019c07b90d909a61f547ef855d1c7a060c06b80170172130409781331e9a06141c280a1014e0b7c3d84189834e43fa05fd23d1e8e35dc6f480831cfe32a493984b1017e051c0a48e3d0a9e030c27892410b1e050c2ca851f0ec6134447540bf9aee49cc026847d1bd2009c0418e7f1946329c24a8f3121b2021c3ea87d91fbe42dc80d913100ce11641b580f90dee47dc2f6824f042a1edc26584dd11061f0c05f905103120e3409851f79e8e329465491f6910f216c44352739e8e11f40418e7f1bd232946548f4b24e6051c0a48e3d0a9e030c81584f1034e069493a8f3122ea3b1402080d7023e14e41ac858f00b2082424e8022a4eb13c4021902f0a72035a939cde91e96013423e8027010639fc04387d50fb221cc85b901b2262019c1b580f9092a3cc48ba90d908b21bdc938d03d24df12fc936503d88d211bc2608003047240f4456526d8992140c26e907d111d49ae25691d8a4d312b48e45267873a0d62932c11f01b5498e00c8230a4c3414440f825ca4bf0e741cf8794a4bb1abc31b86b2a4b7030c04387dd103632946548205043e0c5406d839d041e496608f810d06b1495e305845ea1ab047486a5255806a4112929c16b21a94946085835880bf017c1ac524fa2da3cc2926c0c3006a49262789248a49700d4924c11d01ad491e2289202a48b1424268524389d61342920c4b10ed213f42ca4ff38cca3fca91ec48f1e7548de3dd8086a3bf19c47f948ff8b82159a46ac0ab2049020e46a829511fe048c47f923d23be3294654808300a202bc040827304ca48da91fc2110bc902d627f84d30a85020e05a8082a47b126c47f523b81aa1c3c06b5239a0a21f9c0825237a1a2027c91ac1f92467100422052318342453a917c0af225e43448a7522d815e48ae02890e8a45313c406c522786e60cba912c6690cce1b92911c0d501ae1c3c19752078e9a159a47fcde91aee23fc90392219e76113402d91e988ee18ac8f48f4ca437134c22a9007a00e036206fc0df0431481e90d8ef711aa398c79891fd240d487e33486670241487685186e50cd212a28fbcec523ee484e35a86650c1a484a90dd21b234a3cea90dcca9194a235435d920923ed48661648280a42f112c25684a8a42b1bf43ba51e38ab20e7c0a1510180864402731c4ad23c5185e2568616822f199435a81168c2f185c73148ff891e23fa06fc31501b3037c00880d8a4271804901521184a6483e8958f81224148360cc80a6a417155c37248ff9bd235dc01388d5194a32a479d84951e6223fc35a920724123bdc7f78f810111482605991af057e44bc0cf819d21a2098c21e8300a40f23541478ec4a40b22dc42485f4a40712c43498f338ed21d8c8518f330dc948060cc9168a3ff12c430485fd2146164c2c78763211547ee8fd8086a3fb3fbc7c0912aa207010c88151fb8fb242dc03351dfa3be02bc028812323f6126c8ef51fb806a01ea8fcc2c923d5477e0b88d77028e23546f480270cd60a241478ef71d8a094c04687dd21c2477c79d805b23ca47aa8efc147004e02343ed90030fb242dc12988d51fde44c4798847d095a182c22f84d309da3d1c8ef91f789823d328fac2ad201d477e35a91df0d2547ce3a68692a3e31504321853ea3df011430b8466a3db094c80751eb81460754053479b88161d143cd50978c12425a8f4d01f09863d228f3c8bb0fc9479615682d6a3c7182c27a845ea3c3028402b8358a3bf1d342b7412189ca13cc372410f8242043a8eece4f010d476e23e908ea3b300e427a91c697af1c1c3ba48d591aa37a40558bd6a38300ec06e4bd797ae47040d08f4d1e920b2425f80a300b63cea5ebcbd71fa6475e0018ef6a3ab02ac80b47498e920e828e9c5db0b2547463aa8680a39f18ac23951cd862a33e28e5c46308c2139438585ff0dc9472627a8460a38f125c23051c580aa008a8e1c7550cf946668cc8458a05312bc81451c18986)) (q (ReplayFast.packedGroup 6 0x4a7e27184ef24494a76013929b82ae021a94cc1510ad1159e8018566a05b057c81652978e32196a94ac61323014a4e3059180a5230684050528f808a184c233528d8cd2199c27c84e90dc94a2e866867a903b20744654e419c82327c7a85289804e3f7633d8fdd01114a1e25c84bb097a39f47a18ef51e7e46be0d091aea50306842db525380624006800886f219a499a911c62f06b1476600b807ea33312bc8ec50158cca1aba7a4c67124313cee08f80d69e63093c0324ef78bde094c22c886f10e2206c3e9821d001201a2652c48100564662041cca500b6020c7a4848f24a535de08e9014995303dc06d4ca581063d2425f8f3a84c3182c24a8fce810735dc871808304c20a547a54b6f99ea01e2130cca9010635dc9118ca516de06b413092831ded35de8838d769d8b0fd41574d779aee3d2c14a80829aef4a047988ec51aed4a160d680a09d8b3cec240802b01060a341438ec523323bda941c677000546667f785ef233119d62a98674a503020c93fc03b095e472293ec553095149ee01885ef08b549de2888474a30700ac22b918300cd496e286848f239d460e2699182a4a3213c1c748c98a9205f446451c9892a4722651c4f5194549265b7840d1021488e0d78b6ea3cb124447051aba356115a470c05508ee238423a50e380aa113487151ab9136144a8c8c3630e4545ee2c9858f0e0e1cec37246a58a9214342ea847b0d4a16ca883c05b1e8f11348834e7f8e8a102c3ca46158812050a301c6030c2a1b9271ec0ad235519d633a84a89bd313b4651c48908c10e1e3098230817f00fc25784ed092a1182041cde9017e020c73f8387028e05240ab8e3d249a3d1a130c05101621f241309190870f02fc01a8de9194600b4028917b1dee021c3ee87db21c20e2c91192491e8e047424d838700fe029c12691e4a493030c05f80352491488e6518de9005a020c8bd80870faa3f7c05f80350426014471e92510306047424d88d124b6488a928cca31bd200b48bd80870faa3f7c3ee881b194637a405f8035005a084c02880831cfe0474278849b11a2496c92880db00160814197923d00461c247a4849d094649d62ea858ca4b702fc028849b11a200d408e807f010639fc6528ca90172030491e8a8d19ea3d240d790a6a49305ac9245251806a04742789221893601fc06d91f7849a47a618a8218a323046c47d517b817e0bae02882ea870f02fc0288ca5195206940d3838719ea03dc03f4cf584ca33d2093c12724a143fe093811315191d8e3b1922522f542a62a48ffa8f9302843e480a2a08b11544e850078d7a198a651cec5194602fc7a6c03700a209ac8224ca785960b341ac4ca3893602fa546c2c1151923ae0d681af06b11f2620691908a27170c2b442eb81623fb2104c16b0186050a07dc51309a102fe6bb80bf041203ec7988481244103ee10480fb1aee47dc05f844b05d63cec02d901f1e92130c8778f4c871b0c9c1ac42eb889637a401380831cfe055c04387db07161f7440d8ca519520bac27a804301861184232849f0bce183c2ff838d0046015c02c87c7070e05141ce8359023e1cbc2a1839f0dca142487f47c781ee018c854438d9bd2030c01380831cfe055c04387db07161f7440d820524b608740a28063070f020c73f81850352072c2e18f4885d701346f48027010639fc0ab80870fb242dc3ea8fdf0fba206c2ae8e3d030613d4021846108ca12842f3824f00ca094c77b82e50f6e04cc102838505660a02172c0b90016037418a821e849f03dc0319006841302fc9108de901f6020c73f8d77017e47dc1048f3122ea3d2c0138157010e1f6480d84590bce115c26a90b70faa21cc651804d1fde44c447580671dee093410a812901f21aec3db865d0f8e187444791d6841337a401380831cfe055c04387dd219a13d4021926908ca32847a540fb9bd235dc01380831cfe47dc0ab80870fb2406c85b87d510e632946518ca719523b14127812924ea3cc4104800f0032011c02d805700b23cec2409131071a115c22c8067049a135c26a85e701f203ec11887c906461edc1ac82350bc20fac2fa885b0fc9082676292751e6235dc05f91e91d8a49d4798824f1bd235dc01380831cfe47dc0ab80870fb60e2c3ec901b017e3294654845708b2134c2f380c3008249dc79d844d203e11d40118f490a2208242e183871fa6029c05b82bb05d60b9493cc3590e5e198a1c3c041018606140d381cb06b203dc1c352779d8a37a493a8f3123ee020c73f8d770082093c061802702ae021c3ec901b08b2115c26a84d7025242dc3ea8873017e328c026806701f20e347a587c90f6e0814011891111630a6c05b47c98f921f1c458888f0bea177c8eb438d8cee0e32939c2250045093e6bb91f7017e093c30b8f3124e6016c79d848111d549ce05f824f0c2e3cc46bb91e9017e093c30b8f3123ee157404181831c7a37a46bb80271cfe055c04387db07161f6480d87d51fbe115c4a284d3008249cc7a4901f11d63cea127d1f7017e35dc93a8f3124ee016c79d8481049d49de93b91e9890247a479d52778aba020c0c18e3d1bd2009c73f8157010e1f6c1c587d920361f547ef8457049e25142698f3b203e01049398f48a4eb02fc27a8613219549ce0418e7f0b86062c91e81cb24e302e48c152678bde19ea8fbcd77017e47dc91051e9889a) (q (ReplayFast.packedGroup 6 0x41fc2704fe782aa052c6fa8cf91c912cce29c8b329f7f08e47a5c5df1fcd2d7e0a492d096671bf43b687050ed21c24038874d0e0e04740f98a490b7a15742ea8523166610945aecb5d01052cce07b8b331e9636647d4802b16be3efc40690b700ce12047c3930980b611d27dfc1cf03a2062c0aa8e5d19f2382a5afc047009a11d47c34b5d89763d42599c0f70dce2ccc7df84c710fe220442388130f66073c17b844516be2d74840c5a11f8703ac9364fbf890a2d8e25d8da496671b443738b33090a11fc6c78da50cc6196431587931b561dfc5c182f908892cce599844505f2198a599cb5f16c62ccc5ae84c906c63dfe84092bc9eb32b04561845515913cae1bd8442949307cc5248ea09de314e422f4e19a16e21ec2634a4983e612ec2ea8eaa94770bfc33146a5842e0f02038c769261201c408e8dac80e31a942c0930900e21db43b487090e0e1c1451d8e191f6229242de80f701121f643eb90b710f24c940268f9d154e3dfc733c48908bd2a9e24284c69477161451d4a49804a00ac98f8f7e947728ec2ed8eb294773d640d9930f147602b4795844508422adc5648aa7042e4c5251dc28d149228f451d82171de11a96984876d0ed21c24383870526421a9498b8769264236b47d887050e0e1c243b68f59261203dc3528e671d66009c0aa808d0fb21f6c85b838b264a011c0268f9d1fa606140e585c71e8e3efa733cfc3096612ac70c8f7f004e02243ea87d91fbe42dc73392f89f87405c70c802701121f543ec8fdf216e399c03392f908fa3f0a733c007009a3e747e981991cce053c9895263801e498a352cdad01ee3d649888e19004e4c9c7598155011a1f6c1c586a50a92153c7df8e6703164c8a352cf591c323acc0aa8dad004e02343ea8fdf0fb242dc9948fb11c3236b4352847d090a3f0e22f8f7e8d4b009c0338047009a3e7422684a9097612f47df86a51f854ca66d684ab1f6202dc7bf92f9008e001c25d84bd1f7e3f0c15f80a7030a06a40978e66a64f386401380f703ca07647d880890fb242dc993858f09563dfc97c8047014e09e479e84bd1f854c9e7d8854909763efa992d2f900ce3dfc23e930aa6234c4407b8f59261e12cc01d817d19f2163c06e8e670a9202e47df923d03163f7c40493238396171c7d85321823a4c2298fc4ab08cd4c2638487072612036298ec2f308894c263b487070dfa1614984531b8082036c98cc01d04614c5e80b8e18a62b0a347785313809a3e747e98185025d4c262a3848f1f3a12e47d840718eda1da438487070e0a1bf4984931300e2405a989c6fd0e0e1da438493091c324c546d68027263a093404387d50fb23f7c85b931908fa4c4c89053158e0e1da4384876d26121bf43828071006a036c00b8d7680e34c546d6807700e211947bf931726364c760a380d8a6374c6c0578eb2a63709347ac82711e56108470c802f010e1f7487082db1e554c5e0be80d8a62b46047bf802b262a1f2c3eb9316a62b093498a931981b216142a35315805611f498a8068a62f03640a3817d010e386298ac04d091e3e72989c04d1f3a001c06c81470b0a05d40b58eb31cce48f47df850d0a814c360048218a6131db43b487090e0e1c1408e9309261a46047bf530d9eb24c349898e1902aa053c7598e6703b2153c8b45313a61e4c460558eb2a61f052c67c8e66a61b03dc6d6930d0f9e0e2c3e587d700563d640438e1901563ec40568eb3096603dc795817d084207442de85c70b1e15247df530d849a00042428fb0a6131da408e8dad0e0a1c1c3b68f59049a03dc984847d00021f2c3eb91811efe00ac80b80891c314c269848f7f261712ac22f53099f6236b407b824d090a00043e587d702323acc80b8e1902aa4b42983c17f01b14c162d4930388221e62980c71106de03943f152ff8c0e0114233506b861a0c4c83552fd8ff204ca97dc17509f6010c06e52f9890a00ac03352f78522020a97ac02f011147061868313238148fe2ff8627247d494639a83f724a2236a979cfd90fed3fde7fb8220a5e31c7c38c8540a46f00bc91b40ef81de008a977c3110422428a3fcc7f90fb60232976c40d0812451a975c4ef21454ba647a88a2a3231bbc8c852e7805e428422b52e58e3a1c6c35544718a2a11c42a352e3898e19ec23e85e708c9407e02d901ea5c3054409752dfa00a15a22cbc5bd0b23164424f8596a5bb052404552db894e04ec14052d989420a0296bc02f253543de03d807d047a049a470d0f70119123601c848d11c1217642e889e9137115c44d8568a5ab12d481152d382a24b460178086a59f030c1cc8142a0b30c7482c8102a59b08e412d52cb80c641ca120c02321f209041ac52c981ca06f4082473b8e761cf425452c7808649a62449268a58b0b340cf80a4a587124c02a826ca583112c25584a8a57f1ce43b852bd8dde1c9295dc3ff0fbd4ae60f783d708854ade02d80a2a56b1bcc1b383b306354ace74487551d194ac620786a320714abe384873f0fbe0d0c147832ea55b1a7c3cc442d8dda1e9421652ab81ca0402954c7390f2d4a9e2a484a8a54b00b404446b78d6e1ab2864d0c90b6610443ca52478cca491c2544821904620f230ac615205517d612c88210be9080605981a10401482635c9208a54715242da52a182ca153c2c7482190922082431c4a70b1d10b639188630859) (ReplayFast.packedGroup 6 0x2d06139808085bf143416f4b3d815a4ada59cc4a500452cce226901e965f10241ac4b2981ee07f2592c4b91ec12c2e3ac83bc95ff056466d426d80b609b257dc169193d2bde060810b01b52bd6802808a95e307b40eb8fd295cf029c0f080a2863f0c7c2634ae5897a2b8625d8f7a95bb0d8c18e4ad98eb6238256ac30707ee203a568c2390c47177c3114633857e18ca564c42105b52b160a6812e958300cc25791c6957b05642e1913e9577204492490f6956f00bc22b4ab382ae2a9e2b68a9fa3ba227a268c0c909a12a6605581a11fa51b16226911a89c34b7c04544db89c21b1426d433386c20402083c0eb115103fe083833301fd017e02e805e949312bc2304a3b88220512401c8e70e490b7e2a485b283230be471d40b1829e2b1a03ac03f08cd01c603881750e121c1c08c80d880e301c43b4819100ea02c40be8dcb0ba22922058c7050ed201c403a80b11006174416f4803a3023a3216fd1811ed502c63b6876900e228ec0c880750162051c01792d10fb21f6c85b838b05be03dc40184250b9217440e48fa9030a04746cc92a30a1a1a947c3480381ee3a8408e85c51a9e3aac97c8047009a3d1c74b46a5809a120403343178096414216fc1910dfa1db438287070ed21c240388a3b00ea1d340a380b125a21f6485b87dd108a00bc0428547062e150416f8ea1091e12e474b42df88fa10942e485d11f52143416f849b1f0e3b946cc804d0d4a01a216fd31b05de01dc05b40b19d0617440414075832228ec03887690e0e1c143b686fd00ea02c42a3848f010606e625c8f4081631bf43b687050e0e1da438480711476064403a86e7016206e416f8445166a2ddc1b08ab3063a084c7e442df8dfa1db438287070ed21c240388a3b032201d40dc86e701620b3c98e82ef05be2cd45bb8b7316162ca41b0880290fb007400980da900708dc10b841784b241c439241b9828e1094562918102fa3a346e582ef05ee06e4331831788fa48da0dcc2ef05ee4c6c7378b1b042e2d02058d31d15322b1417b8a9e80eb05ac0be8417062e03dc0dc80750162109440140b1828e02c496887db07160744401ceab09763a82058c1471b96384c6de81d1101620343fa90b7247a001c0588a4925f2349203ac445158a2d9c5b9845516c201d405b441fa33e0aaa20bc0f702fa46046fa814703723a3421281d110161f5c045431781ee06e40a38317083e0744405838b0fae21f49688a491006105a524c17d1c15200e25c80ad220e380220fc0f703720c5c0a38e2d02fa372c96887d50fb21f5c7ef90b710f23a8420b80b11a9e4be40238007097a04bc7588185057e029a20bc44516ce2dcc22a84c6862f16640a3841f084a108c20b8e2d1cf205f46e592d10fb242dc3ea8fdf01ee3a8405883171a9e4be4003812e862f312c62780b11a9e4be4024804b100506e60a38e83230205f479a8ded25a21f6c3eb838b10f2074452480b11af22a9c0414191947601c438487690e0e1c143b6855d01b239042c785490a9e46047788b5d0e121c1c3828317032206e455b931d16692ade21284231cf20bdc5a041b98dce0ec41d5931d16ce2dcc5a484550e92414c5b08af716f6149c8408b6c83231c2437e819103724c7459c81c508462b245a241b987620eac98e8b510e92414c57d8b870372167c75541918e121c1c38286d10f5e1e8c55b830507560d8c55d844503222dac5be8b5308aa1d245b28aff0a4e06e45b8859d1d55064638892a920a6420c1f5840f08222d3c5a58b2515ea1a5434f81b9169a3aac716823b213e06448f34abb95762af482982f7169d2af617b8b8295773cac95d82ff080a2d6a55bcab7088a3cac17f8405168d2ade59e92a920a610445978af1025606e471643178e121bf45688317157a1ebc55b8aad15750c5e38387050dfa0c5c56087af084a108c5758ac985ee39e2560c6fd0dce2b0498e8acc95830d8c18e8ab3a0aa3f9a18bcac1042e0c5c559847d0f5e4c747ac4ac195ce1ebc5648ae5155b0bfc2224317862e1b9c10b8ab30f5e2b042938aac95834c745604ab395664c741778acd158b10945994aad8f5e1e8c39288dd20fa2ab426e931d1585137626484dc955b2ab45628adb20f62b62568c7090e0e1c1437e86e715c22b7456a8ab906c61154568852715ae13247bf4fe791ba4af2778cf351d1a3de47248fe7084a17240c58ac71546100c7954e418eda1c1c3b4870900e228ec2558e411e6a3a347b58fe7084a174498e8ac69c831db438287070ed21c240388a3b0dfa0364259849f01ee1b9c08e80b7059e390483f93151de2202c40687d7216e4b446928e0b25f21744242804b15ba4c4c0004ef1884a03dc0e881c90b9217440c28fa9254640ac2db85271de2101479553159a9e3a846e5848525a248dc3ec90b700024be4023804d00963a5c98985c51e8e3aaa989cae115720d8c10b82592623208418e507fa0fe3a846e5814f1c5a327c987c4bb1d5541fe0a581551c1636f464f84bb1c2539067418d79010637b4242907f029212ec720507f8ba24b4477dc7d710f2131a778c4251eb2052c0aa8dbc94771c24383858514760362599c4231cf12926741842b1df528ee2c0858500e21c243b487070e0a1db437e86e70aba07cc7788a4916663cd4212853914763f9c83f4a3b888a0be451d507f956e2b345618363257a))))) (q (q (q (ReplayFast.packedGroup 6 0x13e01780890fba206c1478c5b21ea3d143eb88790fb60e2c184830b0faa1edc19c8337066a30b413e8c130252013a181c02f01120c2418587d50f6e3f7c3ee88451036065c258855d06721b2c19b86c7060e0c1433b830310520cc41df83b908461d7447788f902660a3c60690f509721f1247cc16523a50cc6181819702ea0cc2414c303032e12c40a390c10662053c8e984bb18410cc618181970962430495d4303805e02243ee884510360c1c182828f184a43d413e8c8b005e02243eb88790fb60e2c184830b0faa1edc19c8337066a30b4609812918d109f601780890fba211440d828f184a43d4198830906161f543db8047032e0c0c0a393131052467c5da8c070a9e030c920803504fa478c7a780229053051c60984bb193e32c2402c293032e20141448c0e900b0a4c4028197051230a2402c28919050cc65e2919f1771065e0cb833105262014674808316e61d646824805851e2edc14788f9005e02243ee881b100a2dcc3ac882517c643d425d8f7918d520960cc914e900b066462d90f5229e2f12198c19705260cc43dccc3b214a020a198c2cf188647bc01780890fae21e43ed900306120c2c3ea87b70fba4384198802f01121f74422830724150cc661685cd1051065e1988289032e320a198c33105122012198c02f011202141448c83097231f41988061016e12ec7e981a9191d0cc6017830906161f543db87dd10360ce419b87b9104a0cc41478c5686630cc419b825d238d4af626984e0a3a7153c8e950a5805e4c8a5b8c08d16e20ee260cc30b060e00bc0418893214a3062645d19f1915482e8cf841918a5309662d919f184947be0ad92bd185942fe2a78b4ca11f030c0b4804106520372745c559241531d602880af211d308e18383050e9a0efc1dd814f0846308a607c30b060e00bc63a8e8b181e42960a792fc9d1704a42a7932498270c2c183802f18264c4c97e4c8b8772108c6294c69809e3d12614c30b060e00bc63a8c2902aa021c3ea8fdf18d204cc6074c698976323c60fc1a922ad23e61858307005e32ac04487d51fbe23e460f814f026523e60178309061602243ea87b7008e23e490080c30082128c7454197900a3de40cb482986720cc419b8335098e12f425c84850ad21f143dc8455105220948f782b104b60b5a5edd0bf098d04f600e813c976f23e48528c0d254a1f7440d90f509762edc9188c2091f30c2c1848305005e31a495287dd0faa206c3db90f50432011c5ed824d015e23e2402cc0f214a322a0cbc4bb191d013e2e8842b098e073423f84bb032e013c4024b73860e0c140178b72a64b48046074b7382b62dca621c02f1956322c6219323a33e2dc404453218342029298bc70d065d478686891e0a62b1c7c0788358a52f1c7494b523f8c5648fa95ec15502ae32aa1f9c79f07e541661b09058885b0da421651cb892a472a728c6fb1ca1312e0a88c4aa5570d8495550f5805243d295cc6eb0e494abe1b892b8a47f0afc35b48d7860a235a746c4031d192bde01a8af69b970d8c6e54b6781562d9a39bc3f90e6d2b763778adc8ce719cc91f51c9808647221e6c3cd255d49161b192bc9b7b15449224ca38086328a524c3d91b7919b601f8a4880eb12bc03a46018cda18028f7c02f23dd49360b5924ca493015492453138292053c61652f988560b628bcc76f22f147be04487dd103647ba967c26b24a935de01a8d76a57712ec65850a582a24b4c85292baa1ab00d486a52bb86160c1c0995085a10a1aaa951c54924eb175c2c75249892249528f7c309060a00b410f4de989ea37a28abc16b22ad479e3ee912aa3bb01143a450f586120c1487a51c786120c140168218a33f0c1c182815508420ee28c9c54924e945e62a7816f0b29423e01a908ea2c3049c03f511b80a202bc84750f7833e33d255dc0331575232625988c8a177237c42850819f02000283fc0cb004540b628690da9e9f113c8bc4f459e8a3d3a7aac4b302fa00ec061854f19f2035c2ca870906ea0a341974f45897612e47aa91071e8940ae0568cc69537125454d501f82ce327a806c065001208722b9c44b09d215cc8c94fe7897a020a362c05b0d8918ce33886329f9312e40414f7f8c1613d47b54f798aaa40b27b5c4ad236d3cd6256848924ad37a625691ee8e9312ac6f4413b82761d22778c0c302893aae2f391809d1b076c7954e83818604f273cc50f0b691a9e35384a89b631be418d48c3918636c2737c59d020d39462b084dc8e471bac1b687229c83039c0804e3b909e41026fac06304b937b637a831a9b971bbc18c4dbd86e235e6384832e90c31cd4858475f881e1e62217c7330f090fce39983f3106e41543e088f510c223cc3c2842f0b861d7a627c47d25cd312e97090a501151cde39b878486ef0ddc381832e96fb0f8c2ca4b73811a0efc5b8ce510fb52db648b802296d70df485d4b678332337c8b04b6585b640340454b6187b611123d9c4230eb21eca5aec15701152d6e16b836505b12d4e0ad808a964b3dac5928f6b00b612ec7a38f788edb1db43724b5184a60b6a05dc0bb01ca04ba5a6c169259d0c5e0248316969723743924b4780b6008a585c4a50d65109e35186bc8833108c585404b8052094c263887910fe21ec40a90e1216e0b6c5648069084e106400480490096086410e87e10df21ef25a2c6710d65) (ReplayFast.packedGroup 6 0x1e2610e847d00a21e245ee8bfa8f131c7c38e847d00a211e423f8bf5015235da10eceb518ae20cc3c4886f219a0874994828d1e9945568668d5d0bde23246ca91d11b393d367a6848124ce3b5266fc1a919be051284ec7570cf9087675a8c5710661e2443887d310ce21bc40d90cd08fa016c136828d043a3ebc7a390f4843b11f402d826d043a3c747a38fb989863c6210ec47d00b609b42268fdf1e8e0874127d26709863b8a10ecea31b363eac773802b04a617bc10e800900160814032803b0046030c72f818b247a2b140a38fa509e2093a7a6d2671ab93ad662b88331d6a47ba62bd1c710661e2443790cd1c163d349338dd090671e2443790cd08a6121423f883318ae346c6c7828d1ab3499c6ad4c698ba2364a62bc833090a1e2443790cd08fa016c62b8c691e8e2d8a634c05b1e8e0a3493384bb1ac1315e1368c689067471c419847f0f1221bc8668e011e9a499c6e748339066315a612c47d18491e263c4883317ee35645ea84811992113402d803b21f1356623e805117bb02a4019909c906711f4242847f10662f4402d8f4709762f72419c6e30dae114c028881517e63354054803322aa43e41358c630c3617bc48c481580a2113487c803321c612ec5ff47899066467c7dc91ef26524c4c40a878909023a444648f8300064c4c24082a31daa094c2f78f8b08563cc48e84789a652205498984531b1235249978d590bde407c69b88c91b2a0534148808308421d6c9998d951a9236743bb84450f114cce2de856d1b3a2274998d0cd23a14cbe1518002a6533e1c2408d98902b4c4c1469329102a1204996c4bf1b2d4cae44e90a5a19a1a0240ace911b123e147268ed50056062c129927b0bde134c40a8f83214a47447c54815807617bc0c5817d0522020c0a588151016336c2e48f8a902b1fd440a82e52479403640d90b720194ca69898453265212046ac8d4924f617bc269803b0186059c67c80d706ea2df46ca829101064c5c6bc81590eb62ba25beccf902ce12cc2a78b7d1ea94ca67488d891f0a3b54015825324f617bc26993291f0633e418a82211032400c55e92f6a65312cc0b6854f0b2a1d347c5842b1e621a02993c14d0ad14c9600b84b302da1dec04c8096a62735ac2408f0aa4e713c47aa51ef9a3e12046fd4fb9a38e11f4419919f24e6382c9898fb91b6e3d346e891ef24f54c8e16681af014d47be7058dc523de4bae2608e0ca3df134c02882c90ce2029c0c281af035a4bac67a8e070baa47bc093824b841e092a8f7c5470a7e1cbc2d893150c5a1aca04dc09b214e0b341658126813709ac02881af013632c40934fb9a626467c6ee8e0b1b8a06a42aa90a7055a47bc6e88b4d0106499c7dc80bca3df4c4c0d491ef214d4c4e23e8833233e49cc97ec4bf1c114bae02885ef0062495412690a523a2383a967c42b0b92073295dc013228d4a1601a811d018605a406b5273957637ea8cfc83308a6121423f919f1a3635a4920c291000506062ea84b30a9206042c7426984be09a2063c0c7028948fe2158d92a33f11fc419847d1576467c90ec4bd1c053d3623e8f4ca33f11f48cf8abb00a20b2485381af035a3aba905c5d11c0947be028847d006e09ac87fd0ff00fd467e2428833233e1ee28e9c54f0b29467e8cf91c7815246d60288d76903b00c42f79267103a08728cfc47f106640d625d8dfe9d5f33d492a4cb18c5a40d2419c05b19623abc75a8f4708fa09b44198faf21eb130c7d4483388fa09b44198b199e32130c78e48339632365c74f828d1dc6094c93388cb10660b6c860c42125ed2c6623e805b08ee18bc314847504da142c14684c316313cc67dc82da96333b9c93d84d31dce17bc6cd825300563a8c58c8e5f03163cc47d29267214b23044628fdf1fb246d45624f318bde094c0159267118a42dc7ec821d001205f47984b1989a63b9c2f78d9b04a642947d285c30076030c0b38cf923c6035c372852306ea1c3413a8b18a14b12cc0b6854f1f661654215874d05b619f47dcd0b510593bc6061816701ad3ad623e805b04da38347a38d049d5f32c402d8f4708fa09b455d8e0d1a0b130c7044ced8aaa3bc2658cc57196133a625e8d7099631214645c47d1915323e25e8daa9917016c7a3826d18fb12f4635c4bb1b4d31a625e8d2698b745ec2544c5788fa30ea629c4bd1bc5310e25e8e169877016c7a384bd157609b4616c4bb1c2930a64688a8c984b016c96741398592451c853813918474bb40d84abb80a202a455d4c2182b2170c55e889919b530662c992eb0b21304e0aa81cc981f199491f42098a9e0822606c5cf180f10940e64be380a200dc87c4bc5845e49ca5dcc15502b63a725dbc05725092ed60a8856c96e706a467680a691f71c6c38f81a10b751f2602c87c891f31c7438f805b08f523be25e84bb1f6d20a625e8805897236423e2c11511f51ee625c875d89763632365c4bd09723a62363c48508fe351a1dfc5a90b6215021ddc057035a143c060810d01e90ce675a85c51d590cde2df85cb1d5d0cd638e847a866312c490e430b82ae144a184c4bd09723e42181c18b026109f6189830f0285065e2e385d11f71013e1498197100a013c60c87b8809f00bc04487dd108a065c181804f0e9a0c1c182919f18460eec211889318a5013e01780890fba206c1478c5b21ea2f1402792312575)) (q (ReplayFast.packedGroup 6 0x380c5fa8bf302f206842a4917f06b204244154789897a12e425d87891c2a40b47014789897612e42ed87890342436c2a49127014e1434287917f0596000c5f9810906b205e4415c43903f91e2682e8dfe89fb039c454416d82da001c27e805b0972347227ec4930342176405384bd0972349c68e850d08f61aa42dc44938976348a172c7190a8908766008bff21a105b6003804b815e46d2003c21d0926012c3c49155000e3c6c73b828d1d763ffc2f7886f219a05b478b8ff125ed05b678d8ebb1912321425988c91e320b9471b854f02da0a447aa80c309d613f48f190dc85cb3ffc4338fdf10de206c2f7802b007605f497b814b247a13c41724815905620f2406cf1d09823c2a003d155000e3a84146935c8f97130c751463183164d6a0b3c18522ad001e8aa93590056059c77b828d1dc60a440418421000e3b8455e81590eb6308444e91ab031621142698e33239a0f02003c083084200ec278817d24e638cc00387cb0f9e1fd41c586309017417476a46318316052c979923c8b2f170c55e81591c4107fe0ff8f82800f10840c5814b000e03dc06c80d7062a02e409787fb1fbe211440483c119b61d342cb41ffa0ba3e92003c18b00ce0724003880b0fea48f20b3c02b1f520a34772825300763d5c7d185c30522020c21081592356134c3188e5d0186059c06b80f703fd18c62e1818b102a202c40687f5216e18c45624f578076094c01584f102fa2df472e818b0522020c210814b1eae1f2c3e787f5071604bc979d27103913d5e000806901ee00240038f5725e648f29aecef71cd94d6e0a581c8a6b3441c9204ef780563bda7f4c4d709aa3fa28aad35910de4d6c8aa8d97097e41746c451559b320a348aa53599b323ffc9ac535b9b36130c2608d97220e36229acc28d1ab91e2602587891c1a130c2608e09220e37ea9a0c4050f314c6e24793409ce3019c03480f7049a4c6a3c4c04b1bba124c68f802b016e087473888710fa6310c03482531ba2417462844e789ce1e22738c04b092602dc10e8e0b1ffe37447388ddd24b63142738ce09097e39c2902c28b0105458e3ab86809ce346a46fd485d90ba0f02621c04721d1012e249821d1886012c7388f51897a12ec79384b91e83441c7894e71809639c482e93489e4b21e48674e719ce2012c146925b1e4a12e473a4f259e4a12e478a4f258ba2131c43c84b910d23ffc75c4eed897235a2761c5090dc939c60258d5f89723c4402d84bb1e8e3c9243fd05d1e21012e146887f24a6012c66b84bd1ce1335e92984b920ba39aa440cf471d5921fe02584bd1d6212e482e8e968f1303146de404b8f120a34440804b26b21e2414688810096494c43f84b9219e3b5a43fc789051a2204025887f10f2458c92984b91db23b5c55e82911d8521fe0258879216a458c92984b91dae173457c8ec302f6327c718814d0ada1d5476f404b809612f425d887f08d2357c025910710ff433c25c8f8e809721fc870804b19ae094c564910709760a447a84cd7a20e12ec7764cd395aa2252025c87b216e3d047f78f8f0b9a335c669804a91030a349029253110212e425e84bb098e174476f805b220e40247774881851a48144409359a4a6441c02d9009097a12ec77748818f1221e44348a9309a62204409920524a60a3446484b91db22df42e382911c6220547615205a40a4ce625d84bd00b611a47a38d5ea40b12ec46484b91f293d5e0be80de9e8312e476d4d5f9abe3ef26a1cd431ead375610685e4839f06140e74d65897a12ec7de84b9220e3e6a6afd05d1f29350e8048f408f131e246a7828d24a6350a6a6c4bb1a99355e2df8d4c9aa312f46a84789851a37549298d6510f242d43c48d5f15f2355a3c4d2531aca220440988c909e235845be85c71a5a062c3c48d578522355a6b2c4c70ba235926eacc8f0976369425c925b1b1d31ce02380a298a7177c90286209887310c6298c43092602dc16492b72671310e6398c43043a494c9ac84bd1ba91c8e39188bb11c54d66249821d24a602dc16492b70972373a639cc73097a4d4c9abc05b09763d1c70a5353897248729a5c06d116e22b265ac329263532a645a88db0e49310e24980b7188612e48d48e0098e7124c05b82c9256e31461458002968b072c05c8ca8892708742498b4517f633ec146925318cd2d1624988f9043a2d1462884b9190131466288abb051a12f49298c7298a302a455d829118a20d541a48cb5087e108435e8a74968b124c47c84b917e92aee38d871d05922d12249c493043a4d4c9ab828d093600cc028845315761b5c37190f9269631929abc493244637449a9821d24a54d561f08230a12b00dc24d9094a6a7124c8e38e0aa6a34294437534f885617440e7534d861a0c44118534b8c3617bc4f1534989724d1e25d8f0ea68b0c4c9a1c30d01b5124e8e38492a6831af453d532f897a12e47cd449389264cbc085c4b91c01030601a810b0182035a99fc05121d94cf602881ad035e4cee67a8eb4a67312e46ed532f89724cba99bc4fd0dc94cd60b48142a667014475a532f8926087491192531b9d458624d9160a44701448cfc26b1d6b126c92a4c3b8046030454640f58216030407a481583161e22249c493102a30ea62bc0f103612f7624988d1244611da3c4c14b19b5087610e878911f220cc5ec8481199520ce242847f17a5) (q (ReplayFast.packedGroup 6 0x126c0858ce319ce026a13dc00704ef00bc25c8e9704ee21e43eb808884ef3e7410ec5d1098d042e01b8fe2813b1cbc2a24007800e087404e847d02162d04406827726263c7454c8fb884ef2034003809d08fa08745a08203021609dc69b8e5f0902393454c84c31cb509de4068007013a0874085827b007611f45a091d5102202ac1488083051a000c226805b11f22a6423b8fd3256e43e41238185033e042413b84c31f423b8c0a98af904a6230440e8fdf0fef002c09742778522020c0158ee71f4a094c0a9817104ee008c05c812f0ff61fdc40d901b243649ea408cd9b0522000c2618a991b2d11c62618d9684f7001c04e847d043a2d04055810b19ee33ec9948d99089a016c54c8fd708ea3f4c95b802b0c5e18a4288850b030a067c86881090e5e0a34772825304f63e8c01d81710522020c0a9828d1dca09dc01180b9025e1fec7ef881b112e486c40b856e84f709ec238480d800e027423e821d1682080c085880d1a6e120482e8e4c901b001c10e80ab226622e4085809d000e11f410e8b41101a02ac34a8203226a0b2433890e90522029495b80190036020c8a38db9074204ec92e873f229a0254408848103fe3b540a9875b0bde2ba2408c0ab014a44d44088d9491730a3410e480da0ba4ca210ec09d0216001c10e8e0d09863824918910723dd0876085809d000e48b482e91ee84072dbc5b341f98bae15248bf409d800e336c055809d1fa6042c0fc9241101907e60038cdb015622e404ec1f9000e336c085809d0332494c1468e32813b336c01d800703f2336c0859135040608741468185034202ac812849d0522020c0a98aa9013a09dc01180b9025e1fdc80d8fff1dc6378e2618ee695534adc432421da4a60a34770420383f2001c66d810b05922aa4015821d015644bc0cf80a3002e3af475f90d1021205c406b80d509a6378c190820308ad3afe38e871b0d6612848124ebd861a04640b880d4955308741648811815644bc0ce819f1022028c5ea8bd9002e4784084817101ae03548ce84d31bc60c846ae927b0407080c041886d0b7a054c3ad9158843b02ac8979135033e3c5c6778ceb021208746ca82c9005644d467580ab225e33bc0ce819f0146005c0b880d701aa467426983151dc2115c2f782531fed07e666d803b021633ec67b800719b602ac5548ebd1d7e016408c81711eaa07e420091e09d7f02ac0504ebd81560292554c10b000e06847d48aa909863eba554c00719b602ac085819d033e33ec67b8f1b225e434416480ab225e05c408c91351f462d9c72e8cfb19ee20440518d99002e035c06a919d1bc60dcc1908ee50406020c129852b02a62aa266dc10b1c16336c92980411ba1384e0d080a699b7042c66d8e0d1c2634168838d049c4309a439790068283058c25381409c27042c6fd92eb19b7042c0038e0b1bba225468f8ef71ba241746fd92fd0c022fec5fb845303420b2405380170ebb006c2b5c56b096e1d725ffc72f1c251d7608c84e7230e15d627b832d01b515ae02c8057003217640d0860121b6152428485b722fe1e2c1ac82690dca1844887410b800e042c3ae803b0ad511c625985db02ee3064254857508e115ae2b5848508fa446c710456b890a11fc5ff847d015644cc88d8ac519b6446c89a8c0116ce02ac89792c523522f4c5e881091a6a16fc0558171051a43a41488d5b002e35d42f780d70eb6054c269932b0ad5336e82e8d8c980341746c54bff88fa1ed45a0c03322351ed682e8d8e8ebb001c08587b50eb921ee25e84b91e251ed601d84bb226a21ec5a087b500560a445ff84bd1e4e3bf42ec875b0d7a3cb43bb85cb17452ffe89a828d203a17bc75e487b80762d043da84bb05222ffc25e887b051a336a5ffd253097a44d41468eea96df003c055819901412d0625d87b5168212f47de4b4195324cba3dac0ab22661ed45b784bb158a44d4790828d05223afc6008ef88f6b02ac8998b6f1eae21ec5ff805b0976494c25c87b490f7494c05581a1153217649488047097221ec26380030b960a8c76f487b805621ec85b806701ee2d027abd13501562b14874805b097612e47c64f558142005c06a837103f12dbe25c8ac5097602ac8d48f94821f043c5b7475d800e1d740854e1386460e0a3aec75d1c26388625e84bb10522a646d34e13a46200cc88d849110bd1d7625c80ab043a0b2499092b70eb9379e38f871b0b71378e89792c5061a0dc48f04cdb9dde3d4c600cfff0bde1d6c9a84bff815643a25a0c17103f52b160559124912b126c88d421d815648aa085c00708a6042c242847f097611f444a805b08ee408469180af0246453c317808104e60872434c0af024621a244acd1b246237fa085c10b000e12f425c84bb1bc6376c88e8de090d32d0491747898b96131a0b6c17501ad042e0b680070f12042c44a805b097a12e47018dfd10d221e42638a938b96381244ac00702da1e2408584bd097212ec44a84bb097221a443c84c71526172c82e8e04952743947084869897612e492990b510d22a4c2698ac515f241746e78de7023205cc19480d8958b38448838dfc91931d6c0a9856c912b380c8838e14905722543f88100821720ac02d810a90cf42dc7f7482b897a12e425d8e171c02384c28681a10bb216e423d86a9014d1e2600385db0f12015c02c805b097a12e425d80031bfe) (ReplayFast.packedGroup 6 0x20404d8007005e02243ec90b7010a02dc46c85e70f9609346128c432241309604280b717b22f54134d0e90032015c13482cd165f4bb485347cb808202dc89790e90032015c1188abb0592451c18687ca9653010405b912f17b22f54874801900ae1fe611882c9228e1f2e1918b2f214d124604d8081000e4ca46cc8f8723fa3b94026802f01124b9c3ec84d3216e406c898806708b2093407b85e7196a000a04dc04b0102026c87184911d3e41743e54491813602040038491023a1fe254cc18921ad1fe682e90e3005e02243ee90cd00a242545a092671bc5124604d811d010233dc248805108ea144447c87f91852435a3fcc0070102014484a8ee5254a1f6c80187d51fbe1f7440d90e31f52124423b862f005e4ccc1268273153104e60a487f904ed026e0288081000e026c09c811d212a39b457bd2671196393c9524139965204e457b4c0188560742106c451041a008a57bd33f15ed04e608e8b2902722bde2cc886491d30dbc392413980a242545948007005e026c04487d920361f7440d80811802116422d84d311d204e40a381491c663ad4126921a91d3014424d81a7034a2aec01a8eb501864d0c474413981121f6c1c58185259e01442cc87dd1036021401a8eb5049a30947ed8221040a0c5406d8af70271309602890951dd130062f784bf10152ca6003808101362ca408e802f01121f748668051212a4cfc9338b6f9dce2d9e2608ed496530474003802f013602243ee90cd00a2020484a8b41035a06bc9338b291d692d069338ee2965331946338cf4813702047c3809b09823eba54cccfb19ee062472e82770172002c01a811d04320c5406d84d309e20c2c7d148c18e521b9204dc0811f0e12fc04d4817a3d2036a408c3e1055509de0a4923c813702047d48081000e02148a08cfb19ee4cf2040c277090a11fc040809b102235a204dc0810136205c43fc4bb21c621a625e8f26902f026c040887a81374174040827708fe11f46408c7f10d209dc23f8081268e001c13b847f010231fc640887f08fa00bc042809b1d7217bc7ee46c7a5161f72262c7050c3502060038277090a11f4262808119161b1a3aec47d04d91b1e003827708fa11fc2628081090a00bc6c780890fba43344148d59000e09dc242847d098a02043dc847d08fe0204242860117a220cc042845305921d747094081815e048c040824d015e014401780890fba438416b82ad0145131613b8485098a1b1c408d05d097a1ed625d88c08d8f1314003802f0f6a02243ee90cd04ee11fc2428d59098a09dc24280070f6a021405b8829090a11fc01780890d8e12ec6c687dd21c2433440880030cf6179c91f82d905b6364c156824d2386028c600800f0032175411883d514e1204623f848518d21b1a262c0070f6a1314408905d21c600bc04487dd219a12ec25e92671ddd20462628c2504ed131691184c5000e00bc3da80890fba433413b847f0976499c76c44c5800e00bc3da80890fba43349338599000e00bc04487db07161f74870827708fe11f42629223097a2aa2262c051010a13147358edf0ff710ac13d44c580a2425407b87fb098a30e461b809a898b10ac9a784c505b11ed63da8817265e1ed613b847f090a001c01787b501121f74870905d1d2e20442158f9c9023014413dc2db0217093475a409b80a2042c04d909484ef001c13b88111abe09ec7a8802f0972022497391510fae134c43c84c70b7a157c82e874d03663c3478a88b90eae4a1a13dc27b04ee2a6482e8ce8953309ec13b8eec9023001c13d8277010a02dc408931b10f520468d4802f01121f5c43c84b9098e39d42e88f1484ef001c017827722ea022497387d709a621e425e84b9098e441425d85bd0e9a157c4088aa91532417400188b91dad2aa676e91071ddd2a66003881104ee00bc04487d710f2131c25c917519ae174482e8ede9023001c13b802f01121f5c43c84c725ce44142af874d0b7a12ec25c84bd0fb242dc3ee90e109a623642f3827b10222a6455491071f6e2ba60ba85909553000c45c8f90953312ec82e874d0b7a000c45c8d8b1f1a06847c987ad05b20b6c156824d014e003c00c80470462019c1ea83e1165122e60bc85909023001c13b802f01121f5c43c84c725ce44142af874d0b7a12ec25c84bd0fba438413d8085016e22e440892b7055a441c75680bd05163d4a460d1071b4d2046001885f10223e4245cc02f01121f5c43c84c725ce44142af84b9235212ec00188b91d2a17447cc48b991723a4c2e88f9291731d342de881084ef001c13d82771172230440b905d1183225c25c8edb04a64a9480787d9055a42dc25d91211f2a011c70948b9a6724cbc13b8007005e12e466a8cd901121f7425d800321c23e540d085d91172384c15682cb059a0b642098173021207f245cc60119aa336404284530ebb005c007875c912f12e46c7427784ee359240ec37106b1205e883880c84ef001c82e827684f7012c13d90e3000e00bc04487d710f212f426384bb20ba3ab42e88fc0901b12f425d8fbc84f70144003827b101a45d425c919f1d71203625c8f1084f7001c017827b22ea022497387d710f212e42639105000616f43a6855f101a217c18488118a92444a406c4bb010a203473585d11dbd203624d80510216425440685d118723a5461b809a901b3e643fdc051212a)))) (q (q (ReplayFast.packedGroup 6 0x35661e1844296cf4a5c5b34cdb80824d3400c805721d5319e131927896cf08c440ec30d10390ad615a914695530ad48af438d871a2aa48ba82831ab90e361418aa9056645d401780890fb242dc9738b6718ce0e347714c67955245d41598b6721ae12fc76a438d805e45d486b8ed5009a019c07b8c6718ca134c1dd84e7014e005c007805901b6130477386b90c6645c479e86270f220e348234b67a2ea2aa46338c65005e02243ec90b725ce134c5b38ee70d7218cc8b8880b0c5a013403384bf01ee3b8c1df872f11d52d9e8ba8aa909863b8c8ba910716cd2aa68ba802f011212e45548cdb0fae21e410e82831dbd336e55484b922ea10f41418e6a996301646584aa9850612ec25e84b922ea41745544cd799ae3e2c2408d9c99af11fc2428d9287430afc8a39171050a1d141d04cb5861e0c441404c6f82b6053c72c483389723b7a21ed15d087a32d44198cd7090246946374cd79b362f545ec920898df3e246658cc9241120ce65a843d22ba4694242847f1b2220cc5e8920898db33242408bd4840302cc99082bb0bb206846f3929100b2080221ec28318d9105e1b68416840304248f0843d040131b6017900119ae31bc25d8c6c99af32d48d291751dce12e476e4cb5a34a1a546458864994b37e400c82bf15764824187914698df319c632920898db02cc15f932118da31bc9044c8b81663206159932098d342943ee4bff8dba1dc25b9c17509212dbe38d86b0968b176c45c4b418eae4412597c5ef22c52c663ab814f11c12b667458144919f056c56c48118c5618ca3fcc11f09ee151a3fbc4ef21151fce0ab86988f9705240c592ce8d331d543f9456b84ee062c5a2426991f2333a035c2811d0201aa06fc00901bd093e6dc8f3c83ff094c84092a4833f170c2b6409b8aaa2dca040c17f0b21001e040809b000e41748838b18800f067c040809b1e36001c0ff8ebb22ea012c98941ff800e020404d8f0b033e3224642808508a6130478e81ff0c0212fc00b800f003615ac78c41ff8102026c0cf8f0b1e3a12fc8728f18833f020404d8f0b033e130478e419f83fe0b240cf41ff800e00bc04487d9216e020404d8c89190a3c6c0428019008e015c02c8051262635ac46c91752242179c75d824d0ff1067e0038085214e0614040809b1e3600bc04487d51fbe39dc6448c85014602dc24d811d1d6a234484a824d04ca3aec0c485ef1c6e3f6c0a487f6813709a402d8081000e00bc3e580890fba433487088cf013619f47eb91070c3a067c156869905b1067e134805b091e11d42888fd70c5e441c003802f0f9602243ee90cd013619f43a6867b0bce499c34a824f11f2113404090d723d606140cf819903fe378c5a041ff8922010440890f9098646747d080b91895026e003802f0f9602243ee90e1049e09a447c805b01360204597905d1fae123c3178475023214440ff82ad05ae2dbc1298ee696df0ab416c841305ae093467f8bff151907fe08c8cff005e02243ec901b0fba206c02d90d723d606645b78e5f03fe3b9a5b7cef724f6094c90d41ff833a067c0c2811911f211a4868919d064602e406c8c4b09e207fa597d05d1b351a6634c87a11653130c7d648118d2a306c71083588f970204134905d1f5e441c87a424f84d2026c0408007005e021405b92b7055a1f2c04487dd219a43844088b29017a020c883828b049d2ca688384c31d3d2046003802f0102026c1348085016e02243ee90e1256e0ab44088ea325f23eca408c007013609a404280b723511f2e0178d991d424adc15680890fba438416b82d904a610849028ee48923176c278859084d3001c017849101121f748668269013602046288f4d22ea2dba134cc5104d2001c2488081005e02243ee87d91036406c594811915760b244088cc91daa17bc77b825324f6088426987cb062a005c00780da9023001c01780890fb2406c85b80850902329402692e709a62cbc00b800f01b620448c14c258232176c0ba859103fa292406c4b2f9c2612fc7714b29800e00bc04487d920361f7440d809b010202145ec8bd51aba45d493d84d302321f2c00b800f01b6204406b47cb8232134c23e82c915ce47ac053854724361cbc126824b21a105b608c84f102d91f1e1648e1326591026240913086ff0f740fe4269800e026c04280b7225e09a4204827506fe0dcc16490e9002e003c00c80d5228e0f3c1554409800e02042488269005e02243ec901b216e1f7440d87cb002e003c00c804700ae102459484811daa17bc129927b00ca134c3e34b29808e003c00b8007005e02243ec901b216e021497380672306134c07b881101b5102600380810136021405b912f17b22f541649147214e1024155835906420f14397811f07051f2e003809b18d109a600380810136021405b87cb165230942408ccb199209a2594c7cb0102026c003802f01121f6480d8085016e44bc59484811996332487480170032015c3fc85e708b6134c45e8359059a02043e58b290902332c04d8007010a02dc8978cc9005e02248748057002e1f6480d80190ff2179c22d84d3117a2cbc1ac48bd808222f23fcc0410ff12ca602080810136001c01780890fb2406c04280b7225e2f645ea8b290bce116c2698c69002e006402b8c81214e0b3481e4c8197aa2f6402092ed045a49941ac4c69810a30a605b90e88f97) (q (ReplayFast.packedGroup 6 0x32da52bc48520911d7653184bb043a29b43ae8a5b05d629c41448a5694e311c4824838c94af12e466a475d94ae1d7488382891a191d76175839708e20e343ae8be094af0c44187828918060e5c52b4a6d997e441c534c4b9196d299e96b87d71e49298e143821c94c30c4415ac30f0569297e1758be109822f4252dc4b917e51ade15f86650d6d295e15a8c04949f177429f4a3786220c4c22691c4843b087425d8c908d0711341888313006a4712216c4f114c50876341805b089a43e46158a3717820874646842d069a0d0401d804100862fb405b8c5904ea31e40ab8485246e085c2478a569483155466f4a3f80a23f72450c35d074a415c4504a37a1c61a0e25c8c7e843b175410e442d947e325c1a58341088e0874615830f061a290452d8a5d14be0fb421285390a5614dc63b8a3714c2299c34181bb085a177452783bf14d12906520834b0682111c10e8c2b016e29b42ea8b35191a325c36f86d7061a31dc3ba84250eb22cea536c0b70bba00ec0be906a947f29045e0821d08fa120c63f8a6d016e4c248838517147d29b65208bc1090631fc64b834b0682111c10e8c2b061a29742128c770d06441c2ee46838baa1a0c0b7c16f157d29065368a4100a200d487c4a6d843a14ac5314a3f97820c343368c79090a33e451f4a63806a04749a24a41861a1134225899f18fe11fc63c4a3f992230ac1a5834f061a30440d8818b15e51a0e6488c2b06960d3c1868c110362062c527421d86960d042238c2b147e2fb43418a4118ee29c410e8c8d0b9a055c5238a6307ce2a1a531c30d14c60d741878a6d191a1b7c1a58a8311421d543d08c93150a2a2435a879495071bd482b43e9a1360c6a10ecc2b0d0628fc5f68a4118ee0c3c1868ab9043a1d340bf83e8843b2a1c3b78c97150a1af45418879043a11f425c826d18fd2a0e3eb92a505163162520cc2b0d062904538cab914e129066158425192d28fe3418c2b0dbe1b5c1a58341150610fc63b9017191a173459482950ef128f6187830d147e28f41d28a4095071a0c80b868318561b8c36b8c8d0b9a05ec96a82a32052324c62c861b18f217bc54146838d062b1c59ac17b238213d463c8b318552001a563c311062602dc02884b918fe113401a8022957f153c13e468398561a0c55cc5d1192d1a0e63b834b068210fc187830d0d062ae459a8b49139e0eac5a18ac695730c3c1868ab9166226ec1d88b43157d2ae618683a5074e2ae44d28b4381220aac5f180b696530c3c1868b291a0a2d641d28b429a0b0c3c18683a907662cc2594c30f061a2cd45a483ad16f11a0e63b834b068210fc61586df0dae0c3c1868c97084a2cd45a489cf07560eb45638b790eea162c341857909511fe630483308edb0d141a88442872f12f41cb45e38bba151a238c48507190e5e2f184c1072e0bac6c48dfb004e11c40418afb1c9a052404387db20061f748668f8b0eda1a647c1476d82fe13c42ea87478b2219fe3a6867c88e311c46fd45e389820e5c8c6447185d636240138155010e1f74866909d1f150e5e1cb910705d611c21cdc0c307364cd21cbcd05220e009c1cb90d30bc61db404387dd219a122427a8043194211922f1c4892612142c288805b08ee13d402184650bc6179c651849f089a43e486988f90186008c10282430c26183c89086e5023e2d348f180db0106051c18a80870fba433440d867f043e1d6c7704397804e19dc1cb84b70e8e1db404387db0986400c7d0869916511d1e0138089072e1f6c80191590fba43342ee805b1fae18bc47c848f26121444890872f0a1618a4061844d0ff21b942ac84a90e8e4cd4041909d22a945662618cf0a2ab3e9c55e8fac872f0e5c0aa8b19850a020a1cbcb19004e021c3ee90cd09e2016c47c8fd7091e18bc31493090a22142c8aa852316524274041817f260e0c34190832b0ece0d6437290a30b2a0aec1cb84a121ae10443a551558fba43348aa8083213a2ca28aac17f15be0bdc5234b1989e2009c2de8b19028e16443a691049633009c27885bd22aa123c984850b00b63f5c31485bd09e223e42618cf11cb62ca458c808302fe1d9c2c8515582d616443a688e0a29f1d9c2c651418e1a1b92899cfad0b863e9a875c50b21d544860c483590576029a88ec7dd219a19ec88dc5e721e9444e0bf8594a21f11fc1c650f5808613d424a84648ec715242ea911f0a9212c427884e723261da43b150eb8192490a864c5b70a2e16ea852c1a9014d42662ea850921913d567aa87d8a12b03246de508b8abe3e9a840c0111b7940f63ee90cd205b3aac33d5021895a125492b501d835233b2803c0c3266940060a686989df31d5c77c4ff78072125c88d4fe3850e380a7eec44b007243e27dcc14f1eaf00b40464f55a036116a7a8c4bd185939662a0854b0a291db60a481571cb11d9e3b3876c832f17340cb4f4d8b9e3e8246bc21711ad3c8627580c501ad38867108157029234e277ec1730ede124277cc425077909161f080da848309041228358846b085411a4eed8a9205d493a4eeb805e056c54f85f49d7f172c3ac856c8beb1d648b345e186ee151a11ac2350bc217d275ec20f05013ae63ac85709d17007400980d49d03030c0af80d497b72f6c22c4e21a132352a6afc4e70dc90ae615c8d5e871b0bac1c64de38e3a1c643304d918ce2402a6afc2bd06b1) (ReplayFast.packedGroup 6 0x384c05b4b478efa2d1a59dc7a51675309634e91e484bf097c6584575808215d2161c4f11849092e161824a866f173419b4615818618521c3c045070d29ae37d8a6a891b155c87541f9947e123207ac1a303f1014e02980f4982f016c7eb4c15801e4c923e2c0af0f8930460128c3c8af700cc67b45738af615ca602c4b1248d300e018921a9803129c8bd41b98372020a5f7c4d718a52fb683392d097d306640598fd297c713d45f0c61321852f7e021811909ea18620dcc1b908d2016c25e8d4297bb441c5d84bd18b3a2ec21cec05517b906ae0d5839d19d92f1e27087dd0fae134c866887925c52f067bc8e388ff300a412980688bfb17f43fc4bbf815a001a5ddc66f23952ec67f38f53010612e482e8f3e96b710ac7a2413ba1d219c41648019003612a4052813b228d2d660ad8f5696931a8c2078794968f40cc5a38b438f4a2d0a5a3c79d17012d0e3d58bb096771e743d18b78966b0b8c1bc9232965300bc7aa808c95e7393c94d439b8ab20e6a576d3170d252bae28a8540892340dc0ba889514921242563c4d3240d2afe94692c0948306a4520827901492ae60cd916a952306a42db4a8f96ba1f7486691c29517134c1854a7782a246ca539c051014d29be634808a94db082c61d480381ca2b5440148218632208412d4a6b86c20c72534c7150bbe4d2a532caed15d61e8c56f4a638cce179208bc2c9022d297e22584ab254d1036051840d014129760a8808694ab053c0464a538b9e3002528c025197528f62028a3587fe1d2a133c04504ce0e1a45cc05b08ed22560ba8119245109f607b9228806709f41448032811f15541878313011d0fce24783f28daf1dbc45c43f38c561982019c3f304fa0a3c01984bd0d0631c2019c29500660ab436b84bd0dc6403c3418a548dc71a0c64a431186220c340208230896b12d446a469d86220c4c2268b4687e700d41f945ad8cca12c495343f3912a00921a7c2eb000d09f610e8cc1004a001c25e84bb1a2246bc686421d8086009408c8a6c838b02ac2579024811f066c0a240338cd632d2012c21d059e023c00380251982112c52f808f004a08741678007198228fc5ef86e3008e016c66a84831571009610e82cf011e001c188830d147a009451f8c5f006e00cc3ee90cd04d632841184033804a28f410e82cf011e001c51f8c5f17c6128c61986e301164b740a3827d1829009610e86e3059e023c003830d062600cc43c87d7011644ac04481471796009409bc4f501b900ce019821d059e02dc51e86e3011e001c52884bd098e12e418f85bd097604dc5298c3717a233448679151199a1d346e3413786960d3c226805b256e3f4c87c82ad004a022488287dd219a438433d8b5b05b20b5c3788a5d14c60fcc23d8a650d3a12a42d68c490362149c0e381c5026e28d2532c30f061a29bc5328a8b074a0c6445688bb10790fce187830d0d421aa45378a6515220e941f94a6380b643c423b4a518066087416780b70dc6023c0038a51089a016c95b90f9055a009404487dd21c20b5c25e868314bb29540228cc294a311f4019821d059e02dc51e86e3061e294c25c8c3718c612ec6688a412292184c60b8ccd219605242e692bc947b28f4019821d059e294405b92b7097a12e43418cdc94a70874167808f000e29a2528c683043a0b3c0478007147e12f46614a3d843a1b8c95287dd21c20b3c0478007055a28f451f8c3325f2331251ec21d0dc60ab48078213059212f452a46e380661b5e3418691897a3012341c311061e3d221f9c3f30631023e149808e889312b43058692811f023c019821d06220c3c147866b05020ab42248bef18ba4a943ee90e125f23d12224c4b9089208740478421062219ac1878281055a00cc5f981550af32a3c0454449843a023c210866b059e0d2c1a0843f0066112434180b688931134187830d14ee29745358fd30d220eac2548a3d0af204dc0c1408f852630bc10e808f08463152047c03317d20874617808f01161f748708311061e19ac4178280811f0c3c0ad814f188a08246044033852a023c019927f157e29a2047c291043a49fc146808f0dc60b3c1a58341087e0d3413a86df0dae0a54531844904a6309c210877314ed1126187830d14a2294c1d2844894c732646598c5d090a494a371c2cf06960d0421f834d04ea1b8c36b830d17762efc5e3842114c629dc539868f0c35023e14a821d24fe0b3c048808f061a0c4c00391c101aa12e428e8cb70a664c2255fc21d15070b3c0034a77861e0c3452e8a6b075a29da52acbe104a631c2224c30f061a11240488a5494c7295410b8a5c946f13d4336475d895e328a019c033146d0e1e188830d070d0ad630990f4843b087415a875d050e2fa23aec2eb1776298c6198485071a1d72538c7d72255298e14382eb17760c341898be9004e298c007804700b630dc24184f515064d12531c44b14bf0c4418987f28ebb0a2462642b5843a12ec531875d08960c4418982b500b61fce0218022856b0ad423e8a5f09061fcc8b68ccc8fe72fcc94e87db2006398c66a87f319c50ad615a8a5f94c2297a15aca710896010c87c804715720c4426082b518092ae6021830d0626009c27a80db1507037407b814723f529c6225804321f2011c1878bf319a2009c80e8c17029246cc3ec90b700ce03dc536c4f52689296e52b8bcb0906))) (q (ReplayFast.packedGroup 6 0x185e30b8e2718ea325424580071c45185e6958c951c4e2c4405b848f146e387430b8c0b18120a9452184bd242638ba521c1831186290a30bc47d090a185c7114b11946e0a9c70e4a379c4e12e47128cb11c5e28dc08b8e2c946f2c4423e8a371a56389c2418e2518eb09b46574567a3a21d542e08567118d28de588847d18ea36bc7138cb11c5e4b0c712847f146e388a588cb1124a6388a588ce27190a2c4469592c3197d2c4663a8daf09163f3c64a8e1f117218ec31b8b1098eb325470f8c751a56094c042900f055a389c05b84b9256e389265fccb11c5d32ce71284b91c4d31d663a8e26996312f471345778afe15dc2c4872a995f12f47174ca3a07a4a922b9c4f90ae5325664a8e269943451c1428db8992b12f47178811190b12e47124c75897638ac25c90e31c49226e017815111352c663ad8aa6807b00f404b4a6d808229b241cc3690dda06ec41c92aa80df01bc05b406d8dda132403643b38dea0ecc18c4b0f8aa616ca082c3e520c503f6073810481e7018c07e40ef81e603ba583c3d908812986073810294b7039c264850520b6040a467c6f9042e4c4412d46e381ae036c19481828d231d34553457b87be1dd2117c5e7045d0c4e1338313004a02cc15991a5264212e425d8cd086270c4c042828914c215ec67f8b0f18ea0acc8d29321199212fc678431386260a1c5fb4313850e29843484311a5ae055c3ec923721b242dc2f384d31ce1099e13386950dc5099e64284bd19290876188821d051215ea10eca5b043a296c1888b0704ce13045878cc9007e1a72133c31104ce319452d8b1905d62f54014830d06260a1c5fb88cf25f633aa64bc30d06264bea631c5d70342451252dc26706220bac5838c970982332465b8c6314b6494a64bc311160e31d48d0426786222c1c63a829904ce2c3c6508c9705c24ada64bcc97087a2fca650c4c1160d325e25e8cba98eb02b40598b0f872e3042583c68319fe009418884b9234a3372204c02708120222188c3110caa2c1a204cf8108112c1e5838c850d060c4436f834b06822c3c5e2805118ea00d487c8c110ca61e5468384470856276c4eb8c478d161e744ec4b0f869a0d0413a864b21ea32ec581c28f000d0e1e21182d886232c3c5818b0706224ccc5ea431184a631941c38311197618340034b078d062c1a587c683190a2c1e01986770d792c0e34186bd0cee00cc6838c8506960d04187830d05261104041868b08462c0c58383ad161d30be211842b185d30fe4918c318f4a247a5e2c34f147e32ea337c5b1082203c43cb86dd0a291336877800f0916473c250866f08c2118c266918896730fec0729050948b172c2e78e8688b742ec392422f805e428422d4225845e0894386830d178a2ce45228bfd8e963d3a5f8c6bb0c352d9e20082e7088d2c5e20082e9088d2c561b68724956b17040c940cf87aa033a557cf6709723d7402d8f4709763dc2555c34f016d2a8e240838c8d9b238c46e885b20fa17e436684d88ef32a8c3bc85630abe2aaa551cb17163a158455a47798ef22aba522c4a3004501be03780a68f931f245224aa1895a119a217c1f5088d0e461fb839087fb167c1fe842e928b2514011409f80a2027a39bc8f50e6d2a068388a7f86da08dc12d4a65810635cc2418f2e948f0074140481d83ea1112067c0cf023211123e4c14714fe2a023bccb150aca2c7221ac49f0b6d092661f8bb08487100c0d840cf85ea0a0c1bb80cd019e10d474685390a4e046479584050802299452385b921ae3e6425c8fac845b05540a78e2284471274251858e819f04640a38aa30492127c06780cb0285033e06782871185033e124849d05ea0b7417682f3028e10d40688375103a16446bc80cf045a088c29e865b04862d9c20180a484930bcc0a387790492408c4618779028e10d406885390b2109260a380d123a6051c5518375061a408c1248aa10f911de60a38aa306ea1c246bc829b01962fc410481430ab21de25f8c14706ea35e414c881d05361c2406888c30b1e1cf43b9481d8a7210d220bc237082d1f263e4881c886b0bd421a484d909a020a5f5c2630cc510d621a870d0e060bb43314ae395c638a40dc4ae38eb21d5c7b9443586ea0a0c197424788021c74123881c8493100c21a8e831185090e121824895b7129456bc021050109261248c96954b01640514a7f8aca158c53f4aa387fe04647954aa195422fac5fe815917e12a865508caf02aa311a550c15702b630c2523ca4715422b5c2d08ae29543167c2ce8ada948f2a8c550859b154929165408a470abe2912540ca4d150215845434c97819e41fa0fcc0a903f12bce579889e99271d548b34bdd81063f2477a84bb17b920ae31e85468a0720ac28147bb80561eec89543cd8e7e0f343b94c91844e0dca646c3ab1b6131fe3a0879290c717bc59442218942218a10dc02900c900161108005043531de36886db0c3531c60768c698b5206c262ec351068609d262cc4f11dd931266248f1509723c7a624cf1f18923ca425e925b1e5931563388a5e984b00ec0548c24989b062c0a4906916bd312625d8f1e987b00fc5dd84af187931168be8a5e89df13bc8c94c3d889649f48e54bbb89422eea61dc2cd014d0dce1b98d78986f089c1bb406b873e01aa588c25316212d1e3d28b1e96872d1c8198b43170530ae02d92b7184f) (q (ReplayFast.packedGroup 6 0x149448881b302321e14483825706751496225844d1602149227ec44b089a2c4c45384fd0a4b335c7b284831b0d13f658988a7122206cc01080150036007c0b6811912021e14483857506d603fc6d187e70fe240ec4738727123e14dc292853116da245448985bf09f91e1632a891c8aeb2444226890704ae094c419833b9202113c00f844d0aea2cac48f872711b6237447288f520aa1efc56e8e410202242c48a80e106760394186871f0a3214544828f4f0b320efc39887851245229e58981b30896008400a801b003e11347b78f8b1b3a335c488811912022cfc4838b2b114e095c48f8b6d0e4e147c47289150f7e390259fc24d0811229e480844f089a241c12b8b2b123e1c9c47287bf114e390408085d3122a03842cc85149657194448e4b139602126c4884b01802a006c8ed4ad3a00a15ba55ac94313660ebc4ec4a9d868e42ba548c4ab09da399a53ec549089613e42748cd494c3007c09f83cf0289291e06d824506ed0e565238142858f0b1c3388281072a0aaa469c7391b7d22162c48bd68ffb0de417d90608d930f641b882e924651b064cc87ab132d1afe1b7907709bd0cf62aa8a9081db03b420885a90362414c10485dc81e70d8437c8217063a233c41f833d0f7e03ca26fc6ed0e490fae1b592b8879b1324530888509bd0f261be83c9079a2cac20082dd088d0f361e48b8b153a0df47108b1306d62e5c323863d05ea2e4c5ca8445088e2d841e283d508062b4c5aa8b3f16020c1c6468afd106d0b8e20082e3088d0f265c58a9d06fa1ca40d98a7d03d6077c46983c907460f345aa83ff0e7e11041448772879b0e8c58080e515a60c1c1d583f702562cfc64882f3162648cc1b58b2b020208dc3f3884f16721b241c943c991a61ca45c58a9d14fa077c58080e503ee2e440f58ad303660f247a283eb167e29241e68b5507ee04ac35f810106d6089c58946bf8fce1fa440087fd156a05721e6c73f079a455c83143eb97162a740d98a7d03d62b4c0ef8b0111a60f24072837d060a0d8408087e70fd2415418d8db10d7e0bcc5c983eb1b5d0f2607283d907922cfc5aa836102021f9c3f4884f20aa1b02469cb8b153a29f40ef8b0101ca07dc5c881eb15a606cc1be8b990ac62e3459f8cd311a60f0c5aa8cab87ee2186095886091a70df453e81eb15a62e646698b8b153a06cc0ef8b0101ca07dc5c8856316e632b46558b970ca60bfc589836b07d6234a669c3a3075e2d5417983ff08812e361b086f5076e417a1f5c44124660fac595823720a12e2e70f8b8b167e04340674b8b99a63884589835f0a762e441be8535088614a45c583a3171a1bec18d883f10ee394426e8ad30abe0f7c5cc4cd39c422c4c1af853b1722100420183ff16562c045aa82370a6a14a46e38b8b171a39bc38b8cd29c43194c5cb4e1f83e229f270ec0e70665371e07280eb153a14a45c64c9187c63242360c31b0d820e426d7c64f162535e62c29078887f0dc41ea843e9a8715242c94d41892e442a69fc1f72639218669f88609a5b11b46c5468d8e2e0cfc4448506812734b43468099012610e4202871b043a132a69fc8530ffe057269ec36f2571064e09581928997132c0534d3b80c62082029c053267534e63f581009a570d846f640998d1a0a4404c45af927e250410b894c81330bfc049868d19ee1a8c85340939a561a8c0ef840505fe111c1a3869b0d1a0f6c1e28cdd0e36026469c87970b5e024c68890c68127024c05b92bb06f20d1410e916090431be410b88209a731a8c3a1878b1a7134ae20282ff0d361a341ed8cdd0f2a34446954d398362050c698c01d228d34be46e92449a571d043a182ff1a5534b634682ff0d4633de14986bc95fb1c5411d8b388d3707c47f5468d85fe101466e869b0e861d04855931d03e2077c67b8afd0d1a12a4688c01f002a035257ec7430d46344457e4d2b89521a3634686bc916f22b410b88b720aa2b7234dc2ff080a42ac98e81f116921e540ef8cf70d36101466e8e8b05013446049868d222134361d58d058dde33e6849924499ef1d148298db9169244f466fc017014d33761b883d50881335633a90dc99a30fbc11b836524c133363aa91048d57199435a86aa8a7f151c29f87291d852d962e78eb89147092c8b045fb884205545b245f78bee1b0c2fd47378e6e228a172c71f05c933161418b02998332547fc4c5998b234da2a6c54d0e76165262ccc590c2e38840aa8d3122ee34cc1498617010a34f4003910f071a0e5c69a847d1989316662c8d3902b634c41498cc0998b09b469f4cc3834207f2660cc591a72056c6988d3d1a821d541458d2d197f00b48824c59997e12c462c84bb1a7532fe69e8cbf1a5e10f48bb8d32997f0b3c8bb80071a6532ce5d08ba30f562dd2658c19d21ed08be269822e98b7428c62d44738e3e1c742394bab887a06e223bc4ab0a9615348c4845f09f2129c85186290bca006423b4ba997522eac3d58b7a995f428c274917d2581091612280d6992b152c2fe4c8588020a0263ac31500091dae34589d48ecb1d943b58f4e91ff1d5447f4c0b98ba3f42604c23b0d2e427a0c9c3f72162064c403c80710a52c463aa932b19252b661648c2a94871cd41c8461387b6110a275c613092a432a064c0c915b10ca6062804102fe0ca427580dc946f10340d846179966389c30b92c3195d) (ReplayFast.packedGroup 6 0x497c35a89d4988f275c4ed8c4713a9041e19d81071a1628c451487a10d1628ba685c7ab0f4a28cc1b9c68b1459041e14984a500420a04147833b08a2113c6dc9053208e497c2cc86b51a160dcc38389ab145227dc3d78a0f248a3f842d288db12c6280c81d81069b53104481c4da3867632b43d587a1260a28c26c3c33b13b2275c3ce87a913b64c144e74d81894a1274329864f0d2535de6978ef31aa710ac73d4d2f8846109473948f18512129401088f106f20a4c5f24d0b894a127435a86ad0c761a4a673c3dd0881338e0198cba91e323c449fc68b12f923c6144833b130225f435a88f112fe1e743d4898312ee10143ca8799260a1cc43a285990b4a255c4b6897501d624fc1b8896b075a4944922493f880a418422081b303de0e8c0c9893e91e30a244be89810cee18f4323837d12f625e42ef86f10be6216c4788c8d07460f6c1e2893f12da1cd43b085630aca25dc296897299ab07b448f4cd3909234ba656c7ab0f5a2842648c9370f5624aa646c4a500422f969198be5088131361498440980b006c5f3c0a303be029a5f2c3ff05012e661a29018972f26043d08982972b1c6c39c8f4e87670d741d946b3894a1ff41bc8b170d652e4e4f489eb0f3a27b2360c6c1130d2e465c5898096ab2d545124b8b92de1eac4bf4b5594461eac4e94b3f939227a43d589ea965728b451487a513a92b76179891c948b29147b385d11d112ade251849d0a6a14ec2c64a3d894a128c1be8a3d088529865158a290f562752453c44b114e36023f7c7ef141d23d649081ed1425229e225844d1ece120c7ae47ef94561ea45144785934a1e9c4d84727945a1e84515457580c624d2292c063127113f61bc82e286770cec2ba8784867713f419d852509a6128c00a801f200e05a41e580dc86770cec39387ee86770cec26985258a4a4bd43ec901b156e13f42268cd710670a4c1a7433b8a4a00bc97a87d9216e1fbc00a801f09fa091407b86a509461274228844f0676229c5f38da317ca20ca453c015003e13f408e82448677047429292f50fb60e2c19d87ef005e1f6485b80f70d4a23d42de84a30292170c453911f0faa3f7c25280210036043408f8a61014e06148c54a6197ca2a3247ac14901ee128c00d81cb189a061405388a7224e04745f2810d023e2a32453c11d1b511fbe29284fd002a007c22687ef114e134c122811d19ad229e19d844d114e3e4c0ab84e10b9a3e2a453c4f109fa1144227844d19c6339c3b384a3093a444a419c76722251fbe2268f8b0a4a4bd497384d306761f5c43c84fd098e11346738ce309461274228844f0b7a17348a78f928e4f12e473047238946298219dc33b089a3a6c29284fd0e46001c14984fc8e470a7c1758eb31546354a11fc23f0c6913f619d8723089a23d4391872706763d140aa87ef18921114210894309fa001c7a2842102aa022c3ee90e1067600942ba801b089a12e425d82d91f320ab405381a90ec6060a27ec7230896113427e47ef88961134175882f09fa022c3ec901b089a00bc66b8459071a1fba417c01b05c20bdc05147ef8bce022c3ed9003094a127422687ef0b9a12e42b691f31f391fbe19d802509721294228844d19ce3e749018f928e4f15d4391844d0e4d1c8e2ba8e0f08963dbc0178f4506763a940aa808d0fb60e2c3ec901b216e1f547ef87dd21c2341c68584a50042005400d872318921114210890f016e1fbc23e882f014e06140e480f700fe09cc132818911d60a047308fad070a0c0a417c01500360ab4169824d21fd1fbe19d85751c1e112c7b7802f1e8a3a940aa808d0fb242dc80d8723088a312421087dd21c220bc19d8ea50aea383c2258f6f005e055404687d9216e406c3918c490842115c26980070fb60e2c251849d0036029c0c28c1313aa16f4345858d21162762391c44b1ede15d4707802f1a0e342c2268f8b094a128c24e80150036007c17584c11b3a335c7d9804d08ae11641c68067198e0afc26985e71f6203dc17b80db0d26301480a87090fdd15d63918295177e0a1c24e8015012e15d419d8ea518922d84860890e902f41144e547238aea112c7b745758aea312415085751892127400a801b015a028c04b82dd04f20a74487890d1e8a0ea4490817d0eed15d619d8add059e0cec595872305523d142228421121e3d1422580911286052c0ac85748e470a4416788330d7a1a5419d8f45088a1084391890f102e229a595c2cf16270a540034b01893a00541ed80968e470b3c19d83a3084211144e486490caa18fc32889d112de274c4eb87231159229e04889429067229c58082a910652c0619d8add889a23d625c8e9a914f0b3c19d844b114e001c74748a7852220ce167833b1e8a111421089d4902f3d14226814b02b2205c23f8e5724e63e4a40bc44b0aeb392c9398f7686770cec05585750f0b11347078727897238122bac525005e0cec00a801f089a15d43938c490f0a3b7c95280af0fba1f6466b8d93103642dc973825303fe1fe426980f70012205a3c2c5750f0a12e477447858a4a0cec0578727189247f425c8d9c8e4f02cc19d45758a4a0cec0598b028a4b112c2268f6f09fb12e47b2433b8676312400d8fec8677127427e833b204a383a19dc49d204a13f419d801b1aee34a219dc525122213f419d85751bae094c3c289068aeb1274812433b8426)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5400f90ad01a90d6e0918289094a00841ee835b06fa2f921adc28902460f745cc8107049a1a3c33b8451089a196c2f98635202a10049198cdd06b626ac2fb8a188be7041c126868f252e048c1ee8289094a12742288015003e101439c8cdd08820d041bd8f3317ae036a091c293131a1dac14783771372048c19d89d913ae1ea44e786e9020e0db438888f113a2311c530867704f21a8420786a31366274c3cc8d87060e08e42ef85a512b217cc4e683f710b603ac3f249b982460cec3b5898d051e0ddc6238a61094a00841408daf1b711a86228844d0d423f2a3b5c1230ed517de10b86f90bee22cc3e0831c931b048c4ce8107049a0dcc09181070896113447889d1042e261676484b91d9523c6091868713a922ae0958e389083112c1448f01089611342bac4b91dfd120e23685211399106e4e488f10c9a2982091c107049a0a2419d84130246106c2ba88411252112c780844b089a3bfc24188aa925323c4530864d13cd23c63248647167d22ae3558d669083048c144841b094a1274349844b0d6a3c2422684c11dfd15d622582890836113477f8123094a12742ba86930d6a130478445758d0e0a24225841b0246104c083824d0676005400d8a610c9a210403f8d670aea279a292c52513d5210619d812308262984225853b156e2914507441b8676106c215844b08460a4c73d441b820e048c33b833b10821c9c6858e1f0ca218f4323841b10931f8451987a714251f863d687a11429106e3f081e108351f8649087a11245106e20d842b06ca0934225801500361f844908a3313d628944b381f30e2608e449c807f00c603945e492388fc3106c1b2824d0896005400d87a1124627b45138a1f12d207cc38a82390de2177c49d807f0be6018c072884917921f82420c1070246104c126833b094a128c24e845108960054227801b003e21043498a6114562474304864d0f5a411c4f38a0f138207b40f081f3129e04fc4b1893500fe04ac0318d329083041c19d842302460934225844d0d6a210432888ab0f5a27ac355829314c922ae09181070d6a0b444558999142617643af48ab820e048c35a88410c8e18f419d841b08460b4433b88f1131e28345058b490de2177c3a285f3137638ec45548f18246041c35a88410c8e18f4328821d0e360cec20d842305a20d941448451089e23c4381853b1e9e411c29085d90a5a1cc43af89851252262c4c98991131a0c1c07386f309921c547df48f1849a112c00a801b06e626e403e88f0937309342258015003607cc03f88f1852623c2420c33b0856108c168841308a211343608fcd16921d7c5aa87310e8a166411c893f108232b43d58da30b4a247c4e18965140a07b4075819312a121065178921138a284c0f681e103e6254c4b38841127124fe3d687af145d05c66568a2f0f5e284a091c2890676112c0918171061a1c241f1893f1e9e1ce4710493f98f6108c64e4171820e0934144833b08960dcc0b8893f137226fc3b28c79085630ca4dfcc7b085630d24dcc24d0d5524fe225893f0eca31ec5e6825318c105c6083824d06e60a2419d844b193205c44788ef3085639ec355c0150036412a0b8c107049a0dcc3a682890676129424e8451089634bc2118c7b1d6e3ccc781844b002a007c08c80d501b6051c0b884d31bb22b4c7ab41238e32048c1868765051e0dda091c015003e1aac091853d01b5048e3558015003e3894091493f98f22f2c1298c5e91e33bcc6b982531d810dce01080150c1a08c2091c6fd0e32041c12682890cee0cec22580150036338c3b28f4f196a1ce43c28373137623c41d2807f1de6048c6a943738f4e0dca355c6fd0e32041c12686770676112c00a801b089a14b429a853100fe338c3b28f4f196a1ce43c288f10f4e271c35589ec91e3112c22689e113761aae1d28a64820f0a2433b833b0896041c6c088f11bae1c6437e893f137e14b428d853119c61d947a78cb50e721e1458786ab1c4625da355c44b0ca6191435589b91e6e2ec43bf8a2c937f26fc49fc719061a1d9461b893e937f1c644df86fd0896389c32986570c8a0a4c64c8f4f0e7228b44f38a210f4e11b450785211405326663c8423193126fe225844d196e1d946e349b987460e946e389b5137e11b44dc4e27802a007c71189771c4b14ec06d4e238f4e25f495889829baf23c46c08107067611442268dd71c464ac47e6840f0cb24aa42cc8a2906d21ebc5078fe10b4a258c50180eb202614ac4fb4e2391e2360419d8e218d16342c5144dd78d1e3602478c8f10ed636026dfc46d1399360608388f10cee0cec6df8d8114c21ad432586550c822cfc5aa8dd713ae311c4e889d91b0e1d7c37885df0f5225642cc85f3139e22ac2d2903b139a11b407585069c3f28c43d08a2e9baf0a24083833b055a112c14782950526371c6eb8ec11bca403c7794dd7884612e47804dc78896113477f84231e5d36fe08388f10cee0cec228844d12de26045c88b970f5a3f344be897712f61ad43288647260a1d7c4b8897912ae16642d286f10bbe25d42f9846d01d622ac81d8506820f23c4083896f094a00841408293127e0cec5cb8db912fa36be35a925e996b1c64252849d08a21cfc7999214820f12942288021196a0a0414981070e32194c3278d8124061cfc90a410785261294010828111e20cec0838c471b72) (ReplayFast.packedGroup 6 0x5844ec810706761144225844f089a2c943ab87531e5e326c308841b0c96191c31b896f13ae274c3ce87a906da08e423689db139e2734823866f0a46268c4d94229842619340b083a307ce0f8411489d9133a25bc37a835f0632415446e88cb11ea2c544eb41d38c9a074c0b0846b0ed62762235c44b0676041c453893f15c6058423587ed13a229144d4896e948b194c4ea446b88960cec08388a7127e23c4571874d02c2298452286410caa274c23589c8948b058419d89d70f52273c3ce89db0e9a29845c589a913a2106c31b897b13a526a610b83e1133925ee23e8161020e112c227844d0c3a11b432f89cd18ee4242453c33b020e23c42258ae30e9a05842288021002a113c226897b13ae2984388879d0dd21ea459289db139e1d5445393551716106c308863706da411c4e989b3047211b44e6866f0a46268e4ac88031255229e32a826b114e27224bdc44b0676041c57188cb11eb008400a86470ca64d52465c16113a9074e326844b0676041c0e98ae307c223d414588ca91eb112c19d81070f561d340b08a6111ea3c1c17b891e91eb0cec083844b0f5632b42158cd52565232e225833b020e24fc47887ad0fda232c5078a1913561484501821711ea25f249fced10eaa3b3247ac5370c8a279c2368a2091e3112c2268f610eaa3d72465c1070fda0cec3d6844b089a2c943aa8f5d1d9a194c465863d0ca223c410b897712f625c4236852112e923c64d289a9133e11b429089a2919711342258f5d141618f43288a1713c611b42908a00918f018c81f41d391e2074c3268161020e0cec225893f14c22c944df8a4511ea0f342258021002a35dc15193550bce1a0446388cb2006393c523856d1e05291e215808b1b8129161098a2f14c2089c1148641135e28745aa86ef0bbe334c2fc442785c2109a51ac01b0142028c35193049373129401089b8937f0cec0b08a61020e129401089211373024417b82ab0d7a0f3c90c48f5927e23d24a0c93f142629841f089b9128207b449049b9885610941e68bdc9283112c73d8d2f079b0bdc49041d38c9a23c41e681d307c20dda0e9c3cd131a26bc08387ed143a1be42258981042e3b344a0833b0946112c29d8a130a5217042e78ecf1cd2074c2da49419272250428d8a0701ce14c429290589283005400f8a468fdb11442258940879b26140108015143a0f344c68230879b084c11380cd1302034c49c836513f61bdc1e68a13038e28ac328863d0a4a289407f87ed25990f3649c85370a4214941e68a06931b194c51549858c8e28aa4a0c6ff0c3524f62ef85f891e319343b5c10707ce1dda326c161020e0cec4a1864d0ed6254447887ad0f4e254c4aa89258dfa4afa478c76b12a2252c420c53b003e005441cc52d01ad1dae32681611286041c19d83690f561ebc3d28953129625543bb92bf1fc20e8c3838709127a251c4a08839124a1dac2ee85990b4a456c4a4476b929607cc481464d82c2250c19d801b0c9a1dac4a887af0f4a252c4aa894f25623f84053476b82c2250c32681070676114422787190ed6252c3d3894f12aa1f2610e876711a51dae0b089430c9a005400f857d0a76035a326c33b094612742c989530b2a1eac2968950869328a4516879d145505861a4864d02c2041c19d844b0eee2b8c5154349869205d40b0891d0c9a0d240b081070676128c2258015003e077c0f8916901ae035491d8371065e1dac4a789c112c604ac7248e390eae28ac27887768f631e8c514476b87fe0a0c220464d869205841ea83db07ba183619d8015003e035406e81f50a6a1fba1a4c34902c22b721a4c015003e11145b083d5078a0d248918446869312940108c8482c305841a4860d05fe0a44222434982c2005400f82f506922c5c1bd837116c203521a4c16105ea006c05180a70806111c1a4834506f2087400a801b22c202da306cb0104f30bd42224161820e05841be82f5191a0f14252802105020b2435e41618c1a041c0b0877705ea005435e8c05226a09e43d841618c1a0bd4083833b094a127401080150d7a1934087840520f6024c3518cdd0ed6025c0b08dba8ed712942288021002a113c155841f05021844823464d88962c9422681f712421d5c7e48f2e8c1b0f541ed85f68c131a8c14045f7802a007c84345f381aa0dec830435b8b52414a091c015003e035429780dc820f0a4c083410f821e048c50a879d1425048e3d187a91465043e5178a310f3e2842083c12305121294010810706e22f92083c2890246041c1268373088a30141ad86b5089a0a240918b99020e111410e8841089610049198347069217cc129810f105235fa087c015003602bc08745f3889611344c2435b8cee112c67184a5093a0d6c34986090be6048c1be864d0e32041c1268289094611447a7860d07aa0f6c1e2874b20c21aac2fb89e71832229c68881f10a6a1f222fbc3d50a7617da306c37d094a128c5b58a35088117de1be84a509460f6c1e2874b20c206cc0fb81e31242242c48089030ed624122f9c4a5093a0d6c34986090c1a048c144844f0bee26342f9909706aa31322f9c33b0fde23c4222832f03ea17ca4c6c6770896338a478c4a5078a0f6c1ea833b0fde128c3a58405088e06cc0fa81e3145626ac49a894f12c61dae0728b8c8bef048c1448015003e0dec1b885f307b603522f9c33b0fde)) (q (ReplayFast.packedGroup 6 0x289423685611eb90f9651587ad141d0f863d688f113fe27842368a0c8767074c0bb814710810dd626c88cc83a705dc0a381610676074c1ba89d713b21e743d489db139e08b41d98db90796048a1d9c177028e05841ba833b03a627644eb87a9139e1e744ed822d020e112c5308b250eaa1d3c3ab84a500420ecc4ac86091b0d0ece4d9814709461274225812b0722391c42985950ffe05740da83a78a5e24aa1bac177028e0cec0e98171024605dc0a3833b03a605c4113822d02c229840838427044e0a6456d432f894a0084304429988a2113c6dc832b208d08b6251801f02860d6c09f42279c3e1eac3d28a3283a7074c14c8107218a05dc0b0833b044e08a61f18776844f0c343848b95003e051c2518143002a089c4ed89b30f46273c2be80d707c60dd44e7832f051a112c11481f3045a37040a58db283e707cc4874229889638e46f2812b029225640ee8e7a844f0c343848b95003e051c2518143089600543d284d9138e15f41d380d706ea0f8c71c8227065e08a44b4429982ee051c00a801f01ba13c414c42f18e361ce410e8f4e853305dc0a38015003e03743838161020e0cec3b881230e72136424189ce844f0e9c45541d382ee051c0b0833b002a007c4eb81d3044e15f406e833b02ee05844eb81d30afa041c8628147002a007c06b83750e12074c0a384a30896007c0a189c3074e0f8c1978e3902562594114c1dd1aee39ec14c81491bc9089e19d817702c2275c0e98147020e1ddc1f1812283a7051c00a801f09b2284438d873905e208747a787070e1203720bbc33b044e08a40bb81d30c9a112c0ba82831aed08a6145817783a619340bb822902fe0dda114c177044e074c3268161020e0cec11487ab12820cec2c283e5076508a60bb822703a61934083833b07c208a42c283b38e1241d426c42298676041c0b08a6109b619320bbc2270c9a0584083833b076605dc5308171045211ac70f4229876605dc326833b0452089a0bbc3b3044e074c326833b0b0a05dc1d2ca0f05e31ebc51441778676089c1d9864d03a6161426c871b0b12121c08384510896113c10e8767082e1ebc4d683a5042e131417882ab02ee35da1d2c4d9093a112c7608425074a39a44e192a11b71105e10e833b09b21c6c39c8f4f0dce4ac44d28a11131e16344bb821705a2105a2c6d2b1131e087438d87391e9e1b9c0838641141a08ec3208a0d06ba1b3439244d989b228543d28a1089b31ebc3d38a30898b25dc3d7897e8767089c0e9864d020e0cec1d98585098a1364469858d0ca625dc3d389828b1b041c26c88d30c9a074c2c28227067615fe51687a7141d136638c81d30c9a1144225844f02f229443b344c587661bf432681d30b0a121c11381070676131436f83e70ee5131637e871908a2112c22787671e9e234c39f8785042e3b041d289bb0f4e271a1d9c487044e0cec1d989af06ba1be44c68981042e28ac31e8a250472177c2fc88b30f82209c18c842304b10ece243822703a6193419d84c507660cec083844b164a1d5c24381d30c9a13644dc890a89b3112c10b817f1d810ece37887ad0aba26ac5078521042e15fc50183b313ee13247e2883e898b121c378822706761eb40e9855d0c9a13144d58a0f0a4215fc50189f70992136444587c1256a14ec49a44c5890e1bc4113833b0f5a074c2ae864d020e112c592874f0ca625ac4bb83050afe14844b989750e2e132426c888311161f0c3e085eb0765121e11381d30c9a041c19d848708a2112c2c2858d098a282c3d78a1a8b1b114422787190fda282c3d38a190f92287a243c64d020e121c50c89b91231121e3268161020e0cec3f68a61090e136e4dc891e890f0cec08382270fda1934114c7ab137d089e0e98161020e0cec251849d08a2112c11382290c361fb4382870d0e16106c4eb89d914c226742c6879d0c9618dc92289db12de274c46d88e3047225ec45a884b0c4a12f42434229844e074c3268161020e0cec228844f13a2232c10e822913b216144e784db12de190432989d313ae1e8c4ed871b25621d9c4c386110476267492286cd91b622d484f869505e21af226dc16113a208a44ec864d07ce058432681d3045227642c489cb0dee16144e782270aba18444ce82170d9a136c4eb46cd844e058411489d90c9a232c08384a500421bf43b9873f05020b8442c82aa8c230584083833b0e120ddc3b989d70e72120e3d189da8453232c0b0833b0452275c3ce87a913b6273c113864d020e11ae4dc8a3484530584083844b11962c9419d8757044e074c32682290ca625ba114c17f08963b041bb82171339089e465864d0452089c1d1816113a20f844ce86f90c2223d44eb422782c208a44e8821303a6157432681070676112c23589d90de2232c59287570906275c3d489cf0afe272c308822712de1b3458a461193a2084c0108015133a08c46e58641107a274c42d893c890711ac0e984a3093a466c225844d0676058423589d9020e232c59287571e5e18f432889d309062722235c22903a6157432681610b0a16244e789cb08d6275226dc6cd248911ae0b089d10dee084c083833b08d6275c3d189db0d9a1ce492287730e122672235c9d10dee084c31e89d30bbe17e444384da8453074c3268161020e0cec114846b0b0a1c143b989cf0e72276c3d189d50c8e275a235c16113aa) (q (ReplayFast.packedGroup 6 0x6de22a89c880df041c19d841300de1df43d08177044e1c9c29b852d0c8e27ac4fd8455143901be0378a33067606dc2098a2f06d206ec50e86eb046632a40e0423380de28cc19d81b702e2104c5178369037628741198b3f0a3e281c3758711260a39fc4b389c507e20c1c0758843067629840eb8655172108ce5178107067611544fd92b911b6239c45a903b03824c144b38e7f138a08cc28b8a0684671c440758ad503d30cec228844d046618d45aa823b08da1b0428385990ebd070653086950d461a7c3608b550476427a0ddc1e90676104c0db806f1466298431b8b5502e228bc1b481bb03822e440eb8b3f081e1a8c5a48799260a1d142cc85a512ce271450383f1060e11b4075868c83d30cec20981b700de298431b8b55145e0da40dd81c11722075c59f81070d820b441ad825d06ba1a540f4435d904e239c40f88b50c421b0c392435b889a1214240892105ee3c2a0f4c687079a1af20ebca61047208dc5aa86a10d81070619d864b14c106ee0db833b0826192453041b780de26140378107067628740db81bb07c906de0378a1d020e06dc50981bb8a6e27ac22a852d13f506de0378a330c7a289450e810708a2113c3298651130227ac22a89fb0a6a1c0449c9047038e271411c871507da0c1c29a893906ce018c28d8a0701ce3f9407e406f8676114422687ad036e01bc0dd81c1129621241f28fcd1692191c50687451416194c4dd897707520d9411c865113c2105c29a893100c6208406989a4838306ec0db806f020e14b40eb81c10a6e1a841708521081e1a8c5a493050f321cc43a285990a76194c0f4819507e20d744b989f5125e27bc1ad89b686bb11544bc8a17126628044de835b86ca08e4073846d060e1a320f4c97113ba278c49689df136a27941b282390de6039c38b84c9060e0fb47a541c183ae041c0e981c083af0cec2098451089e193c37f86390a76191c39389f712fa24d45108521208e0d9438a82391406270426480e7060e0fb419f88890a0a11b449441bb836e01bc19d8107037607a4296835d03ae1c9c29b864705c1075e08384a50a420d6c98284830e6214ec29b81d70c72191c35641d78d2a075c4f3897113ba278c4ef89b50d3e1bcc2648307071f29a44f241d783a61a7c1c78455132225e450b89331402075c4de438f931625cc4fa892f13de26dc0ebc2d10e2a018c07381d686bb14dc32983b313cd0b864f68a1f08aa27f20f4c33b0f5a113442483e5131e19bc4ff865306760f944bb8365046e0b4431e86470ca2283450589e1082e11b429a8623126222fc4138df483af0c1c66841c18a6e279a0ddc01b014d06564b0845512b503b64f2864112e101be19d87ab0826006c4a88a61044e03b403789c30e8a2d24053406f81da0cec20987ab0e6a0ea40dd8c9100de0d7406689ac80df0cec0e08171060e104c11381d712ca0fc4530806f0ebe169450280eb05c20e3c42887e3032a10ac67b8bdc80df05c40f4841300de29820e0c17103d2089c2098a610d4601be48f82f7012201ba0ddc3a90e6a0c1c209833b0f5605c411381d701da25941f88a6106ce06ec07281c10fc60a660ca869f0d462d5411d86c0832b08cc19d8451089a18d45aa823b0d821d7c2cc8195100e0e3a0ebc33b14c2114422687150e2e2d54502869f0c6a16941a8879883830cec3d580ed12ca0ea41f88851208103b619d822702e2104c53084111b4616a495686a316aa1b0420885a906761eac1ad89c31b461a8c593844d0cde4ab45ce8a0503ae03b419d87ab04760ea4183893706ce039c26241b786761eb43d58413002a007c0a383b509b229840b88227045a06dc06a893701ae0a641b381c113860c1c1f6848712ca10446d185170b524ab43518a0516aa2e7436080e70476413a243c0e5148634e442841b7828e0cec3d684d902e2089c11683b50f5607744b281b709b60fc4068851d135a121c502835d1bda270c075883720a620042cc819489b706dc1da8147002a007c06e89f9053215944e183ed10c1136626c85350a7614f420b89e089b3051c19d8451002a113c00f923b01ae14b4298851b10920f9449890b313fe411c31e8367038225dc38b80e71376283411c8101060e0fb47f244c58fc621448214487876a051c00a801f135a03541ae8ded106e213c521896503bb10440ee8c70890710447ea4417820e0cec1f289f10c8e0f8622a8a0a8767041c327865303a7286422a89f682ef21244ed89d90f3e273a0b0c57f13a9041e241810702c208a40e98177028e128c24e8015003e13c406b853b0b1d05861d9833b07c205840e987270ca62e5c31e86510896005400d844d146627ac51287a7142614ec290807f0a4a40fc50343b386760f840b083b30fc105861f081610676276c4ec879f0766273a1f0c1d302ee051c0b081070676128c24e84510896113c00f844d082e0f844ec84830e06411c0a189b30766273c2c9856311e2391c4ea812b0ca218f44ac89c913a619bc6df448383a605dc0a3846b802a007c213c0dd0a6a035220bc1d302ee051c08380150dfa1ce45ca906b0ee10f860e98177028e041c19d84a3093a112c00a801b003e11341d9859307ca194c31e8651082e01fc06b851b07c224e450389eb1302231c512441782ee051c251849d0b26074c083833b0896113429a852907c2281c4fd89eb1426) (ReplayFast.packedGroup 6 0x7d406b407982ee050c251844f089a01e41a9834b080a100c1ff835b086628544e389690b6e1c0c28a89b114120eb45e8407980f205dc1be8441002a007c1ed8cdd084d01e625282dd15ae0cec0a182f5145a10ec0bb81070946005400d801f089a36e48298e7f1572066c6c88289027e0bcc17681e700f206ec32189e6837706ec3ac87571b3e12047c741bb8372020c3aa847f032712146c54177867605dc3d4814300de064c4ed89cf0376176482941bb867605dc3d4806f0326273c0dd81e1121d06ee0378193067605dc3d489cf036603940aec1ed121d0396037895913661cd419d87a9139e250c55a83910256214442987ff02ba15944e583a707ee0c1c0a1806f13b60cec53080e505324c020c9c33b02ee1ea40a18021002a006c00f8193021e1fbc0498b6c83270cec3d481db028e06cc251801f03c607dc0fa813f120a248c4808193037624320c9c0e5080a24741838735075e0fdc1c8819310a216649809341255a1a8c48d823b1211076e0ed81ef03ee240a0edc021002a006c00f894b03d62db20ddc3c51b7105de0a1806f13ae28c4202817719ba01bc4eb833b06ba0ecc3f7417780de275c0bb81db06ba01bc30689d682ef26b403789d702ee0edc112417780de275c4d683b302ee06ec6958936844b25440edc1eb123d06ee508806f13ae050c518840503660dec0ed81e7088225944a88563078a32ac4e1417780de275c0a18a31080a20dc4278177126e0dec0ed81e7088225944a88a43078a270a0bbc143146211340bb80e501ce25943378a0482ef01bc4eb89ad0366247c0f58b8d12a1050e037833b0efa05dc087834903761e744eb822502860ece0fb891e82870cec3ce835d02860ffc00a801f088a111c1e3912282870cec3ce89ad0e661c4c25284a30042007c4e183f906ba11141ed895102860ecc4bf8379162e0a021d9ca9d075a1bd41af83b5132e08dc1d98447080625941c883e910a10ece182834306f624dc6f6883716720ecc82843b586be0eb418284010d422c5c511837b047224dc6f68837109e41441c883b381ce259450285a7036108960bb806f067606ec3ce89d70efa0d2408784a500420dc41128b1704b20a021aec2ff123d09661b883ff1ab108961b8833b0f3a06cc0f181f503de259449b895101ca08944e183ff07860bd422042258e660ebc1c8812b0326214c2d087ff140a05742b2851713f106ee19d81770efa043c0378015003e276412c82250a7206ec0f780d683770cec0bb877d0692043c03789d903760ecc1eb835d21590ece19d81770efa0d2403789d903760dc458b810f044a0964251849d003616542ee851f0b76100c22382ff0145089612c89fb00de27640dd8371067605dc3be8349043a043c08384510896006c00f8b9308aa2874386835b255e0d940fa80cf085e110c1ab8bf1078608921b2c015003e035a12cc17700de276419d877d069209641aec2ff124109663be833b02ee0d2410e806f13b206ec387835b021e0dc412c844686b71294251835507fe2ff218cc403219109660fb8920837705dc517806f13b20cec3be8349135e0d8c37781bb0c8228943258a1d2572236c46e88b520aa30244cc8b3507460c6a0ddc98102ee26bc03789d906761df40dd8981143a085c51786ef06c6043c95c88dd20aa0c6449083a31a7d06ee0dd89fb02ee28bc4d786ef06c60c1419d877d0692043c31b8649144a2e4c11c87130a5e145c3928939140e236c073846d116a41443c08624837705dc51789af0dde0d8c03789d906761df41a4810f020e0964512872511b622d41ad898104720d743248b930376120429289210c4a0dec0fa8b670d2e26621aec981145e0d8c377872511ba415450e865f042e14e4535893886b70cec0bb877d0692041c3258655143a11545c9425982ee0cec3be8349020e18dc12c42d183ee111a12cca1d08aa18fc4f541bb82ee28bc3778b1511ba4154471882304720d8c03789d906761df41a4810f093a0054966907304260b3c343831b07460aac8568d3f012d05de3be833b02ee06ec12c82d1046714b4186823285a30cec0dd82590a5a27dc08389ab0a4214dc29d8a0313ce24d40e983610c9e18e44be8a2104f3018c2368a5a84b328ac3cf8a0e8377194432381bb143a1df408384a3002a006c22689eb08aa27ec12c863d0ca614d428d8a13144a260403f8525140e16cc2cd846d1b1906ee323821d02ee1df419d879f0376282c29682330a7614b412ec015003e036a0ddc65106761e7c3be87130946005400d844d0376089c12c89f10a6a146c498865313fe16cc31e897700fe039c506806306d611b411c8ad1179e363445f8783101d096610e81770efa14b4119853b0a5a268412c821704b90966296852113de191c12c825d8ca625ca12cc92f0042005400d844d049a018c118807f1ab611b431e89f4844f278429689dc83770cec3cf821d02ee0df43be810709a611544f0863d0ca627944b88233133e06ec29089de8377085c1af823906761e7c083845513c21bc439984c9044e1f0441381bb0632096449683a3059e2072119c719094a128c00a801f0a761c0c7a7874b07fe4abc06b42278bbe1c4c45f86cf18120c141838989133e26d417483c3246506ee3e087f11a5638741d181b304f105de3be806f020e0cec0bb852d13aa272c323853713a2)))) (q (q (ReplayFast.packedGroup 6 0xb3c06792cb1275039610e80b500da01e40a181070676039451882e1143e2e4c4c186e9027e2c5c4cd823702ba26c4387852f06b624ec22382cf2595057610b815d02ef14bc49d415d9a7a018c540413f943e28c44c1837b06e224ec4d88d3d00c6085c471865f10461a8453f899a81cb04fc0368079016a024c22283a301ca0dc448f89071232235c485413f85ea01b205ac0b50a5a01b41be871900f2050c083813f147a110c1a584051e9e1bfc29b82e0827f02d429b80b50a5a01b40a18107027e08cc1e482e113fa26c432786390a4214ec4c18a27141224ec1af8278827f01e403680b506fa4184083852d027e0a7c14b87ed019904fe03c806d01e70df41799060819b24644888455122502d605a807900da050c516837d080a110c066853507aa005400f861301a9033605a80cd13ce01e4036837d028628b4830840508860a7c07982970fd903ce0e9810681c30f844f840cd8a7a01b41be853100f2050c05a8a2d080a110c00a801f019a26ac1eb80d6819b0c5412e40b580da01e40a18015003e02d4070831501e60f2429e80cc81e70df483082ff0ca22442070c06d06fa038432880f2816b01b41be847d016a0384079c647043a1c6403680790286041c25284a305c226c4380825917f903860368079080a41841428442816b11f4036837d00f2191c0a18107016a14d407282e0816b01b41be80790286038405a80e51275038623e8647043a1c6408384510da21c04170853f204d02d6036837d00f22c5c323821d0e32050c3298f4f0c7a28f41d180e1016a287c072c2f520c103864c1906105fe241a05ac36100c6208411b8239132501b60a1806f020e114422789db00da267405a89d50c8e18f40cd89d113a624ac1b080e108aa272c38090470ca626cc4b783ad047234ea070c06f016a27540cd806d002a007c4e480cd8a62036a05ac06f00da267437a83050286276c19d844f089a29844eb87a906c6273c066905313660eb405a89cd0cde1454291895906a624ac3cc92ad06361a8c5aa883715fa1b0205ac33b00de050c4ed806d133a1bd453089d706c61ea44e780cd20a626cc1d68735016a03846c381dd0d4604a436083f508b642c2070c0b500de275c19d80790286276c036899d0dea29841b187a9139e033482989b3075a038459f810712b214bc4e5845513a218dc5aa846d115e223439240b5867601bc03c814313b601b44ce86f513ae0d8c3d489cf019a414c4d983ad01c202d44e584f10bb9038628f85dd139a157429589cb0636137443b883e819b01bc19d89d70f52273c036899d06c61bd4182814313b616642d285a9139a256407580e113660eb4066892b01ca2cfc09f88a901e504fe03789d706c61ef444740f38a56272a072c06f13ae0c141b180e11366039444488e52489039603789d701d61c4419d8a610286276c283846d13a6200c34f81e881c303ac03789d70e220cec530814313b611442278745208e39fc5a486950d3e1b045aa83fb04761f9419f88bb1112427c45489d10e16272a066c06f0286276c19d89d70f52273c2d289cd0b522564075859900da26741b1852f2026272a036c14300de276c38d833b08a2113c18680f313ae1ba43d489cf00da250c0668f4f208e1cc44d98ab5027e273407085990b522564072839101d606d4428892b112214bc45489ca81c301bc22784510286276c066904713660c1c03c80f313ae1ba419d87a9139e01b455a871b061a3d3c398822d0e222984083815d12b2361c20881dd0d2a1a8c34f81b112561b045aa80e106de0fd411d880f0bba0abc479855d059e1d8433b800682bb113c228814300de276c066904700f203cc4eb86e906761ea44e7806d1286128c24e818501ca06d4495852f0b2a177209fc44f08a2050c03789db019a411c07989d70dd20cec3d489cf00da250c226866f0a46256407281b512550336037807901e6275c374833b0f52273c03689430286276c08384a3093a1b44387870d0906272c2ca89d112b2159422a8b3f0a3e17744e685991f8501b6037833b0286276c06989cb019a2cfc28f89cd00da1b44386848313a22564075806f13ae0cec530814313b619545c8836d0e4a404c46d8599116a07043c9406d93ae2cfc28f89cd0e222984186871b08a2113c7a790470e6226cc183841b0caa18fc4e88b9116aa177c1b6806d1695033603780d3139601bc4eb833b14c20c340a189db0e36041c228844f08aa2744386864b1e9e411c5c889b3162a238c411813f019a24aa09fc33b14c2192c5c881d700de275c1b687110896018c401825b12b2084c6c386b518ed03ce03780f313aa041c323865101a606dc4e840f380de275432889c908fa01bc4a18079020e128c24e80150036191c0cd865313a224ac4b7807f08aa018c4e5852d139e164c2b181c31a9501e60a1806f09461274226817700f2276c09f89cf13aa18f44e9819b125603cc4a181fd0b26158c33789cd0ca61944355896f1392018c69640f380de01e40bb89d50c8e274408380f301a605720dbc1b7139503ce037817700f227540cd81b301e5066e32389d1020e14d44e584550a7a2722079c99d13aa191c4e88107125603cc0aec9cb08aa19444e440f38c8e27442988653139225bc03180f2827f01bc03c815d00f201bc0bb852d03e60d9203cc17700f207bc00f852d002a) (q (ReplayFast.packedGroup 6 0x3b6066807901da089c11884050d36279c10e8b950e0e1bf42a34231844e03b406689e108a20054227801f13da279c10e833b0f4627a438c865306fa191c37e863d0dca1cfc11883d9088a05b483c4231936a278c4b88021002a267c118821707ba27944f680790042005400d801f215648cc4a2898916160eac34b8ec6844f0bcc03c40cd819a279a076c06d13d50336076822713d201e419d806d13d60334417868b0d7a197c34f89ed0f4a27241ee8d3e844f25c403c85bd0c8e148411389e313be1bdc26482f700da27ac345806d13d61c6410e8451089e1bf4372873f136a0c1c398864713c61af434a863d071d08ce03c82ff03b707dc17640ed81da194c4f440ed8c8201e417e821d00da27ac06689e301da27240fb8379088a1acc22386bd06aa1d92076c6eb00da27ac19d824d01da01e417e83690f4a1c944f688db256222d44c4823b213e1a5434586bc819b01e410e87050d0a076c19d8b9513da1e944e482ff03ee2aac1518444812f08cc4fc4079923a025c12c80cd1226247410e80790e0e2e5416e8c3f06750c166a3847f1a9109662968304846727a422a8a1a819b134c0838259012e0d2429d823301990d2612c8097069214841ab823309a60b74083833b12320b8422a87a513d10d5e04b8079089e113439c909084670b7419d8c31123a01e4382823286930964269891d012e0c142a1425985ba025c29b851f0a7209641b38369126d096603c825906921c1448c434985ba247419d83490f4a192450d4349923a087403c8b950c92287a171c7050e12269a12cc91d043a01e412c891f06920b8c5ca434986760b743d28922867f0f8c83c4259923e1bdc16e891d012e01e439288dd20aa41f46d883a3076209640f1894884b3247403c82590aba41e2091c3e702450bee2368d8885eb0c3438486e485331ebc19d4097812e0cea0edc45108961a1430d4097812e0a6448781db122d0bc61d289d4853301e437e8299122d0b8e384890a85bb025c4874299812e243c03c87a7123a08ce178892283b71ebc48f41b7939a166c4ed40d185c6260a04bc2dd05f60cfc1b8844105ba01e419f83710466248c17d81b71226034417a81db1206127400a80970946113c22683530806185486481fb120a14542be829912290cfe17a81db0bed0bee1ee807885eb01e416e82ed87ba111216ec2f51239096e3d88a0e844b1bf45ca41db83b624720fac707172907862408d9683b701e41ef81b71226162483c41b785da01e40ed81b7123a1a5403c87390e361144227821d0d3e1b9448d87050dfa1c2448c891f116e242a0edc923123a134c17d8917020e0bb403c845108960c1448f836d03c21c14342861b0c9218dc10989111236076c11c88db11c622d4411825b0902018c31289010d2e0dec0fa8b171211078626982fb122e041c48c80cd044a24240f08c090c7e246a0f0c4d3060a247c03c88b511b6078448082f507ba2072112c4d3060a247c17686ed049a01e417484010d92089448582dd120229ac83688e8860b041c323853701990bee083833b0f46247c48e86470ca20332176c4d3120e247432581070caa0332171c2e30b3e255a171c5990b3603c44ba42dd920e242c10b891885971144227830d22810a662d08248847f1144226823e81e3113c22680f10a2909e61b7836713ad01be037806d13b1050e03681431465097e2ce8a0882bb152c0ae425d80561a9212cc6ed09b908ce2028b06844b0dec21741f385822a920f7c36f1c8107a6017845883cf1e7c1fe41e387ce35e20f0c36f09bd07761be906083b71bb458a41d78baa23da0e0c03b1de106ee165825e836f101481c406d8e9a01b20bbc1490ad5057636e9098821f016466d40e589423002067cde31bd502d60d98396813305646064079924201b6036833b016a026408784050fde01e400a801f05ea2d8466e85f28133033c29c814300f201b40728099127605740bb8445030a2d841e2872312aa06d44e3409981ca06140ae806d00f20bd42228b6101320f143918901121a06d448140e582ba01b403c8143002a007c0728969080605dc223912d00da01e45b0417785fe248a072c15d00da01e4072415d819e01b403c8143003628b4202851f03761c445018177059e05744d58259255e27044a7822d060e14e449a836f01ce06d44b193050d2a331c15f82f9132a25f411b8ec4836b06d4095861682bb033c0ae8539126905760dd8143145a01b403c8405036e110c1d1815c836f06ec0bb806d00f210dc98e891c819f033c0db81bb816a28a20dbc06d019e2b740bbc06d028628b42028079088a111c1d1837b06e224d44d5815d836e4912067c0b500da01e40a18107043a033c1bc82fb0ffa190417184471462289c4cd840307fe0d6c38886e9047625a44e3864b05c21c3c4d88363100605da067c06d00f2033c072c0991469033e07280b500da01e40a1833b14622e4c4c186e906da033c4d8815d13360ba458b844506f60e8c49d8725036f237482a8d2a82bb050c072833b016a2e4c4c18a310dd201b403c8107046e05741bd81b705ea111a0dbc36d0e22100c1ff8969138e148c5048b1501d62b54473415d930608dc00a801b127601fc96582cf124602dc3438bbe819f050c05a8a310dd208740368079094a128c1b882590e1a2c5c3a5835b13363d3c223823706ae) (ReplayFast.packedGroup 6 0x1e400a80ed01fe03440b081f103be08fc28d80d681a3033422680ff19ae006c075809700f2194c323863d01a2077c11f851b032a0b842cf80e081a303440fe8529047d03460d9807903b203c4068893113fe26ec5068977142a018c1b5871701ce03f418383f904723f92068c44d0b8a03440db87a712762824513806305f503b604b80cd00f2128c58785b70a36077c0b0864701d905c603c80af01d501fe07580cd00f2113403f40f3812e014c37e80eb019a01e42268b9500ff02bc165401b812e014c37e80eb019a01e400a801b089a07ac0f281ed067603cc327864700fe05841658b9481e70cec075807903da07540f281eb012e014c37e80cd0946005400d844d01e601fc1658b950b6e03fc11f851b01db0384076881681e70cec04b86fd019a128c3298161172a0d2c95485b50a36074a029c06f094603ac03c81eb03be07dc0f880970e32033400d844d00da050c5098967080a344418683650a36014c50385b50b3a03fa075c09700f201b4075814300de077417f8a2a81d703ac19d809700f20f9c98e817101e61a3c323877711a616140b0417187ce0cec29688850b121ce483c816081e701e41f3931d012e1bf419d80cd102e05c45ca80f303c608c20b8cc2f062503fe07f847f090a363207fc1e11f0903ce0a1833b019a01e417080e10f4e074c40b83df155903ae075846b012d03ae04b807901d6050c079806e81d7025c0758015003e05c407f9153045103fe04b84a3093a14d429d858f01fd05c6186871900f21d941bb82a7116103fe04b8719061a114422787030dca1ce419d80cd0eee0f640b0864703360384076c7a705c103ae1a780970e320c34076876501d503b600d8c3724a903ae1ea806e812f03ac03c801b067603b4595825b03ee025c17c84fd06f20b4420180a6812f03ac07680970676096c03c8b2b03ee050c252844d07ba1114173925d0eda033a076c09701d6050c03c868505ee001a04bc0eb01da0cec595821d012e05c4383844f08a203fc32f871d0d421b9439f8ada81ff2cac03c82fd0d16001a076c17101d601e425280ff03ee08cc33180ed09fa1aba07fc25f01d601e407f81f1027f01e419d825b05fe02dc598844481ff033412c809702e21c1c0758451089e0b94135833b04b60874372873f01fe24dc09f865f12fe1a84031836b132e08dc467833f135904fe03c82ff043a0de4320827116161af43b28c05088903fe19d825b027e1e8c4988d3d11b622d407f83790c8209c45068c09131d03fe69e88e50f7e0dbc03c82ff0cbe25dc3508063131e03fc11b81b3119e11141ea89a4827f01e419d825b05fe24ec4e3836f1a7a0c1c46d88e50f7e06444c1813f00c603fc0ed81b32111064649d807905fe08741bc8641144e09c4585899b0d7a2bf43b2896908060642138c079002a007c58b86c903d60352135c2e50a8a05c4075833b04d6096e12d8a2c84d701e42518451089e113410e82ff0ece11140ef85b70a2a0d1c1a9844084bf03ac12f826b06ea0cea135c17100f209ac03981f10cc60bfc176426b82e2005400d807f04d629241388079003e03541ef90aa84bf018412c809702e2033407580790946006c2be85170a5e234492a82710532190419d825f03ee0b4418c85dc84bf0a8c12f8a31126e2814511827901ce11b42ef81030fce22d481d861f0efe141a12fc6eb06d21e943928a0904be24ea151c9d7139a24ac073836f20ee34f214cc01b11a203ac03c84a501da1abc14c8b2b06750a660fb8b6684b305c40758a1b04b20cea12fc8e501ce1efc0814259943e1e943d189d1141608cc50c423f847e285412f8968847f08fc4af859b12b908fe2cf85a113fd076e50a893b053225a20b8c0eb0285025e0758143019a08c407582e1012e01e40b8881705fe0cec3d181db01c105c63d2833a81db198c11f865881d70a8c0b880ed01d6198c03c806f04b2101417c82d08597295c63642a381da03ac112429986de4b2212cc06f06f2198a091c123090211fc6cc41239b1e12147c340eb8e361ce411d80eb04b21c1c2be81230ee909660b880ed0463074c06640eb81d6104c07682f1067503ae38d8739047603b411880eb135508ee228844f05e903ae0b880ed019a03ac0fa81d281d70d8c3778313059e0d2c1a080ed019a0cec67380ea82e303b438d81710e720964165834106960c4c167823113560d8c11d89d508820e8c682423b82e203b4209825906260d2c39c833b0f2e0bc421585d9182103ae1a5873905e21e5c7f085a50b3225644e680eb0e4a404c46d88e5139640ec3df85070a5e1204081892a846303b451441b580da01e40fb840505e62d841e2869b153a254c11689c5127206d46348966844b1fbc19d417180da28ac076c0ed0127024c03c40ed843a033403c80ed00de4ac45ca81f504b21b9c04b881706d205c44f9898b05ee1a2c35e86950d3e27d411d8ca9213d05c6066817106d21b9c22a8cf905c505c6384822508aa05c44d0422585c605c61d881e3128e11544a640ed843a03b412c806e81db03b4066821d13a2115411289ca81db087406680ed04620cec0b882598e0a2e52118c21d141611544f8822583ea01ba076c21d067605c43d78b950e0e1c1404b40cd93ce087407680cd04620964112806e84b3033407689c913c20a644f44231939227844f687a70675))) (q (ReplayFast.packedGroup 6 0xbd63c586ae85e30e1c15687b30efa4052171c43305c5093e1279170822304940888e3e85db00e424c8abb0956118423184f90bfe32ba172c67700660902171cca709950b860c8812085bb1fdc29f42d194960f6c53a42a782b617d2151c4ad0c161124563845e853704848104299824214fa13cc7910d5d09c63fb919284d7173404b4261912a0f8c5b9425fa45e09cc3e2425b8aa6057a12cc4bb1f69090633286b525ca03ca0aec5d50a92447c258815f096208c40ae423f982a40aa0b8c4b30ce205c20f8c1f1189210945ee423b9c321fe2119c5d10b8e3f02118c76909dd05760ae9224845b43d42738ced073e46220a2cd31028908a60c28a7283df19c40b181ee844f0afc07642258eb62da2069c0d30369088e00891d8842f06440f741f782b22d920fac62714c507c62108b5a83df4b947fa815e83d7056442e819e83bb0ab497c40978972025c6a382eb0127025c25c8d47187200940f5834f1d0a00e424c86cb01263a4c2558fc708c2183c2ff84e90aee15cc0ee40eb978e022a049c0970972351c0f58e9700a203ac6e18093005a467c73541eb812e12e46a380eb1b8649ac7428e7525ea1f748708051187212ec74a8eb5004a0934139826505ae23ac8a141e38322156a0f0d0a30369005600a918483bf00542a641dd802a316a077c01501dd076e00a8ff283b3005453641d5802a17f20e9c0150661070e00a86a6836f005485441b5802a45320cdc01523bd065600a90f88323005439d4171802a4a9a0b1c0150ce9058600a8ffa82bf00542544023802a008a0a1d11d254904fe0a88616827b0cdc75440f3802a1ad433284b11ff203cc64a86d30c4e4bbc2f2413b802a16b207eccf5114503ae14386cb027612bc07e80970d9604ec0548015177a12bc01280ea81a70b24069413b8d9645cc04b8b131a89041e15f80a5198e006497686710502015c35c826315520e8418087450352409a07fc285027503f6148813a81db1c745b740cd94e221d204fc8eb0995025e25c809f1d0a025c23e80cd22da3a4a066c0ed1b86033474b80d11d3503c60ad913e81a31d548a840cd813e3dfc7424097812e027c8bb8e84812f03b404b8e931b8639ac95287d710f2034204fc0ed1b86033404f86b9012e39ac61c8025090a45d474b86b70c4e03cc0788e9281e7005433284b11982480a078c0ed1b86121404b8e6b22ea3a5c04f829f225639f43ed815b20063afc74d40e1802a00fc5dd84af057e0382076c287013d033625e8e98813f025c7358029013e121474280cd1b864a943ee90cd1efe3a5c049902d1d25033604f84851d0a11f461c802504c23f3c33680bf1d2e179c2698e93097a3a6461e8e950ace3a6a04fc0971cd639d41298061019a3a5c77b8e8501da370c05b920f013e403a076c0151872009425786cb01d70b2433880e18952034e257803f092a472c7e7874324b9033604b8e6b1cea094c03086cb052a370c05b8c43241d025e06980971d0a12140668dc3071a0a6c74b40d3812e3a1400384bd1d3230e40129213012e3a1424280cd1b864bd43eb88791d2603463c48e9a819b0a541418097000e3a1204fc2ad18e5025e6f48e971536370c01392951d26024e6668e9a8123005406187f280f3057c74140778cd60a02037c0af013d01b60038f0480a7005420782408043153c1ca401f8732058c09e828080370f2c1404015820e006c037806d002a006c00f8a2f0a62006c029401f8036007c50980150e42025c01086550a66260449c8649143a0fac46e88e520aa1efc03b80d312a614640e181ef140d01de00d8981143a1bac1b689af042e0c72010c72100ee007e00a852d0a56025a00ac01b00f2007c113801503ee008203bc01b0449005600a801b00ee089200ac01f00f20bcc202807916d61a6c00a40778126007a010c1b50889007e00d8142802b005400f91148037006c0108077019a024419d40cd819a0f7c03c81eb044e1112066c0cd00ee008400d8015003e0cec12d85310a7a035a066c01b0ca2006c066807700420cec1ba849b027d033603b8021003601e419d80cd03e214f41ba40cd867601dc010801b002a007c066825b0a62035a066c01b00ee008406681fd002a007c60286c901a9033619d807903be02460b0865106e901de00d85370a5614e40108079002a007c19d80d703da078c59583dd2639008603b871b0e7208ec00d8079094a128c24e802101a2087432a864925620bdc0fa86bd012203841488777019a163a070c0150e361ce411d807905ee0cbc1e8841e812301e400a83e70122107a068c0770e72006c06886fd11a61dc41f385310a6e088a068c077000e0cec38d87390476006c03c8015003e0b3c179831305e207d429c80da819b08b46dd40778512006c07086550cae01dc066853901a101de00d80e100f201dc33b847d09a607d49738341069a00cc5fb82a704e9038600d80e10936006c299867703ea00cc2268cc90e361ce411d837300fe0c4c228844f0e0e411c03c8bd50d1e14c48fe825317ee25b44b5892712fe02441b08d0d0b5d038600d84a3019a14f4293853901a21ad48418da90b69034603c833b05e2101434d40cd803e1c6c39c823b002a036a03fc03318c9006e079809700fe14ec00f801b002a20e404b407f803e025c37e871900fe3d3c39f844d019a05c400d8cd701d6) (q (ReplayFast.packedGroup 6 0x13e804805d009d024e3018f6a809f017c131872f07e5012603f800d03ea00b40248d8b05123c3412992a50fba1f64870881b2036013c7ae848508ae07fc90784d301ee00240238219062a03648fc8093016e0774051404f8092003433b80330976097c7c6404983ea00b403f800d05120b440ed804f090a04042e685cb1892094c95288d903fe483c3ee92e70be217b400480491036211426a85610abe08641b083330fce1fa482a831b19ca0c5c3e1841507120ef2080c07f03ea0a2416881db090a12ec016810104a64a940ff920f0fba4b9c07b8009008e206c2698219062a01fc06c91f91851040635a8485001a3c3c0808a6701250406242866525ca19dc01981a11ef238d444d84d30202093a0edc1f50512003425d81db0b963dfc7b241db80fe0b4401686770066003433286b525ca076c12992a50fba1f6c87088472006085423e82a31ebe3d9417882c905b6299435686af082610ac3168791012e042404f85d903421cbc1ae8cb2842b3bec95241db8d6a199477f8f0f095a08ec0ed821485a3003416882e38b96364a168c00d097636346b492a50d6a1f7442390e117a619dc0198d9305e235d457d8d3502a213842698101012602dc21582d084771a4422441f580fe00346fe8289097637fc0fa8def1526003468e84851bb608ec02382678592309c05141f58d6a19dc01981f484bf1ad40fa4257946e02820eec1dd1f2509562e6836484a300d41ab42358842304a117c02d1652087c26985e8842b054471a410f85260b248b890e91b724592079c5c9180d039e2a7815e801b0a24147800c81c712e497e409d82a636da006c295001a12e46e88ddd01ce347c12980e3013a3dfc6f88fef0fa21f3c870838b097e382414980f282030eec08c81730342176406c81fd06420b8a079cddd010603cc6e28369067503ce35a8f790342093a073d1c7001a12e45fd812725f9038e006829509722fdc12040cd852a3822006c00d00ff01fc12f40bb89621dbc198822f0d2501fe2168240801b12e403f800d1912099c079400d80fe12e40068e771ad63dfc7808481010a02dc013804d190e320c33b809d02ae4a7486c92370faa1f643ed84d309ae179c43990b7200644c412e824d06d608d407b80f90f6e02e405d85ed019a12fc78c40cd8d2a16640668c490b9e1d442b640cd89ae13547f48a6908dd02ee25c8c8904ce021475d8041117a1b8c0dd8189214e0284166810e801b01fc1338241097201fc34a8d6b1efe3c0404e80bb1d7606cc0668481004e013497a840925ce1f6412a84d5216e406c12e81e9042a003407180e68177010424081b3009a12e408c82a50106056c96890d9246e1f543ec84d309aa3f7c43990b70c3244c412e8e3706d602ec073c1010fce22d481d88ad23ad01fe073807f013a12e4128845306fe0902128c07f013a19dc9498ce30481039e25c838f04ae01fc240804d0cee1a5497a84090f764b9c3ea87d904a21bdc43990b718a6097423780e724dd095e03f809d09724a4c1b7407f86fa3dfc25c807f06de12e41c781b30d6a199416486ad0c3a095a165c119064e384a12bc481009a00bc04492e708121f543ec84d504ae21cc85b846f04ba12fc073850280ff0df47bf837106fa19dc25c846907220c3403f8bd50596304402683108723021405b912f0d6a1994972837d09720b2485380a30d5a405420880570c4e0d6408f8327071e120425c84090f7609342f384bf021e3b8a1c7c28f1ab90df625c8f7f06fe1ad433292e506fa04641c7917105921ab4313839100320c9c829828087230b2470984bf1ed10e3e08c86b50cca4b9425c8f7f06fe0e3c00c917105920a04356862720a60c9e02c800f002e139c3c8878b013e1b9427b832701b50e3e8fe84b90f8d01e60cc807886ff32ec8fe8bd486fb021405b86b50cca4a943ee88451efe12e4874801906fa3a1c0ab82c905020a4c1c2808308323dba1bec019254a1f6c1c580850cca12e48fe8d4922e20b241408745214e0a4c20587df030a020c0d48aff0b86365a1bacb5d25ea3a1a170c15b0831068e0d1917e84bf00d402881950d6a1994972825f023a126c75a812711a2099416486ad202a029c3228411262a17742a24127806a01440ca9323024d027625c809d052a381a04ec4b919de33ac78b86b50cca02746ca828f05923b8435691fd0c4e3d9c25680430c1611241708aa0813b12e41648cef19d6027425f8fa0824f014475a83bb19e90276028932309361ad433286ad202a029c31685a911d616c4093809c86e733d48b0437189720dbe1478eca86db10ac2e781cc86d3173c7074311805e0c421b3c42b0b9e2dd21b2c15716ba1f743ed8363a1c20e2c1afc42b232d0d761f3837e86b7030c0b480dc86af030c0114355810607c45fc8e7683bf05d408c8045095613ec79085db25e2077c97f434982a23162115c10905b9088e24b84f522020d24861822b04450b762ed860120de1e2c16e40e98eae03a21a4c4f5023a036219fc15b02a22f045d8433b83662bfc210818522860b4a198c4b122f10ca6194908f07364cda197c5d90f164a0218ec17301b10c66008931884b719a412d43078cce375217fc60308bd0bf61758d2684ff407413f8a72842f104461d41f58c1612b424a846300264084279866503ea085c22442fb8512367a17ccabb2411) (ReplayFast.packedGroup 6 0x1ac42088c56841b23e465c416f818608340b74225897a3d8a101c22521f63fc20eec1dd0406001c7b742cda1ea492431d91088407080c0eec4bb03b90a860b991028407080c7d8429f801e43b2078c15b15ea03c214dc1570b861382139c4210b2d080e93f82031c1e3674124d11d2255037e07b80de8487009c5594203a3323fdc5f191ad04064b0c0ee84c31f65080e1558039093213d408e8a4f048a03be00e80ee83ff001c6f941f5a0ba2b920eecfad09723e64003805b1efa43bc25e8fc082d3122498441678cce19a414d41538e3a1c6432c40cd9efe01e205dc2e5157e3cd2058c02d153d01e614a806f851201e403780b11d3e382478c8293176217ec1268e9f1e3210ac2228a75266602da058c4bd019a01e41448153016217440378025001a3dec7938e151a1e10ac05d8bb1088a055453a92d1016e1f743ed805106c5033603c828902a6003425e84b90ba23dec7938e151cca3e5c0a48b5f0fba1f6c870838b00b60d7a058c06f051217740a9800d00f2059c25e85d11c2a3edc0ab80cd0161059e037828902a6003403c84bd0bba17440128f271a1e3edc1b384b9150a2a747cb805b016e090c05382c50739054e03c806f001a12f475640cd82d22b7a03cc2950976054c0ee8079019a130c0068e0d001a3c740fa8e5f0856340c67f85c925ea1f6c1c580bb0106059c60940bb86624a7c05d41f58f96419c5af40cd897600342618f6c80f30a840ee84bb02a601e4149800d0106130c21285c91c1a055496887db0716304c0c2818b22ae397a03cc4bb03ba033465e800d1eda0b3c18984c100f23d6a066c4bb02a617240ee800d1eda1dfc14f8083084a12c40668b7b05e62a220eec1530b9201bc2ee829301620a1c0ee815309760a4c04184c30b9200347d28e0d02b21d640fa41dd82a612ec149808300de177400681dd050e3d9c0ac8df10bea227c7278f5706dd07762e48f011eda10ac3bf832e83a7123c9844153897601bc0068ea30efe054c25882891cee0a4c041844506aa2e0c3cc879b18fe420c1a181ff051e2bb203cc05b091e11d428885210a16075403c8beb05de10320a9c5dd021e0034751877f065e2e943cd908316ae2e8c1d482930105045647c8ce0819b31fc3c9874302bd02c622281f116e902be0568a8480f3197433186290e52074a037c0af00f202c47b482891126033472d8f1919e633c401782931762108c0a7808d0fba43841478ee316a201bc6cb40b180f2224c057800d03ba02bc0068293176202c421184b915ca4bd43ee90e105b20ab425e8e651f2e053c02d8be723d62b2a03cc0af022a080c0a98f691f42382401782931762056c1448f19011a1f7442282e1070a01e20a9c115040602bc0068ae502a638442e5829317620a246f08423104a348c894828f1ba5054e00680af15ca0a4c5d888ef005e172c1654115815e04547b48e5b019a3e841498bb102a61d6401782890cd63c64211808d0fba1f6c870884520060b841e0856f070a0c54269828f1dc6046443e8b510502365c15682d50f890456057800d052604540eec4bd096a385208ac0850492022c3eb887915ca12f408a40b1897a02c208acfb70b96131c242804b1b4d02c61448f26815f130c00680af09763db4149828f1dce02c414a8e0c81cb21541dc40b18106108c0068d0319fe0b3c16681151b36094c8fe912b01623e243ee85bd00b6438416982ad091e305c8f593090c5247fc28580e5240504566818cff00dd02c604282cf00c2094c8fe912b1f121f7402d90e105a60ab40ee91eb15ce2f9c0588e5e815f003425d82891e3901be05787c502ea04541398cb1246a01ba197cba526822dd2165c75905950ca69529005054d0b361668fa4827b2c345a38b22822f045c09e87af0f4e2eba09ec11717061e8c5bf405f891e04f402f4327897a3612166ceeb1f5509e6166827884831424120431b91f22a620b7c16f0651041e55d810680d71b74035423384660ce2077c01101dd088e08e8222862f154c19740fb8aa203ea118c4b104610c1e3028306810313c4040431189623cca178c4ab14f901ae36c806a85cb122c23b42d18e52357a0c9cf8303263d72165c15b154d097e82984070d6109060d090648477025c74841ff884607fa077c4cf01dd08662ee810f14f103be0778514821f043c10c823b1e9a3a7a087c10f22663a9211dc5c90b823a7210cc5d1066e17147534215974a2e8c3d08b7480bf017c93b835883ff2d3c59b83ad170107d60178aa6801b0a3c00641db89ee03620cbcba916762e9c3d08b76827b1c7c19a409d810631bc04e8e06822f2e945d087a516e9043e0cb813c801b0a54006407f8b9a355a024c41125510036024807f001a202a03fc049001a045c66482410526012403f800d022e36241448f0b1f06094c35a866501060b248b886ad0c4e043c1648dfb02b6362489587db2006332c66482cb1f0a17d47c5410f859200346c48dfb1e1644ac3ed838b0fba438474880b7214e076c08781a91f09077602d92b7241a02da0edc5c306750126172807f0092076c0068d5b0976496c6b041db8092076c00681171dad076e25d8049001a076c6e7807f1ba6303c56c41db822e012400681db1efe3b220edc00d03b6003476f848514ce025c7bc8e310b96131c85e8a7683b712ec76c41018b6211ea024c1170091))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc645804f002201b421e828305b102fe690843d1b3d02ee6d5925b02450206144806d8022001c027800d19d1013e02780810022114c1b7800d00d902060278011000e003425c84bd1e8101b625d806c809f0a1c144804e80e312f41ae404f802201c425c804f232a12e42389034809f00440278071010202ec408880c8177204405a84711859020604082e5012d020604091a5261d0206238808117d212ec6e4408180b612f404082bf1bf21ae416a4081a34a3732038c0bb009e00441899107183e12e424282b3017e38047298cd90292436426984bd1f3619c408386b90c661abc13c86270c5a1e2c2ea84e705a2496437283bf00e2020412740bf897211c490580be81770c4c100809700b602ea070cfb7001a3ed2029c71b00a5013e143804e81773d1c04b404f8022013c00680bb08e2038482e80fb89724652070c313009e004405d80e105f212141b38a67012d0386006847104b211c400684b906ce3e3a05dc011009e02ec82e84b9206902ee05d84b9001a0d9c7008367235e09ac05fc4b9005612141418dcf0bde2f6a05dc4b9057e04046fe404f809e0a246b2406f80de386a027c01108e24d4c0088471007f12f49ab40118022013c0708d6d1ace02ec01f80be8177013c00884b91ad2359c0708d6d23ba013c00884b91ad2359c5e180e11ada0c4c6aa80fb017635ba07dc04f0022345c6b380e1194635b205fc4b90e9235a2008c04f002215d482e804f06fa004600880bf0022013c07083268023004402790f32692004462a832e80230cbc0278163002212e407d401191f2058c1898011017620320b1c4b902c60af46ed432f8086013c070832f1e4612e49348f0c865f013c07082491bbd0c9e25c875d1e190bee0bc92a281f74a4c788404f81f6013c1b180fb009e0c9a17ac4b91af9013e07080fb009e45dc0f042f182f2350a0f0c4b91b15013e07d80e10626078401f8749009e096e25e8da083c30c4c07d80e121a60782122c2451a4d078602782fb1b4202d48d28d4a81f70a1c07d81e120ba096c134c4b9066d096e07d825b09720784070905d1eba46bc04b85d5001a12e47b086b91eca09a460f8e4284d3174425c814915be34240bf8f2e83c30c4c07080fb21e609a425582bf0d72460407681e084d312e413484bb1f1909a625c8269057e010c35c837f17760bd212dc0e101f6096c1b441e18bfe183c0f042e189560b7e2a781b484b70c4c8bb804f06ad03ee070831301f60b820ebc4b103ae0b7c12d81af0f290b8617084b905ca0d847b18097016a3d8435d815d00de3d92172c0b305061242170cf7505ca3a2405a8f730d760b8425c91071eb90b9625c91a51eb90b7e2ea82de85c301bc7bb40fb81c203ec8bb830881f7038407d8163862623e417292c109164c24548850b0c1e395207dc6c511dd00462458473091612ac178816308c24c2c00880fb23110af6755928885471c7c17040e1854603841c48d670d2a12e41978d68854703841b883890aea49fc25c800d1bb63c4401382a3057a025a151cddb004e0034788838f1c6a05441514045808a4bfc303851908c50e3e7bc93468713038443d8371a0ba0dc4070837d897a3c221b8c0e121e61b141b7c4bb10d10bfe2568669243e0bfa15ec15705470dbc62440e181c20a8c14384b905790b666d28d63065236b215ecd1d105200346c782831ab60cec6c942a3857a43cc15e80e1097a1b1463542459a4a02d4689422d9a4e36ac16c8da681c312f415e80e1048a08b414386c51ea108b61be822d0546009c0ab836f0d8a0d7625d8fc085471b1425d8eac845b08b41438370845b0d7494e87db2006173447c83130d8a12ec1168fbc848b038425c8fe301c20af41be8097097209ac18982451f3612e4013815706de3e7a122c4b9022a4a743ed9003045b1aec24a81670545038615e90f3057a08b41be83890976025c25c8313048a0afc35c80ed01c236d4702875520022274866911b0cf1091625c82bf0d7203b40708dff0352026c053800f071e2eec27984e50d5e46e4356422d857a0df41c484bb012e09ac013815706de12e4189822d253a1f6c801838b0faa3f7c0ab82bf06261ae47cc8e5711924c9c7a284d3071e029c0c292e1039602e407b804304890e3e0768495002e003c6de8bbb08ca1abc3c59188845b08b40d48f98845b0afc35c80ed04590e261be90f3001a09ac25c8389050e38021c4c4b9001a009c14281b905963e721bfc4e7231243d21bec37d234a12e405984bb19023e5a1bec31305f10dc61448e1686df172c3aa8aa6845b08b47cc404f891211cc35c862b099a4214027435da58e3ac212fd25b04bd095e02d85110a1a095a12fc8f904bd0af6143835c84bf1ae43159009009e005c15e825f210a1ac42538a3a86bb12f41ae8df706d312e44088dee86cf0afc080d0d700b61ae431581010d610d962ec908c86bb0d741938363897235f402d82bf21ae1ae431586b108f612ec2d88d8286bb12f414484b906c60d7482e8f6086bb12e4408835c86c712e47b18361a20e2b921aec0d11ec909fe02881a904fe09421abc4b91bf90c660a892df25a5032e065831886771d5465f4339a6621f7219bc4bb1ebd0cd63bb839b0ee10cce21c843306b1076e19581da865f43cc6b842ef8a964622170c71d08f10b662df80f085ab016c31590d708f6) (ReplayFast.packedGroup 6 0x380c05484af00a200e424c911700fa01ec336852f0c962a1202ac00324d600fc03f8055101901fe025800280231734008405580aa000c175803f06dd015601f82cf0cee000c02a81f903ba12f425d8f5111de0954756403fa1c6000a008c00300722d740ab8bc6800700fc001801105ea0204008c0f5000612e43dc80d3002231546c54011800612e407a82e30006004407a87b901a603ac0d080e1053e01fa075c003002212e407a8d4702ae010c03fc01101d601fa07ad05d01a503860a88f7918b1034e00184bd097620a43628da680e316dc2dc855100e10046069800309723474148807f007e4a0c00840d3a1e61b143ae8f5080e3154c022404f89da12ac2a485d5232640bc3a6814711c1000e25c807101a6013c070800321e640d2070c04f00e2034c7a8404f807e49fc06984b9066e417493f804f01a7441c06940df801e384a069c07101a612e490e80d3007e12e493f822481a7034c2a480df064a000a06fc17101a701c401f8011097201fc167867701a6000c5fa8bf31bfa037c18b80e10bb2068424a867321da0a6400c82c70221038627586010241037e03f803f002212e403880031b86381421582b51b9e094c16d882d216a470a069cac5007e004425c807f0476009406f8f5d051a3b24069825305b620b485a91c31ec9037e55d8c3c80e3021403f8249000700fc040826900fe00fc00884b9010237bc89587db07161f74870802700e20b3c25e8f630c02000c23e80df016e025c7b285d108564be416d82ad00c6073c05240df837632e465b81a11eca33347ae80f50455000e89587d710f212e465c8cb7098e0c7c8a880150e9a000c13582711eb9000e8a8874d22561f5c43c84c70b7a0c7c33b8003004e12e47b28ccd05e23d72040c03f220e07d2038c03f002212e403f80711bde3b2489587dd21c22d4419b80d30102025a069c4b908563d92040d12b0fba43845a884130fb242dc8f682ad04a6009c25c8e13008e086c07b85d919863d9466684231eba05e47974071897a00fc038905d1da501c625e803f002201fc33b82cf010237dc1648c2b00e1020625e803f002201fc167912b23da1f7415690e118562d44040847d04da2b82040d12b0fae21e426384bb22a21eb47be407f80fe034c040889681a700fc25c807f01023d8425e80df09723e6c33884b9095e336401980d281bf00fc008807f01023144040803f002212e403f84bd1f363d84167867101be11f416480e1020202dc8748017001e00647a4801b079e04da080c2c90ce612e466c8033059e12ec7ca85d91c260c5c00c805905320b1c08440e1807e0044040807f0005037e040803f002212e403f8e011db612f47cd82cf242212ec02382671f2902ee055929081033dfc006803f0972089403fc03f00fe00348798b2480ff441c4069107258e013a036c42316a1013e572803f807e2a0c05d804f00da020403f803f097234746c7829715ee356a027c03f1506013a038c4bb03fd00fe038803f020101c600684bd0f6a00fe14a803f00e212e4006921c8003094c3fc80df000100fe0388295001a00fa038c071001a21940db804f00e212f425c800d090a3e4433b803322564b9c3eb84d310f212ec7cb80e1022a09ac2634115877604540d08119054a17640b98edd03fa0364129843308720ccc1ec877901e308f426540e180e212f400684b91f2244ac3ed90031e86056c75f8f9e80e312f4070804f090a003489587d710f2075c0388233098d01c600681d7090a4b9c26987bb0bce016c25885db0dae4a8425d8bb11cca053c03884230af20ab424791eb17ce3d62070c085009e0b3c88380e1016e121407840e1897a441c070804f090a00ac006912b25ce1f74269881b097605cc08c82a501b23bbc18a8253261a4842078c48f0431038688384bd0976003433b8bb101c22d4c0ad87db20063afc7e04081810212f482e804f18d50206040806d009e0044078847d166503c6144925b048a0e34647408180fe01b414e808100da013c078801082c71ae48d840f181e20406006882881e312e468e843d1b1d02068d2806c80ff01b4143806d009e004403f808110221ee2040c00d09720d9c68e8d751b1e00bc5a08d9280ff0204036804f00fe0a246a8816318d501fe25c807f010201b402781b7220e040404b40bb850e01b203fc06d050e01fc036804f062602ec25c8d8b04be096a05dc07f010201b402784b9017617340c9800d01e220446ba40f1902234740788d8e832702ec14484b9020223b425d81a91b4e02d46d24101900a02d46c740bfa4b208ba05dc09711da06a46a6407f809e0204036801101760a1c22980bf0972040423e81b903c201fc136819280ff11f425c807f04da35d40788d1c83c311f41368122837306e46a581631b4106e66a68163045a35ea0b1c0b516c50406249838d16c502fe0068c7c817701b4143808100da013c00888c3017e0a24008847d00da013c22980bb1a3609b412240bb802211fc23e804f25a212f43ed900301762ccc0f0830519ae400469a40bf8512040468c8d25017e0a0c68a4101805e0e346cf81b91a9e17340b1408180da0b9404040bf9ffe21bc8668b2f1a5102060368287010201b40278011017e04020b1c2cb1b5904065d58d18817f0044027806d010202cc22984b7017e12f407f82fc817f0044027806d0102)) (q (ReplayFast.packedGroup 6 0x2c6006813e80eb02c408a84f505a2114c0a1800d06ba088c1bf83d500ea03ec2f385c304060f62111d0f50446050c006835d05a2179c58881008447055c1a48bdf01f5050e168813f8986096a058c0b104b61b1420d40b1859204540a180b104460dfc1a4800d01ea04fc08081a11c263cf400b838501161f7442282a10832020a111c37f001a1554900813e8163050c1bf800d06ba04548d782bf01f6055c058809b02020e145ae87dd108a3be41ee40b1822a050c1bf91af01f6055c006835d03fe0a0c0808081016240020a1c3af075230f2048c091060a0bac08a4091822a115433b8143069e012c557820b051a0144111828b0122060a0a1c677238e0d3c03e8aaf02860bd222ac11508be2abc8da80a905ea4bd43ee90e12666012c11e824d08aa0b6a22fd26b05e1116e00c807688ab10ac17644458cd6039a1fcc2a9010507c633b82cf036615743bb844503e23ce41fc445184a60f1a227c5530e82057a02ec34706a6017402f444da0020952225c1f7012d112626083a0812713d404944478bf6020a221c14902ae08cc9268aae887b138c84a4231846248920a0c1f705b101ae368806a803f0e640a0801e88770eac260833688670df41ce80b5074110be175835d016a096a216c3a1084f13040dd441f85d6096c20dc4c103ad105e1cb84c10475105612f84c103c110161468083164a0af407582530809102e15e80eb0546094c026821a87ab012c1bf81c507a910261d081c504cd00ee021803b007d002600490b8880f47f40dc440595f210847984403859e0c4c24a86b90ce646244608bea87e30fc419b436d86da0dba200c74323950ffe0068b2487f321ac7a242b9896e06d209fc3f906b9047e0ab813e821b043408f9259057246ea1fec73706c10fee5a881ce87f303ec08a8a8f02010fc61f8823a83df06d435c86331552189c2d581ef0e5215021fbd24d06fd0fd63aa827087e7324c13843f183722a3c09343ed88421d6c1de43eb81061ddc22283e722710fa680288fe87cf1d5c3ad82ec87cb1b545ff43e3829e08ca0f1c1e302bd0db60a6900111320db21f0d0bf01050f76142808287b705340ab837087b30a4404143d7969a020a1eac04b05790f461e4837e800300a400040458e3e0112066c5990199041e341810680d71b7c03542418aa209021e6c55709a10a6624a82988797054411943c986ba10f415e43c788420b4a1e1c84523450276129807e8007000c04e435580060d521bac00306e90ede001884c876b000c5e243b380062ee21d8c0031a010ebe0018bd48757000c7d743a980062f621d3c00318390e960018cfa8107000c04143a1800638321cec0031c150e6e0018cc8872f000c75143918006341a1c7c00319fd0e260018cfc86ff000c68f437d800637121b8c0031b6d0dbe0018e0e86d3000c6814363800631021b0c0030ba50d760018d9886af000c772433780063e1a197c0031f510c9e0018fb0864b000c750431f80063c6a18bc0031e010c260018f1c860b000c78b42fd8006322217ac0031c0d0bc60018fa285db000c7d342e580063e82171c0031c110b660018fac85ab000c74f42d18006365a15ec0031afd0a8e0018f5a853f000c7b4427180063dba136c0031d0d09ae0018cba84d3000c65e426780063db212fc0031f55096e0018d9a84b3000c7d2425580063eca125c0031e3109260018e76848b000c752423d80063a72119c0031c8908be0018e5c845b000c72f422b800638ca112c003183508660018e5a841b000c73041ff800634da0fec0031c9907e60018e3683eb000c7c441e180063e120ebc0031b11073e0018ed48377000c6fd41b980063e0a0c9c0031e1504de0018cca824f000c7c5411580063652080c0031b3903ee0018d4881eb000c6b540eb80063b2a070c0031dc5034e0018eba812f000c77440818006357203fc0031cd901f60018ee080f7000c6e8406f80063b9a02ac00318c900fe0018df08067000c6ee402580062fea008c003009639da001c0030022009400684bd00660154028804b093601bc01f807d25ae1f6c801811d1d6a01ec45c90e30c82191403c85dd1f822a2c2a3407b80aa01ec012800d000601bc25c84bd00fa014412a8f9e80fb12f4012800d0972000c24d8051006600447c88f471172492432080791f7501ee01284b900060bac25e800d10fe3c4a037c0030096014425e8025001a01ec04b4055897a009400680110006126c02a8c251172438c924864100dd015625c8003097a009400691c71c0500ce012867700660154012800d0cee00cc0ae885e80f712ec44040558006126c02882a3117218a4984850b03aa19ac901864124910096012803f80060144008803f21c64024572403f802212e4106800309763d7c25e81271ec500961a78002802301f402a800d004a004407d4025807e000c02a800d00f601fc25c801100a23c440258025012e09547ce407f897201540088003001a438c028916f1c01009600190e3097201fc008c07d0006012c0128055010212e404b801105da333c25d81271f1902060019199097240d4001804b0972009402a8051264612645fa933f035a33d412588d111d501c621a807080ff000c02a800d235a3e3a03ec0032586015203dc2eb0005015600191ad00aa0c24001926b097212f402a8003009609ac04b8f9b0022) (q (ReplayFast.packedGroup 6 0x30613390e300ef130415140738072014401a80c1032a492c00e80c500ee09a4039811d01b20cac065ce55022501ce8e3803900ee00fc025826d21aa08cc0a4801104d2492c06280b900a200d40ca80c100c2020c21080e50122061c06c80f702362a340518073019603ac7ab87db071608a40e440cb810608cc01f828f01962c9441d85e70d8d061e01c804b04da020c21091c7007e05241348051006a065418a818701d60cb4191883b1caa07643ee83c32219061e01c82eb009609b48e3803f0292084c7ab87d51fbe48f414f81b7055503961348051006a06541cf8c4a80ef492c05c801d21aa014401a8195018200448e3804b00c20d3c0df8091023a036418a807706fa00941b883db0cd6044c0418421054e039409941138642044a03bc83300ed044e546801a80ef06fc0308091022600bc08e80d9062a0d3c92580b9003a43540288035032a03040088083011a1f547ef82c108422dc41c28077074e08aa03bc061037e02440418011005e0bac089808d023a036406090d52496007405c87d51fbe0b04210834f00964b840c3802f062a2dc41c2828f00ee0ddc162843f152e2b0c35f8acc85830d3c0288035032a012c1b1861702660a9e1c2822b883601da0dfc34f249602e400e90d500a200d40ca80c1238e012c0df836306fa185c147829300fe020c1db8fb90faa3f7c0998385058201da0dfc34f0096471c86a924b017206dc0df82e306e208ac7ef88090526020c1db818b238e09de079836e845748f414983b6837f0d3c008805121aa492c05c802f037e04e4147822b254a1f7410690e10ff506fe008834f21aa492c05c81b704322d7c3ee87d521c23f7c0a48051025e061414980a701060ab405e401185d600448e3803300720c5c1538083069e0a3c06981bf0faa3f7c17e824b04ee1f7440d811d00a200d4011820505d6034c8e3803300720c5c017922084ef02e4061827703f10bf68e382eb006600e418b8011054e020c17e834f051e034c0df87d51fbe00d40aa8313009606dc13f81f9030604741dd80d7017204bc1cfc18506bf106c53942a780720bac4198316823f094408e8eb523ee21f2089c04b023e0ecc942808281fb0a541a7403997c22b041cf81130072012c935849908c2119425085e701fa01fc03d815701161f7486682a681fb126401c8a3f00a20d7c01280fd0742106c05383a5035e115626182e2874b009422a40fd947e00e4012805101f90d7e2f3849924d628fc01c82eb005a0d7c008929b0fba43341d240fd8592497410b80fc874b0bac935867b063d0d7e2f3804b254a1f743ed90cd21c20e2c1af867b06490d7e0288157074a173c1af43a58bce19ec02882eb074a106c053846b035e0772235c3a508ab0144757441b80a20b0616282c106e50e7e8d6806101210a9e33d8356822746b402580512186125c0898d410c9e178c24b81130a1e150a0dfc1551ead06ae017803100f5067e175855d03660f5206ec4c103f90266175855d00ea0a1c0d983d5073a4a743ed838b01ba0c9c04c83dc81bb0bac2ae8075050e06cc1ea839d02860b3c1a4818501ba23b419b84c10756067c04d832e81bb061447682b300c206cc1ea80dd066e13041d580a5050a0bdc12740dd836601840a183d5059e0d2427a83dd050e01840d983d507461d6c0c180dd084a1ddc56782f31499037614381b30746060c3ad818500c2050c1ea82cf0692010c1b7929d0fb6037480181bf176a083206ec0dd108a479a06ec2b307820c5466f80dc81372aec15983bb09ce026c0d5839f0805067e94e87db2006067c14280830eb60a9c193434984da2c9418b8287069200fc94e87db20061a6413843d582863dfc1ea8289062d0f5603a8143051e3dfc075826d04a60a5420d803e82bf403c01f414387aa057c0a18455000d118e22981ce88ab115422fc28f039d1156006828f08a713040374451851e01fa1eac15f0286001c03a83d5047609248fe837d05520d5422843d582be050c003800d00ea0f541e88453000d1146129845088a7094c1498295010606ec21084518f9a3fba1eac143000e01d41ea844784a6106e149844687ab050c003815f001a0f4618483678982064a0afc143000e003403a815f06ce0c2488384c304950d9e0038085016e016c05182ad25ea1f6c1c591ed051e01fc147805b014206141498083046a170c88380e083a7095c0e9415f8286016c003807502be0ab41498295051e020c01980b706fa01ec22880a1106206141c58aff0b86441c171415fa56e0a5405b4143850e050c0af82890739057e0a1815f051220441d5910703df130c197415f82860b3c189828708a601d41a48367001a19c419284b702460cdc94e815f21b21f6426990b70d7209748b880f7097e0cbc2d181ee86cf0d9c144833686cf130414483aa828701d41a481430fb621b49688677050e10cc141881100f606ec2408ffe86930a1c1a4837d02b20f721a4c15b07b9050e8018143050a020c3ad810f0ad9050e143807506920f4434c836702850f461b7838d1022335a1a4c67708660e3423e84811666105c150c0b503e9088e261839684070b5405a825e82870df4551823a822b400c55e83dc80eb045403a82bd0162001c1ae828706fe0f4401780fb02ae02343ed90030d320402058c0b105a2003412d9107083504fe00b800f01a9) (ReplayFast.packedGroup 6 0x6c10d83cf01ee04fa05ed173007e02f4061c14902ae08cc85f8aae817b45cc01f802d01121f6c1c587d51fbe4cfc0c280c280db02f403680cb955e0c5c17582bd04da067c07240bd89e200ea036c03b00da13c4557406d80da0a54136808302b215740368421059e0fac592406d810600ec01f84f104da2abc0aa802d011a1f6c801803b09a607dc138403b84da019c01f806d017a03a41ec8317053e032c119818b00220af4033803b007e10846108aaf02fa042c16d8253051a03aa085c14b031620b441887f5071604bc938863081d3019c074803e8197019c01f80cb01d30a5459240cb80ce00fc0e080f716fa2abc18b829f04e60f62036c067007e01b406540bd80ce0a1c01f406d80ce00fc80f806d02f602f206bc067007d032e1438316817b01b41368067007e004405e840502fa2aba05ec1b707aa2aba036c26d046601b4033803f017a032c04183ff001a09b421082cf02e20faa065c26d00da0b3c033803f0022032c14a86bc81970a34136808308422b2c16782bd01d6302c1298ab0817b09b4119827100ce00fc05e82a9164902f603680bd155e019c134826b2002227c4098a5301ee139c1dd803b01ae03640ed801d019502f60338181007d01b6033803f02960f62033c27100ce0c5c00882bd22561f74870806d070e0b5c0418253017901ce0bc8cc2803f0c5c89587dd108a19dc042808322220e14074801f07c501b600882bd00da44ac3ee90cd04e242740418073017b0a2c075407380ce0c5c0368011057a44ac3ee90cd23862abc84e80830cfa1d348708b5108562d14136406d80da0a7c0088067055a0c5c15e8027164a01cc1368e13036e19ac00c8aaf050202241c282930fba020c19f8845083209c2036c011057a01b4592912b0fb6400c08f812d0216019c18b80bd04da176c00882bd164a44ac3ee90cd0cfe2ba2096c233029205440a7826d155e0984041411f80ce0c5c00882bd025a007e00f826d02ae05541f08aae803f02140cc811f01060a2c00f80eb055a094c0af412d80ce0c5c00882bd00da2c9489587db20061f7486680bd04da04b40b285db0e8d04b6592810b87e62aba036c10b046601cc13682930106004415e8027023e01b4046411f82b6224c557410b80220af4013829301062954036c7dd21c2019c18b808300220af4147827100da03aa079c293010501ce0338317017a0524039823280cf021403380f304da02d41448b2481e7019c1358201022501ce0ab8155155e0cc4041406784ce004415e912b0fb60e2c3ec90b7057e0034167802704d209ac14182f904da039403980f30466052440886b90c6618b41519171009a019c23e8ca1003a006400980a7042e061492c887d0396035c2de817f0bc103ce00882bd059e099c006826b05f20394136912b0fb60e2c1429157183e020c0c2829f02aa03cc138407380220af41678267001a09ac17c80e50d7245c40398c1f0207414c10440e586922aba039c6b900e60a1412740738c661ae48b88811054618b407b84bf00e60a7c39783be817b004415e91b30fba438405e8b2501ca0a4c564808281cb02f45928011057a094c14780ea818b4be413840bd810a004415e91b30fba438486681b3059e02dc0f9867b0bce03141458083017a17ec156824d256e028c93182a3064601cc05240c580220af48d987dd21c203ac5a8842b04e101ce134826b11d600e625f829e8023471c01c8011001a0d3c01f804b04da110c01c8011001a0d3c8e3803f01161f543ed8fdf07164cfc0c280730106030e0618385073204c411940c3a67e061433882c905d600341a78317009609b413483b51e923af400980c3053e4b3c13840c380a24c8c0d6837280e7004499f81850592471c01c800d069e00fc1758317164a012c136808b0fb60e2c3ea8fdf0fba21141d18421046a44440e485bd070a03dc1f683bd07722abc3a683150b2204d4119803501b600be05c812c802303140858051238e01cc02580e50306094410281470072082c008826d00fe00bc96887dd1036047a008c051238e01cc062804b01ca060c128820b04fe020c008810b018600d408e80db062a081403080910072051c21083750fba1f6c870881b108a0e2c1dc83c10e6a040c14f80e1005e047a081c421030604a40a385c3046a07440c2818f031a0e4c42880a70fd60ab4081836b05a5042e8e38073018a012c0728183018600d408e80db062a0184048808300220df4210827f05c607ac3ac836e81cb031403981470022471c01c804b01ca09b41be92d10fba4384175804b00a23ad4126835505b5039603991c701ca042c0b58370821701cc0728039002203140418421028e01440b5823325a21f74870827a81cb471c062808300e6042c0df814701ca1f5440492d105c6062c13b40e59fbe06fc02880c5238e01cc01a80390216061c041814703b20b8c147818b247a06ac03d80b90046039440c838b04ed039608e805101c9076606280110106014475a824d0bf506fe8e38073002200e40858187028e00fc14f828f01d63d5c3ed838b0f9609c20c3c34f0237099c089c4c3053d042e062808300e6051c8e38039036e0d3c592803f21fa1d5c13840c580e605fc06240e58216044a062c03901ca20cc14580eb00c2024414980c4822708148f4887c81cb471c01c8833007d0316592833b04e1)))) (q (q (ReplayFast.packedGroup 6 0x318c0d085d90b72143409380451916000c35e923100ea0154041828f08460fea02ac047191633dc001c003008b011c64581a10bb216e428683d08007011c0d085d90b724a042a9843519160904027800300aa0114581826680ab011c63185d9000606842dc850d03ea10d4918807500de00f446a83a0807b47f48e482668007011c63181a10bb216e4286923100ea000c02a825308c5000e146800318c617649408553034216e41208435009e0114645828f000e2abc01f8271164a1d5487e400398c617649408553034216e41208435009e011419e8c8b028e00f400182a5000e2abc1e5803e807b02ac01e4055808e06842ec85b90a1e143402a814700b201ac1a880710a4e14a40674071828e318c0d085d90b72143c19e8de7009e07ec66180ab0666000a035c05500d606842ec85b90a1e379c0278e3e80d7051c63185d9067a068409281fb198602ac21c800280b306842ec8de71916013c9188c5d00b204941bc8cc280ab318c0d085d90b72143c28692810aa6379c6459231009e06cc2cc805518ba01641c08379022e00b202acaef16362ac4591805516420414582806b06c20ff44528b0911be0f4c8c887750e522c7a035c7a30f4e2c7c58686fd0af501563cf81e725d20d82027c04724620684187834106960d3436f821d0626023c3ca82cf044a0ebc1c885d9009e09d402a825315de2c6c5848b2302561e9c3cf8ab1161a2c841ef844080b303c41ac402b80561204260846f2262115c22c823917dd013e023838f009e016c260839a809f01040ca4047958a0b2499090e500321a0c55d8047002e013c2aa806b21be07940f6808a809f013c145868303423cf455d80471b721764038404f801a0232023c047235e48c4027849f0aaa003403a800704660ffc55788d5007e44ac0a880670fb6134c80183f50add013e027800d235e001c89280ab01ad013e2ec800d008e06842da851b0a32013c05582b8809f23ec87280590346015c00691af000e09ac1ac928103424c8480888350d521982023d0e5008e46bc91881a10a9204ec2eb913b21b623ec0038091057a00fc18b826b04e2019c01385190a3a01cc16e804e81231a0c0d085d91bce09042a4906f095602440e180de812315242768c450e561c1498f408da35e06842ec8de721da3cf4341801900b20b1c15583c5079e0424661408b8ce60a62039d12b0fba1f6487090b700e5013e1ab804f01d501ce1298b510436104c21180f700e6020a044c2c921d2029400c805725da4b6c0d840698f2a06bc034407780ee0382040c4150b86105a03bd1fd053d01b604e824880d3103c0524035809a00ac21087cd00d100b62608126803700b400884f5005a006c04181b3006900ee579830a806f007c27a8010806b20cc00f403186da0dc2016c01d00360f7200ec01d0366001c00f917700e90076079801b803a06cc016801f00363314040402d803a006c040807509564a3c00e84ed00e90076016801c805f23e409b402d89e2004200ec011003606cc016807d003a01ec14a834f09ea007a00ec01109a600745ae402d83662f8c00f828f069d00763ed90030895006e00d8289006213c40088035006213c4008803706fe0554016808d0fb60e2c00e81ff0412455c0b58385030a2dc40e4831504f9007601884f1002200dc1bf815506ba006c21781b3025200b404687dd103613c400882bf07520ebc1d191770d72007c2f786331552093c3168ca1082200741028013017d006e01884f1002200dc1bf802d02aa06cc05b808d005e1f6c0ff838b003613c400880f5075e1d8c16887cb020100de01881b3202e02b414a801b800e45dc00d4035884a0402018c09100ea0044269805104260e8c0d98159006a13dc08e84f5003e00c40428b5921b21f543ed847d1fbe400c92a81f7244e00dc13f818301aa02e4106815906324b84099856f037a0eb454a40378022134c14d8b590fb6400c0a040318366004427a801f069e0bac0188295006500c60d9801109ea007c01880fd006e0b8a018c1b3002213d400f803102b2134c02885c30a2646ac44e889f08fa43844099255049a2bfc8c783c6806f014424d9255004a00d40ca83bb11a20994475835e805f00bc0aa83f6805f49341d783a9006e00ec00684b1083e00bc0738167003500ee1d483af085e0afc8978cc7014a062400b800f09e205ac79d4037874603d4210816b226d00be2a7905d02c210bc003401f803e099c03b801f220e046a011c4c104cd007e00f802322e600fa011c26d00462abc1ff8a8f04e1008e00f82eb001a021400d80eb006e0144136803b0faa3f7c145820b05924cfc888808304a2008c0c2838502aa00bc119403b84d24b74045823302aa05bc041401f857a0ffc00d80eb051a0a2c14182c9007e007c138401b8076006c16784f10195006e036801b052200fa00dc01b055a0c5c136806d018600b404687dd21c2031200dc31704da01b4061802d011a1f6c80187d9216e1f7487082130076134c00d84a70112016c028840b057a2d445a681c7046613c494c8aae803701b41368213018600b404687d9216e006c044c085011202f405b80a2817b099c26180c1053d006e18b8017001e006402d80510502006c20583cf0f0d022618b806d04da0b2433880bd057a00a41298291007e02dc04490e90fb2006402390b71e92) (q (ReplayFast.packedGroup 6 0x3a027c00f047e003403a82e1003d0086007854f036a00ec02782bf0d7203b4007854f09421abc8299027028a02fc337837b00e200842c3854080e3128415f854f0b060e52027c6b9001e040c5a1403b857e1ae4076800f047e00342a782cf062606a402785d5228a10f404d90a522fe1e2c04a801f002e132c39680750ef6066c2c582f3004732cc01187ad0f522dfa011cb810f5e2eb2007c03b03521554007800d1c7a026c15c400f8076441c0158071050e441c21d841705d600740118433016a027494e8255003e1f6c3aa85cf092a400c2b884d314de179c1598465001e4292038c03b220e01c201dc287015e00ec35d80b9019a0bb40cf8244807702bc02b82870076043c167831305d6007403484330176020c2188437011e0204039808d0c5e305a046c0a1082e02d4046408185d600740878069086602ec0418437059e0c4c15b82e705d2020402c81888177009c0ad8b1905960c9a057c053007501d6093832701260dba029c2f3020d00ee14380750d721aec050822300ea1ae435d8069014210cc02985dd05d60074057803b182e123c269882a80d301a417840af814203040554075821e1774175801d00ea0b9416a82d9015e0b8c94e81570fb6400c05c800d0d320cba05cc2d9059e0c4c20a80a1182e123c984851100f218bc305808900a901d602c80530bba0b3c18982eb003a01d482e8c17091e4c24288862f01121e641ac872f0a8e134c143811706de0bb4122803b804e00ea044c2cf06260d0c15d831a80eb016408782cf062602241768245024e130412a82bf00e9022602c8053021e17741678313019a022408b8cb321060f949548739012a0d4c3838aea8113033402c82cf06261ca405d905301121e4c3cb8095034e1b840644089924a414c3978059021e177436e85590e8202248268515017e00ac21d80b90eaa02b454340b98876105c16780bd016a02e205fc741059e0c4c805878d0c5a01ca05ec4950c86007c8058417013a10ca05dc7290bba033408783350429014e1598052816302d41934053821e0bac00e80530d721aec05880bb04aa09641cb83ab0eaa023495b80ad048610ca05dc0530d721aec26180b1882a2cf4050405380b202f405f8529016214f49848053082a02ec060c4c1011902fe08785dd1966045c02490830e72029c0068771001e1ddc383870906b502f608782cf06260bb412280bd04aa01d6048807506de02b471e81a702c501d6006832705d600740138074817b0b3c18984c1024e435c60b81a70c5e496205dc417024e033405540b9a612043c2ee8259072e0eac1c483b104be09543aa8b2d16f22e6c5c781f508520fbc2368501055e2e7c11b8645163902c629a8529079a016416783130e5245f404a86af0f1a0432055c2a1087502965f681ca8143080c197409d887602d404981f4812b1b948be86272015024e1758aa3003902461a38353034a132a047c1ef0755023625f81f4810310cc175801d004e3f4c20b802b0876020403ac15700e9022e0cf843a81130694063407596320f72039c189099501c620b806b833e00aa034c23d016a096202cc02f0982089c1b44057805e13041b4405380a602b416783130602098c0d380a480a702b4029405582a6319a029c057034a0282027c1a92379011e33b82aa8013009c9528fdb00121f62022c2c921d20224052801900ae2d34611401d808e02c403a801d000e0af4255801b01f60ebc1d4804515d246dc818873d05dd011e0278074808b00740588075000e011a00ec0750566011405992b7016602c400e837f0792075c25584c101fe096a027c01b0bb603ea023c4ed057900f60c88ffc803b007414380f4803b00f416780ab0039011600d80fa803b007407d403da02e01d2011c147193e0f6a001c04f008e068400185d9004602ac05d8bb7264201a400b800f00a6113c092809503f5008e01180450376011c2244023808e008c918855d00ea322c01e8055008a016418481f504ce47f4147806e80b301146458367007a008c2ae923100ea44ac3ee90e11916015402292310046157403a8047000639fc1478059055a116c709405985ae130412981ce808b011c00181a1008901560038b2504e2034401f403d808e322c2ec80030e36013c0d086c5007a1b6c2a9844f0e821e3c90b8e790d7a044471f83450c6a446201ec047000639fc38d804f00a9008e001871b008e008c01e854925821d043ca90e7001e12ac2a492c1009e090427691930462119c17d914a807b008c023803c80ab1e54873840f001e006496c91ca807b1b1401540238342008c01e82f50bb202ac20e403d834244ec01f8c8b0079008e00180470342008c022c05b21ce1e542a983648047008c0238c8b07a1008e91882cf004601d415e803d836e001a011c023007a101c557403d859e175c0db800704e20a8c0268072804700f41678047036e001c01182a2807b0b3c5578b0300f9000e02381a118c617642dc850d000600ae12c84c10371000e02385d92502154c02781a11bce090464580030d7a024c02281a1008e318c2ec84351916000c35e88d50cee16e428684ff067a48c403a805503ea08b41d08267009a009c01e8a5d0faa1f6443990b7203600aa02ac1a10bb210d446a85b90a1a109c0d085d90b72143419e80dd2462318c03a802714ba1f7487084c1008e) (ReplayFast.packedGroup 6 0x13c42ed8119112a0b0c77e858f033a0ddc72c4055a2ee0052023c01523aa00de01f84f100cd00560018015097e00aa00ac015006e011c025801d000601da023c015009600742348039001a011c8fe8462808f012c00e803901d62abc138832901e500e6003803900ce2abc138912b09a60fa201bc015006e00e425a807b000600341d082f505c600fc1b7877f05261704025801d01061ecc43388fc8073001c5924037802a000c33b800700710056025801d0006071400a801905c601ec17a82531efe0e7427a90f50232179c1b791d1162223140a38fd918ea036200ac04b003a000c00a8f7f05e200f4197835704a64a943ee881b09ea43d408c85e7064e00141948315063a020a00ad0f50bce1304025801d002a00a603e8097067244aa00ac0430096007400192a50fb6400c00a82530066014c0158bdf0eaa17045da8024802b4a943ed90030fba206c025801d004e000c00a800501ee0c547408029004a00cc029802b02a2324a014cfdb040e4a943ee881b000a012c00e8027002a4384866868116a20b5c1f38d2b07de011a004c029003e01541be8037003a017c004823d22561f748668f7f21ea0c942f391d10489002602c807f230245b42f3847d0011017e01482b5003d00de014803680ab00a4028d27f003d00a60038029052a0df2014c051003a001c01491fd08a10146003802900a246d4054829306fa4bd43ee90e11d6a093402a82da808f2054158400b8016011a02cc00b00d9015e00581dc80ab002c1aa405380163122027c00b214d001e00580068093002c05b403d80160c7a01dc00b061100ce0058304805b002c35e402b8016092a014c00b0491009600581f88047002c0c940218016034a00cc00b006500563ee900d0fb1003e0cb800f0f521e8c3d78b88801f003c3d387ad1765003e5c2879f170d002e0058ca500164694005800310c9002e005800f05aa00548838416801f002c2cc800f064a003435d84170076004e03c8244801f002c11182b3004a1664007800b06c60b3c18986b920ba18cc3388aa9047618b465080930032004c00f80a7042e008c24a8021021a12ac27a9315149d002e005800f005208b482e81fd002a12fc10c4023880206d2005c28900464174011801500160cbc25f83368017008c012814905d6007401380870fb60a0c015800b20ba073c049801f22ee045403e400b804a0524175801d004e021c3ea8fdf00560c0c09c800b03161f6c1c587dd103600b400f804309ea0054175801d004a009c87a91770bce087c18a810f02ed00ae00a802b003e0bac00e80250292009c04387db200645dc172900105b100ae012809320ba0782011c025029200a4175801d059e0c4c01380850756021c3ea8fdf0056008c00f8203031604e4181800b005a0a0c037402d804a0e34175801d004e021c3ed838b0fba206c16785ef10c6087c7ed86fb00c602940e485c9114100ae8bb82eb003a00940428149004e00a41d580870fb6400c226806880530094042800f0d2a02d4014802b007600b4117403b8912003c0b482570a161b1402b82cf062612b417f860b1522078c17b8692805b00940a48085016a1a54016809900d100b601590d3005100ae0128085016a0b3c1898023051207ba014c695005200ac0128085016a10ec43282cf06261d8a014c0250d2a021405a808a8047441c012801f002a021420b809d0ec601aa00ac6b900b20b3c18982bf002a19c413c900b0c5a027a00ac059059e0c4c1a383430e5e09bc0148023092a19845f586270029008e01484d3004a007c6278022805309bc397910700b20b3c189800d0b32009400782eb003a00a400f92f50faa1f6443990b72036008c23e838d03d24b9c192822f066e179c37b8149009a097432d80f90c3a11bc04c926c804709bc0298025003e4bd43ed90030fb2406c3978343068e441c167831300b20034175801d004e003c3308beb0c4e179c22c812319ae12040fe823b200206e42ea811700461e2c02740298e5e0d0c1a3849517d6183c01491bf177642048be402986860d1c3c584e708050056090845d002900961438289004a10cc0168028804b1ae41438024805306ec05981070891009601681bb01c60bac00e802d03760134144839d004a0b3c189800f085a0afc01d85d505062aa43388ca100f61e2c3c88a5f003208441078029007e029c3fb809f09023ffc337872f10e215043e9885680770dbc17a800306fa0a241ce800f06e2400444f88130b9e00b4216814d050a020c21281cd030a093a016c289234202cc82e843280430d1c927400fa34e003c010803b005a1aec024402d804200ec016800f059e0c4c01e8049887601540fa804900bb45dc00f4049812601242194055804200ec20b800f098202ac024c29d24e500f60ae929300f100b601682548077008402b800f059e0c4c2468c17091e18bc044805d05664adc056803d00761aec0ea8054807b0acc95b82cf0626305c317805b0112017c397910700421e6402e848f0c52003c246805700920154179803c80930acc17b92b6807b2d0c08b8581007900ee12280b104a9008682e86b9057e003c2a7803b004201248b8404fa2961c1414b861a8093414c0248144804300ec1678313057e1ae40768091001e153c027802100e21284357900b20a618b431c8643028a069c02a407185be))) (q (ReplayFast.packedGroup 5 0x42dc801800f001a00040b980830652049a000c4d304a6300c000400f82b603ca006c5690b82049a005c009000a002c25a81c5000e0a8a004c009001a007c003800f096213c40088013009211140e940138012003400f8295000d003e004800d003e001c0098295001d004e60b91070012003400f800700b6007400d8eb50c82004a007c009001a007c003806100924adc14782ad07aa00cc17a91ed00f90036004805b000a00bc245804311721a7431782cd24fe43d400e80490c7618dc2068a5914f649640318a3880134174025801d000600140178009182e123c317800d258e12d400a801700f218f43208019001e0ab401083a104ce097c7758083054a47b40374021800a00bc004848f182e18bc006801700064b1c03c863d0c82003c00a84c30041003e10e81190006016c86b8be715ce43449818547001e0e0c1908bd70d120642010c4b500060b8c025801d055a47b414780e08033000c004825909860b9200bc00305b2130c12a401580060052006c003001a005601584c3007500360018007001a021493f8113081100360018009001a00b402b8007091e4c242888c170232012c00e805b01ae43d415a85e70c7618e42a38af115ce03643af8247027a094c03d802906ad0036003800309ea046a004d0d323aa00240038036801305d4002802f182e176c44a8b7309e218a4110830d06210016002800900320054005c295000e0142004c00b24fe00142248005001a002c7bf839d05ea0054004801b00c2012400b804503e1005e002800d00163dfc1ce82f5002a002400d806100920b240278a41030a00c2006d1770017005400f8007052a005400f80070012001400b800b001a0e840db84548017006c030800b0036094c0038481006a0fe200bc015003e001c01f80208017050c17a4005802a002400d80610082002c0128005003e47f40a1807c800b009402080150012006c0028f7f21ea0d5c2f38028800b0054004801b009a009c0058253254a1f6485b806501ee1f7440d804300c2021402484f521ea179c002831501b6005c8fa80a2804b005400480410016017400d800723fa008600684528017010401092a50016003401c400b802a002402087db20060214003803d003e45dc8e48033093e011c012800b00562af41eb400b95f6002a023c03d2002014a020c2b5007f0054662801e8073130401d4015808e010400a804b003a000c147828d056a0a7c01c803e808f331400a4041802a47540238041006d011e64b81de808305d400a8041000611a400384f10bb604645b9816d20d60884978831101de47c4183401588d2005402a8047000e016625881750006) (q (ReplayFast.packedGroup 2 0xa8c003800b0376000411d801b088e008a001c009000a000400581bb22ee3dfc1f84001800a002400581bb0006078400082a322ee43d45ef8f7f0372179c0fe8337024e054458840018012001c000828f00b100060048005000e002c0dd80230096007400181e10372046414781cf254a1f743ec87db1036) (ReplayFast.packedGroup 0 0x12001400182a3000e117c00480050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38831 : (runProg 6 (evenMask 217) (s38831,get4 s38831 0) p38831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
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
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h39 h56 h71 h74 h85 h86 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s38831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z828,Z4628,Z828,Z828⟩,⟨(R u91 Z1584 91),Z6084,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2571 116),Z7006,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z192,Z3696,Z192,Z192⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4874 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1822,Z6460,Z1822,Z1822⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7438,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R Z3976 u8 8),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1252,Z5276,Z1252,Z1252⟩,⟨Z2188,(R Z6623 u104 104),Z2188,Z2188⟩,⟨(R u121 Z2975 121),(R Z7644 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z717,Z4308,Z717,Z717⟩,⟨(R u91 Z1429 91),(R Z5748 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2369,Z6842,Z2369,Z2369⟩,⟨Z3220,(R Z7768 u128 128),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3509,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z909 u22 22),(R Z4696 u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1620,Z6273,Z1620,Z1620⟩,⟨(R Z2616 u52 52),Z7296,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z3756,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨(R u86 Z1137 86),Z5065,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u101 Z1892 101),Z6500,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2839,(R Z7465 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z608,(R Z4044 u8 8),Z608,Z608⟩,⟨(R u74 Z1345 74),(R Z5413 u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2255 108),Z6725,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3052,Z7673,Z3052,Z3052⟩⟩,⟨⟨(R u71 Z759 71),Z4436,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1496,(R Z5847 u56 56),Z1496,Z1496⟩,⟨Z2401,Z6872,Z2401,Z2401⟩,⟨Z3268,(R Z7803 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3570,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z973 91),(R Z4757 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1654 u128 128),(R Z6320 u104 104),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2680 116),Z7350,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3810,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5138,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u39 (R u37 Z1970 37) 39),Z6558,(R u39 (R u37 Z1970 37) 39),(R u39 (R u37 Z1970 37) 39)⟩,⟨(R u57 Z2915 57),Z7512,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4140,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1378 91),(R Z5634 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2272 108),(R Z6778 u128 128),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3142 121),Z7702,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z789,(R Z4500 u56 56),Z789,Z789⟩,⟨(R Z1526 u22 22),Z5982,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2438,Z6936,Z2438,Z2438⟩,⟨Z3339,(R Z7848 u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z141,Z141⟩,⟨Z1021,(R Z4829 u8 8),Z1021,Z1021⟩,⟨Z1760,Z6364,Z1760,Z1760⟩,⟨(R u116 Z2698 116),(R (R Z7376 u104 104) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,⟨(R u86 Z1231 86),Z5175,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6596,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2942 121),(R Z7540 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z699,Z4232,Z699,Z699⟩,⟨(R u27 Z1397 27),Z5710,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2342,Z6801,Z2342,Z2342⟩,⟨Z3183,Z7738,Z3183,Z3183⟩⟩,⟨⟨Z812,Z4564,Z812,Z812⟩,⟨(R u86 Z1543 86),Z6022,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u57 Z2497 57),Z6977,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3469,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z859 65),Z4648,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1591 91),Z6234,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2578 116),(R Z7011 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3713,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u86 (R u85 Z1125 85) 86),(R Z4888 u8 8),(R u86 (R u85 Z1125 85) 86),(R u86 (R u85 Z1125 85) 86)⟩,⟨(R u108 Z1846 108),(R Z6464 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2793,Z7447,Z2793,Z2793⟩⟩,⟨⟨(R u74 Z592 74),(R Z3996 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5359 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2197 108),(R (R Z6627 u104 104) u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2979 121),Z7650,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z727,Z4384,Z727,Z727⟩,⟨Z1451,Z5752,Z1451,Z1451⟩,⟨Z2374,(R Z6848 u104 104),Z2374,Z2374⟩,⟨Z3237,(R Z7774 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3539,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z922 86),(R Z4712 u56 56),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1625,Z6301,Z1625,Z1625⟩,⟨(R u116 Z2623 116),Z7301,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u71 Z380 71),Z3763,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u86 Z1141 86),Z5078,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R Z6504 u104 104),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2850,(R Z7478 u128 128),Z2850,Z2850⟩⟩,⟨⟨Z618,Z4068,Z618,Z618⟩,⟨(R u74 Z1350 74),Z5535,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u108 Z2259 108),(R Z6730 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7681 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u71 Z765 71),Z4452,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1504,Z5851,Z1504,Z1504⟩,⟨Z2418,(R Z6877 u128 128),Z2418,Z2418⟩,⟨Z3276,(R Z7809 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3577,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z982 91),(R Z4762 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1658 u128 128),Z6330,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2685 116),Z7359,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z5142,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u57 Z2067 57),(R Z6570 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2919 57),Z7522,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z673,Z4160,Z673,Z673⟩,⟨(R u91 Z1382 91),Z5656,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),(R Z6785 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3150 121),(R Z7707 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4516,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1530,Z5989,Z1530,Z1530⟩,⟨Z2445,Z6941,Z2445,Z2445⟩,Z3347⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3633,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u116 Z1030 116),(R Z4837 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1765,Z6377,Z1765,Z1765⟩,⟨(R u101 Z2734 101),Z7401,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z524 27),Z3866,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1236,Z5181,Z1236,Z1236⟩,⟨Z2148,(R Z6605 u104 104),Z2148,Z2148⟩,⟨(R u57 Z2947 57),(R (R Z7545 u104 104) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4252,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u27 Z1401 27),Z5723,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2351 u38 38) u45 45),Z6820,(R (R Z2351 u38 38) u45 45),(R (R Z2351 u38 38) u45 45)⟩,⟨Z3201,(R Z7743 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z816,Z4580,Z816,Z816⟩,⟨Z1549,Z6042,Z1549,Z1549⟩,⟨Z2547,(R Z6984 u104 104),Z2547,Z2547⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3473,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4664,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1598 91),Z6246,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2582 116),Z7022,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u86 Z287 86),Z3719,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 (R u85 Z1129 85) 86),(R (R Z4900 u8 8) u56 56),(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R u108 Z1853 108),Z6474,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u86 Z2799 86),(R Z7453 u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4012 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5378 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2205 108),Z6702,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7657,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z737,Z4400,Z737,Z737⟩,⟨Z1470,Z5773,Z1470,Z1470⟩,⟨Z2378,Z6854,Z2378,Z2378⟩,⟨Z3257,Z7785,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3548,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z933,Z4728,Z933,Z933⟩,⟨Z1634,Z6308,Z1634,Z1634⟩,⟨Z2632,Z7311,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z385 71),Z3782,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R (R Z1174 u7 7) u21 21),(R Z5084 u56 56),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u101 Z1939 101),Z6513,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2857 u103 103),Z7486,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z4096,(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1362 27),Z5591,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2263 108),Z6768,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3105,(R Z7689 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z773,Z4468,Z773,Z773⟩,⟨Z1512,(R Z5871 u56 56),Z1512,Z1512⟩,⟨Z2427,Z6921,Z2427,Z2427⟩,⟨(R Z3286 u56 56),(R (R Z7816 u104 104) u128 128),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3593,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,(R Z4786 u8 8),Z995,Z995⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6340,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2690 116),Z7365,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3830,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1206,Z5150,Z1206,Z1206⟩,⟨Z2112,Z6582,Z2112,Z2112⟩,⟨(R u121 Z2931 121),Z7528,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z680,Z4180,Z680,Z680⟩,⟨(R u91 Z1387 91),Z5660,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),Z6791,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3161,Z7724,Z3161,Z3161⟩⟩,⟨⟨(R Z803 u8 8),Z4532,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u86 Z1535 86),Z5994,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2455,(R Z6951 u104 104),Z2455,Z2455⟩,Z3357⟩⟩,⟨⟨⟨Z179,Z3641,Z179,Z179⟩,⟨(R u116 Z1034 116),(R Z4852 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1799,Z6394,Z1799,Z1799⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7409,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3877,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u86 Z1240 86),Z5236,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6610 u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2951 57),(R Z7565 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z708 74),Z4276,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1421 91),Z5731,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2355 u38 38),Z6827,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3205 u128 128),Z7754,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z820,Z4596,Z820,Z820⟩,⟨(R u27 Z1559 27),Z6060,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2561,(R Z6993 u104 104),Z2561,Z2561⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z904 u22 22),(R Z4680 u56 56),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1614,(R Z6261 u104 104),Z1614,Z1614⟩,⟨Z2587,(R Z7035 u128 128),Z2587,Z2587⟩⟩,⟨⟨(R u71 Z331 71),Z3743,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u86 Z1133 86),Z5005,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u116 Z1860 116),Z6494,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2828 u53 53) u56 56),Z7459,(R (R Z2828 u53 53) u56 56),(R (R Z2828 u53 53) u56 56)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),(R Z4028 u8 8),(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1329,Z5397,Z1329,Z1329⟩,⟨(R u108 Z2251 108),Z6720,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7662 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u71 Z752 71),Z4416,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u85 Z1481 85),Z5788,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2382,(R Z6860 u104 104),Z2382,Z2382⟩,⟨(R Z3262 u128 128),(R Z7790 u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z945 27),(R (R Z4747 u8 8) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1644,Z6316,Z1644,Z1644⟩,⟨(R u116 Z2675 116),Z7343,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z406,Z3787,Z406,Z406⟩,⟨Z1181,Z5120,Z1181,Z1181⟩,⟨(R u39 (R u37 Z1959 37) 39),Z6536,(R u39 (R u37 Z1959 37) 39),(R u39 (R u37 Z1959 37) 39)⟩,⟨(R u116 Z2892 116),Z7503,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z656,Z4116,Z656,Z656⟩,⟨(R u27 Z1369 27),Z5605,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2267 108),Z6773,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3132 121),(R Z7696 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z781,Z4484,Z781,Z781⟩,⟨(R Z1521 u22 22),Z5969,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2433 u103 103),Z6926,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3321,(R Z7836 u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3602,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1011 u52 52),(R (R Z4795 u8 8) u56 56),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R (R Z1735 u33 33) u38 38),Z6354,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u116 Z2694 116),(R Z7371 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u74 Z508 74),Z3854,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z5168 u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R Z2138 u44 44),Z6592,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2935 121),Z7534,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z687,Z4212,Z687,Z687⟩,⟨(R u91 Z1393 91),Z5691,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),Z6796,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3174,(R Z7731 u128 128),Z3174,Z3174⟩⟩,⟨⟨Z808,Z4548,Z808,Z808⟩,⟨Z1539,(R Z6000 u104 104),Z1539,Z1539⟩,⟨(R u108 Z2468 108),Z6972,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3375⟩⟩,⟨⟨⟨Z188,Z3690,Z188,Z188⟩,⟨(R u86 (R u85 Z1070 85) 86),(R Z4861 u8 8),(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨Z1815,Z6454,Z1815,Z1815⟩,⟨(R (R (R Z2774 u38 38) u53 53) u56 56),Z7431,(R (R (R Z2774 u38 38) u53 53) u56 56),(R (R (R Z2774 u38 38) u53 53) u56 56)⟩⟩,⟨⟨Z570,Z3883,Z570,Z570⟩,⟨Z1244,(R Z5264 u56 56),Z1244,Z1244⟩,⟨Z2160,(R Z6619 u104 104),Z2160,Z2160⟩,⟨(R u57 Z2955 57),Z7638,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z713,Z4292,Z713,Z713⟩,⟨(R u91 Z1425 91),Z5736,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2365,Z6836,Z2365,Z2365⟩,⟨Z3209,Z7760,Z3209,Z3209⟩⟩,⟨⟨Z824,Z4612,Z824,Z824⟩,⟨(R u27 Z1566 27),(R Z6071 u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2565 u52 52),(R Z7000 u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z829,(R Z4636 u56 56),Z829,Z829⟩,⟨(R u91 Z1585 91),Z6090,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,Z7007,Z2573,Z2573⟩⟩,⟨⟨Z193,Z3707,Z193,Z193⟩,⟨(R u86 (R u85 Z1122 85) 86),(R Z4883 u8 8),(R u86 (R u85 Z1122 85) 86),(R u86 (R u85 Z1122 85) 86)⟩,⟨Z1825,(R Z6461 u104 104),Z1825,Z1825⟩,⟨(R u86 Z2788 86),Z7441,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z3980 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1254,Z5341,Z1254,Z1254⟩,⟨(R Z2193 u44 44),(R Z6624 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2976 121),Z7646,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z721,Z4312,Z721,Z721⟩,⟨Z1446,(R Z5749 u56 56),Z1446,Z1446⟩,⟨Z2370,Z6843,Z2370,Z2370⟩,⟨Z3221,(R Z7770 u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u86 Z914 86),Z4700,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨Z1621,(R Z6289 u128 128),Z1621,Z1621⟩,⟨(R Z2618 u52 52),Z7297,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z3758,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨(R u86 Z1138 86),Z5066,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u101 Z1898 101),(R Z6501 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2841,(R Z7466 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u108 Z609 108),(R Z4048 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u74 Z1347 74),(R Z5414 u56 56),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u108 Z2256 108),Z6726,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3074 u52 52),Z7675,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z760,Z4440,Z760,Z760⟩,⟨Z1500,(R Z5848 u56 56),Z1500,Z1500⟩,⟨Z2411,(R Z6873 u128 128),Z2411,Z2411⟩,⟨Z3270,(R Z7805 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3572,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z977 91),(R Z4758 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1655 u128 128),Z6325,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2681 116),Z7353,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3811,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1187 85),Z5139,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u39 (R u37 Z1972 37) 39),Z6562,(R u39 (R u37 Z1972 37) 39),(R u39 (R u37 Z1972 37) 39)⟩,⟨(R u57 Z2916 57),Z7513,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4148,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1379 91),Z5636,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2273 108),Z6779,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3143 121),Z7703,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z790,Z4504,Z790,Z790⟩,⟨Z1527,Z5984,Z1527,Z1527⟩,⟨Z2439,Z6937,Z2439,Z2439⟩,⟨Z3341,(R Z7852 u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z161,Z3616,Z161,Z161⟩,⟨(R u116 Z1022 116),(R Z4831 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1761,Z6366,Z1761,Z1761⟩,⟨(R u116 Z2699 116),Z7383,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u27 Z515 27),Z3862,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1232,Z5177,Z1232,Z1232⟩,⟨(R u108 Z2144 108),(R Z6598 u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2943 121),(R Z7541 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z700,(R Z4240 u56 56),Z700,Z700⟩,⟨(R u27 Z1398 27),Z5714,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,Z6803,Z2345,Z2345⟩,⟨Z3192,Z7739,Z3192,Z3192⟩⟩,⟨⟨Z813,Z4568,Z813,Z813⟩,⟨(R u86 Z1544 86),(R Z6025 u128 128),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u121 Z2516 121),Z6980,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4652,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1592 91),Z6236,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2579 116),(R Z7013 u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3715,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u86 (R u85 Z1126 85) 86),(R (R Z4894 u8 8) u56 56),(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R u116 Z1847 116),Z6469,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u86 Z2794 86),Z7448,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4000 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5366,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2198 108),(R (R Z6628 u104 104) u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2980 121),(R Z7652 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z728,Z4388,Z728,Z728⟩,⟨Z1457,Z5760,Z1457,Z1457⟩,⟨Z2375,Z6850,Z2375,Z2375⟩,⟨Z3251,(R (R Z7775 u104 104) u128 128),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z924,(R Z4716 u56 56),Z924,Z924⟩,⟨Z1626,Z6302,Z1626,Z1626⟩,⟨(R u116 Z2626 116),Z7302,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u71 Z381 71),Z3775,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u86 Z1147 86),Z5079,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u101 Z1936 101),Z6509,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2853 u103 103),Z7480,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,⟨(R u74 Z1352 74),Z5550,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u108 Z2260 108),Z6764,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u116 Z3093 116),(R Z7686 u128 128),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z766,(R Z4456 u56 56),Z766,Z766⟩,⟨Z1506,Z5852,Z1506,Z1506⟩,⟨Z2420,Z6881,Z2420,Z2420⟩,⟨Z3277,(R Z7810 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,(R (R Z4764 u8 8) u56 56),Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6337,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2686 116),(R Z7361 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u74 Z488 74),Z3817,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u71 Z1193 71),(R Z5144 u56 56),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u57 Z2074 57),(R Z6572 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2925 57),(R Z7523 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z674,Z4164,Z674,Z674⟩,⟨(R u91 Z1383 91),Z5657,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),Z6787,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3155,(R Z7709 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R Z799 u8 8),Z4520,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u86 Z1531 86),Z5990,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2449,Z6943,Z2449,Z2449⟩,Z3352⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3635,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u116 Z1031 116),(R Z4838 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u39 Z1771 39),Z6381,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7402,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3868,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1237,(R Z5187 u56 56),Z1237,Z1237⟩,⟨(R u74 Z2150 74),(R Z6606 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2948 57),Z7555,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4264,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1402 27),Z5724,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2352 u45 45),(R Z6821 u104 104),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3202,(R Z7745 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z817,Z4584,Z817,Z817⟩,⟨Z1553,Z6044,Z1553,Z1553⟩,⟨Z2548,Z6986,Z2548,Z2548⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3475,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,Z4668,Z883,Z883⟩,⟨Z1606,Z6249,Z1606,Z1606⟩,⟨(R u116 Z2583 116),Z7028,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u86 Z289 86),Z3722,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u86 (R u85 Z1130 85) 86),(R Z4903 u8 8),(R u86 (R u85 Z1130 85) 86),(R u86 (R u85 Z1130 85) 86)⟩,⟨(R u116 Z1854 116),Z6482,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2800,Z7455,Z2800,Z2800⟩⟩,⟨⟨(R u108 Z600 108),(R Z4016 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5381,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2207,Z6716,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7658,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z747,Z4404,Z747,Z747⟩,⟨(R Z1473 u21 21),Z5778,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2379,(R Z6855 u128 128),Z2379,Z2379⟩,⟨(R Z3258 u128 128),(R Z7786 u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z4732,Z936,Z936⟩,⟨Z1635,Z6310,Z1635,Z1635⟩,⟨Z2639,(R Z7312 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u71 Z387 71),Z3783,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z5085,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u101 Z1940 101),Z6522,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2858 u103 103),(R Z7487 u128 128),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z4100,(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1365 27),Z5598,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2264 108),Z6769,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z3106 57),Z7691,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z777,Z4472,Z777,Z777⟩,⟨Z1513,Z5872,Z1513,Z1513⟩,⟨(R Z2429 u103 103),Z6922,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R Z3288 u56 56),(R (R Z7817 u104 104) u128 128),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3595,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,(R Z4787 u8 8),Z1001,Z1001⟩,⟨Z1712,(R Z6345 u128 128),Z1712,Z1712⟩,⟨(R u116 Z2691 116),Z7367,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3833,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5156,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨Z2117,Z6589,Z2117,Z2117⟩,⟨(R u121 Z2932 121),Z7529,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z681,Z4184,Z681,Z681⟩,⟨(R u91 Z1388 91),Z5662,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),(R Z6792 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3169,Z7725,Z3169,Z3169⟩⟩,⟨⟨Z804,Z4536,Z804,Z804⟩,⟨Z1536,Z5996,Z1536,Z1536⟩,⟨(R Z2460 u44 44),Z6954,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3359⟩⟩,⟨⟨⟨Z184,Z3642,Z184,Z184⟩,⟨(R u116 Z1035 116),(R Z4853 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1812 u103 103),Z6396,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7424,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3879,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u86 Z1241 86),Z5237,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u108 Z2157 108),(R Z6612 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2952 57),Z7633,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z709 74),Z4280,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1422 91),Z5732,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2356,Z6829,Z2356,Z2356⟩,⟨(R Z3206 u128 128),Z7756,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z821,Z4600,Z821,Z821⟩,⟨(R u27 Z1560 27),Z6066,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2562 u52 52),Z6996,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z905 u22 22),Z4684,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1615,(R Z6262 u104 104),Z1615,Z1615⟩,⟨Z2592,(R Z7036 u128 128),Z2592,Z2592⟩⟩,⟨⟨(R u71 Z334 71),Z3746,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u86 Z1134 86),Z5010,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6495,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2834,(R Z7460 u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u74 Z605 74),(R Z4032 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1330 u10 10),(R Z5399 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2252 108),Z6721,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7664 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z754,Z4420,Z754,Z754⟩,⟨Z1483,Z5821,Z1483,Z1483⟩,⟨Z2388,(R Z6861 u104 104),Z2388,Z2388⟩,⟨Z3263,Z7794,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3566,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u27 Z954 27),(R Z4752 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,(R Z6317 u104 104),Z1646,Z1646⟩,⟨(R u116 Z2677 116),Z7344,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3789,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u71 Z1182 71),(R Z5123 u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u39 (R u37 Z1960 37) 39),(R Z6538 u104 104),(R u39 (R u37 Z1960 37) 39),(R u39 (R u37 Z1960 37) 39)⟩,⟨(R u116 Z2898 116),(R Z7504 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z660,Z4120,Z660,Z660⟩,⟨(R u27 Z1372 27),Z5606,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2268 108),Z6774,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3136 121),(R Z7697 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z783,Z4488,Z783,Z783⟩,⟨(R Z1522 u22 22),Z5970,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2434 u103 103),Z6927,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3322,(R Z7842 u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3603,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1013 u52 52),(R Z4826 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6357,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u116 Z2695 116),(R Z7372 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u74 Z509 74),Z3858,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z5171,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R (R Z2139 u10 10) u44 44),Z6593,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2939 121),Z7536,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z691,Z4220,Z691,Z691⟩,⟨Z1394,(R Z5704 u56 56),Z1394,Z1394⟩,⟨Z2325,Z6797,Z2325,Z2325⟩,⟨Z3178,(R Z7733 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z809,Z4552,Z809,Z809⟩,⟨(R u86 Z1540 86),Z6005,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u108 Z2474 108),Z6973,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3376⟩⟩,⟨⟨⟨Z189,Z3691,Z189,Z189⟩,⟨(R u86 (R u85 Z1072 85) 86),(R (R Z4864 u8 8) u56 56),(R u86 (R u85 Z1072 85) 86),(R u86 (R u85 Z1072 85) 86)⟩,⟨(R Z1817 u103 103),Z6456,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),Z7434,(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56),(R (R (R (R Z2776 u22 22) u38 38) u53 53) u56 56)⟩⟩,⟨⟨Z582,Z3888,Z582,Z582⟩,⟨Z1245,Z5265,Z1245,Z1245⟩,⟨(R u74 Z2161 74),(R Z6620 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2956 57),Z7640,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4296,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1426 91),Z5737,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2366,Z6837,Z2366,Z2366⟩,⟨(R Z3210 u128 128),Z7761,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z825,Z4616,Z825,Z825⟩,⟨(R u27 Z1570 27),(R Z6072 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2567 u52 52),(R Z7001 u104 104),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3464,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z830,Z4640,Z830,Z830⟩,⟨(R u91 Z1586 91),Z6094,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,(R Z7008 u128 128),Z2574,Z2574⟩⟩,⟨⟨Z247,Z3708,Z247,Z247⟩,⟨(R u86 (R u85 Z1123 85) 86),(R (R Z4885 u8 8) u56 56),(R u86 (R u85 Z1123 85) 86),(R u86 (R u85 Z1123 85) 86)⟩,⟨Z1831,(R Z6462 u104 104),Z1831,Z1831⟩,⟨Z2790,Z7444,Z2790,Z2790⟩⟩,⟨⟨(R Z590 u44 44),(R Z3984 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5348 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2194 u44 44),(R (R Z6625 u104 104) u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2977 121),Z7647,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,Z4376,Z724,Z724⟩,⟨Z1447,Z5750,Z1447,Z1447⟩,⟨Z2371,Z6846,Z2371,Z2371⟩,⟨Z3234,(R Z7771 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z35,Z3514,Z35,Z35⟩,⟨Z918,Z4704,Z918,Z918⟩,⟨Z1622,Z6293,Z1622,Z1622⟩,⟨(R Z2619 u52 52),Z7298,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z3760,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R u86 Z1139 86),Z5072,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u101 Z1899 101),(R Z6502 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2843,(R (R Z7467 u104 104) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u108 Z610 108),Z4052,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1348,Z5521,Z1348,Z1348⟩,⟨(R u108 Z2257 108),Z6728,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7679,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u71 Z761 71),Z4444,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1501,(R Z5849 u56 56),Z1501,Z1501⟩,⟨Z2414,Z6875,Z2414,Z2414⟩,⟨Z3271,(R Z7806 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z979 91),(R Z4759 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1656 u128 128),Z6326,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2682 116),(R Z7354 u104 104),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3813,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z5140,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u39 Z2016 39),(R Z6566 u128 128),(R u39 Z2016 39),(R u39 Z2016 39)⟩,⟨(R u57 Z2917 57),(R Z7514 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4152,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1380 91),(R Z5647 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2274 108),Z6783,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3144 121),(R Z7704 u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z793,Z4508,Z793,Z793⟩,⟨(R u86 Z1528 86),Z5985,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2443,(R Z6938 u104 104),Z2443,Z2443⟩,Z3343⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3620,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1025 116),(R (R Z4834 u8 8) u56 56),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1762,(R Z6370 u104 104),Z1762,Z1762⟩,⟨(R u101 Z2729 101),Z7390,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3863,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1233,(R Z5179 u56 56),Z1233,Z1233⟩,⟨(R u108 Z2145 108),(R Z6599 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2945 121),(R Z7543 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z701,Z4244,Z701,Z701⟩,⟨(R u27 Z1399 27),Z5716,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,(R Z6805 u128 128),Z2348,Z2348⟩,⟨Z3193,(R Z7740 u128 128),Z3193,Z3193⟩⟩,⟨⟨Z814,Z4572,Z814,Z814⟩,⟨Z1545,(R Z6026 u128 128),Z1545,Z1545⟩,⟨Z2537,Z6982,Z2537,Z2537⟩,Z3408⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3471,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u65 Z866 65),Z4656,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1596 91),Z6237,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2580 116),(R Z7014 u104 104),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3716,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u86 (R u85 Z1127 85) 86),(R Z4896 u8 8),(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨Z1848,Z6470,Z1848,Z1848⟩,⟨(R u86 Z2795 86),Z7450,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4004 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5369 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2201 108),Z6678,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2981 121),Z7654,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z731,Z4392,Z731,Z731⟩,⟨Z1463,Z5767,Z1463,Z1463⟩,⟨Z2376,Z6851,Z2376,Z2376⟩,⟨Z3252,Z7782,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z927 86),(R Z4720 u56 56),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1628,Z6305,Z1628,Z1628⟩,⟨(R u116 Z2627 116),Z7304,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u71 Z382 71),Z3776,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1148,Z5080,Z1148,Z1148⟩,⟨(R u101 Z1937 101),Z6511,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2855 u103 103),Z7481,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R Z639 u5 5),Z4084,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u74 Z1353 74),Z5570,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u108 Z2261 108),Z6765,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u108 Z3094 108),(R Z7687 u128 128),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u71 Z768 71),Z4460,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1507,(R Z5869 u56 56),Z1507,Z1507⟩,⟨Z2421,(R Z6882 u128 128),Z2421,Z2421⟩,⟨Z3280,(R (R Z7811 u104 104) u128 128),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3579,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,(R Z4766 u8 8),Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6338,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2687 116),(R Z7362 u104 104),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3823,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u71 Z1194 71),Z5145,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u121 Z2093 121),Z6578,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2926 57),Z7525,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z675,Z4168,Z675,Z675⟩,⟨(R u91 Z1384 91),Z5658,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),Z6788,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3158,(R Z7710 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z801 u8 8),Z4524,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1533,Z5992,Z1533,Z1533⟩,⟨Z2450,Z6944,Z2450,Z2450⟩,Z3353⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3637,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1032,(R Z4842 u8 8),Z1032,Z1032⟩,⟨Z1773,Z6382,Z1773,Z1773⟩,⟨(R u101 Z2738 101),(R Z7403 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3875,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u86 Z1238 86),(R Z5189 u56 56),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u108 Z2154 108),(R Z6607 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2949 57),Z7558,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z706,Z4268,Z706,Z706⟩,⟨(R u27 Z1403 27),Z5725,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2353 u38 38) u45 45),Z6823,(R (R Z2353 u38 38) u45 45),(R (R Z2353 u38 38) u45 45)⟩,⟨Z3203,(R Z7746 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z818,Z4588,Z818,Z818⟩,⟨(R u27 Z1554 27),Z6054,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2551,Z6989,Z2551,Z2551⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,Z4672,Z887,Z887⟩,⟨Z1608,Z6254,Z1608,Z1608⟩,⟨Z2584,Z7029,Z2584,Z2584⟩⟩,⟨⟨(R u86 Z293 86),Z3724,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u86 (R u85 Z1131 85) 86),Z4908,(R u86 (R u85 Z1131 85) 86),(R u86 (R u85 Z1131 85) 86)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6486,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2806,Z7456,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z602 74),(R Z4020 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1307,Z5383,Z1307,Z1307⟩,⟨Z2222,Z6717,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7659 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z749 u7 7),(R Z4408 u56 56),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u85 Z1475 85),Z5782,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2380,(R Z6857 u104 104),Z2380,Z2380⟩,⟨(R Z3259 u128 128),Z7788,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3551,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u27 Z938 27),(R Z4733 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1640,Z6312,Z1640,Z1640⟩,⟨Z2646,Z7334,Z2646,Z2646⟩⟩,⟨⟨Z396,Z3784,Z396,Z396⟩,⟨(R u85 Z1178 85),Z5086,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1941 101),Z6524,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u116 Z2886 116),(R Z7488 u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z647,(R Z4108 u56 56),Z647,Z647⟩,⟨(R u27 Z1367 27),Z5601,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2265 108),Z6770,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3112 57),Z7694,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z778,Z4476,Z778,Z778⟩,⟨Z1516,Z5894,Z1516,Z1516⟩,⟨(R Z2430 u103 103),Z6923,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R Z3290 u56 56),Z7834,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,(R Z4788 u8 8),Z1003,Z1003⟩,⟨Z1726,(R Z6346 u128 128),Z1726,Z1726⟩,⟨(R u116 Z2692 116),Z7368,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u74 Z506 74),Z3835,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R (R Z1223 u22 22) u56 56),Z5158,(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨Z2122,Z6590,Z2122,Z2122⟩,⟨(R u121 Z2933 121),(R Z7531 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z685,Z4188,Z685,Z685⟩,⟨(R u91 Z1389 91),Z5671,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),Z6794,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3172,(R Z7726 u128 128),Z3172,Z3172⟩⟩,⟨⟨Z805,(R Z4540 u56 56),Z805,Z805⟩,⟨(R u86 Z1537 86),(R Z5998 u104 104),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u108 Z2462 108),Z6957,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3372⟩⟩,⟨⟨⟨Z185,Z3644,Z185,Z185⟩,⟨Z1036,(R (R Z4855 u8 8) u56 56),Z1036,Z1036⟩,⟨(R Z1813 u103 103),Z6449,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7425,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z560,Z3880,Z560,Z560⟩,⟨(R u86 Z1242 86),Z5247,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6617 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2953 57),Z7634,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z710 74),Z4284,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1423 91),(R Z5734 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2361,Z6830,Z2361,Z2361⟩,⟨(R Z3207 u128 128),Z7757,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z822,Z4604,Z822,Z822⟩,⟨(R u27 Z1564 27),Z6068,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2563 u52 52),Z6998,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3496,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z906 u22 22),Z4688,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1617,(R Z6264 u104 104),Z1617,Z1617⟩,⟨Z2594,Z7293,Z2594,Z2594⟩⟩,⟨⟨(R u71 Z343 71),Z3747,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u86 Z1135 86),Z5020,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u101 Z1890 101),Z6496,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2836,(R Z7462 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R (R Z4036 u8 8) u56 56),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R Z1331 u10 10),Z5401,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2253 108),Z6722,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7665 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u71 Z755 71),Z4428,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u85 Z1487 85),Z5829,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2389,(R (R Z6862 u104 104) u128 128),Z2389,Z2389⟩,⟨Z3265,(R Z7795 u128 128),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z967 91),(R Z4755 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1649,(R Z6318 u104 104),Z1649,Z1649⟩,⟨(R u116 Z2678 116),(R Z7345 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3791,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1183,Z5124,Z1183,Z1183⟩,⟨(R u39 (R u37 Z1961 37) 39),(R Z6540 u104 104),(R u39 (R u37 Z1961 37) 39),(R u39 (R u37 Z1961 37) 39)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7506,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R Z665 u69 69),Z4124,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1374 27),Z5607,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2269 108),Z6776,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3137 121),Z7699,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z784,Z4492,Z784,Z784⟩,⟨(R Z1524 u22 22),Z5972,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2435,Z6929,Z2435,Z2435⟩,⟨Z3331,Z7846,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3604,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1014 u52 52),(R Z4827 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1755,Z6358,Z1755,Z1755⟩,⟨(R u116 Z2696 116),(R Z7374 u104 104),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u74 Z510 74),Z3859,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u86 Z1229 86),Z5172,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R (R Z2140 u10 10) u44 44),Z6594,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2940 121),Z7537,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4224,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u27 Z1395 27),Z5708,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,(R Z6798 u104 104),Z2329,Z2329⟩,⟨Z3179,Z7735,Z3179,Z3179⟩⟩,⟨⟨Z810,Z4556,Z810,Z810⟩,⟨(R u86 Z1541 86),Z6010,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6974 u104 104),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,Z3378⟩⟩,⟨⟨⟨Z190,Z3692,Z190,Z190⟩,⟨(R u86 (R u85 Z1073 85) 86),(R Z4867 u8 8),(R u86 (R u85 Z1073 85) 86),(R u86 (R u85 Z1073 85) 86)⟩,⟨Z1818,Z6457,Z1818,Z1818⟩,⟨(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),Z7435,(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56),(R (R (R (R Z2777 u22 22) u38 38) u53 53) u56 56)⟩⟩,⟨⟨(R Z586 u10 10),Z3889,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1246,Z5266,Z1246,Z1246⟩,⟨(R u74 Z2162 74),(R Z6621 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2973 121),Z7641,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4300 u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1427 91),Z5742,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2367,Z6839,Z2367,Z2367⟩,⟨Z3211,(R Z7762 u128 128),Z3211,Z3211⟩⟩,⟨⟨Z826,Z4620,Z826,Z826⟩,⟨(R u27 Z1572 27),Z6080,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2568 116),Z7003,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z833 1),Z4644,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1590 91),Z6233,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2577,(R Z7010 u104 104),Z2577,Z2577⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3712,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u86 (R u85 Z1124 85) 86),(R Z4887 u8 8),(R u86 (R u85 Z1124 85) 86),(R u86 (R u85 Z1124 85) 86)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6463 u104 104),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u86 Z2792 86),(R Z7445 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z3988 u8 8),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5352,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2195 u44 44),(R (R Z6626 u104 104) u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2978 121),Z7649,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z725,Z4380,Z725,Z725⟩,⟨Z1450,Z5751,Z1450,Z1450⟩,⟨Z2373,(R Z6847 u128 128),Z2373,Z2373⟩,⟨Z3236,(R Z7773 u104 104),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3515,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z920 86),Z4708,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1623,Z6294,Z1623,Z1623⟩,⟨(R u116 Z2621 116),(R Z7299 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3762,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u86 Z1140 86),Z5077,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u101 Z1901 101),(R Z6503 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2847,Z7474,Z2847,Z2847⟩⟩,⟨⟨(R u108 Z611 108),Z4060,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u74 Z1349 74),Z5529,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2258 108),Z6729,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7680,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u71 Z764 71),Z4448,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1503,Z5850,Z1503,Z1503⟩,⟨Z2415,Z6876,Z2415,Z2415⟩,⟨Z3274,(R (R Z7807 u104 104) u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨(R u91 Z980 91),(R Z4761 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1657 u128 128),Z6328,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2684 116),Z7356,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3814,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1189 85),Z5141,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6568 u128 128),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2918 57),Z7520,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,⟨(R u91 Z1381 91),(R Z5649 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2275 108),Z6784,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3149 121),(R Z7706 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z796,Z4512,Z796,Z796⟩,⟨Z1529,Z5986,Z1529,Z1529⟩,⟨Z2444,Z6940,Z2444,Z2444⟩,Z3345⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3632,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1028 116),(R Z4835 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1763,(R Z6372 u104 104),Z1763,Z1763⟩,⟨(R u101 Z2732 101),(R Z7396 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3864,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1235,Z5180,Z1235,Z1235⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6600 u128 128),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z2946,(R Z7544 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z702 74),Z4248,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1400 27),Z5718,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2350 u38 38) u45 45),Z6819,(R (R Z2350 u38 38) u45 45),(R (R Z2350 u38 38) u45 45)⟩,⟨Z3194,(R Z7742 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z815,(R Z4576 u56 56),Z815,Z815⟩,⟨(R u86 Z1546 86),(R Z6028 u128 128),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2541,Z6983,Z2541,Z2541⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4660 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1597 91),Z6245,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2581 116),(R (R Z7015 u104 104) u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u86 Z285 86),Z3718,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 (R u85 Z1128 85) 86),(R (R Z4899 u8 8) u56 56),(R u86 (R u85 Z1128 85) 86),(R u86 (R u85 Z1128 85) 86)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6473,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u86 Z2797 86),(R Z7452 u128 128),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z596,(R Z4008 u8 8),Z596,Z596⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5371,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2203 108),Z6684,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2982 121),Z7655,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z734,Z4396,Z734,Z734⟩,⟨(R Z1469 u21 21),Z5772,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2377,Z6853,Z2377,Z2377⟩,⟨Z3253,Z7784,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z929,Z4724,Z929,Z929⟩,⟨Z1629,Z6306,Z1629,Z1629⟩,⟨(R u116 Z2630 116),Z7305,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u71 Z384 71),Z3780,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R Z1173 u7 7),Z5081,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z1938 101),Z6512,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2856 u103 103),(R Z7482 u128 128),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z4088,(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨Z1355,Z5587,Z1355,Z1355⟩,⟨(R u108 Z2262 108),Z6767,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7688,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u71 Z770 71),Z4464,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1510,(R Z5870 u56 56),Z1510,Z1510⟩,⟨Z2424,Z6917,Z2424,Z2424⟩,⟨Z3283,(R Z7815 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3589,(R Z113 u7 7),(R Z113 u7 7)⟩,⟨Z992,(R Z4771 u8 8),Z992,Z992⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6339,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2688 116),Z7364,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u74 Z499 74),Z3824,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1201,Z5146,Z1201,Z1201⟩,⟨(R u121 Z2106 121),Z6580,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),Z7526,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z679,(R Z4176 u56 56),Z679,Z679⟩,⟨(R u91 Z1385 91),(R Z5659 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),Z6790,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3160,(R (R Z7711 u104 104) u128 128),Z3160,Z3160⟩⟩,⟨⟨(R Z802 u8 8),Z4528,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u86 Z1534 86),Z5993,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2451,Z6950,Z2451,Z2451⟩,Z3355⟩⟩,⟨⟨⟨Z172,Z3639,Z172,Z172⟩,⟨(R u116 Z1033 116),(R (R Z4845 u8 8) u56 56),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1789 u33 33),Z6384,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u101 Z2740 101),Z7408,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3876,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u86 Z1239 86),(R Z5204 u56 56),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u108 Z2155 108),(R Z6608 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2950 57),Z7559,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z707,Z4272,Z707,Z707⟩,⟨(R u27 Z1404 27),Z5730,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2354 u38 38) u45 45),Z6826,(R (R Z2354 u38 38) u45 45),(R (R Z2354 u38 38) u45 45)⟩,⟨Z3204,(R (R Z7747 u104 104) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z819,Z4592,Z819,Z819⟩,⟨(R u27 Z1558 27),Z6058,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2560,Z6992,Z2560,Z2560⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4676,Z898,Z898⟩,⟨Z1610,Z6258,Z1610,Z1610⟩,⟨Z2586,Z7034,Z2586,Z2586⟩⟩,⟨⟨(R Z295 u69 69),Z3742,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u86 Z1132 86),Z4910,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u108 Z1859 108),(R Z6490 u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2824,Z7458,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z603 74),(R Z4024 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1318,Z5388,Z1318,Z1318⟩,⟨(R u108 Z2250 108),Z6719,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7661 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z750 u7 7),Z4412,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨Z1477,(R Z5785 u56 56),Z1477,Z1477⟩,⟨Z2381,(R Z6858 u104 104),Z2381,Z2381⟩,⟨(R Z3260 u128 128),Z7789,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z941 27),(R Z4738 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,Z6314,Z1643,Z1643⟩,⟨(R u116 Z2674 116),(R Z7335 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z405 u104 104),Z3786,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u71 Z1180 71),Z5116,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z1957 u104 104),Z6534,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2889,Z7502,Z2889,Z2889⟩⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,⟨(R u27 Z1368 27),(R Z5604 u56 56),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2266 108),(R Z6771 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3118 57),Z7695,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z780,Z4480,Z780,Z780⟩,⟨Z1519,Z5965,Z1519,Z1519⟩,⟨(R Z2432 u103 103),(R Z6924 u104 104),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3317,Z7835,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3599,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1006,(R Z4789 u8 8),Z1006,Z1006⟩,⟨(R (R Z1734 u33 33) u38 38),Z6353,(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u116 Z2693 116),(R Z7369 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u74 Z507 74),Z3841,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z5165,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨Z2134,Z6591,Z2134,Z2134⟩,⟨(R u121 Z2934 121),Z7533,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z686,Z4192,Z686,Z686⟩,⟨(R u91 Z1392 91),(R Z5689 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),Z6795,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3173,Z7730,Z3173,Z3173⟩⟩,⟨⟨Z807,Z4544,Z807,Z807⟩,⟨Z1538,(R Z5999 u104 104),Z1538,Z1538⟩,⟨Z2465,(R Z6958 u128 128),Z2465,Z2465⟩,Z3373⟩⟩,⟨⟨⟨Z186,Z3656,Z186,Z186⟩,⟨(R u86 (R u85 Z1069 85) 86),(R Z4857 u8 8),(R u86 (R u85 Z1069 85) 86),(R u86 (R u85 Z1069 85) 86)⟩,⟨(R Z1814 u103 103),Z6450,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2753,(R Z7426 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨(R u86 Z1243 86),Z5261,(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6618 u104 104),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2954 57),(R Z7635 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z712,Z4288,Z712,Z712⟩,⟨(R u91 Z1424 91),Z5735,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2362,(R Z6831 u104 104),Z2362,Z2362⟩,⟨(R Z3208 u128 128),(R Z7758 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z823,(R Z4608 u56 56),Z823,Z823⟩,⟨(R u27 Z1565 27),(R Z6070 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2564 u52 52),Z6999,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z908 u22 22),Z4692,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1619,Z6269,Z1619,Z1619⟩,⟨(R Z2615 u52 52),Z7295,(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3749,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u86 Z1136 86),(R Z5038 u56 56),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u101 Z1891 101),Z6498,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2837,(R Z7463 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z4040 u8 8),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1344,(R Z5412 u56 56),Z1344,Z1344⟩,⟨(R u108 Z2254 108),(R Z6723 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7666 u104 104) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u71 Z758 71),Z4432,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u85 Z1493 85),Z5845,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2392,Z6871,Z2392,Z2392⟩,⟨Z3267,(R Z7796 u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z971 91),(R Z4756 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,(R Z6319 u104 104),Z1653,Z1653⟩,⟨(R u116 Z2679 116),Z7347,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R Z429 u10 10),Z3792,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u71 Z1184 71),Z5131,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u39 (R u37 Z1969 37) 39),Z6550,(R u39 (R u37 Z1969 37) 39),(R u39 (R u37 Z1969 37) 39)⟩,⟨(R u57 Z2914 57),Z7507,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4128,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1377 27),Z5616,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2271 108),Z6777,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3138 121),Z7700,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z787,Z4496,Z787,Z787⟩,⟨(R Z1525 u22 22),Z5974,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2437,Z6935,Z2437,Z2437⟩,⟨Z3337,(R Z7847 u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1019 116),(R Z4828 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1759,Z6362,Z1759,Z1759⟩,⟨(R u116 Z2697 116),(R Z7375 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u74 Z511 74),Z3860,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u86 Z1230 86),(R Z5174 u56 56),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6595,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2941 121),(R Z7538 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4228,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1396 27),Z5709,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,Z6800,Z2341,Z2341⟩,⟨Z3181,Z7736,Z3181,Z3181⟩⟩,⟨⟨Z811,Z4560,Z811,Z811⟩,⟨Z1542,Z6018,Z1542,Z1542⟩,⟨(R u57 Z2490 57),Z6976,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3380⟩⟩,⟨⟨⟨Z191,Z3694,Z191,Z191⟩,⟨(R u85 Z1079 85),(R Z4869 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1819,Z6458,Z1819,Z1819⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),(R Z7436 u104 104),(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3891,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1247,Z5267,Z1247,Z1247⟩,⟨Z2170,(R Z6622 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2974 121),Z7643,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4304,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u91 Z1428 91),(R Z5747 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2368,(R Z6840 u104 104),Z2368,Z2368⟩,⟨Z3219,(R Z7767 u128 128),Z3219,Z3219⟩⟩,⟨⟨Z827,Z4624,Z827,Z827⟩,⟨(R u91 Z1580 91),Z6082,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2570 116),Z7004,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3456⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38831 ok38831)
