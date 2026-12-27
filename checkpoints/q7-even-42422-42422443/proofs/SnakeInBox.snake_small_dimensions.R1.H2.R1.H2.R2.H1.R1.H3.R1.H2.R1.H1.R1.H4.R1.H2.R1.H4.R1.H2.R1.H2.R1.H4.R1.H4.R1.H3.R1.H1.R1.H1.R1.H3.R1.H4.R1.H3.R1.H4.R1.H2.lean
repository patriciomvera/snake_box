import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s30968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298239962830412316700) (lf 57349) (lf 57349)) (node (lf 15637749927) (lf 122059750793310) (lf 15637749927) (lf 15637749927)) (node (lf 16175079633) (lf 8117360110635189665818) (lf 16175079633) (lf 16175079633)) (lf 17114816731)) (node (node (lf 1812127763) (lf 8855401021365870575662) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715618958) (lf 6936669403027247153164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 69825364451359) (lf 1071984265401319456) (lf 69825364451359) (lf 69825364451359)) (lf 116061638510497148659564608)) (node (node (lf 33537319477275) (lf 806241099718197260) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526453) (lf 936830095883141134) (lf 12953526453) (lf 12953526453)) (node (lf 9076870068535266394278) (lf 1071971073140834364) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178801)) (node (node (lf 7010483411371519295630) (lf 1112518860668239898) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523358271) (lf 1071984264193359886) (lf 8523358271) (lf 8523358271)) (lf 70926084186161) (lf 3539325))) (node (node (node (lf 122887) (lf 7084333443002902364200) (lf 122887) (lf 122887)) (node (lf 128655344124066) (lf 1112511168515915868) (lf 128655344124066) (lf 128655344124066)) (node (lf 712727) (lf 1062963871604375578) (lf 712727) (lf 712727)) (lf 139105067049149)) (node (node (lf 10268876947) (lf 9298023806540972556346) (lf 10268876947) (lf 10268876947)) (node (lf 12953460909) (lf 6493992581253686394892) (lf 12953460909) (lf 12953460909)) (node (lf 9371954918370892693662) (lf 8707709969688055742500) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9482770506747171700928)) (node (node (lf 51131384569877) (lf 1153019920293822476) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393243) (lf 6493974567954688507918) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906726115) (lf 999920077514719324) (lf 15906726115) (lf 15906726115)) (lf 3350935)) (node (node (lf 106113677910169) (lf 1112518861070893088) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221944865) (lf 6493992585651732906004) (lf 35738221944865) (lf 35738221944865)) (lf 141303419314385) (lf 8855211858086892765208))) (node (node (node (lf 1206988890263601156) (lf 7896017206044386557996) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12684992677) (lf 1071986461069115443) (lf 12684992677) (lf 12684992677)) (node (lf 8255152219) (lf 1044925284241145888) (lf 8255152219) (lf 8255152219)) (lf 141304358887647)) (node (node (lf 7895918115861830975622) (lf 9372026958916594040896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 936852085981806604) (lf 103916265447589) (lf 103916265447589)) (node (lf 141302345490641) (lf 9445804912619148918820) (lf 141302345490641) (lf 141302345490641)) (lf 3162383)) (node (node (lf 121506840682637) (lf 1112518859862933518) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977629) (lf 9445471634152094990350) (lf 35738221977629) (lf 35738221977629)) (node (lf 1639378441600868396) (lf 8707863122861712195676) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3195229)) (node (node (lf 1368227) (lf 114361021423664) (lf 1368227) (lf 1368227)) (node (lf 7121298999747529801888) (lf 8707709960891962720276) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2056371) (lf 6346436651858344083484))) (node (node (node (lf 1319055) (lf 9371954890327439704108) (lf 1319055) (lf 1319055)) (node (lf 34637904994319) (lf 1044913188270882828) (lf 34637904994319) (lf 34637904994319)) (node (lf 1567305453124927516) (lf 8781496943784004911136) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 70927023808625)) (node (node (lf 85232590831888008332066826) (lf 9372026976508780085344) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466519) (lf 8781641047976964751372) (lf 1466519) (lf 1466519)) (node (lf 1908963) (lf 8707854091473201627184) (lf 1908963) (lf 1908963)) (lf 3277083)) (node (node (lf 52228882915343) (lf 1112518860265586708) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021037) (lf 990906276761010190) (lf 139100906021037) (lf 139100906021037)) (lf 132507192058031) (lf 3162479)) (node (node (lf 11342766243) (lf 114361826730044) (lf 11342766243) (lf 11342766243)) (node (lf 1695823) (lf 8781713109969049321492) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 6862999529118679597084)))) (node (node (node (node (lf 286739) (lf 9371720695450234617886) (lf 286739) (lf 286739)) (node (lf 12416589993) (lf 16577790160) (lf 12416589993) (lf 12416589993)) (node (lf 1794259) (lf 8781442897289941483546) (lf 1794259) (lf 1794259)) (lf 2072701)) (node (node (lf 10403111059) (lf 9298276001523035996206) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 1044919785340747788) (lf 62125695688745) (lf 62125695688745)) (node (lf 105785658228184424664121374) (lf 6936768495413189017636) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358969569)) (node (node (lf 51129237069845) (lf 114358605504524) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526441) (lf 8781316789903305113614) (lf 12953526441) (lf 12953526441)) (node (lf 16712016103) (lf 8781641074365243818044) (lf 16712016103) (lf 16712016103)) (lf 3375413)) (node (node (lf 8191210140627843072142) (lf 806241101060374560) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575599) (lf 9445804900524521013262) (lf 12953575599) (lf 12953575599)) (lf 132507192107185) (lf 3309953))) (node (node (node (lf 10134610055) (lf 7084360464600666636328) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 1071977664975962163) (lf 59926672416805) (lf 59926672416805)) (node (lf 135254360342678) (lf 1044956070164529178) (lf 135254360342678) (lf 135254360342678)) (lf 139104127525053)) (node (node (lf 12147990677) (lf 8265105220901695832128) (lf 12147990677) (lf 12147990677)) (node (lf 483379) (lf 8191093036038052151308) (lf 483379) (lf 483379)) (node (lf 70925010329693) (lf 127557308809252) (lf 70925010329693) (lf 70925010329693)) (lf 9482761497348356702400)) (node (node (lf 103914654638235) (lf 806241099852414990) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224227824150620029082) (lf 8191075022739054264334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846282987) (lf 1153042464845594716) (lf 16846282987) (lf 16846282987)) (lf 3547567)) (node (node (lf 10805813401) (lf 806241101328810020) (lf 10805813401) (lf 10805813401)) (node (lf 96718788228421268288241712) (lf 6936768486617095995412) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 9445818464107210014896) (lf 9150548914451132366872))) (node (node (node (lf 11544002701) (lf 7084387488397454164012) (lf 11544002701) (lf 11544002701)) (node (lf 15906349229) (lf 1153051258992459884) (lf 15906349229) (lf 15906349229)) (node (lf 14832853203) (lf 936845490254118944) (lf 14832853203) (lf 14832853203)) (lf 140204578824383)) (node (node (lf 3825475609) (lf 8486511197877514797142) (lf 3825475609) (lf 3825475609)) (node (lf 846777897163571364) (lf 8707709956493916209164) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 141302345474209) (lf 1044938479454617648) (lf 141302345474209) (lf 141302345474209)) (lf 3293455)) (node (node (lf 121508719730829) (lf 1112519959374577678) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 8191147080333092323342) (lf 68723839311901) (lf 68723839311901)) (node (lf 16980484269) (lf 8781713149551467921500) (lf 16980484269) (lf 16980484269)) (lf 3342685)) (node (node (lf 29139809902627) (lf 999897535378866224) (lf 29139809902627) (lf 29139809902627)) (node (lf 9445602263833815416992) (lf 999913476418420756) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1126035161941164210) (lf 8855193845887406506012))) (node (node (node (lf 14027071631) (lf 9372026947921477763116) (lf 14027071631) (lf 14027071631)) (node (lf 11879702695) (lf 5903624713299868942348) (lf 11879702695) (lf 11879702695)) (node (lf 15101305051) (lf 127557308776480) (lf 15101305051) (lf 15101305051)) (lf 70927023743041)) (node (node (lf 102814874558611) (lf 9298276037806919712880) (lf 102814874558611) (lf 102814874558611)) (node (lf 1368215) (lf 8781650055176219508748) (lf 1368215) (lf 1368215)) (node (lf 1859749) (lf 8707863098672456384560) (lf 1859749) (lf 1859749)) (lf 3244321)) (node (node (lf 105014166282395) (lf 1112477079225761818) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472877) (lf 1071971070053826574) (lf 139101174472877) (lf 139101174472877)) (lf 140203773485287) (lf 3342703)) (node (node (lf 11745419427) (lf 1112511166368432188) (lf 11745419427) (lf 11745419427)) (node (lf 7449862223) (lf 6936696432321592819738) (lf 7449862223) (lf 7449862223)) (lf 1153058410315186360) (lf 8264979100320919928860)))) (node (node (node (node (lf 1335443) (lf 8265006123018195828766) (lf 1335443) (lf 1335443)) (node (lf 11745468579) (lf 135805525426284) (lf 11745468579) (lf 11745468579)) (node (lf 14698569875) (lf 8191201130125690634266) (lf 14698569875) (lf 14698569875)) (lf 70926889361469)) (node (node (lf 1220629) (lf 9150449850652492824628) (lf 1220629) (lf 1220629)) (node (lf 11216124826914795126824) (lf 6936696424625011425292) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 140202833862863) (lf 1044931881579446308) (lf 140202833862863) (lf 140202833862863)) (lf 141304224751841)) (node (node (lf 18143888187405) (lf 999897532962947084) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622809) (lf 6936669404126758780942) (lf 16711622809) (lf 16711622809)) (node (lf 16712016041) (lf 8781650081564498575420) (lf 16712016041) (lf 16712016041)) (lf 3359031)) (node (node (lf 35736342749209) (lf 114361223086112) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325087) (lf 8781343814799604269076) (lf 12819325087) (lf 12819325087)) (lf 141303419363537) (lf 6346382606463792283672))) (node (node (node (lf 11342651527) (lf 7896071247040891846696) (lf 11342651527) (lf 11342651527)) (node (lf 33538124849165) (lf 127558248456286) (lf 33538124849165) (lf 33538124849165)) (node (lf 712729) (lf 8707863086577828479002) (lf 712729) (lf 712729)) (lf 1139548160517701820)) (node (node (lf 10671562903) (lf 8855446067257749012544) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 6936768482219049484300) (lf 1532083) (lf 1532083)) (node (lf 70925010329633) (lf 1044956070835617828) (lf 70925010329633) (lf 70925010329633)) (lf 3547567)) (node (node (lf 121506572230805) (lf 135803645837326) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026781) (lf 9445453619753585475598) (lf 35738222026781) (lf 35738222026781)) (node (lf 1941613) (lf 1153043564357222494) (lf 1941613) (lf 1941613)) (lf 3162443)) (node (node (lf 12953329817) (lf 135805256630308) (lf 12953329817) (lf 12953329817)) (node (lf 141300197744801) (lf 1044931880505704468) (lf 141300197744801) (lf 141300197744801)) (lf 9445818463007429755056) (lf 9298239960631389061144))) (node (node (node (lf 9961593105863866925062) (lf 8855301941074556616748) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130304007577741) (lf 5682236762817187397644) (lf 130304007577741) (lf 130304007577741)) (node (lf 16846151899) (lf 8707655924293503942688) (lf 16846151899) (lf 16846151899)) (lf 9445881521099733975230)) (node (node (lf 10805780629) (lf 9371954913417183887446) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123072213014) (lf 999913475881549836) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1153045214564843680) (lf 990906279042711600) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227925)) (node (node (lf 8117414157133615890572) (lf 806241100255068180) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570745373) (lf 9445525677347623534606) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129856897071) (lf 8781713150650979549278) (lf 62129856897071) (lf 62129856897071)) (lf 3318163)) (node (node (lf 10773132750418740527108) (lf 1062947930162167856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 876623) (lf 1153035863749296148) (lf 876623) (lf 876623)) (lf 991351) (lf 7084324429206577840156))) (node (node (node (lf 11879587981) (lf 9150395804158429397038) (lf 11879587981) (lf 11879587981)) (node (lf 131403519221903) (lf 936830095748923404) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101304989) (lf 8191345248612301635616) (lf 15101304989) (lf 15101304989)) (lf 70926889590849)) (node (node (lf 837756402579759250) (lf 806222408020246540) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543157) (lf 8781713105571002810380) (lf 4362543157) (lf 4362543157)) (node (lf 1941669) (lf 1153049059767877680) (lf 1941669) (lf 1941669)) (lf 3195173)) (node (node (lf 122608365609119) (lf 1112492472388780058) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697964) (lf 8707854072781503954958) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8855513644349823500462) (lf 3408249)) (node (node (lf 15503515783) (lf 1071960077420576828) (lf 15503515783) (lf 15503515783)) (node (lf 16040730831) (lf 1044923084815204378) (lf 16040730831) (lf 16040730831)) (lf 2056315) (lf 9150449837458353291292)))) (node (node (node (node (lf 2483200005) (lf 9150548917749667250206) (lf 2483200005) (lf 2483200005)) (node (lf 102266259734690) (lf 140751448465536) (lf 102266259734690) (lf 102266259734690)) (node (lf 1810581) (lf 9445579727140221845530) (lf 1810581) (lf 1810581)) (lf 114852675792889672658288700)) (node (node (lf 10182836929063844724740) (lf 8855401024664405458996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953460911) (lf 1044923083875680268) (lf 12953460911) (lf 12953460911)) (node (lf 9371954918371161194702) (lf 936852087592419364) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141303956250817)) (node (node (lf 51129505521677) (lf 1062947927746248716) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819341499) (lf 8707556835206096961550) (lf 12819341499) (lf 12819341499)) (node (lf 7449976939) (lf 1153049060573184060) (lf 7449976939) (lf 7449976939)) (lf 3244349)) (node (node (lf 10625756967207516225564) (lf 1112510064977739808) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 8117288049742616723476) (lf 17114325151) (lf 17114325151)) (lf 132507057856721) (lf 8264843990133075312664))) (node (node (node (lf 122891) (lf 8265105207707556298792) (lf 122891) (lf 122891)) (node (lf 11879686309) (lf 1112519964743286878) (lf 11879686309) (lf 11879686309)) (node (lf 991257) (lf 6493992592248802672672) (lf 991257) (lf 991257)) (lf 115457138711704186634747966)) (node (node (lf 14429642899) (lf 9298194946625347829824) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286629) (lf 1044931879968833548) (lf 33538930286629) (lf 33538930286629)) (node (lf 8657838113) (lf 8781650068370359042084) (lf 8657838113) (lf 8657838113)) (lf 3244301)) (node (node (lf 88521223348365) (lf 1112510063769780238) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860085) (lf 8191093037137563779086) (lf 68723570860085) (lf 68723570860085)) (node (lf 13429788193594314407980) (lf 1071986467645800556) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342667)) (node (node (lf 1335331) (lf 846775148047990832) (lf 1335331) (lf 1335331)) (node (lf 141300197728417) (lf 936852086518677524) (lf 141300197728417) (lf 141300197728417)) (lf 2023635) (lf 7895918118056491204636))) (node (node (node (lf 13892968591) (lf 9371909854331165917228) (lf 13892968591) (lf 13892968591)) (node (lf 130304812884109) (lf 6936615359831718608908) (lf 130304812884109) (lf 130304812884109)) (node (lf 9224371956933029675162) (lf 8117414157129253093408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70927023841401)) (node (node (lf 828750302635278484) (lf 9298239994716249522262) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515671) (lf 1153035863212425228) (lf 1515671) (lf 1515671)) (node (lf 1925347) (lf 1071971072335527984) (lf 1925347) (lf 1925347)) (lf 3424537)) (node (node (lf 34636831121435) (lf 114361222987796) (lf 34636831121435) (lf 34636831121435)) (node (lf 95509714830349899516968988) (lf 1044938477172916238) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 110620845065368920025317422) (lf 3195245)) (node (node (lf 11611218085) (lf 1153019922709741616) (lf 11611218085) (lf 11611218085)) (node (lf 1794255) (lf 8707863083279293595668) (lf 1794255) (lf 1794255)) (lf 2040055) (lf 9297933718055750565916))) (node (node (node (lf 936845490254889100) (lf 9297996778346138517550) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 16040583343) (lf 8781316788803793485836) (lf 16040583343) (lf 16040583343)) (node (lf 1826911) (lf 1044957170078826528) (lf 1826911) (lf 1826911)) (lf 70926621089889)) (node (node (lf 981886983952621714) (lf 806232303625043980) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362543129) (lf 5903624714399380570126) (lf 4362543129) (lf 4362543129)) (node (lf 13208400242012121219110) (lf 990906279848017980) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424553)) (node (node (lf 122606218076303) (lf 990890334647713818) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808193998979228) (lf 8707863079980758712334) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1974385) (lf 3187075)) (node (node (lf 1333096278779019300) (lf 120960239165532) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1071978771065200782) (lf 936838892781600794) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 16980599019) (lf 9371909845535072895004))))) (node (node (node (node (node (lf 155653) (lf 7084324430306089467934) (lf 155653) (lf 155653)) (node (lf 11879653541) (lf 122059750301790) (lf 11879653541) (lf 11879653541)) (node (lf 131956429430990) (lf 8191147086930162090010) (lf 131956429430990) (lf 131956429430990)) (lf 17114816699)) (node (node (lf 10134659219) (lf 8855446057362144362542) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 936833394283855884) (lf 1450033) (lf 1450033)) (node (lf 69825364418591) (lf 1153049058694135840) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002361)) (node (node (lf 51129505521691) (lf 1112485874379390988) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 8191020979543525720078) (lf 12416622761) (lf 12416622761)) (node (lf 1108013067185963174) (lf 1153035866433650748) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3211569)) (node (node (lf 8191075032088930599054) (lf 1071955127940530202) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341807) (lf 1153049057486176270) (lf 4228341807) (lf 4228341807)) (lf 132507192107241) (lf 3359103))) (node (node (node (lf 1171591) (lf 9150368779262130241576) (lf 1171591) (lf 1171591)) (node (lf 1417261) (lf 127558114238556) (lf 1417261) (lf 1417261)) (node (lf 6376054867) (lf 1071971070859132954) (lf 6376054867) (lf 6376054867)) (lf 141304224653533)) (node (node (lf 12147925139) (lf 9371810782835944980538) (lf 12147925139) (lf 12147925139)) (node (lf 16174817457) (lf 6936714439023520940044) (lf 16174817457) (lf 16174817457)) (node (lf 9371950412022486253726) (lf 9445579732637779984420) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506747171569856)) (node (node (lf 51131384569869) (lf 806232303759261710) (lf 51131384569869) (lf 51131384569869)) (node (lf 12819325083) (lf 6936696425724523053070) (lf 12819325083) (lf 12819325083)) (node (lf 16846266603) (lf 127558114476124) (lf 16846266603) (lf 16846266603)) (lf 3375425)) (node (node (lf 123705863954585) (lf 1071955128343183392) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567473) (lf 936838892378947604) (lf 70922862567473) (lf 70922862567473)) (lf 141303419314353) (lf 9371810764144247308312))) (node (node (node (lf 1206988891270258698) (lf 8264952087519248678956) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11611185293) (lf 1071986465699643500) (lf 11611185293) (lf 11611185293)) (node (lf 6241869851) (lf 8707601881097975398432) (lf 6241869851) (lf 6241869851)) (lf 141304358887615)) (node (node (lf 1253401) (lf 9298276011418640646208) (lf 1253401) (lf 1253401)) (node (lf 103916265447573) (lf 8117414146134136815628) (lf 103916265447573) (lf 103916265447573)) (node (lf 141302345490593) (lf 936852088397725744) (lf 141302345490593) (lf 141302345490593)) (lf 3211535)) (node (node (lf 121508719763613) (lf 1071934784022142990) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 6936768483318561112078) (lf 68723839311925) (lf 68723839311925)) (node (lf 16175177963) (lf 8781650099156684619868) (lf 16175177963) (lf 16175177963)) (lf 3244381)) (node (node (lf 15235080355) (lf 135803646115888) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545776) (lf 8781496937186935144468) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1859795) (lf 6420223628153316507676))) (node (node (node (lf 1450127) (lf 8855473077860397006892) (lf 1450127) (lf 1450127)) (node (lf 61026184060943) (lf 8707502790911056789516) (lf 61026184060943) (lf 61026184060943)) (node (lf 12839492374438441861148) (lf 9445579730438756728864) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023808609)) (node (node (lf 85232590957989897477251082) (lf 9298276029010826690656) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564839) (lf 9445723834631716569100) (lf 1564839) (lf 1564839)) (node (lf 15638225061) (lf 8781641067768174051376) (lf 15638225061) (lf 15638225061)) (lf 3326235)) (node (node (lf 52228882882575) (lf 1071955127537877012) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557138605) (lf 999913476015767566) (lf 106115557138605) (lf 106115557138605)) (lf 140203907735759) (lf 3211631)) (node (node (lf 11745435815) (lf 135803646214204) (lf 11745435815) (lf 11745435815)) (node (lf 778319) (lf 9445804903823055896596) (lf 778319) (lf 778319)) (lf 13872528070710259515448) (lf 7084360458003596869660)))) (node (node (node (node (lf 9518673074317735018500) (lf 7084360459103108497438) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 15637815465) (lf 129756331606067) (lf 15637815465) (lf 15637815465)) (node (lf 1728659) (lf 9445525683944693301274) (lf 1728659) (lf 1728659)) (lf 68727732019293)) (node (node (lf 14161207443) (lf 7084387492795500675124) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 8781343810401557757964) (lf 62126769446959) (lf 62126769446959)) (node (lf 105785658228184424395685918) (lf 936845490522554404) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358969537)) (node (node (lf 33537051025421) (lf 135803645820940) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 9445399576558056931342) (lf 12953526425) (lf 12953526425)) (node (lf 15638257833) (lf 9445723861019995635772) (lf 15638257833) (lf 15638257833)) (lf 3391797)) (node (node (lf 8191210140077751713934) (lf 1112485875721568288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 6493947549655459119124) (lf 12953575583) (lf 12953575583)) (lf 141303419363561) (lf 1080981565829988363))) (node (node (node (lf 11208351879) (lf 9297969753449839362088) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350157) (lf 1071977669606621276) (lf 33538393350157) (lf 33538393350157)) (node (lf 135254830145686) (lf 8707854079378573721626) (lf 135254830145686) (lf 135254830145686)) (lf 1153060609606910172)) (node (node (lf 810733705035423890) (lf 8855401031261475225664) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 417827) (lf 1044925282898968588) (lf 417827) (lf 417827)) (node (lf 53332690051105) (lf 1062963872275464228) (lf 53332690051105) (lf 53332690051105)) (lf 3162371)) (node (node (lf 121506840682651) (lf 1112485874513608718) (lf 121506840682651) (lf 121506840682651)) (node (lf 1548349) (lf 1044923084009897998) (lf 1548349) (lf 1548349)) (node (lf 1958123) (lf 127558248693854) (lf 1958123) (lf 1958123)) (lf 3162439)) (node (node (lf 123705863938201) (lf 114361223118884) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268288241696) (lf 936845489448812564) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8892402629997261095088) (lf 9371909843336049639448))) (node (node (node (lf 1171471) (lf 9297996777246626889772) (lf 1171471) (lf 1171471)) (node (lf 15906218125) (lf 1153052358504087662) (lf 15906218125) (lf 15906218125)) (node (lf 16846135515) (lf 8117360113933724549152) (lf 16846135515) (lf 16846135515)) (lf 140203773386943)) (node (node (lf 10330428900450345598996) (lf 8855446079352376918102) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 846777897163571348) (lf 8781496932788888633356) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1153045214564942032) (lf 8707709976285125509168) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326223)) (node (node (lf 6936696433977169445004) (lf 1153019920428040206) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33538661785629) (lf 1044931880103051278) (lf 33538661785629) (lf 33538661785629)) (node (lf 1135039063399415980) (lf 9445804943405474496604) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162463)) (node (node (lf 29140078370853) (lf 1112511165563125808) (lf 29140078370853) (lf 29140078370853)) (node (lf 843863) (lf 127557308678164) (lf 843863) (lf 843863)) (lf 8389599349) (lf 6420241642551826022428))) (node (node (node (lf 1319053) (lf 9372062976718496792620) (lf 1319053) (lf 1319053)) (node (lf 12819243183) (lf 6051198665889813790732) (lf 12819243183) (lf 12819243183)) (node (lf 16980353243) (lf 1062963872007028768) (lf 16980353243) (lf 16980353243)) (lf 70927023611969)) (node (node (lf 120409073885339) (lf 9372063014101892137072) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023575) (lf 9445732841830971326476) (lf 2023575) (lf 2023575)) (node (lf 1941737) (lf 8781650074967428808752) (lf 1941737) (lf 1941737)) (lf 3277089)) (node (node (lf 122606352326811) (lf 806241100657721370) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472861) (lf 1153035863346642958) (lf 139101174472861) (lf 139101174472861)) (lf 140203773452463) (lf 3482023)) (node (node (lf 15503515811) (lf 127555966754876) (lf 15503515811) (lf 15503515811)) (node (lf 6375989263) (lf 936836693758312474) (lf 6375989263) (lf 6375989263)) (lf 140754200477880) (lf 7896071240443822080028)))) (node (node (node (node (lf 10872832134) (lf 8855301933377975222302) (lf 10872832134) (lf 10872832134)) (node (lf 12550791341) (lf 130855843815534) (lf 12550791341) (lf 12550791341)) (node (lf 1810643) (lf 1044938477978222618) (lf 1810643) (lf 1810643)) (lf 68727329366109)) (node (node (lf 83417800140907063963435012) (lf 9298023803242437673012) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678124) (lf 936836692818788364) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 140202833862815) (lf 8707655926492527198244) (lf 140202833862815) (lf 140202833862815)) (lf 141304224751809)) (node (node (lf 33537319477269) (lf 1112511163147206668) (lf 33537319477269) (lf 33537319477269)) (node (lf 9150449853405299277976) (lf 936833394418073614) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 136905372803241) (lf 9445732868219250393148) (lf 136905372803241) (lf 136905372803241)) (lf 3424567)) (node (node (lf 53330676293657) (lf 114359947681824) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 6493974571253223391252) (lf 17114325179) (lf 17114325179)) (lf 141303419363505) (lf 6641530511643681980440))) (node (node (node (lf 1384601) (lf 9150449844055423057960) (lf 1384601) (lf 1384601)) (node (lf 59927477723173) (lf 1062971569863491678) (lf 59927477723173) (lf 59927477723173)) (node (lf 991329) (lf 8781650062872800903194) (lf 991329) (lf 991329)) (lf 1153060608667254972)) (node (node (lf 10268893319) (lf 9150593972437638709312) (lf 10268893319) (lf 10268893319)) (node (lf 1466531) (lf 936845488911941644) (lf 1466531) (lf 1466531)) (node (lf 8657838173) (lf 8707854084876131860516) (lf 8657838173) (lf 8657838173)) (lf 3383707)) (node (node (lf 103914386186381) (lf 990869989521514510) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 6493992582353198022670) (lf 68723839311931) (lf 68723839311931)) (node (lf 68727060930667) (lf 129757943038060) (lf 68727060930667) (lf 68727060930667)) (lf 3195211)) (node (node (lf 15100813465) (lf 1112518861339328548) (lf 15100813465) (lf 15100813465)) (node (lf 106115557171361) (lf 8707655917696434176020) (lf 106115557171361) (lf 106115557171361)) (lf 111830139851395718072385586) (lf 6641539521041959993372))) (node (node (node (lf 9961593105864873598986) (lf 9298023798844391161900) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 103915460010125) (lf 5903597691702104670220) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967070875) (lf 8781442900588476366880) (lf 14967070875) (lf 14967070875)) (lf 9445881518900173848766)) (node (node (lf 101715631349909) (lf 8855473100950141190230) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515699) (lf 127557308612620) (lf 1515699) (lf 1515699)) (node (lf 1153045214430625952) (lf 999913478297468976) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3277077)) (node (node (lf 1302559) (lf 1112485874916261908) (lf 1302559) (lf 1302559)) (node (lf 95507501207548606221221916) (lf 936852086116024334) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 69826438324327) (lf 9445804944504986124382) (lf 69826438324327) (lf 69826438324327)) (lf 3342687)) (node (node (lf 99517145063587) (lf 1112518862144634928) (lf 99517145063587) (lf 99517145063587)) (node (lf 647179) (lf 1044956069761875988) (lf 647179) (lf 647179)) (lf 1040503) (lf 7895981168451274506268))) (node (node (node (lf 1450145) (lf 9297969756748374245422) (lf 1450145) (lf 1450145)) (node (lf 11745419407) (lf 8117234002149041668108) (lf 11745419407) (lf 11745419407)) (node (lf 139103322218653) (lf 1044956070567182368) (lf 139103322218653) (lf 139103322218653)) (lf 70926889525345)) (node (node (lf 981871590655615122) (lf 1112467182681440268) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639465) (lf 9445795892225754628108) (lf 3825639465) (lf 3825639465)) (node (lf 129757943185572) (lf 8781713125362212110384) (lf 129757943185572) (lf 129757943185572)) (lf 3227941)) (node (node (lf 87421577519247) (lf 114361223036954) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697948) (lf 8781641049076476379150) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9372026984762365821102) (lf 3424633)) (node (node (lf 8486285992611741450374) (lf 1153024870713393212) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845519) (lf 8707583863400931000346) (lf 16040845519) (lf 16040845519)) (lf 8523849851) (lf 9298023790048298139676)))) (node (node (node (node (lf 1105927) (lf 9298122870339612098590) (lf 1105927) (lf 1105927)) (node (lf 128654538801314) (lf 140751448047735) (lf 128654538801314) (lf 128654538801314)) (node (lf 14765670548) (lf 990906277566316570) (lf 14765670548) (lf 14765670548)) (lf 141304224768237)) (node (node (lf 10182836931262867980292) (lf 8855446060660679245876) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16174686383) (lf 8707583855704349605900) (lf 16174686383) (lf 16174686383)) (node (lf 8265145767599913156766) (lf 8117414159328276348964) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141303956119745)) (node (node (lf 51131384602653) (lf 1112518859728715788) (lf 51131384602653) (lf 51131384602653)) (node (lf 105016045559963) (lf 8781343811501069385742) (lf 105016045559963) (lf 105016045559963)) (node (lf 7315742819) (lf 8781713131959281877052) (lf 7315742819) (lf 7315742819)) (lf 3277117)) (node (node (lf 10625756967207516225560) (lf 127555362619424) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9371810785588751483038) (lf 1044923084412551188) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 141303419347153) (lf 8855139800492854706200))) (node (node (node (lf 221195) (lf 8855401018067335692328) (lf 221195) (lf 221195)) (node (lf 12685025453) (lf 129757942800492) (lf 12685025453) (lf 12685025453)) (node (lf 1549304248956272664) (lf 936838893184253984) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 115457138711704186634616894)) (node (node (lf 10671546503) (lf 9371981922920320254016) (lf 10671546503) (lf 10671546503)) (node (lf 33538661720085) (lf 8707655913298387664908) (lf 33538661720085) (lf 33538661720085)) (node (lf 123710025212113) (lf 1062977066414997540) (lf 123710025212113) (lf 123710025212113)) (lf 3260685)) (node (node (lf 103914654638229) (lf 127555362471950) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064438813) (lf 1044925283033186318) (lf 33539064438813) (lf 33539064438813)) (node (lf 1639371844329750572) (lf 1153051260938616940) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 3342675)) (node (node (lf 10699552943005363372067) (lf 1112492473865175088) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 141300197695665) (lf 8117414150532183326740) (lf 141300197695665) (lf 141300197695665)) (lf 2023603) (lf 8264852999531353325596))) (node (node (node (lf 927837191354310790) (lf 8855446056262632734764) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8707709976289488437388) (lf 936826797213990924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1810525) (lf 8191201133424225517600) (lf 1810525) (lf 1810525)) (lf 70927023841393)) (node (node (lf 1269787) (lf 9372026971011221946454) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 8191345237617185357836) (lf 2023609) (lf 2023609)) (node (lf 1859747) (lf 1153035865628344368) (lf 1859747) (lf 1859747)) (lf 3162395)) (node (node (lf 52229017165851) (lf 135803645886484) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 8707709957593427836942) (lf 106115557187757) (lf 106115557187757)) (lf 110621361578709332567638062) (lf 3260781)) (node (node (lf 810742502202319010) (lf 1153057306105086000) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1925327) (lf 8781650059574266019860) (lf 1925327) (lf 1925327)) (lf 2089207) (lf 7084333436405832597532))) (node (node (node (lf 1204243) (lf 8486367060699206123566) (lf 1204243) (lf 1204243)) (node (lf 16040452239) (lf 5903651734897633214476) (lf 16040452239) (lf 16040452239)) (node (lf 69825498701911) (lf 8707863089876363362336) (lf 69825498701911) (lf 69825498701911)) (lf 70926621089857)) (node (node (lf 1286173) (lf 1112477078286237708) (lf 1286173) (lf 1286173)) (node (lf 8120705081) (lf 6051198666989325418510) (lf 8120705081) (lf 8120705081)) (node (lf 131407277777063) (lf 999913479102775356) (lf 131407277777063) (lf 131407277777063)) (lf 3457321)) (node (node (lf 122608365592731) (lf 1112510064575086618) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592315) (lf 8781650056275731136526) (lf 4362592315) (lf 4362592315)) (lf 70926084202605) (lf 3219847)) (node (node (lf 1333096279248805926) (lf 120960238674012) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 132506252353743) (lf 1044925283838492698) (lf 132506252353743) (lf 132506252353743)) (lf 16980599003) (lf 8855446047466539712540))))) (node (node (node (node (node (lf 155655) (lf 7895981169550786134046) (lf 155655) (lf 155655)) (node (lf 12416524453) (lf 135804585902174) (lf 12416524453) (lf 12416524453)) (node (lf 1522266157846519826) (lf 1044931880908357658) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 16846119099)) (node (node (lf 10403094675) (lf 9150620984139798331438) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 8117261023746805940236) (lf 26941189365801) (lf 26941189365801)) (node (lf 105785658228184424664186958) (lf 8781713116566119088160) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304359002337)) (node (node (lf 15944730714125) (lf 1112492471449255948) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 1044916486940033038) (lf 12416622745) (lf 12416622745)) (node (lf 1108016365720846502) (lf 8191345264005464424508) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309873)) (node (node (lf 8191210140627843104918) (lf 1112519960179884058) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341871) (lf 8781713106670514438158) (lf 8523341871) (lf 8523341871)) (lf 141303419363565) (lf 3383707))) (node (node (node (lf 1237127) (lf 9297942731852075089960) (lf 1237127) (lf 1237127)) (node (lf 33538393350181) (lf 1062970470351863900) (lf 33538393350181) (lf 33538393350181)) (node (lf 135254830145746) (lf 1153035864151949338) (lf 135254830145746) (lf 135254830145746)) (lf 141304224653501)) (node (node (lf 10537345173) (lf 8855401027962940342330) (lf 10537345173) (lf 10537345173)) (node (lf 8855301943827497320616) (lf 936838891842076684) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1843297) (lf 990906278237405220) (lf 1843297) (lf 1843297)) (lf 9482770506746634698944)) (node (node (lf 88521223397525) (lf 1112477078420455438) (lf 88521223397525) (lf 88521223397525)) (node (lf 16845889723) (lf 936836692953006094) (lf 16845889723) (lf 16845889723)) (node (lf 1941739) (lf 1062970472298020956) (lf 1941739) (lf 1941739)) (lf 3408193)) (node (node (lf 15100813471) (lf 1112519960582537248) (lf 15100813471) (lf 15100813471)) (node (lf 70922862567457) (lf 1044925283435839508) (lf 70922862567457) (lf 70922862567457)) (lf 132506789224625) (lf 8265105198911463276568))) (node (node (node (lf 9887652997285959254020) (lf 9150395803058917769260) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906218149) (lf 1071986461673111660) (lf 15906218149) (lf 15906218149)) (node (lf 6376087579) (lf 8781388857392947822624) (lf 6376087579) (lf 6376087579)) (lf 141304358756543)) (node (node (lf 1677910037) (lf 9372062987713613070400) (lf 1677910037) (lf 1677910037)) (node (lf 101716973625493) (lf 8191201122429109239820) (lf 101716973625493) (lf 101716973625493)) (node (lf 141302345474257) (lf 8117414165925346115632) (lf 141302345474257) (lf 141302345474257)) (lf 3244303)) (node (node (lf 103914386137229) (lf 1071955127135223822) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221912093) (lf 936845489046159374) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980517101) (lf 1062977070173093980) (lf 16980517101) (lf 16980517101)) (lf 3277149)) (node (node (lf 1859747) (lf 990890336124108848) (lf 1859747) (lf 1859747)) (node (lf 9445602264933595480224) (lf 9445579723841686962196) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1859763) (lf 7084306414808068325404))) (node (node (node (lf 1712271) (lf 9150666019036560490540) (lf 1712271) (lf 1712271)) (node (lf 61026049777679) (lf 8781289767206029213708) (lf 61026049777679) (lf 61026049777679)) (node (lf 1567320846287716380) (lf 990906277968969760) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 70927023808577)) (node (node (lf 85232590957988797898440714) (lf 9372063005305799114848) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564823) (lf 1044957168736649228) (lf 1564823) (lf 1564823)) (node (lf 1941731) (lf 9445723854422925869104) (lf 1941731) (lf 1941731)) (lf 3178785)) (node (node (lf 88521357615255) (lf 1112519959777230868) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472885) (lf 127557308629006) (lf 139101174472885) (lf 139101174472885)) (lf 140203907735727) (lf 3285391)) (node (node (lf 11342766215) (lf 990895284127760444) (lf 11342766215) (lf 11342766215)) (node (lf 909391) (lf 6051252716781923729434) (lf 909391) (lf 909391)) (lf 141303956185273) (lf 7896017197248293535772)))) (node (node (node (node (lf 1204359) (lf 7896017198347805163550) (lf 1204359) (lf 1204359)) (node (lf 15637881001) (lf 129756332187756) (lf 15637881001) (lf 15637881001)) (node (lf 14698602707) (lf 936852086921330714) (lf 14698602707) (lf 14698602707)) (lf 70926889492573)) (node (node (lf 14161240211) (lf 9297996781644673400884) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 6051252709085342334988) (lf 62126769446953) (lf 62126769446953)) (node (lf 123710025195735) (lf 8117360116132747804708) (lf 123710025195735) (lf 123710025195735)) (lf 141304358904001)) (node (node (lf 51129237069837) (lf 990890333708189708) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 5903651735997144842254) (lf 16711688377) (lf 16711688377)) (node (lf 16712081641) (lf 1044957171957874748) (lf 16712081641) (lf 16712081641)) (lf 3473717)) (node (node (lf 1318945) (lf 846775146974248992) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 936833394820726804) (lf 17114341567) (lf 17114341567)) (lf 132507192074449) (lf 5829873772398985314328))) (node (node (node (lf 1253511) (lf 7084387486198430908456) (lf 1253511) (lf 1253511)) (node (lf 59927477755949) (lf 1071977665580089436) (lf 59927477755949) (lf 59927477755949)) (node (lf 794711) (lf 8781641055673546145818) (lf 794711) (lf 794711)) (lf 1153060609606910140)) (node (node (lf 2080579607) (lf 9150548936441364922432) (lf 2080579607) (lf 2080579607)) (node (lf 417811) (lf 8707601870102859120652) (lf 417811) (lf 417811)) (node (lf 8657838175) (lf 1071971071530221604) (lf 8657838175) (lf 8657838175)) (lf 3195139)) (node (node (lf 86322065875085) (lf 846775145766289422) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026805) (lf 8707583856803861233678) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925347) (lf 1062971571809648734) (lf 1925347) (lf 1925347)) (lf 3211591)) (node (node (lf 12953329821) (lf 135803646017572) (lf 12953329821) (lf 12953329821)) (node (lf 96718788228421268019740704) (lf 8117360107336654782484) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 9445818464107209818288) (lf 9150593950447406153752))) (node (node (node (lf 9961448981879698046982) (lf 7896071249239915102252) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130304007577765) (lf 1153057310265835630) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832853147) (lf 8191147090228696973344) (lf 14832853147) (lf 14832853147)) (lf 9445881521099734106334)) (node (node (lf 10268893333) (lf 9150593984532266614870) (lf 10268893333) (lf 10268893333)) (node (lf 828761849185206420) (lf 9445579719443640451084) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1013431976714698912) (lf 8781496952580097933360) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178773)) (node (node (lf 8117288054694580748428) (lf 1112473780288176148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570810925) (lf 8707655914397899292686) (lf 68723570810925) (lf 68723570810925)) (node (lf 1957999) (lf 1062977070307311710) (lf 1957999) (lf 1957999)) (lf 3211615)) (node (node (lf 88253503491431971867082756) (lf 127555362750512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1468229559387799558) (lf 1062963871201722388) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 8121131061) (lf 6641602571436743295004))) (node (node (node (lf 1450125) (lf 6862999539014284247086) (lf 1450125) (lf 1450125)) (node (lf 11879702671) (lf 6493920523659648335884) (lf 11879702671) (lf 11879702671)) (node (lf 14832853149) (lf 1071971071261786144) (lf 14832853149) (lf 14832853149)) (lf 70926889590897)) (node (node (lf 102815008776339) (lf 9372081028500401651824) (lf 102815008776339) (lf 102815008776339)) (node (lf 9076653869361316282518) (lf 1062977064804384780) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15906709669) (lf 9445732861622180626480) (lf 15906709669) (lf 15906709669)) (lf 3326241)) (node (node (lf 122606352326807) (lf 1112485875318915098) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905971885) (lf 8191345238716696985614) (lf 139100905971885) (lf 139100905971885)) (lf 9372026984762366017742) (lf 3539315)) (node (node (lf 11745419399) (lf 1062952878165819452) (lf 11745419399) (lf 11745419399)) (node (lf 7449731087) (lf 8117288053041151606810) (lf 7449731087) (lf 7449731087)) (lf 136905708339384) (lf 8265006121918684200988)))) (node (node (node (node (lf 1409392645) (lf 8265105202209998159902) (lf 1409392645) (lf 1409392645)) (node (lf 12550774947) (lf 135805659644014) (lf 12550774947) (lf 12550774947)) (node (lf 14832787605) (lf 8707709964190497603610) (lf 14832787605) (lf 14832787605)) (lf 68726792364093)) (node (node (lf 10182728842672787832836) (lf 9371810779537410097204) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11216124835161333661736) (lf 8117288045344570212364) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 122610245099679) (lf 8781442902787499622436) (lf 122610245099679) (lf 122610245099679)) (lf 141304224686305)) (node (node (lf 51129505521685) (lf 127555362455564) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 8117261024846317568014) (lf 1531963) (lf 1531963)) (node (lf 1117024664621465768) (lf 1062977068025610300) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3522871)) (node (node (lf 10625612834976808796184) (lf 135803645984800) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819226783) (lf 6936696429023057936404) (lf 12819226783) (lf 12819226783)) (lf 132507191877809) (lf 7084252369413516525592))) (node (node (node (lf 11275534470) (lf 9298023796645367906344) (lf 11275534470) (lf 11275534470)) (node (lf 59926403915789) (lf 1112518865231642718) (lf 59926403915789) (lf 59926403915789)) (node (lf 794649) (lf 1062977065743908890) (lf 794649) (lf 794649)) (lf 2089087)) (node (node (lf 14429659287) (lf 9298167925027583557696) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 8117360102938608271372) (lf 1466515) (lf 1466515)) (node (lf 6510321697) (lf 1044957170347261988) (lf 6510321697) (lf 6510321697)) (lf 3178765)) (node (node (lf 121506572230797) (lf 990890333842407438) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504365) (lf 936838891976294414) (lf 33539064504365) (lf 33539064504365)) (node (lf 68727060930605) (lf 130857454665838) (lf 68727060930605) (lf 68727060930605)) (lf 3260747)) (node (node (lf 15101075617) (lf 1071955128611618852) (lf 15101075617) (lf 15101075617)) (node (lf 141300197728441) (lf 8781442893991406600212) (lf 141300197728441) (lf 141300197728441)) (lf 2056439) (lf 6862900449926877265948))) (node (node (node (lf 81605370723245044522893318) (lf 8265105209906579554348) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304812884133) (lf 6051171644292049518604) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698569883) (lf 9445525687243228184608) (lf 14698569883) (lf 14698569883)) (lf 9408965512754617893054)) (node (node (lf 12416393365) (lf 9150621006130030886998) (lf 12416393365) (lf 12416393365)) (node (lf 1564857) (lf 1062963870664851468) (lf 1564857) (lf 1564857)) (node (lf 6913024035) (lf 127557308907568) (lf 6913024035) (lf 6913024035)) (lf 3293461)) (node (node (lf 18144022454295) (lf 846775146168942612) (lf 18144022454295) (lf 18144022454295)) (node (lf 95509714830349899919622172) (lf 8117414147233648443406) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 69826438324271) (lf 9445804952201567518828) (lf 69826438324271) (lf 69826438324271)) (lf 3539303)) (node (node (lf 11342749859) (lf 1071955129416925232) (lf 11342749859) (lf 11342749859)) (node (lf 876635) (lf 8707854076080038838292) (lf 876635) (lf 876635)) (lf 974951) (lf 8264916049926136627228))) (node (node (node (lf 1712289) (lf 7084387489496965791790) (lf 1712289) (lf 1712289)) (node (lf 16040452263) (lf 1044916486805815308) (lf 16040452263) (lf 16040452263)) (node (lf 16980353181) (lf 8707854082677108604960) (lf 16980353181) (lf 16980353181)) (lf 70926889525313)) (node (node (lf 981886983952629915) (lf 806229005090111500) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639541) (lf 9445804899425009385484) (lf 8120639541) (lf 8120639541)) (node (lf 1892455) (lf 9445795912016963928112) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 122606218076311) (lf 114359545028634) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401632412) (lf 9445723835731228196878) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9372026984762097385646) (lf 3449251)) (node (node (lf 1384489) (lf 1153057306910392380) (lf 1384489) (lf 1384489)) (node (lf 14966972559) (lf 8781370839695903424538) (lf 14966972559) (lf 14966972559)) (lf 8389615675) (lf 8265105201110486532124)))) (node (node (node (node (lf 1543626759) (lf 8855446048566051340318) (lf 1543626759) (lf 1543626759)) (node (lf 128655344124076) (lf 140754065948800) (lf 128655344124076) (lf 128655344124076)) (node (lf 1761367) (lf 999913476821073946) (lf 1761367) (lf 1761367)) (lf 141304224768221)) (node (node (lf 10182836931263069331460) (lf 9150666023434607001652) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 106114751766697) (lf 8781370831999322030092) (lf 106114751766697) (lf 106114751766697)) (node (lf 9371954918371161194654) (lf 8191201135623248773156) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141303419248833)) (node (node (lf 33537050976269) (lf 1071955127001006092) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107355) (lf 9445426598155821203470) (lf 12685107355) (lf 12685107355)) (node (lf 8255283307) (lf 9445795918614033694780) (lf 8255283307) (lf 8255283307)) (lf 3309885)) (node (node (lf 10625756967207516209176) (lf 135805256597536) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1581121) (lf 8707583860102396117012) (lf 1581121) (lf 1581121)) (lf 141303419347121) (lf 9150287705672744402968))) (node (node (node (lf 1155085) (lf 6862999537914772619308) (lf 1155085) (lf 1155085)) (node (lf 11879686285) (lf 135805525622892) (lf 11879686285) (lf 11879686285)) (node (lf 1794139) (lf 8117306070738196004896) (lf 1794139) (lf 1794139)) (lf 141304358985967)) (node (node (lf 14429708439) (lf 9150666030031676768320) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025198314593337380) (lf 8781442889593360089100) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 141302345490653) (lf 1071984265669754916) (lf 141302345490653) (lf 141302345490653)) (lf 3293453)) (node (node (lf 121506840682645) (lf 135805256450062) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860077) (lf 8707601871202370748430) (lf 68723570860077) (lf 68723570860077)) (node (lf 13429788193594314407980) (lf 1153052360450244718) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3227993)) (node (node (lf 11208532131) (lf 114361020866608) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695649) (lf 8191201126827155750932) (lf 141300197695649) (lf 141300197695649)) (lf 2056419) (lf 8486213928416270598172))) (node (node (node (lf 1171597) (lf 9150593961442522431532) (lf 1171597) (lf 1171597)) (node (lf 1433647) (lf 8117206980551277395980) (lf 1433647) (lf 1433647)) (node (lf 68725718605853) (lf 1044938478380875808) (lf 68725718605853) (lf 68725718605853)) (lf 70927023841377)) (node (node (lf 50029859676187) (lf 9150666047623862812768) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564851) (lf 1044956069225005068) (lf 1564851) (lf 1564851)) (node (lf 15504007331) (lf 8191345257408394657840) (lf 15504007331) (lf 15504007331)) (lf 3195163)) (node (node (lf 18144022421519) (lf 127555362521108) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187741) (lf 8781496933888400261134) (lf 106115557187741) (lf 106115557187741)) (lf 110621361578709332299202606) (lf 3309933)) (node (node (lf 3154452519) (lf 114361826246707) (lf 3154452519) (lf 3154452519)) (node (lf 1925339) (lf 1062977065341255700) (lf 1925339) (lf 1925339)) (lf 2023655) (lf 8264925057125391384604))) (node (node (node (lf 1812111379) (lf 9298023799943902789678) (lf 1812111379) (lf 1812111379)) (node (lf 131403384938639) (lf 6051225687487578062860) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332690001951) (lf 8781650066171335786528) (lf 53332690001951) (lf 53332690001951)) (lf 70926620958785)) (node (node (lf 18143888236565) (lf 806234502648332300) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825541145) (lf 6493920524759159963662) (lf 3825541145) (lf 3825541145)) (node (lf 131407143526567) (lf 127557309005884) (lf 131407143526567) (lf 131407143526567)) (lf 3522857)) (node (node (lf 122606218043535) (lf 127555362570266) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 9445732842930482954254) (lf 4362592303) (lf 4362592303)) (lf 62129856946225) (lf 3391869)) (node (node (lf 11342766245) (lf 135804451684444) (lf 11342766245) (lf 11342766245)) (node (lf 15101206735) (lf 8707601877799440515098) (lf 15101206735) (lf 15101206735)) (lf 16980598971) (lf 9298167905236374257692))))) (node (node (node (node (node (lf 286727) (lf 8264916051025648255006) (lf 286727) (lf 286727)) (node (lf 15637749925) (lf 15570960563) (lf 15637749925) (lf 15637749925)) (node (lf 1761491) (lf 8707655920994969059354) (lf 1761491) (lf 1761491)) (lf 9372081034554964132026)) (node (node (lf 14161191059) (lf 9298194936729743179822) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 8191048000041778364428) (lf 35737416622121) (lf 35737416622121)) (node (lf 105784551419033653416149022) (lf 9445804910420125663264) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002305)) (node (node (lf 33537051025429) (lf 114361222922252) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622837) (lf 8707529813608332689422) (lf 16711622837) (lf 16711622837)) (node (lf 16175145191) (lf 8707854098070271393852) (lf 16175145191) (lf 16175145191)) (lf 3326257)) (node (node (lf 8191210140627843104910) (lf 806234503990509600) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 9445795893325266255886) (lf 12953575611) (lf 12953575611)) (lf 132507192107217) (lf 3441023))) (node (node (node (lf 1368199) (lf 6862999535715749363752) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1112518865097424988) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951382) (lf 8191345245313766752282) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304224522429)) (node (node (lf 12147957909) (lf 8855446063959214129210) (lf 12147957909) (lf 12147957909)) (node (lf 434227) (lf 8117306059743079727116) (lf 434227) (lf 434227)) (node (lf 6510338141) (lf 999913477492162596) (lf 6510338141) (lf 6510338141)) (lf 9482770504547611443392)) (node (node (lf 88521223397517) (lf 806234502782550030) (lf 88521223397517) (lf 88521223397517)) (node (lf 16845856923) (lf 8117288046444081840142) (lf 16845856923) (lf 16845856923)) (node (lf 16040943843) (lf 1071977671552778332) (lf 16040943843) (lf 16040943843)) (lf 3440961)) (node (node (lf 123708011454623) (lf 1153019921635999776) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862469153) (lf 8707601874500905631764) (lf 70922862469153) (lf 70922862469153)) (lf 141303419117745) (lf 8855401009271242670104))) (node (node (node (lf 11611119757) (lf 9297969755648862617644) (lf 11611119757) (lf 11611119757)) (node (lf 12684992653) (lf 1112519965682810988) (lf 12684992653) (lf 12684992653)) (node (lf 14967087323) (lf 6936768493214165762080) (lf 14967087323) (lf 14967087323)) (lf 140204578824415)) (node (node (lf 2214797333) (lf 9372081002112122585152) (lf 2214797333) (lf 2214797333)) (node (lf 103915996881045) (lf 1044938477038698508) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709890896033) (lf 8191201142220318539824) (lf 123709890896033) (lf 123709890896033)) (lf 3260687)) (node (node (lf 121506572181645) (lf 1071934784626606094) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311917) (lf 8117360104038119899150) (lf 68723839311917) (lf 68723839311917)) (node (lf 16175177901) (lf 1071984269427851356) (lf 16175177901) (lf 16175177901)) (lf 3293533)) (node (node (lf 1351717) (lf 1112510066051481648) (lf 1351717) (lf 1351717)) (node (lf 9445602264933327044768) (lf 990906277163663380) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1728691) (lf 8264898035527627112476))) (node (node (node (lf 11879587983) (lf 9298239971626505338924) (lf 11879587983) (lf 11879587983)) (node (lf 11142328850567594819598) (lf 9445372553860781031436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1567320846489067548) (lf 999913477223727136) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 70927023743073)) (node (node (lf 85232590957989897410068490) (lf 9372081019704308629600) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2023615) (lf 8707863078881247084556) (lf 2023615) (lf 2023615)) (node (lf 15906660517) (lf 1044957171152568368) (lf 15906660517) (lf 15906660517)) (lf 3211553)) (node (node (lf 88521357615247) (lf 806232304564568090) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557073053) (lf 1062963870799069198) (lf 106115557073053) (lf 106115557073053)) (lf 132507191861423) (lf 3309935)) (node (node (lf 15503532199) (lf 999902483382517820) (lf 15503532199) (lf 15503532199)) (node (lf 647183) (lf 6493974574551758274586) (lf 647183) (lf 647183)) (lf 140754200477928) (lf 7084387479601361141788)))) (node (node (node (node (lf 1335431) (lf 7084387480700872769566) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 129756331696236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430134419) (lf 8117414153830718210074) (lf 14430134419) (lf 14430134419)) (lf 70926889492541)) (node (node (lf 7748434236364146507923) (lf 7896071253637961613364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681343016) (lf 6493974566855176880140) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 140202833862875) (lf 8191147092427720228900) (lf 140202833862875) (lf 140202833862875)) (lf 141304224751857)) (node (node (lf 51131384569883) (lf 1112510063635562508) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622825) (lf 6493947546356924235790) (lf 16711622825) (lf 16711622825)) (node (lf 16175145129) (lf 8707863105269526151228) (lf 16175145129) (lf 16175145129)) (lf 3522869)) (node (node (lf 35736342749213) (lf 114359947124768) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 1044919785877618708) (lf 12819325103) (lf 12819325103)) (lf 132507192074417) (lf 6198808653873847435288))) (node (node (node (lf 1384583) (lf 9297996775047603634216) (lf 1384583) (lf 1384583)) (node (lf 59926672416781) (lf 1112519964609069148) (lf 59926672416781) (lf 59926672416781)) (node (lf 991319) (lf 1044957169676173338) (lf 991319) (lf 991319)) (lf 1153060609606779068)) (node (node (lf 10268893331) (lf 9371909865326282195008) (lf 10268893331) (lf 10268893331)) (node (lf 1482931) (lf 9445471633052583362572) (lf 1482931) (lf 1482931)) (node (lf 6510338081) (lf 1153035864823037988) (lf 6510338081) (lf 6510338081)) (lf 3227907)) (node (node (lf 103914386186389) (lf 114361222938638) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026797) (lf 8781370833098833657870) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056427) (lf 1071978771064406110) (lf 2056427) (lf 2056427)) (lf 3227975)) (node (node (lf 15100813469) (lf 127555362652196) (lf 15100813469) (lf 15100813469)) (node (lf 141300197744817) (lf 8191147083631627206676) (lf 141300197744817) (lf 141300197744817)) (lf 9445818464106941382832) (lf 9150666008041444212760))) (node (node (node (lf 9961593097067773902854) (lf 8265006130714777223212) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130304812916909) (lf 5460875833932270125068) (lf 130304812916909) (lf 130304812916909)) (node (lf 14967070931) (lf 1044931881311010848) (lf 14967070931) (lf 14967070931)) (lf 9445881521099734106302)) (node (node (lf 10805780631) (lf 9298167937122211463254) (lf 10805780631) (lf 10805780631)) (node (lf 846776247694688404) (lf 990906276626792460) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1153045214564941984) (lf 9445579739234849751088) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195157)) (node (node (lf 8117414157133615939724) (lf 806232304161914900) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 8781442890692871716878) (lf 68723570810909) (lf 68723570810909)) (node (lf 69826572574827) (lf 1071984269562069086) (lf 69826572574827) (lf 69826572574827)) (lf 3277151)) (node (node (lf 10773096719422698307588) (lf 135805256728624) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 745551) (lf 1071971070456479764) (lf 745551) (lf 745551)) (lf 8389566517) (lf 6862963500321660567580))) (node (node (node (lf 1712269) (lf 7084360467899201519662) (lf 1712269) (lf 1712269)) (node (lf 16040468655) (lf 6936642381429482881036) (lf 16040468655) (lf 16040468655)) (node (lf 16980386013) (lf 1153035864554602528) (lf 16980386013) (lf 16980386013)) (lf 70926889590881)) (node (node (lf 120409073901723) (lf 9372081032898448162936) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 1071984264059142156) (lf 1515577) (lf 1515577)) (node (lf 1908901) (lf 1071984266475061296) (lf 1908901) (lf 1908901)) (lf 3522851)) (node (node (lf 122606352326799) (lf 846775146571595802) (lf 122606352326799) (lf 122606352326799)) (node (lf 7084401006900703232156) (lf 1044956069359222798) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 9372026984762366017710) (lf 3252619)) (node (node (lf 15503581351) (lf 1112518862949941308) (lf 15503581351) (lf 15503581351)) (node (lf 14966989007) (lf 8191075029336124031002) (lf 14966989007) (lf 14966989007)) (lf 1153058410315186360) (lf 8855301932278463594524)))) (node (node (node (node (lf 2483134469) (lf 8855401012569777553438) (lf 2483134469) (lf 2483134469)) (node (lf 12550791331) (lf 140751448047667) (lf 12550791331) (lf 12550791331)) (node (lf 1728661) (lf 8781496940485470027802) (lf 1728661) (lf 1728661)) (lf 114852675792889672658419772)) (node (node (lf 10182836931263069331474) (lf 8265105214304626065460) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 132503030849705) (lf 8191075021639542636556) (lf 132503030849705) (lf 132503030849705)) (node (lf 140202699612319) (lf 9445525689442251440164) (lf 140202699612319) (lf 140202699612319)) (lf 141304224555201)) (node (node (lf 33537319477261) (lf 135805256433676) (lf 33537319477261) (lf 33537319477261)) (node (lf 11585104751533025091634) (lf 1044919785474965518) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1925227) (lf 1071984267280367676) (lf 1925227) (lf 1925227)) (lf 3391803)) (node (node (lf 10625756950164884652056) (lf 990890335050367008) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325167) (lf 936836693355659284) (lf 17114325167) (lf 17114325167)) (lf 141303419347177) (lf 7895909108658213191704))) (node (node (node (lf 106507) (lf 9371810772940340330536) (lf 106507) (lf 106507)) (node (lf 59927477723149) (lf 1071978769118249054) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120967193) (lf 8781713113267584204826) (lf 8120967193) (lf 8120967193)) (lf 70927023726687)) (node (node (lf 10671546515) (lf 9371954901322555981888) (lf 10671546515) (lf 10671546515)) (node (lf 1482805) (lf 8191147079233580695564) (lf 1482805) (lf 1482805)) (node (lf 70925010313249) (lf 8707863092075386617892) (lf 70925010313249) (lf 70925010313249)) (lf 3195149)) (node (node (lf 121508719730843) (lf 990869991333789710) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504349) (lf 8117306060842591354894) (lf 33539064504349) (lf 33539064504349)) (node (lf 1639378441600868458) (lf 140753059315840) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3293515)) (node (node (lf 8265006124671624773784) (lf 1153019921904435236) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197728433) (lf 9445525680646158417940) (lf 141300197728433) (lf 141300197728433)) (lf 2023651) (lf 7084261378811794538524))) (node (node (node (lf 11745353871) (lf 8855401020266358947884) (lf 11745353871) (lf 11745353871)) (node (lf 130303739076749) (lf 6493893502061884063756) (lf 130303739076749) (lf 130303739076749)) (node (lf 16846119067) (lf 936852087323983904) (lf 16846119067) (lf 16846119067)) (lf 2105473)) (node (node (lf 12416458905) (lf 9150666042126304673878) (lf 12416458905) (lf 12416458905)) (node (lf 1515687) (lf 1071971069919608844) (lf 1515687) (lf 1515687)) (node (lf 1892579) (lf 1062963873080770608) (lf 1892579) (lf 1892579)) (lf 3326229)) (node (node (lf 18144022454287) (lf 1112492471986126868) (lf 18144022454287) (lf 18144022454287)) (node (lf 95509714816837451367415836) (lf 8191201123528620867598) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 69826438291503) (lf 3178861)) (node (node (lf 12148056227) (lf 1112519961656279088) (lf 12148056227) (lf 12148056227)) (node (lf 1486246157188972554) (lf 8781641052375011262484) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 974935) (lf 8855211860285916020764))) (node (node (node (lf 1712305) (lf 9150422825756193669166) (lf 1712305) (lf 1712305)) (node (lf 12819226767) (lf 8707529812508821061644) (lf 12819226767) (lf 12819226767)) (node (lf 1135030266232520860) (lf 8781641058972081029152) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926889394241)) (node (node (lf 981886983818403986) (lf 1112473779751305228) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543145) (lf 5682263785514463297550) (lf 4362543145) (lf 4362543145)) (node (lf 7449927719) (lf 9445804919216218685488) (lf 7449927719) (lf 7449927719)) (lf 3375401)) (node (node (lf 105014032031887) (lf 135803645935642) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298010295745849426076) (lf 1044957168870866958) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9372022478413690945710) (lf 3539321)) (node (node (lf 10920724719606218145828) (lf 120960238452787) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 16040714383) (lf 6493992588950267789338) (lf 16040714383) (lf 16040714383)) (lf 17114833147) (lf 8855401011470265925660)))) (node (node (node (node (lf 2617368583) (lf 6641611585233067819048) (lf 2617368583) (lf 2617368583)) (node (lf 128655344107682) (lf 999920075568562268) (lf 128655344107682) (lf 128655344107682)) (node (lf 778327) (lf 127557308727322) (lf 778327) (lf 778327)) (lf 139105067180221)) (node (node (lf 86321931657363) (lf 9150449853951027707962) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833321) (lf 9445453618654073847820) (lf 132503030833321) (lf 132503030833321)) (node (lf 9371954918371161129118) (lf 1044938478649311268) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9482770506747171700960)) (node (node (lf 51129237020685) (lf 1112519959240359948) (lf 51129237020685) (lf 51129237020685)) (node (lf 16845873339) (lf 6051252710184853962766) (lf 16845873339) (lf 16845873339)) (node (lf 16040960235) (lf 9445804925813288452156) (lf 16040960235) (lf 16040960235)) (lf 3326269)) (node (node (lf 10805829785) (lf 1062947929088426016) (lf 10805829785) (lf 10805829785)) (node (lf 35738222010401) (lf 8781370836397368541204) (lf 35738222010401) (lf 35738222010401)) (lf 132507057660081) (lf 6641602569237720039448))) (node (node (node (lf 1206980094170578948) (lf 7084360466799689891884) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 15906250925) (lf 130857454428270) (lf 15906250925) (lf 15906250925)) (node (lf 6376104027) (lf 8191093047033168429088) (lf 6376104027) (lf 6376104027)) (lf 141304358985951)) (node (node (lf 14429642887) (lf 9298239982621621616704) (lf 14429642887) (lf 14429642887)) (node (lf 93091568025198314593337364) (lf 9445525676248111906828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123710025212065) (lf 1153049058962571300) (lf 123710025212065) (lf 123710025212065)) (lf 3326221)) (node (node (lf 103914654638221) (lf 1062947927880466446) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977645) (lf 8781388847497343172622) (lf 35738221977645) (lf 35738221977645)) (node (lf 1639378441399517228) (lf 1044957174105358428) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3178845)) (node (node (lf 1351843) (lf 114361223217200) (lf 1351843) (lf 1351843)) (node (lf 141300197630113) (lf 1044938477575569428) (lf 141300197630113) (lf 141300197630113)) (lf 2056403) (lf 9297870667660967264284))) (node (node (node (lf 14026924173) (lf 9298167914032467279916) (lf 14026924173) (lf 14026924173)) (node (lf 26941189316623) (lf 8190993956846249820172) (lf 26941189316623) (lf 26941189316623)) (node (lf 1567320846489067610) (lf 8707709967489032486944) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 70927023841345)) (node (node (lf 85231410240267290920763402) (lf 9298240000213807661152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466535) (lf 8707854071681992327180) (lf 1466535) (lf 1466535)) (node (lf 15906709731) (lf 1044956071640924208) (lf 15906709731) (lf 15906709731)) (lf 3244315)) (node (node (lf 52229017165839) (lf 1062947928283119636) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399599773) (lf 9445579720543152078862) (lf 103916399599773) (lf 103916399599773)) (lf 140203907735787) (lf 3342701)) (node (node (lf 6912548903) (lf 114361827221564) (lf 6912548903) (lf 6912548903)) (node (lf 15705260238) (lf 1071984264596013076) (lf 15705260238) (lf 15705260238)) (lf 2023639) (lf 8855220867485170778140))) (node (node (node (lf 5570207763) (lf 8265105211006091182126) (lf 5570207763) (lf 5570207763)) (node (lf 131404458745999) (lf 6493947545257412608012) (lf 131404458745999) (lf 131404458745999)) (node (lf 69825498701855) (lf 1062977066146562080) (lf 69825498701855) (lf 69825498701855)) (lf 70926084087873)) (node (node (lf 18143888236557) (lf 1112479277309526028) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639529) (lf 6936642382528994508814) (lf 8120639529) (lf 8120639529)) (node (lf 1108016365787996386) (lf 1062963873886076988) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3440943)) (node (node (lf 122608365592719) (lf 1062947928685772826) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592287) (lf 1062977064938602510) (lf 4362592287) (lf 4362592287)) (lf 70926084202545) (lf 3416479)) (node (node (lf 11879653543) (lf 122059750096947) (lf 11879653543) (lf 11879653543)) (node (lf 16174948559) (lf 936845489851465754) (lf 16174948559) (lf 16174948559)) (lf 17114816747) (lf 9371954881531346681884))))))
set_option maxRecDepth 524288 in
private def p30968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d8c5b48b25088e190471a83a10932054c05e8e3d1602044c6e8835516260c5409a80f7011a3a1a73cc3d1045a384c29e875d0ea21af41f38ec51cf2296c7128b249d8b0f8c5688e2518cd39e611683d11c2614f43ae87510d7a3a143ac877b0e060a0c1f08e791c6a18740a9817f02f23b141d08e250526241c12e83291c213b165498beb0216396a742c3e518da389456b4e79845a0f947424e1387ca0f9c1f183e11cf201741f283e707c60f847098e7992622d8c5b484471cf1384e304822d07ca0f8c1f08e8515a2319c1d08e250d7a1d44382829304ba38a40a983e315a2319c5028a0107ca34bc1f083d3079e3aac2268c1d0832384c5e44e8587c2111c23b8e8515ae03ec1f08c6d0742389435e86b70ea21dec38286e70526097471481531d87065421a81989d8312d42304ebf82f2388a72bc6a51cae15ca742ce3502fa3a1275ec85104b609ec29581bf044238a42b981791aad3aee0b58e228d9f1dec3674eb985ca0f0275bc4130a4d3ad61cc86509d670f847564eb19bda010a757c6bb0dd60672756c59108053aae2098e869d531904753c4991b97177c6e54ea5818e0252751c58d08053a8605e84289d3f10d40ca4e9d8ede1b4274dc52d07bd3a662978e8e9d2f172474ac1c500253a4e31f8e9187be3a3e29685c89d1b16842014e8b8db61de43724e8984f6390a6f1c4471bc51bb639086ec9d0f149c1ef4e85888e12f432084991b93177c6e445278a52149c2e44e8387420662740c7510eba14ea73fc221001e016a73ec315044139ee06180349cf338d43208dcb093136ee2238e351b76127a73bc41709d21724228852907bd39d618a821e9ce7114c07a4e71838a0882706c4c31c1939be325849e9cdb14ac735c5911cd319042b94e678b22190471a86a5093e17ec3184e65888e38e2731c2431b4120be0df8218905720bc196882a9cc31d6429e4e5f86160f0272ec4a908c5396e1e983cf0eae1d743bc87510db61af407080030089396629e875b0eca1d142324dd187a60f3c6e84e5784ba0e741494e37837e38da72ac45301f1394e0bc8e2a9ca31d9438d4e4f8e421afa712c3d31c4938f63208447097a38f424c4e4d84860122725c58b0c7a15ca375c7650dd5392638182929c2314ac1108e110439391e3bd87409c8b162c721c52b0ae539062238e3f87c238e271ec415085138ee3ad8d7d08c538e629583de9c6f090c0ed4e35888e190425e849e9c6709ec718c52b1b4138be25f8141088e127c23b86470c5938b608d84629c5702146cf4e298046016a713c52b0441389608b80429c470214710c45301e5387e02388529c3b0f447054e1b8bbe176c2514e198bbe176c24c4e17837e004a280c2df0b8a140270ac31d01e9384e07f8df100fa373a370c7650dc138460df825a9c1f06fc1104e0d8c82127a705cdfd0081382630a82370246381e29e8d5d0085381629e8e0389421d1a700c3b1077a0bb26ffc2b50566004a6fecd5d0a7937ee0fa80349bf31aa42b286a29bef1d443824df59bea34a42538d309beb12b42598d209be7083406a80349be300dc00a8111007d37be00a80451bdb357429d44a18ea21d7224ec4a107b212722b1c3db07ba126a2afc5630abe0f7a6f5c0b9084d1c462ed83930e2119462ed86509bd3050c09d841a9bcf2a3c0868c4a9bcb0b6416a818a9bc712fc23b47398e720f5a6f0c3070155377e3618daf8ef61d622f5c5d90bd50afe6d782be9bbb0c442f54ddb823230026ecc2d905aa06023c2c7230f071e143c14dd7888a05840704dd585ca0f1a6e9c1ad0789374603e80e09b9f03846e6cd610d69372e05e8dc9880e10a26e3c2e9030137160f385029b8729e46e0c0ff172136fe0c382be9b7b16042bf8d388bd317642f4470f872e15c2358c6b10e1d0afe15382be8ed7176c2fb864c8e170abc1b2870a8df71dac37d47738e4e1dd43b94c9f9922327c1158aaa859f0abc1674dbb8bee18b2385c3010595061e38587708307060c17281869b73065c6dbc6b71b6b1dec37346d98eea1b626d9c5d91b620b5c2f44db189ae140a6d7c7250e171dfc38547118c061942359c6b30e220b4237cc7270eea1be26d6c5f70b9136ae27d82ec9b5303041764da78562176c30185c885930abc16442cd855e0b3218bc2a9062d36962fb864e9b4714946d0c1bf04351b4e3b286d29b3f11340794d9d8bbe02d420384269b3716f42794d898bb236226ccc37d075a35a61688d690e45361e2ec8d86879316fc20d43c587920b541e24d97916e238433d88e49b2b22f4474865f11d5364e0b58d91810a03ca6c7c3bb075e0bb22f7c30d0bdd363637f87750e250c3e2ec830f0bdd362e6c582e50ca5362e2ed84270b7e19326c4c30f0bd9361e18885ec9b0b0a446c1c6b70ef61c0a6c0c26f0ae135fe35d8d7d8eca1d126bdc4090b9135e629283de9aef147c1ef4d75838a17226b9c0d101551bd63a886f49ae3113c2e4431b863605a40784d6f84c601426b6c45307bd356e00b8d5b008300dc020405180720142395c7790e5535ae2be853a8e130b443848d698f0a1c426b3c02100a1359635a86c18ef21b026b1c0cf05d935863bc86da9abf1b743bd86c29abb1d743a886bc9ab7073c6acc6b90de71dbc379409f813e004a6abc3930c060ca246ac3f700b5175e2ea85d711a90ea6178832d0751) (ReplayFast.packedGroup 6 0x38f45c38b710c2228b271ec63305060f141d0822d1452286a214c6411c7a396c1c483c105b20b6c29584291ada0602214c49f093a113c2144e5b9c7a16443208e6b07ba14a424f838b07820c34318869e9c7b16443208e3d0bb21a9a722ce290e8a0bf41f38b2d164e08b44848e4509662cc2722ceb3010138f62c886411cce1a9431885bf08a23a8424c4e2980ba1c12484c3d1079e185448449438b7a14a428185768e0b0bf404083e707c2250c3a28e2314c62dc4596822b1cf20e8435e86bf0ea21c843828749052609747148e6d170d38a61e78611170b12dc2314a4585620ca2516c4b71169250e04082fd12861d145164a4185b20f02516c3a107ce0a0c1f08065148213045164a419d5a28b61e28633145238e43f98453029d28a6307861516e927ee2ef8428928702041f3874500ca0f4c1e88a531c122c9a3a2ce4105fb02041f283e71c52250c17e874500be2e123a2c3e707ca0bf41e883cf045a27ec02f874516e527ee02f8b2e85fb054c17e8a41190a2e145788a4502f2391217ec15307a60f441168e5b05fa05e471e8a6485fb08b41e883cf13f628b45148ae105fa30b272dc15307a22cbc54e8c7702f218545fa8e5b0a79250e714808100de250a72cc77b0c1239824a3c6eb0329250e25d844702a60f941f383d100ca251c4a18a65165e2e1417e822f1cf20e8458d86bd0d6e1d443bd875d0dce14f40ca860908ee04c40638b089c8b0bf461b4e2981020f941f383d1079e38a4722805f165e2e145b9822d0e8b185429e87450eb5394e1d082929c8b38a41f283e707a60f447118a65170a38f67048b728e8b1d943a284b508c538a6040806f07c2111c70d80810976127c24d83e507ce0f4c1e88e23128a29945c2822f00861af43a8875d0a7a183c5c484071d25388e03280809c2714bc2e44565821a047c6068e23177102062b2808107ce381e0308b528acb02041f283e707c60f84709893116c62da45b38e0702d605b4589856501f6041c0878b0116c238f425f844708ee105431684290c8e12622b2c3e7045a0f441e785651c89381e1f283e71c262da41f18b6301020f8470380fb1ca6296c7148b61021e04845898e231601394e07d810b023a048c5898b011c562d82703c3e71c262d9c11683e516d20f8c5b1808107c20f441e78e0714b638a4722c9fb16c138fe1d183549c77090c717c1bf043d38a671a8e2e9c0f08b41e983d11c0e38245b04e0787c20f4c1e88e351c0e2daa712c2a904f6387e295821c9c27018404047078e421c1a703c60f1c0d0e0e11683828e37101c2e440818e3602041f38d8d80ba2d4a484ce3b0a791c6e1f3808116a6315c1f18cfb15821c6c07d80ff022204646068bb91ca633e238dc081158233fc11783d307a23ac2154c25b04f614ac707408187c60f441e78081055234846968c670c2a046c1168e5885531c6c48482a89437387c3f947598c82391238dc2a901020f9c1e883cf045a1c6c02e8b610c2a046c72c471b845a02041f383d1079e319459286150a7a1d6c3b287450e3605e45f5810f08c91c6e0408c650eb21c6a4fbc27b0a5639fa3acc0fb021e04845f58e23172d1c6e0408c65079e1192154c08107c60f4c1e882a91a422b447048d2c855302041f383d307a20aa452d8b611c122d9a154c3e701021c6c1d083e507c20aa404083e70e36282c1f283d1079e08b43ac815302f227dc4fdc6151cb127de4fd89f7159e0bf460d475987ca02043ac8a1787c2283e13d8e289417045c08d8ace8eb30f4c1e88d271c122b5a38dc3d307a231ac6328e091525020604087590e361342484c3e700ba2d9a38dc44707ca0f9c1f0871b1c722da238dc08100ba1c6a3acc0810e3612f41f183e700ba2d8a38dc28300f2129448484bd07c23b1c1d0875915aa08ac08b871b1c491d661f284a5121212f476383a107ce0a0c1f083d1045a282c0a98179142e183c29e87590eba1dec3a886e70d7a389474181011505282e1e28e29141603ec08b810102262a0c7158a70941709ec69e85ad0c1e11ce3f78473117d24261f383e307c22b446968b6318ce08bc08b83a11d8a1c6e35e86b70ea21dec38286e70526066412e81531c5102061f283e707c60f84709808116c639945b4456587c60f9c5b1844707ca38fc5b44383844608947198caa810301741f383d10706020452d8b67164a2dac117860f1bfa38921c1c3e307a22b446988d2d045e183c6fe8ec481030f941f383e1088e3b1c1d080810553282c5078ad50456389435e87510e0a0a4c12e8e2902a605e417e8c2081030e841f283e707a208b42b2815302f2285c307853d0eae1d643ad875d0ef21dec3b287510db61c0c38d86bd1c4a0a541498909150604040ee83e507ce0f4c1e7835506b20aa4179838301c202046c64a1795b2286c50b82fd1849159611683a105060f941f083d11c52127c12e85650c1e14f4724c7590ef639222b2c3c51a7a28642b28ebc9d8f0f446358c6f152608b4307853d0eba1d4435e8e7901f6042c08e8beb1ca62e5a73cc3d30085384e1f283e307c2384c6968e651a710bf608083a107a60f3c1158e250d7a1ad435b87510ef21dec38286db0dce0a4c14a80e101c606540ee838301020bf46c6c2d11b1a099a709c3e507ce0f8c1f083d1045a384c29e87570eb61de43b286db0e3639e402e8931125e)) (q (ReplayFast.packedGroup 6 0x3ec02286b51986358439e8cfb088e1b040108d670d56013c12e82630372054c3a58d0092870c543c4c3f713ed1d2e1f9874b1c4e127c3018a448eff0a0c6c1477d99fe1dee1178d828ef30fcc6dd47758b6a250a3b7c0371bdd1db600a8dce8ec314a4725475187e638323a5c3f31cdd1cf601d8dd68bc7176c6c544f98baa13e22e8c5d10bc518ee2e9863a8c73174c31c40e78076039a06fc03b01bd039601d80e481c700ec07140e180760382029c03900a50af615382bc809b00e4026405580720152027c039009d0ea61bd83a8807f00dc01f4043806e010a022c03700891ca61fb8e888e430fcc71a41bb8e5206ea37ec7290df90b463ba82d08e3f1c8438f46e38e421b8a36bc7210dad1b2e39086ca8e271dec389400b8ef6002a378c77b0de11cee3bf877c8e2f1dfc38b47378ea21e2238ec7510e391abe3b786ae8e6b1dbc39e472f8ede1cba356c7790d591aae3bc86aa8e671de43b047318ef21d2a2d9c76d0b65101639d840487af1cd41eb47138e660f5a377c73707ad1ab639883d685a31c4c16841bb8dde06ea005c6ad00151abe357800a8d571aac0054d6787ce00e46b34dc58bb237726d9c5dd1b8936c62078dea9b4b176c6d24da38a1236ca32ac5dd1b6117be2ec85ee8c9b176c32646538bb61952327c5db0c9d17b62ec85ec8bcf17642f345bb8bb6194a047c2b5011d0b2e15782ca8a07177428144ff8bba13fa212c5df0849109e2ef84268857177c21545018b7614026c4c2451b451d962888d888baf17442eb474f8eca1d3a6e7c037020a373a748c03701f604f45dc80151b9f01f46e780449d0b004410a80f69cff08e46d040d385da034c16280aa942f112c50b4e7982ca0bb2738c23903b539b620c8bb88ecf1d443b34e6b89c21722733c26b1cb539862fe821e9cb7009401382ec9c8b14642ad4e4187e6111c25f849a9b0701cc6614d57837e0f4a214c12b1b3d0f4e295826f04350e0e30a846285fb0e0c67f83e105fa15e41f28d010b02340c1f18d8319f50e0e030842907a60f8c6908d571b6a01741c14e3d87820c0418580aa9c53102422c438387c6319c08d8383079e3b1435fc6bf0e421d242324e2382e60bb26abc3e31a4218546964a178892172236dcd571d110f4e2148db5142e054c02b805d07c6319c5028a0107060a0c1f08ad11d8a045c35a87790db60f4c60e8e1d889a3aaa1e9c3d3079e038c18a82a91c3d285e2148a171b6b0f8c1f28d2e97d31b6c3bc86e503312bfe701853e941f0834176471585a21ca438a442980c210a23f9c7d9035a214a368c6310d4910a621482fd0af20a0c1f08be907ca1b4457f83a1070636d470e811b078a18cc4298a0f008e1fca70ec6110c2a34ea6dacd250b0234a2507c3c5141e05e40a787d105522fb47444be987c20bf42bc8be91b07190474446dd8ef61b72607cc0f021e046c5f54c0f98ca040460d4be987ca10a4693805d17d12fbe2968e708e8336d43a045058a2a135c2824be987ca34e4116861507a23a14588c6bd0ebb1d443ae853e885301842144aff9b7a34f2214c05d08511b46635858118dd10a672083d307ca2b5c636822b1a6a045c02186b90ede1b4408b841909de2f3c65680150576031c04e42fd810201bc1f382fd1c462d6c1f18b5701022964117842901f62fa45aa8119021a047c5918b111d762bfa5f4c447097611dc3048e1d002a106457f4429810201d41f382fd1c462d6c1e88a59045e0f4c02186bd0ea21d7429e83e316ae0f945ae808105060f845f48b550c1a2d7c260842897d3388c17e83e707c62d5c1f28e4116b92a065f48a911502040c5614be997d203fc08c8c0e97d331640868be88d6f1dec35b4bed8562355a17ec08100ea0bf2484c6010ca11d1630a853c8e0b360c149447384ee0bb217ec3e707c60bf42398e2316da2de4594822d023612d4484447385fa02041f383e308e61c14594811700de297a382c3e307ce0f9404082fd08e61c141f0805f0e8a045c0808bed150d1d161f0808108e60f8c1f383e505fa1c1402f8a9702162fb45f7470596f631f408b874488e70bf404083e507ce0f8c1418705098a0f14714806516f22ca45be83a10c1e2ddc2c684729c5313141e88b7b1aa2354c116860f0a7a1d743a886bd1cf21d12382c08105fa0f941f383e30e0a388c5bc806f1c5129061c58a41031138a611683e107a2297c73c86bd0ea21d7429e860f1d5a2df2194c2b107220ca25f6c44d1c711d1602f8ae88e0b01945bd42fd81020f941f383e105fa1c1425d87448e0b1c143a2c74517da01bc714811702362972714cb270246294a5f6c0fb17da017c514ca29022e040408d8a8497db114c0bc80f3001a28b613d88d4945328a4091810f14f528a654a810b17d91d163a2805f165e046c5b947458e8a31dc0918a9c8e8b045c08d8ae08e0b03ec22384770e0a36ec754862d0c8e3a9a382c44701f61d1408b810102261c144a2894916362c24042841501ee17f47484705888e017c545870514f11d162238b2f0e8a017c54e474581f6042c08e8bf5173e1c160bc8d9085fb02041f3828305fa1d147148705094a13041e28633145a0e845148b8716e2184445f858d16fd28a625283e7045a28a448488bf0b1a2dba516cb2d164e08b448447059c521d14040870505fa0f9c14183e11c8a0e8421483c50c66) (ReplayFast.packedGroup 6 0x15023bdc3f31ad91de617c83ab015a35a2392ca4517dd16ce12e80508acb129c23044f98af214ea26ac60d0b0214f20b7c07d088600e40b7825d00a21b0c36e800b09aa06e473a416f843608740dc83150d5e1b7c0724167812a10d423041638eae14ea040c6d70ebd01fe03f83e716a6019c17e8cc280ff33fc0408cf90e4a058c0b38405177201fc4ef89e313b9059e03f8153010233e435a84f916a605bc0b38cfb181a10fc6ab407f99fe020467c877b13be278c2d98cff010233e403f89df13c61aec6be877907aa14cc70380fb021a047c2b28c0d177233ec6c8808508aa115c078832301a2117c2e484a5095207140db8d0300260ef472d4e078a6603a26eec4ef04b51de601b8cff010233e439286b50d7a12843bd86ad0ef2340c306853e9b07115422b8e6a8e4b01fc67f8d831a011c5e1d587170e49355e0408cf9021a33fc01e80371ac21b6c0718519062a340413d80671c2101fe03f8e0693c315dc24e845d89ea107620e83cc80ff0f9c0408cf919fe277c4f1845d02c601fc27c8405177227760208043002e03ec0868c99181a05a40b2808501a6009c0de80128e2b0714305c4170b9101fe67f845d02c6020467c89df13c601fc2d9c40517720104021801701f6043464c8c0d010a3644078860508aa039a202c11f002a01120b1c22f1aae330a03fccff0d7a12840398cc3045e150467f86bd00e6330c117808119f201fc08f8bb901f604346068d9107ba0214078860508aa0c8c35a86c11bee00f40c689df13ba27844f1860d02c6097406880ab0b92071410d801304b60b1472d407f99fe01cc661822f0d7635f435e84a1010233e403f84a5080a146e29e842387aa118a202c07f094a33fc35d8d7d08ba020467c860d1a061de4230407f80e6330c67f822f0d7a12842a0807f00e6330c67f822f0d6a358436086bd1bee11740408cf9007a06344ef89dd13c2278c304860d1a06058c3bc825d0a5638442028125010a3644193832308aa03440db83bd1cb63a5a202c315181a2fb4071816119f636ec2028e5680ff01cc6618cff045e1aec6be86bd0942020467c807f0a7a03a61ea846480ff2ee40398cc319fe08bc35a8d610d821af46fb8e4f08ba020467c803d031a27744f0860d0c16184c68187791bba145c28d816304ba384418a84d5181a03a41938323039e33ec03f825b0fae10162c58cfc80ff277c4f1807f05df023407341cf88a61d420b1c05300a20a44149801f003a0dfc17b8d69075503a667f808119f2005422e877900e6330c11786b50d821af437a8e4f007a384419180eb01d21d4467d807f1932096c10d81b9001e073c0fa81a9006901fe4ef89dd13c2278c0df80130036396c6b3807f009e0bbc12f82610b66058c38a407f884601fc2024ddd99fe01cc661822f1bd9373e28484d709e51df632086a48ef310f421f875119f511760408cf919fe00dc68085191b9e054c3bc8073198608bc131804300a61b0c6d7871308ba14f23bcc519006e1ad43bc816b0ef9373e67f8d010a32020467c803713ba27840398cc3045e098c6e780410086000407d80510aca1b0c67d8dd7887e1c4a6e7c263045e146435e86b51b9e12846fb87670d8214f414882930412156402880530c1a182c0ef837f05ee18ec00e878785a21e1a3beccfb087e1ab23bccc0d0db7110c35644d5888606ee03e80e481b710fc230408181b6020466183e705fa2d4a040c08101b61df4040815301b60f3c67f83ed07d6340467d8d5709a902060dd80db19fe020466185810afa340c68087210db5020606d808100ce2d4c1f683eb1a0233ec25f87791bc51df65a9816f0db70f8c67d44d582d630343b68e6c8377381c3be80db07a2020467f83eb19f6377435e84a10a7a18246f140db99fe375c06d81bb0af233fc01e89df0d6a1b046c18d0109aa2d4c1fb816700e61b6c71244d582a61352706c4450ed937be13482ec81b733fc06d8dd780e6330c1178ddc9aaf088c11a8d571931360e2be8d8289c7107c24340db9c0e06ec67f8d830afa34042c08d030e4233ec67e828301021ad4360803d13be278c06d8c0d1b3e113407a8011011a14ac19384e304b6086c3b1c25d1acd138e27185c881b70a0c6b086c101b60584029825d1c211d5603e80948377381c3be8ddd037613e60a986b50d821356010804e83771df40dd86c30d6e37720ddc77d1bba1d8c67d8d8319fe1ad435c8dcf1ac21cac6b38dd71a0233ec1418081007a00dc4ee825d04be14ac70880db181a367c008807b0436096c0e38021083e1abc1e684d509f206ec3aa40e789d2172206dc31501b61114027800501cd37ae27d81f29bbb01046ebc0151cd91d8e67f80810efa360c3b18d010ed30fcc7324763888e12fc28c82631bae127c31a82090ec61da435b86cb008200040284dd79b76378c72c86c29b9f1ad436086bd0ece00dc28c82630412014c24086ac9b770fcc6808d8b84c6359a3bfc1610e7a1d2e002804e84131464131855a81b7054c06d816117da33ec25f844707e6127a040ccff02563034040874b079e08242c0822f0afa340c7488d0102a61c8467d83eb1c0d0826661806707ce2d4a0ffc1ff04120bb2040c77f198602043a5c74b1c0d27de28c86ac8e971dfc07d813d177200543be80450d6a35840958c0d00fa1cf467d84bf006e2ee400a8c0d00fa))) (q (q (ReplayFast.packedGroup 6 0x11da054c6c102ed01fe00680348017002c5dc817301f601fc62b89df13c6106467c841719fa040c2708c0d1da6172204cc4530311002e29c8b531df6326400c80a902e603ec03f8c57022a33e4024824b19fe03f4606844d1d0a01b4661822319f61b246fb86c30d9e008401c89df13c6104c67e80c709c2172429783271d92088407a8f4500f602241ca800b013206240e48ef7052215f46804cfb815205cc03f8c5700da330c07e8c0d00423bfc79e8cfa9e8b02a40b980fb00fe315c08a8cf900da330c07e8c0d089a0124742825d04c6389c6804f438d961ce2766c52b1d9905ce054805d02e53c5e228823c8ddf1284377417780420f9c027417396a605dc0b98cfb083233e421f807f18ae12bc0af83eb0042107c24387530d963bfa0b9c17716a63c5c60689df13c6105c78781729e2f01fc62b815702ee00841f3804f0d86391c78b4f41801a03da79fc26300a53cf60108d6f1dee34026b7c3ed1add3cee30684b708cd3ce617a85d09e6f097410e4f3588ee17e42e44f3380fa00aa797c6030726193a6ddc39101ed05de054805d16a60f9c0108bb902ee33e403f8c571b7630347998f2919f63bdc0b9cb531a0205cc66182631ace1b0c6d78f2f19f93cce03f80c718ad3cc619386069e5f13ac2778cff19323cb61148d6a9e57101c20d4f2982be12ac7844f2388ae1154789c4e50b913bf66be83d69d671b0c6d78d6a9cdb036c77f8e598d961d226ddc07d1ad1363650b85c9047b14bc1ef417782ee277c4f1823d1e52303211ec0a9177208f46c64ac18dba3aca29cc05d015108f603e807f18ae031c01083e702ae013c36186cf158105de1ec80a9177201fc62b8177181a04d40248223047a330c02e8b53018e00847858cfb07e636ec68086c30d92098c6d78df7049633fc28c857d05260e9c68184bd08ee182429c423d815205dc6068135047a01220bbcbb900fe315c03e80c702e6330c0bb86cd1583025477d8019193105de03f8c570d8235840158cfb07ea36ec5a9417380da02a6560807f18ae02a408c81111cda33e2054cac11e26005c77e8e59198600fc35d86eb0d6a05dc0548b53004600dc79180850026106467c8cfd09d605cc67f82fd00b609ec10b8d0101f2146421e86ac9e472b04789801700fe315c01f86bb1afa05dc6068f17883233e42218ec09dfb02a45a983f519f605dc5608f13002e01fc62b841919f200fc35d8d7d01b539ee05e842a9ad714646b54e598152018c5a9417795823c4c00b8e591df905ce0548b530046277c4f1817302ee3c5c5078e7a9cb3396479189df13c63ca622683df1e4f13642098e129cb339645dc4a0f8402283a72ccf271cb233fa793c0a916a60fdc6808ac11e2608d428c876f0afa018c6614f239772303403e8ac11e26005c03f8c57018e025474e86b91e453c967278df09e472b0403f8df118ad3c862238d789e3f0fa43564f1d860a0b2a36bc6d70e9109f613e827f05d911ce139847282fb05f40bf82ec881f103c4fd40db8956036a77ecac119f201fc62b8119007e1aec6be86eb0d723a7425a8bb9018e11840cb843d0886054c77e8c0c9e3704c478cc08501ed3c5e03f8c5702a605e40cb84ab19f5075e0eb80128057056c22280e0805300a401582ec9c4705dc71140a99cb202a278acedd07bd3a2e221815701c23a2c0cb40a999fe2b0405480171e27326477dc4ef19f935a622181571ad20382054cac100fe315c77d8cf9023212d401083e71e0600fc60686b50d721b0474e804f1dfe054c67d84531dfa02146c880f919fa2b0477d8cf900fe315c08c803f0d7635f402589df13c60c8c05280a908ce18346818f13004a009c72d820d0bca0c4c6c780789e2700d410580789e2307041764efd958201fc62b8cf90232054477e8bb88def01ec04a46b38d661bdc0fd4f0f8a4e1dea77ecefd01e53c360a9804e9e17057c2578f099dfe3c1e0cb8f058dd61b1a77fc3eb1dfd37460ab8dd1009d3bfe0af804e9df72b0477d8efe9e0700841f3815701fe3c060278d65007d3bfe01083e700fe315c20c8bb9002a04446f886b50d721b0474e804f02a6055c6068d9f1dfb01ec7524efb81f62b0401083e700fe315c4ef89e308322ee40a580151be2113435a86b90d823a74027815319fa031c2708413012a172403d832701f13be628f877a9def14ac3bd4ef58436087c0f1838f05013bce12580489de3095c0244eef8da61aea776c22700813bae0b0876c9dd309a410d4ee787d6058402941d3810a02ac0e98012865317f41944ee58816106a771c4c908ed3b8618182c89dbf07040094edd8a4614842e44edb859202aa76cc07d020a1cf276bc2cb03b53b56311854a9da702147644ed19c9e1ce2767ca170b92148c1ef4ecd84f60882765c7130e993b2622b832701ed3aee1f58eba9d8f0c1c2f54ec58a4a08fc10d4ebd88aa17226abc1051aad3aee0b0804e9d671d342434eb187be3aa6272840908a21722753c0451d4335946b34e978d6e0112749c6c30d6e010a748c6b50089194e1c986030ca53a2637083d69ac7035c6b14565887e159273ace4f007d39be1c78a4481d703ac22a84571aea087a03fc07f1cb313ac67e4e578c821262725c07d0212038271ac605065138961768e07816e02ec009407f80fe01ac5604d698dc21b1c0274d5780fa03824eec60d0b02) (ReplayFast.packedGroup 6 0x3e9607c801104313e8e6c280429f43110c3b64f9f8d863e7635b8f50809b055c0cc86e70dca1b743608053009a0f3c00280e09f37046c7414f99858e076a6d0c2411b413afe0978ebe9f2f04ec1dc8378837b07f40de81da9f2b04340704f939afe010a273c4e70b913e4630a85191bf90da61b486329f1f0c7410e4f8d89ce285a7c5c2451c5d3e2628f8efb12120f7a7c3c443020603827c2c11b095610fc1c14f83837e0c7410f4f81845e01027bec4d91ef33c5c2e4494d874e25327b0c3d1046a14ea7a6cbcf07ce01945844427817a109a73ac4631cea1d2279cc4c10b36100a76ccf61008937e62928eb09b4f04647b74c93802202243d6818895430aec11287cc92bb04740888c5e92af3c140cc494d89720672425c2bb0f25212611880448927124c41ec3990b751f3e0a4804881430284009433b868a0d2c19d888a8dc31f3c19887cd065a1f42198c7cf06620cdc41f40e580fa005437080e48f9f1f3c41e834110911a6615882af1b4d15ae76c86988a131efc55d446b82860dd21dfc3bf10a6211c196884a877f0efc4248339107d0efe1998343107902ce05382cc815f02cc057801284231134224821101a2033c04780d71e721424235856b0d461a7c1dc8585077d15ae2ed864312ba396c00943bf8a120efc10880d100d63ce4225844d088e10f41ee8aa10ad6097413d8c931bf216dc2b0839d0af2162c27981bf043e088c4ab894c9e73084415a82b3005a004a773c2470015377613a827905d9369e0a183b90c4e0dca284c2110622176422485ed0b1614240a183b90c4e1a942708a171b4e0abc1b94509842201ac18885ed0b1617644ae844d07ba0f6428485710ada09bc5f6821f09d6377276cc22f0f7d324e13a82791ac51dfe6b086c107d61dfa550cbed1e9a1a8a1dfc3bf0b261aa24d9cca71db22fe24bec5851e890846236821089bf137c50b49718172004a4aec2b3038a285a2b5c9050ad5084603082108dc31b8435d8044920b0f741ec85dd0bb615da466c237046a32223dfc7bf199608c464947bf8456089c65046998d1a2b241d8c225155908461d8844d088e1a641088391042a381c0c542118d320ec422684470f7e062c17580bb016e15ac10880128d330ec4226844707ba1a6471a821f043a0acc0e2827903160bac50b4699889a111c1dc862706f20dd4157839103160bac05d80b70d311eb61ca83911c4d07ee1be828703ba07ea3d4c7ad119a1e9421987a8919b10e421a88cc8f5b10b421784310f591efe17383950ad51ed614381dd1b311ece010804c8d1b08bc114822d15450ec60db844d08960ee47a683b10b0a15842b5825d0d191e062e68f388d631ac43c0468d8b0a1584224844b089a111c275841912ba3c4a2b0c3dd07b20ef62ee85db0ad90ec623581b707720efc1de83dd07b215841d885790b161a342bb825d083206dc226844b1e9a0e743da897d0596111c1ee806b120a1ecc3df8223043e06fc0e28a171366089c4e947bf92e21efc77386c30d921b746fb8ed905262eca3dfcb4d0f7e2c1a4b8cce917b21efe3df82928f672b9c5318ac90f6629da482c4490896111c21e83dd120a255c50b81c512e2087a4abcaa105261c0c38086b70d823df429c8f7912ad3df64798ee712253de608580429543272c4a9892b1dd6240a482c3dd0446087c0df81c5142e2414116823704662a82482c9bb045e24124bec449089611341ee894d142e071410f806b12e3039c12d494d92da25344b88981045a01ac14988f70f7f1c0c35b85388f6b1134223895c876306dc2b0868b08d6113422583b91e9a0ec41de83dd07b21a7c2b885db0f6a3de43df821e92bb27ac4be893b14623df44ae47bf836e1a2c34f85db0f7e112c22481d901ce3ab428a8a068f7f06dc1dc83bf00d6096a3dac68b0d3e176c2248447084e0b8405f80b90d333a5450b468b87ba0f6434586990ad915860db83bd08d6113422583b91e9a17742b585610a1217b23d9c161020e1efc3d983390f693df603e81071ef93dfe14981c91acd3df67738f7b9abe1cf22b5ce2717de0acc50b45618ad6158434f4f798022003c06081e89eef10d4218843911993dd672d80349ee7107c55b4f718d6a0102756c3f11d593dbe7b080429edb14cc3564f6b845e15f429e4f6982a6126a7b3c07d1ec610d404a4f658e9603827b1c11f1ea23d866bf84609ebf0a4c38187010d6e1b04020800100993d7607f822f00853d6e39f84629bfb37f40224e4b8886392a7acc525043d3d5e38f87489eab035416180aa9ea703dc008821e9ea3005408f803e83f70bdc0fd46f9810a0eb618e80f683d3004c6ff81e905d907ee0fd86f907593d3e2fc85fb07bd067e0cf8057031118e61c2863893c7005c4f14e7f8a5639fa7a6c38714893d2e2f986389e93197c1d5c38107553d1e1bf83aa9e8b147c2a54f3d8bee194272ec43f1cb93bf601c8161088a3d0c0274efb888e395e1f983de9b77005c11a80409b27145c304854a8e1b1ab43ab853c8ac70f6c2b184990732193a37dc6fb0e1934066dd8d9099ff01ec6cf4cfd828e012267dc119007d33e622680f699870fcc72b43d787ae32666be845e98af04946c94c0d8aca10fc77e45218a46148420985c89773055c0274b539b5e14ea4f1c53b1aba01024efc4430e2514e600a804083931b043804173897a)) (q (ReplayFast.packedGroup 6 0x42ee08e8044a17303ec3b750b78bb2176c35350b58a66117a859c16b02520c7473950b197de1722857d00f01f13bf60918efca15b131475650ab82322e163068b84a153113409b8476a06b0b1c81a50a7898a3a32709c22117de384a82dc4af20b5429607f81969e6712ac79950a3825640c2850c3b9025206da84fc11f0c1a37f284ecbcb1a56383460f509b9ad61d7c7278f80a13315f469a50978af2150284ac3a70339424e25883a7033540062c090008a9f153c2424f6d9eda118a6c2cd851f014246297821aa11f0c04176508d85620acc713508b8e7e1192844cf83063a04a41ee80f4a10f380c2a0508593f6128a841c5df0bb61272840c22d0c2a150283fc615021e118a83ec37904260dca83dc40b002541e61c483c2a0ef0e8c63750758c2a413a839c51907ca1ab2838c51907ca1c4a4a1c153128540f6063903ca0df0e342dd506d81063f0a0b9c44702e541ae18a8354a0d3146429e451b845a185408d851aa0cf191c3034f19825a3c627dac3f70bb6177413d8fb49d9700ec2228ecb207141962508540a0c70d0c0c350618112004a82fc0031f0d08160118a2c83fb08140fe82eca0bb04bc07b505b883e40e2729c22d1ca5415e0df9056a0b3033404180c081db02dc076505784823e6282ac15b20a1414e1208e32858b0814162505182023a0a3a2c22d0e8941262219048a09f06743a08466a09b1d1c25089dc8e1b14642be870c8e3f1c7c3af504b8012026a824c10308c1411e089800aa08b02c40448d9e84ff09fc0bf88d49bd707046f55043874e12c40cc5041840213ec28a503b837e40ea81fc08901f140f6089819ca0770c741208218858b0b140ed503982b611142434e89807611147448f1e9c0b3e1430a8e04a06f091c0998048a06b021409780aaa06704d4818c44d01e940262299008a05f0c741ba502d9e6a0f7a815c3270c3a181a814c13701e90e461c583c081db0e440768184a04f046c2558f850e823a0a812c11703313c6e2268f1aa04712dc1d28198a043045c08e8b96a03f008c6ff501d822e048c6324c5982a240240a74b99888604342314b959732048c08f8b949733316408e8b98a03731840918c76a03331cc08f8b9aa02f046406d5015888610fc60e40e382b6038a809c2b5056203da808c5170d593f660228fd906a5403e22b8ebc9cdf087c737821aa01b0044078500b87ea016a804c08501f13cf63128f3ca00f363c1524fe58c52050c6f14f918162036277ec2371f211ed617b87b49d170fac77e4dd181fa37426b4c1031ad103ae1ee80ea9b9b040c74546db80761b6a649c10d1b990cee649818286630cec1984eeb888a3baa072c10501c9278e11a89e2841315f41044e09806e38220c3c2f5030d3e9e0818fa6919b08bc4664211899208420cfc395033d34661248d188be70e042f94f3987de3ce27c1c2411f05073e0b581ce86cb0d947f24f8b8a4a3e2a059c305016502d605a8dc89b63177c6d85005889a04ac23b500382d23f12800c3a7052515662be85589fff14942a54ffd887e121a7fdc15301f13fe611183d29fef09bc7c7470f8e1e15b27fac3ef1e2d3fce74e809a9fe3145c29d4fef9d3a1ba2715c1311c553fb623283d50a7d3fae2258f12863704a418d4d1d82d634727f3c23b063209ac10c4d1d88a604a40794d198a4a0c6410e4d038e92393c7a84ccf846a01124f9c9f31a31328e5a9819718c7001437386cf01292b36257841f07c6121a4f9cd0318c63f9c6678d031f562b3427584ef1a3a27cc6514c6380ea318a7f4c4f5083a126a7f3c0771a053eae037800a9cfb097473e4f33887e118a751c3f11d453c7e07e8f329e1303f43aa4eed9c8e36bc2308ec187aa14ea6c0c52b0b1e360271ac43f07c61ab262bc45318ad347e2238d1387de35e2685c525043503be0778e349833057c1f584ab087e3eaa5e2c4bb08052d7e203842493eb10fc78f49f3802e3f9c4fa89f31dda1af435c86bb09423a746be8d6b1a3e0fc47f48ec11a1610642098bc500ca04440638b5f012a3c2403e8d131e1e3062760c1191d813fa66b58d1f087a38e27f3c22f044e34742788ca29e3b089c0224f0982be0fac0888df10d6a1b043bf80531832098c2268e391a3d2d4e0af8f088aeb2d4c361456f8aea0f6c2b741879fce061c3c04e7f810a03c2540c26f1cfd28a65148a808ba3029c78e451385fe17420fbc1dd03ed0c3e289830e9fcf173415e4fe586020b227f1c6931fc30c342f54fdf82863f7231dc5cf0c310e5e1cb85ba8be7197c2f9863a9f2b040c026455b87da156a6accd5903a137362218f951b9a010a7eec62708ed0f3e1e780e09fb70c1c2f64fd99ca21aea1e7c3cf009d16762ce86250a953f5e314854a9f573eac2434fd58d961d4a1b3c36707893f4e0298fd183920a4a271c43f09c53f3e08c804285830b0410281da85230a4417b82929f9b05241294fcb826a01227e4c0171dd93f1e1118e32875b11341d64fbf888e0fbc7df4fc5889a04dc70a4fc385da11cc18c82188df304bc37c4fc1894a3dba7dfc4bb093d3ef60e482909f7705247dcc2470091094e12980489f6f18742e44fb58a5615da7d9c0c7032d156e2ad80509f630c8c10c4faf8186067200ec01d02ba013a2adc6c90ece156a7d6c4d709fd3eae3a986cb009d3ea610c801101ed3e9e221815701c5) (ReplayFast.packedGroup 6 0x19d447748ed8cf619944764cb18cc2196445f48ed8ce223b2654c6590cc622d2620cfbd00a12fee2578fb29557045479449af935e2aaa5d2c1611c96357c0bb4b3b9ea2047c89a49af974a32c44d78cb522fe2cec6548e7317f52e968c28ca900ea45fc59d8c4108322e940888419174a26bc65a8ca382be12bc0638ca29ce7405c08c8e6d0e9200047278cfa9a3f115c82e4cbf8c463b8a64fc3a50339324611b811d0edd26be4d78c9f192126be4d78aaba33e2aaa65ece9b09e532ee1f985770ae219042d849af995201d46208065167626bc65d822f2302008465e80510d861adc8c39199196132f603a8c4100ca2cec1f789af1976098c65e8e391d5a111c65890ab197d26be65489af17f701d462049b18b0e100a4d7c9b117f6347c6588ca9135e1ad46b086c123021d2c0328b3a9a3f347c6544c5998b239ca4d8c52508a6465a4d7d1a11962467c5559199135e2fec22989b1193f01dc65449b195563d445d286f9193d26be8d08cb12312468c6208003000246044d889af1ad22cec8d2c3f51bf1468e03a8ca8a34346248cf8aab230b00548c2519f80de32a28a3c413228d46760a49152a31332a48c4806f1555466e3608d6ea31300fc68f8cb119f646228ccc0431f9e46228cbc3df07de32a28cac4f32327170c20d51918a4a463e29684f28e8b14642be8744a31b05ac2145189a31231028c5c179093d3ac628f83f31d6143761f990dca313043408f8bfb18ae2e923bec4c30ef93ade75b8efaa30f08bc6ab918588322e928c1c2590c4a25f2855c22f1f9e1af435d84a11afa13541ea90aaa30345fc1f38b3a9d5b1304756517f80ca32a282ac4af20a9402e09982528a07008c80544dd83d61374281517d82ae05da831c0430d7a1aec2508d7d0847108c29f5019861a1a6c2f547e78ce2418a3f0c1911e8d1b8615e86fb03f10cc637083310fce1f8419787e28fcf0cfc19a87e68cff406433f88b30cd2239233fc6670cfe231280cc67b0cf2198445b4dcb8c1a382a390c4471986372c3904bd397a6406454c4bd3a2fa2b740888bd2a2fb045408c8a74a2f7124424783dea2f3188c4be5177821a00fa8bac10b0456011284ac4b7212945ce15982b104720862070c6dd01c143ce15782b501a243ca734c3f31cd145c615982af04ae076a8b7c12b229d45b628f8efaa2bb0b7c16e915c92df0974131896ea1a31494868508d84ba42328aec525050243424f2c2b305623b324b7c2b30562389c52148d5804623524aac2b10232044407f89e512aa3c6c4b74f5984920acc1588f58929f0ac48ae81230216253c4cb8f1b12cd45ae16f82dd05660ac410c821f0a560a028b4c1c91ca5459e15882b512fe3954519512b803244aa86fc01b1bfd404e15982b121bd026616e82e105620ad407880992025459605486b4a2c7054c804516185660ac411f8f58a2bf08e410190e2a2bb03ec08f8105132e453c4b3515b84e20fdc28f85890ae1456614c8370875304d48a742bf85e20cb415f83a8a2af054c72a5155826e453a8a9c2590091454603e8d68a29f11348095127a24e2aa28a6c6e5032d4176042832120b93ea608d8fa88c8b1aa435285e50c8a0bb285ec2372179452e69484ab1a61452611d87869aff35fc23351479dba152a792c60d096e119c7928748a28b182423351439e2e039a7f5c4491fd5450618e8370a253056c78f844522511c7e08982bb0466183c38f513f87ea3c8289ec31501f144ee0bc9008a273021482e4b858886040c5c250c78c1a431a38fd0d50e3e1502874c1211f5318542334787889a04dc7d4439f873e1e1a6abc01521d11b8e3718f1e958311145608d56a26f047c20291359afe159281cc01710911d4e20f82bb11311b8e81c86e30ea544ce36d873ea2630aec44b512f8032044c15d8092a25b107c465512b857607426acc11d05763564022426d84da3b12894c6dd0e9a1222893c637155d44965638101153143de08c90f6a24703fc6164a479486291c17651218c5242a288fc6272151447628c876ea23718842e45119826e411288bc4b71a41445608c8bc6a2270d0c3ec5103861603625aad103164e045c5aa4fb1813203da4aec95d173a045c5e04f8784d63ec23a5c1570e963e1a888d111022e048c63a511198be0464683510f83721aaa886c2e905ae0362885c08d01ed07a60f481ed05d93ea618e8fa8a2130c7407c510782a63f12747c44d02860c7423580f70c4200440468e8f043d1ece0a987b2a20b04343bf4e619cc239ba881c11902462c8a880c315201143fe3088e5ca1fb056c58948d1895a18dc46850fb8382088287cc61108cd43de07f8c2aa1eb0214879c125015543c663a810d17e543be22986f8a1db043461050eb82be05da810d021001543a60888044a1cf04bc6c850e58bba176428a50e3855e0acc0ed43ad826e0eb2870c23b21b5423e157908ea1bf09bc7134bc587de2f1286ec6411c8709bc72150d78b46435a86dc6f907ba3e3a86cc1371b3d435e1db82a4830f19640c350d58c1e0e941ac50d388ea18c2868c2b105660882867c1230216306a866c85110d2199443250bd8c1e42f2768c5191da1432e30690bca19308ec1e95065a0ca1af23d9c25d0f65431e28c857b0a6d43162ed856ea1870f5422f50bf8af6146485f50c198ae306a85fc60f023a37f285ec57b20d1)))) (q (q (q (ReplayFast.packedGroup 6 0x23c447c83a7052a1c0471386c10ec507262bc89e50b0e164403a896f05660abc79281db12960acc1588e27048209740e489a713e645a46b341c99c9226346b381c92001252e15982b11296389c120825d1c9224b2792cedf0b0e29262e284f292df246449f8a4912de01d44cf496f92de0e9c7af815302ae057c8b34f1593ca45aa76fc4ef1dbd392630783a31c92150276fc58b0b1a163c2bc8edf203e26fc15982b11c4e45ac12e8247143224bc0058d6707463f4276fc58f0b1a0acc1588e2713ca09744df890713563b8c4974ebda3220872754c2e3041d16e62dc841a9cef1b043664d1182063442725d0f721e1332600a8cc899cb3b7c0e081ed04312a9e7258adf04522a9a666d1391a3e3af2665d115172d07c60f581f10025332608f8f511dde027234bc697078907e617f81dd03f1331600882209827304c8928a8898273314609811717e1331608580ff18b932262ec85db0d3d318e0c080f19f6203c20f2c2370c2a418a0ebc1d7059107860f281e0988f055c3bf914c9753060c40a4b439ac21b945fd4ab19c0614ea4ddc3ef1ef126e64dc8c4700ea002a4dccea91686318c66289bb137206347d58ab100f2322473989e707de39dc5588c63198a3aa45a1818d00f239cc4f38cc9199a3224278895d07de04644dd89b9175205447a886bd094206fc78b90c701ce27cc20584b5018e1304009802d0f3133266318cc51d522d0c73989e7191213c44ae8119137626e46728ead17523c944f94c89991206347548b4318c6331401e8119002e01e467d86bd0d7612846be8e7313ce33241f78c63198a25746658f3b13e63ab42608ccd0806146427c4ea980ca002a752ce350a663cca746c4c11d1939de20b91429caf110c2324deb896618345cc4c638016318c0378ab098c7002c03a8065188e2d0c20c84131752005408880c71bd6279c0af8f0b18c62fea6f5c9bb1372111c6dfc3ef1b633df41ef4d95826a3bca6bbc0390d821ab4027843d1ed133262758cc89a37359477f4d1582be2d5a683c7110add3406887822099ef09bc70f41e183c2004a67ace7b1b62109420680f899e317fc32641e383c60a02676c1bf047242440734cdb87ee35da617c52504392ede3028e6e8847391c6d78422957f057c0ab8c2e93b705148a949d9849633f242cc1451f710d1655f8ced10b22edc4ec89db19e2336c1f78417068933961f78e76992f147c72b4c5587de3aa420b8f1496a31aec6be9016957f2d4455f806f19b52d4666d8c9718aa21645db806508322d447398ce4958305845604c9780ea336a42cccdb00ea2162605c1532211216642c8cda911b149c77d485998aa21640378abf19ca3d4435d8d7d0dd61ae474e8015022a02444ec89db1d4a031c25a841b00f601f404e8467032e06742e18c0b02a60d0c857831d13e5216662a885900de2afc00a811100ca22345e28b511d3a33b4374888f82be2fea446c06516a2031c04a80051e162f14676488b87de100a42cc57918aa216467b8cf109de166464b8cf50a32214c0378abe90a7044442948598b1a33c2429c2350edd211e0638f0886a3004407c434f8816102407b434b814200d21a2cf171cd50d061a0834506a20d2c44943458682214c1a7883e86830d141a48341108d202e33488e689072254447848310150cf61a6833d111520261938e1288ff0f641ed860688fb17346df878088f711ec42a88070906218223dc47d100a11ec404447d88fa11fc42c433f865e0d1c19f888c91db32a46ca88ed1181332e4ae806f00ee1a343df8ab099633c5c7894bbb823204445dd4ca98c6a32c2650c66519511f8617c87e098bf09d46f5420987da082260ac3f11c712f060428d0092ab045c4aa494f822e253a5adc02520b1103e2958fbc833f02c40cf40b98172103a0b7c10902dd27861f989e095930f7479a48838bfe0f7a1cbc883072e23824f7c6c30d6e3f224aec00b1fda25740378ac90f7e13bc68a495d801625740378ac892bb257468a49ed896a3dba4aec00b00ea002c2778ca1002e27bc4f6806516b6317c4ae80450d6a1ae43608e9d182a2f0420c84171a0e39ac7398ff513cd305600584ef1942005c7f68ccb00ca2d6c06380951e12001460a8d6f1e16346c82ecef713cd3fde20b8e6a9fdb01dc0054fc18d8245f24aec95d083244427b5c3eb00721ab279fc4c113cd1b6e1f686db0d6a33ec00080031ad13c9e0bd83232011377e13d81790a05372e08a8ea493cf279c0054d1182ae1eea377c5190dde35aa687c5c309e534366b58d059bbe362a562c56d0e1e24224f3c9e71589331e1d389f2993b1af435d84a11afa3fb262dc5191ed5279e4f38d05198e0a0c68684ef09d632743df8d0f1f921af425080751ad6316c688811907e23a8c71c843d1f8130461318ea0977b08d42bd85191b95279e4f3807518b52d5e1f68f3e93cf10644f38c1100ca2d5c5de917d0d861adc6f88ac580de2b124f4c0a90dc9251e4a386c693cf11347fb83df13d2279c7934ff79a1a3fdc2758d0e9fef10645de84ef193a0fc4688807518b614640378ac5022208d43b7857d198f01dc6634fbd84763fda717c2411c5d3ca600b8040919b18d424247bf919a1efa771cea11f91392e113822f1965357e1c7821e996b23b46ca88ef91da23ba658ccb51b2a23b46584cb58cc219a432d88c291df) (ReplayFast.packedGroup 6 0x72e2e781cb057a1bec0fb469b8d363712451c9af049a34ca1b1c309053a0f02142c30106c60f020fbc28503ed227e2238476805300a402d4895861200d2448c0111c4d22268be8e771e110e466ec839083df15b40f785728d67045408d8a6e86fb005c118804085ef0df40ee82f70d6521f625b90f889bf137c66d42558c4a0b1c12a8f9690ef0b1c1208f968ce3237446f8671116121d62648fdc820b21d4082811d001625dc4b9887702220dfc07d887d184a132443c8c1e910f3f6c1248378910b06dc2f680611bc921f643a8105110a2ffc08e800b12ee25cc43b811106fe005407d887d1fca30847c086bd0942378c304841318b62234611487d90ea04144428bff023a002c4bb897310ee005407d8c1d095a307c43e84eb10f230842098469045e160473588872136308a443c22f12ee25cc293841f07c63e0435e86b509421cc418f853b0c0e0f54466487d92ee25cc43e488582220414039837e90fb11bc43c487b9cb6317a43cc4e10826285c88d84768abf157c18f847e90ef21d4082811f183521d6088810500ea0dfa439c2411c6121c629282491fad21be50b902c90db18a431385a8906f182462d48358b123d12419ca171d5520b616c82d503111c86312824912f9094e0a2825288fb12f439042f585ea11f2139c1c104e6342a24ac24b0a4a0fdc13d8d0b043a003c02d80ef1af1109e24a842690530e2c0c448258746089414943d7887e0fa41eb4823888e3f7a231ce470e26364c2314821845e35ac3ab875f0d82393c6b780011f01207e098844d1c562f040c447e7845226e23bbce610a951ce60968ef28e1310a42058e6a81c3038436146fd8aae2a6c0378c6a8aaf08bc2ab8227188613bc63f46e1817e2d6a0fed057010607f22e6c52f063e38ba2abc22709e2155a2ccc3ef089e0f7a2abc4eb135d151e18e821f038a33321bfcbf10aae151c5f3837f17ca08a42cc45a588120f7a2abcbf10aae13bc5f245978b2e3b522abc5570b3313ac5f94595887e277430684a919321d6a2abcbeb0aae01bc53d45578aae2fd400b896912ce2fac03283f10b1a2c3402086b50a5638e436084091ace39ac12e86010ae5155e2a382df17cd151e03b8bea8a2702bc06c437f89de2fc217dc4171e250a9e153837f0e1214020d0c1a11f21063e17d818f1e8d0e361c689088a0f0e5471245018b9e0d0c15e43c383c200d219cc307059902fe05f897085c333c43b5854a856701f46e642978a320fb439c41f983be01dc0fc829705c2018c20c89f9006e005c19c8973021a110c8b09013141a284c11a82b2867324bc20c89f9056243cc4c88cfb0d6a1b0419c817722c62802170c077140e0a5c03b84eb141a13bc4d5823504162564031892f05a60b8415882b500e63ca44c880d90d6a00d419c86c11ac2006c50081771ba2455c4b943398d82437c77f432d88863d8a17fc2351edd0ace8398e90853f06b445f429b883e235a14bc06d00ee241a0efc1df135213bc4e641df83be1b0c80f892900420a6c4c48075137d077e35b81df04463ca414b890085370f9c15882b51dfe013c8be896b02a639544e4429780de26fa10ccca9196a231a0e4c60d0689061e0e481870446077e80f916a8393061c11182b305620a6c10c4187830e17140e485a50b3e077a0e4c187039201b448341c9830e07240fcd15f135507260c39161141a072428c857913c507260e48a13030e16942cf85c503bf0acc15781df1ce213ca0efc18705660ac414b829f0431061e80f81871296077c2d089cc83bf07248b5818713aa077c4e88519129615e41a285a909de26a40fc89c521961d7c7278dbb00de24020fcc9d1083201bc4a8890104b61dbc8aa810512d5077e0e4915c830f061c0e485070a01061e0e4894b0af2061c0ef85a10b3245ac0fc8945127e249c03788f105bf3ca416ec6bd041f12846b541f983f2098c03780751b161b0c36486b71bee0a4c10783a7136e3ca4490420f930e3ca447c41f985be0b7416982e1136a291c5258075134601bc48e825b002e3c0c855898322aa28aa0efc2df05ba072414090d11491061e4a5820f05be0b740e4828105a6438c2a38955030e28fc49d89eb04c607e40ef8075078107e61d080751335077e2e082b1055e21bc43a8339066e21f486987da830f071c16f82dd0502170416982b1055e168428683c30c5a061c0ef882110de21d443d887d05e6173c28941df85620abc17f82f703be21cc43c8889110e0cb42e681f883bf0bdc15882af0aae221443b887103be0ccc2e786e08aaf0ac415786710fce27cc199886c85ff207c41187e71049061e0c382870b2a27c4131892c830f0b742e0864f05620abc0c388c5112a231c45188bb106e0bfc2e58513867207e60ef86e0830f061c0fc88b9118610042ab8ca1149507e60ee82b1055e07e4448889f05e6173c19c86e083f3172c0fc86590dfa1ddc289418785620abc414882d106620d419c818692ab083c12090e2841f143c16982df041e07648b5494f8042466a4a5c9bf0392284c503901f09d62834686892e90570abc15a8d72904f0f9c1318c408b2b0ac4157882b05620abc1998343104d072676f8a0700de3b7c5038edf0b2a27342c8859513ca3b7c2bc8075039207d44a582d305be083c0fa82b30562389c78a824104ba3e8c4a789551319252e15982b11242)) (q (ReplayFast.packedGroup 6 0x1cac028817704ba054c2b8845d1c813e8e09190fe9ebf14ac7344d018886039403e83151a013c5622b8f5e9c6f0c9c30545b38d6a1adc2d9486b941e01fa2d9c6c10b661cb6396874d10d5278601086c10e5601444f0817690d70f3424284f51e29081e0df8243040e38dc165886b05aa0a048488a45105d3df601382809ef718fc7354f79864203da466c44311993da681b905c9ebf0c9c7474f538422208a7a3c3f31c7214ac5db4f438116039a09fc13f1f713cde09f91528eef06fc3bb4cb5804232d2534c3f314d13cd678b8e39089f113c7354f338a563e0a239c1bf118640ec15e84729e532b942758ae69e4b114c6bc418185d60b9c0c08e1a9e2b18d42b74ee58c6a122a76fc3f71c713b5631e902a9d73359c18f8f369d6b113409b88749d5f0c9c819458390f2446c19084d10c7a11fa26fc51f0b06137c1fb83bc9d57088c3e787e68de73a743798b949d530e8481e4ea5998e0d141d289b883d30b5c0f44e9b8d9e025a211c2330c2a046c2114e9384760c747d24e8f82ee359c0a9825d1123224407c4e8d80f6372a742c11501b524164828d829cef105c68f8e6a9ce314ac1f98f171ae135ee1f98e391e2e35ea730c58b1cd12e5600c822517293956004912a9c930c9c23f4e4387f20f7a718c61515ff2bfc7d44e2d887e3d0c8754e258c2a38b2707c233172b044c5ca4e0787e6158470c4de79b16098c8b44de587e63d3c6b84ddb8a4a16726ecc1530409375618e8ccc9b9b0aec6e64dd18576025a6e6c0c7012d21f608d887c9b8f00644234cc78742331a494c1531251369613d821a9ae30fcc1de8d7107bd364e4ed849493bf00ec4ef4d8587e63c5a6b9c40f06fd35662c48d589ad30c8423f4d59849e187c7a24d178476435a681c31f043927860a9825d13c13316086837e84ef0c6413b821c8b0b0924390851f07ee336c13d8d191c3e342c18f81c509ba17242bb844f0ca103be28f802307ee336c13d8a2d01de389c26e85710aee16141cc84970ca132d67bd8eba8b27164c86e4ca18b9a039a0b7c01902dd1b863608eba84eb36240df82c504ea377428386e098330e546e38280976f2edc10f4c0f8e863a7404b47778a4a1dda5fac5dd218909b68ad84dd04d929a632081ee805305f40144271906a09c41fb915b19b63ac47a786551e260ba416b82e308aa29a21c1c12307052fce270883297e30fcc721450b810a004a156c1251cfd0aae15582ad0d550c0e18182cc83cf079c285865497d700fc4f386b9057623bc5f3ce9d20952f960b083eb021a3c025ddc14719fa11344564b9585762c36825912a915b02140798bc103123a14703409d813a22cc21688ac813b10cc21788a8812f0274001809694f700841f38d6900063c0a484d0791c1d194648488830ca129ce1fa892c94df0054082804494d30614014478984f60fc429582210f1213742b885770b22125c3008eb4949716444844603888e180a4f5c0ff13d5292621e8c14948f0fbc2298db0947f0fbc25d83df1d36386456449f1833e24024f5ce9322f927564ea80ff1bb527566f3837e93a3009c0f949cd8d6a36ea4e4c31d0252403411049c587de24b2280c3430a0126fe1dc86a88fcf08cc3f349678232259a4dbc3a11d5d26d620f86b18042306230bc2d91d710a8e1518dd28a03173c28086b10c2d2626607800a8f7f04cc8a9436386120d8c0ec8ea88e2f37647c846fd8632283a284c22d0df90dee66a90991a650c5e1bd8717062d0ec64ae87bf0762142224fc9fb017a127a2fac38f1f150c5e2fa837b06660c5a493ca950c2a2a42477c0191311158e1ee856283ff03fc0ff48758a4a249a411c14310e91ace08c86b28b3b093c2ce4347897a208a19ec347067919a633488ee93630f8c82d4971802a25c24d4c3ef1d19068618581a0934f0fc44d84427881a109a4c6d0131e29191685b8644931308c46ac4987a2de3a3a4bec015213d1416872850491df15e44774971846e42fa179c11b2045072e17981ca92df05841bf496b87323692280c2f10a0125a60a98f0092cf057c780495582323a921e7c44320e5073600481cc83ff00240038d610d820f3a065c1ff200d02b605681910195254601289fa8eb30b646ea470987e61d62301c44f08350e4e5418a7102122b3a047c951011d0ad63e691130fa1023e15a80d1019e018403a895507e63b9405c840b00d6023c095816b2146378c841849d0c0618241c987090c9e039c7898073104626bc4b38cd500d601d41128ad300ea25a4794909920c925a603a8d3292cf25744dc8ac716b2208468b4955856a03440678ee50816111c1ef808f1c321364095886e92a3034425f8ee49297047481c492d888e104c6d849298a4a0c74124835186a2087a493c31d04923d4a490c3e30042057c02788bb9e0a3a0a1e7c157079d21ae16b82cb037921a642e84fe8df722ec37d81170236044c539485d87e207be0f786550ad91a4e68184648cf31a4c2f7466790d2199c430866110b9199e333867910d521a643288690cc6216a480ccc501ed23368438464904f15f4117882704c600046c248c784f214ac110821b0632096a26acd1b1be10e2686184d485330e2414c81b11cbd230e0df8241058122ee5ca86fb14d2048454a48b98bfa18c237dc6fb17761acc56146fb972a2a4215ec02520c107de22983f52315) (ReplayFast.packedGroup 6 0x10a607784ed08522b4a077c36f085220d4077844d19b6296c09a8ef916c62cd45a2858917762c943df849700160aec1d08113059e1f8c30b842b083e1f92077c835085203bc5598b451f761252077c835085203bc8ce800b0a3e3bec035805d04962c9459a8b1303062d8c8bc815b044a21aa077ca5b120e137c1fb851f01de09ec12487211a3209cc7c486550aed20d621488351566365441a851f08522acc77d8cd300422ffc75d86c30dba01ac6248f1f13b22eaa41ac429106a36544c64835809610a428f898d00d63bec0c188350f1205dc36386eb12dd20d6214898d233a002c28f8efb009601ac0c18ca7183a319c1128157106925be8ce800b00d6092c41a917912dd26362758ad292df08945fc8c3b195e04048214835906a3bca435c145078a200c1258078906b092c8bc8dd3028a200a3c4c15f12dd10a62788428889304140858b8c885311242758b6506de1a1441a878909d610a411389ae885310644358eb5001610a435a8bcb12af005485d4429a2de1b040bb8f1502a610a4504808d1e2521ae20c8d2b10d61ad47e48a6f174521ae01086c11d76307a41ac4f109d631a427589af0f1213ac224868516ca008469589ef1dfd11261b78cdb09d6112c2248a09140e3c4a3c4d16d06dd1a162758cd48c5f043472b40bf817e10aa30fc95b12b2172230dcc5717fd049604281251db5177681f886b01f116961d384b70331167609488748b1301840358a5a892f2c0402e8a7086df13ac02f4127802e3c0a02fcd2306de049c02f8cd5092e307c53d83c68b0b45dc67d837e892f049c02f836f19aa13c401083e71df226bc695801712ce0f1e0398c6886df0dbc1bec06d15a50dbe0938cd484ef2cec6954275936a2b4209cc9b519a5019e0108eff22fa307202fc13909e214c402f80670016049c0fc8063166a0df435d8d7d04ea08fc0318931106a139413b861b0c1509de0058b6b0c5e3e8c2fd8c9716c509d60058063166a08c4091803d16020aec11f82cf0f9a01cc0a84067824e07e4298805f0a3e04e42c4859d1ab2093c7a2806709ca24c45b582750c162c0213ac9310c12047c7a886bb1afa39747588b6282df12cc5cc4139824e0dbc5a241279a460f1c01083e70a3e09dc13a8497001613c44d7824b1de603ec0938c1f02de2f2c09c8c6909bb0e848be8157096a255a13bca071412008401c84f1135e005c1138fc90d6a1aec3608d7d1ace097413b8bcb0b0a002c091856509b916165038a090042092486d8c1f17ca13767588d2a84ef147c59d8d011a563be460f412781f63be40938d2b04ee31a224bc9db1e6e1efc5e58c6922a2307a1e3cb6506df407c7c742af823227b213bc4ab124109d656985870a3e0fc41de8275134e2174272807504ee245430542778c8e18f4267427595a609b61f8851f0b4a106a02fc26d00be09c60378b6484db017c53042599e460f7a02fd05b00be364c12c4145828a002a12cc06515a5051675290771891017e136805f092a09644c6405f80be05141fb851f0b0e0ef4171806904e2161c28f885d19b60fdc1de89e50f123c8c5f642718b0e147c42e82491e8a189479e8eb11df20abc15882d3029a0f1c1b7414589e2051412480ee828b2a945678a71028a002c09082bb059e1f340308150828b241c485858480bf09c42ee805f1ae2088c28f827507e213c42c381ef1e8a17dc342861f14ad017e1118be91f8e09dc024814500be257466b8225195509de1fb822315aa0ec4295827b1b4a305413b800f09ba28b42b88577092e292a5f4c4f120b11a164ed862f0d0a269a13aca5b125e2d1449889db0016089413a8b348bbb2fa4138c06300da01dc52d4067a2b6019c2ee827097d338cc82c8d7117d2412a6b8ca6300de2d9a5f4c61f00de088c02480fb16c224bc5808931166a01ac1128b25001640dc8c18b1316d612dc1d38eb116c63c7c0ad8be88c3f147c1118a5b11e229541f88587044a13941718f4510ba296430f8d711e79416682d905900ca40f282dc05d00ca2b5282cc223131a01944858907154a08942c2800a931b263424a8fb50b090b8e17186550e1d38ce1118e3320b213c45b3505989e201bc531504b968a01bc52b503d80ba2aca81ac28303f240b62748dd49fcf08dc11789b8977f044408b8bbe9bdf06fc7f388c320760af46f7502b850607e47c390239cb6142a80bc2c7027602aa809c3dd13c138fe3078e3ea00f045c803500d823204445eb500782222f0a3bac119022e34220fec0d1206902be16381bf0a56090471788c31b4206f418c8ddd0a0e396c0fe80af017e0302154c6470ee903b60318023037e08148298e33002603b41544275848a09d2800c44320fd03d6094832101e9103620684249f1f3ed42c280ee9a1714941248f8e88c7088c2314d078a3e1624137823f1a1620d48bc84dd038a341a6f2d13b042e140a644c623099232248a34d0784de33dc6f28d069fdb19242b740e181c205da7efc07d020e026a7eec4c90256113423b84130c3a39aa6d4cd631b512e9e2758ba69faf2ff462b8ba69fa306740618f749f7b42cc0824fb9827606da7d8c6470ae53ebe22688229f570aec08e80969f4b0a2c1aa4333887a1be218bc333062d03a630a80e91c1138367da8bf29287111407289431c192fce1fb8bf29c8307d41468faf006911761f980210d82))) (q (q (ReplayFast.packedGroup 6 0x232a2a4c15720a1108e08e825684bf1324411825b0d1a216c21a842d0f42367442b420f9caa44ba0a2c8c7141d019e6958d311a5a0514033806b1a5a019c1078cd31a5a34bc2be8c6709de10646538bc9018e01745b182631f76279c729811305763a6c381420f98ce281450084ef00ba10646538b63179213842098019018e285c29385c9111218f430e8f311839019e2778ca700ce2b4400b8a05140210645e484e1142e3f74411810517d5019e6698ad1045e13bc6538fc900ce1af41078d2e80cf319c12f8b631f921ad436080170832019c5e4902117d5097e5028a0117e505166958d2d04be01ac6908cd309de329c11484e118ce2814500854913ce185408d865b1792182c25a8e3108461b0c0a285191a5d051602e8b631e2a051232dc3a105760d6437987188a9301745b183e7004240dc42c8c1d22a22f2212fcd210cb6097c6978d2d19a62b44030854884bf334c5688d2b00c22d8c696822f0a56097c4f386150246098664e804284bf097c2778ca684bf34c41dc832b00420f9c0c6822f006e27fc50180171f921ad435d86c11afa359c0bb825d04be09840a989c9183a04346808bc9027603440db8661202a12947b646618fde1de43cd465b8cb634846968cd315a2319c11782dd1f9d196e6958d311a5e01e46698ad10cb634b2033ca011ace019c12e831d120a3a3a32dcd2118ce08bc7e786bb0dd6046463384e10e52081431e8153140a28043058bc9096a3eca302c015108d16ee36582968a9320845b1453187aa1afa254c0d1202d0f1e2958e2e849b200c275802f049a198c17086370a610b860178d3484a300bc113824e849b01b40178657049a1dac12882e10c6e12b401786570ed62b4c314800b09e226bc118823f10c10b860178ad7095a18a4005802f00e631b41d28549005e18a400584f1195a08c43338679109d094612686091a462b4c25483c7087e046473a801709e226ba127c4f11959093614181f90cae00bc126825100e2152c12784b10fb62654290424f8cae0b8412786610cfd093e32b82e10cda19a42f7865a849b00bc1268637049e14c625685ba849f093c14181f90cae00bc504867c849f093431b8657005e093c6fa85ba849f093431b802f0a62348c569843f095219b412788a30c0a002a336c65705c219a4473866d0bde2392126c24d095a00bc3e4424d805e285414181f90cae093433ec5210bce152c256867120de19f2126c02f15ae349c462843f1ffe093c126800b195a181600b86048ff706d410c47c98cae16ec33f86350cc317bc3e2465b8cb6198447145bb8cae2384837876b0b7519fe32b87c90b7716ec338467d854219a6334880b11691676791859c8bd319f42f48a788cfb0414570810915151936678864d0c020f7a335c3c51d4a22c2302c6110c09198e4778cd4866f1fec453833711350cf633f833d0cc619f433588ea8cc70cf433f88c10cc622f2477c57f1a6923b60828bca91bb04a488548c59a4e12a469745f59bea132c19e45e997ae04345c841e38bea078a2ddc5bb05aa17a245bc083202d22ce1ec8ac4914308b471f42a987e60aa2227c451089d224e77b8f4690d3111c51f4363807a275214ec29d06c516d62df85b48eeb1dd480d441185621042334c6750cd11c6e2ed8dac8bbf177c38d434d87ba2eda056c2f90159072e1a681ca8ccb14a43324809807227da17bc4d710d10bc614382f6854f0bc415345b58b6a2022435c02f19750f0e01383c2852f00e414b482f905e3af241ad17319d909e613c856e8c0b048c73a44118c0a10442e4480f895a334a403cb4519a62acc5ff8bab0fbf0fac56047db8fbe1f6c88b8c668fd31e2487e8b248f8b23743e288de8fbf452c63747db896212a463247c991c2237c32f88b08f8b196447047c3877e002a33dc617220519ce33987ef0f920a1c3ef46738ce60a2c14487c48ce71f0c14687da8ce319c433988e30cf622d2339c6750ce619b445946698cb619cc45b466588a2419a087c10f00150e661cc83950ae50efe1df8acf024229c21dfc123023a2f1a087d0cf021e2b3a19fd00f01e50cf633f8d9711ba1994458432f8fd21f5419787ec866b0cfc1df833d11260cd445042199952086447686690cda231219fc39d067e0efa180c37706ea0c0416648038cae132a3f2c41914e105be308816e85e7184417983a502a644f41aa4777824243fa390c1571a22011c403465588860aba2c4c6e70dca1b743608f648acf001478044ed9c820a3a26fc15f1d05125e25a80c7056512561d0902489072d94214cd2b183e058484e4185857604740c2436f8462089c4dc42db824644d481c42cb98ae2c4a12bc2bb129623bc5f386b8839b110c0868ed8830b073404d414582ee1e240338c66805f00bc1b74141883e1cb2017c02f050607e42758d0681df005c00a8ba280bf32d43bf80031d2100be28f80ef08523bc4276825701f6017c7e587cf02823bec8bc800b005e05144bb8bff183a0dfc612849709622484589414581de10a40178ef109da017c0a082570f9e45e41e2814519fa147c77d8fcb030a1252017d171005e37fa0c2c00b0bbe0bac16d82e70b6a176c4ca8a05030a0b2c522815b0906200c19a880e892b03bc21484ed092a017a24bcf8d19b5125612b87cf1f96147c73181bf0eee39bc2b385bf0b7a3b3a087c10f1505) (ReplayFast.packedGroup 6 0x40dc58940cf964a3a1458040ad89de02b2058c8230846002a056c669015a15f403380b1154a2b6456b841f024a033c56782110832208c53881a98016096c0b4c2cf16be0aec42040cf894e15f456b806114b6008420f83e31216241c0678a7101a2030454181611d7605967ea8ffc819f129c21f806114b6008401c841f07c6242c4838ba51506030406b80cf1bba1cb472390b50e25030627080c1006a01fc0078025118e10ac72d85e50f5206bc0d2833e8183080410680c11bba3804507864302d10306012816501122d7c06041258162019c20f80ad0afa2b5c4858907152612bc03c8bf3099a0eac6ce803310720a2413d887e8163095c05881a901a2033c0338669015a049403082ad053609e42708413142e172406780d71c723774145887b1ac50a2e324832508fe446c70842798cd201840c780210516009c62f425780ce02b433480b1024a0184156829b0352033c50780d101ae095c27081e7082617246ee8fec84af03bc7c086b50e561b04156866904ad06a60338669016202b40928061055a0a6c0d48307083203bc270841310663e042e483e10d6a1b0439580350036107c1e684f50a2a00d400d800f118e3dd42f28b6b1d7609e2183c067015a19a4058812500c20a6c15681a9006a0094013801b051600d4007841f060e231c7ba4307806a006c03f83070d6a3f240218ca501f6048c7aa800a860f0f8c360872b079a13d428a85e5060e2dac87a8ebb18490a2e3348061055a2d7c14d80ef1f020f8c35a86c10e56107c0c783cd00a213d414582890a2a20c47008fe0855b2fd44d6893104ba3b8a14dc92f1356423477141a980ce19a40588b5f015a049403081a9083203bc27084131f02172435a86c105362dac5e88eeb04f33c5461241a980ce19a40588b5f015a04940d482ad141e14440f387a90996190c13c42ad96b606941c041a98162019c0568669024a01840778f810d6a1b043958257004a06a212bc3e3141e063c20f80211ace0f3412e84f50ade190c694913717a105a60b48323073506a65af85110f520694060808b083504962be8db5195a34f450a8a13002e2d7c09280d1179e44dc69384c909c2104c50b85c91046187400590050892095a092c41f0afa32b400b8a13142a01845b480211f021ad43608d67024a0a2c14480351062009c0128e00824b32b400b806116d23e0435a8731142628540fa829b1a4e06a421f84a717ca121c611815302490a6e26485ca824b08345ad81250dfa0ab2058c067015a19a421a80c3053600cc87280b100f2097e80f8bf2816301e421a8067015a00cc33480c30536008c05883f7203e4394270825f1be609f446a830b0a52182a185c571073236aa12fc06701860a6c01180b107ee133407780d91f020c2c18885150836097c20486a70ad20f7a058c0b114590a6e2be8c6d195a0c5c2578fc9051a1aec14d86eb083206740888bce886b02b4033843500f1172e28887a8886b19a480f8023006a07d418b8e0d0757008c01a84cd16be0e063b287a8862f15f46368cad002e3f2435c829b1d3a10645e78111018e025417cc0091ab50a6e35d8d7d0d6a00dc63689551a4d097e35a80371a522f4471a811f0a663272056c4ef015907ee218879a835700dc59a8b690cda3f220d4c18f104e068e6939137179d063e580913716c102b62e5866905360634033818f0bb202b452d8ad9083e2d7c42b825b06560ee445581a30f4e241c0d981a90cc221e456741a3886a0be446586910d12236446d831707020eac452872304261e0c44082631e9502b614d80ad01a203bc7c086b50d82019c2e5818f0bb22d7c06b818d036600b40d88033034613842f5825f1bfe285a0d1c41f115620ec33081fb1ace2d82056c067053619a40c78b5f0346286420f8857015a1a6412d41a380ce0a6c2e5818f0bb22d7c0c681a3083203bc27085111f02285c01a86b504be0f8c20f801b0d822dac2f5883b00a20c340fd88aa8347019c14d818f0cd22d7c20f80ad831a215c3d3825b086a0cac46584cb034a06d434881af102e22ac46c87f70fc20be418b8727114a1b6418e81050159063e334829b00ce199c56c841f0cfa367442b88d70866096c465832b077206ac0d188ab01661fdc40b85cf0ee6063a33ecb5f0be1199e334829b00ce2d7c3338679083e02cc17a46798c32019a333c6690536019c33380d1036606c40778f810d7a12842a086090d5234a459d8bd08ccf019c31dcb5f0c33107c2f8c7a70872235a2e5c06105350bd642b88d71132096c219832b0286232c17a87f703463f14082429b89de0a6a289cc65095e44b214dc0790cce019c5af841900460c0c334901f0826138422d8513053619e43b8873b0cfa096c19585cb15b2242c20f86270b92226446c85f10c75172e0778f810d7a128429d85410a3a172c30c467d885e215a33cc42f0b9d144e20c8023060619a480f841309c217642f087650b922fcc01a80c306223714289861d0cf22a4c257841f1196215c238869b04b608541b9467981de3e0435e86b909421cd46b58c6d095e107c21d45cf91ae1e0444c45cb8b9e172c44e430381660c0c01a46678cd2199c5678ca51f921ad43988c6500ce1334257885b04b612bc20f89b11196306c18e8cf48cdb0fa476846678cce019a334c229045e2a92333c4cd0cc3129c20f865b96be)) (q (ReplayFast.packedGroup 6 0x3b2c3a686610a66391c31742f9825e2d7c3fa40c1846a0be464940bf806205a41a280670772270c0fc80c119a2189c2648143017e21e48028d871109030606080611689030666a84ef00422acc253843f1ec62eac0688037138607e46458dbb002e1ad45f2907317fe030466c41698062019c22289b915663f9c20f8cd509de106412d8c8b02d22eaa240c419175511165598fe71372334421f84a701a506f61638023037e09044618013037a41b221dc22f0a71062e3d6818a886b12bc754442b8f12013a1c1c4af07030fac22281010b12414219ace251c064202186c5bb1b1507f60fe8808861704d4035830b06423d04181430b826a0c848198cf906e602dc41442f58866216a0fec20909022d5a0d4c2d7050100c603380311422283469d81a903fa31ac1f184af083e0bd4699805d09c210645b38a17179a104c0af81771cd61b14363861d0e6a1bac3a78ee506490bd620f8c6b1a4a01743588b6683fb01ac0d4c03100ce2b540fe8cab044e005c0d48c6b07c60bd420c8bcd095e107c08880c70dc6011461086bd0d721aec37a8e9d0dd62e5404a8bfb12ba01ec0a990d885eb019c01881fd03522b546358cab044e084469241a980622b540fe8cab044e34ec5068a1100ce0bd4692841f1a6610645e684e1142e208c0d442f595aa32ac00b8227141a28446999137179a03440308b671f9200845f286b518421b040608d8b1a710b3675480151d2e1b9a0fec03103ab13bc69940d78246047c086895d179a07f461040ad96762f32018c30b015a019c0188d3701ae0754100c06b15a5075684c822f141201845038d3703aa132420c848303b34014209861d01cd07565048a071a460eac21f84a7015e002c069c12301a5035e03589af15a6005c11480d71a4610645e5801700c2120c211820081af107c1f19099087e129c0308b651f0200842d94031861601ac01840d39f260e0a05fc4c90c4e26fa018c067015a0c2c06b8031017e367406880d315a608bc1d540d39b0e34dc264841f11ae10cc46540bf89d2018401a807f001e009c01280bf0c322d942ec8fdb0bce17b418681db05a60b540ea80d315a507562098a170992172430e8e990d4a0f7c31e83f881a7088c0ea901701a643d400580fb00861af435a84a10efe420460d41d58446090400587c300861af425090811a4500c61668d9d006207640ea81e705ea08bc83d838085eb218c1e58856859b1d940ea80bf0c31035e334830b015a019c21585c3084a2b4c19a80d71b0e03441668bcb083e44dc17a8d22866b02b421a8ad30856170c212830b00ce018403f861916ca3f6c2f385ed061a0b5419a8419099219a40778f810d7a12842a084298c12401421443358b86366c8c990f5015637a4869800b04b6291419a443580661d9421585c3084a19e2215c0ad09e50eae691913717950c2e18580ad00ce34dc20f83e318d212bc02e8b6502be1ac40bb8d230d8a1b1c20c87350dd61d3c5e58acd09163aa421e86350016189c192439b885e1eba1ccc15f204d0e064858907045a19a4650800a861702b4033830b15a6104c20c822f070242645038a0918d22f2c29384af07c6107c29c81110dc61aec60f86eb089a2fec1ef815f07ee2d921c0cb5f083231a45e584af083e044446584710fed0c2e056806715a6348c21f822f055e31a2183cb3b179509e6089884a842310fc1574201889a208c005412596be0b3c42040b1802e138450b80b0819f3fbc04b40ad815a01ac05684ef00ce08442be8b5f00ba049422d84a7099a033c20b820107d609e46378995132231b461d8e6b0a4e08a420f863d10aa0c1c30486150d3e1a940058dcf06b61a2c3034307887e117c467873f0bfa17ec3988f190fd23ff2100c41708b613342538b5f164a24bc498841f1cd608040058d1f0fd22ea2100c6150742046c46788a90fea3f8c05287a8819f129c067820118762e5c5d2841f06fe40dc00582cf226108060108200824b02b4033805d16be13bc0928419082e13344fc89fd194a31945b0841f095e39ac114815f10aa20540238ed3030504960568067042201745af857d024a0c1c056841300ba13842778067061631bc4ca899118da30ec5cb8e6b1066107c30e863d08fe3eec193800b059e1fa40c182bb10190c2e0af81770d861b1c36786f10dd61d3c1854325895e2fec06380fb033610ec23b839d0bc21a84268430b9f76002c185852b062e25644ad8bd10c3e26c450b861d0c7a3cc45c6431782262fea185cbcf172a32b2183c4cd18ca2f1c20f84af02be031c145c8150f4a095e4168f90824b13845b58b25125e24c45b08b01083e2da42578a1710660f8c20986e307b639ac76a8b12819f2c9459a8b01019e1d1c39f87430dea358474e8f1f172a0492108c06716be095c2668211094e44b213cc15f10b2409c0054257815a019c5af84ef08320174209827904ae0c1c7dd800b059e0a2c61d8753172d0c1e20984e116d62c9449789311602107c2578e6b10660f8c46586e30c7a187423f847116261fdc190904684af0fe412b4279844608b43e7800a84af095c2708278851700840af8eff0d861b1c6d7874f1d822b3213ccfbb001609e44ca89911b1909e60108eff1bce1b0c6568bcf0d9e1bc45ca425789c224bc4988e6b142e08f2108c4cd0a25080673680fb02363b9c02441258016) (ReplayFast.packedGroup 6 0x189426183b90d5213ac7ed82491f2d059e06e806109d6002c170822b16ca042e608804281bb0c1c06e83451566059c22e8cd102160d1c005410b82160474165445d823e0434165c61b1755059e18380dd068a2acc66b82cb02ce0d1c7f3800b068a10645d5801512ae1ae474e845d17fe01f404d82bb191611f62778cd488bb0054261816b231a401403d80b9093a02543418f7682cf059c66b441d9622255a0b3ccd100c22d1466c83ed0a3200dc261841d077211745d58015011e2ffc221807d0d5a1b3439f8166811f130c68e816b011e428222ec061168a315c5ff844301c110760308b4519a233641f68519006e002c7f38615083a2ffc62b8bab193a255a20ec61508861ab484542cb859611f466842cb839e2ffc2218ab3098601845a282cb07721df430480e10d262eaa070c3e70042034409d81b702a603840018f008597073c5ff8ab319ae002c7f385ba81bb0c1c1658ad515b2117420e8ad700c2296c13185190afa03ec261890b120e0084569851d0ade2a0c06e88790015037606e810714e115be261816b231a02e424e86350ab50376116806114b6098c1f685190afa315c541830d1b1603743618fd31b5e0d2429e451d959e119428e90b3072514760308a5b18ae14745414465821e315c3e1445d95aa018452d83e70042130c2328ad70afa14641318d8b0ab61b0c36486351b5e37dc22e800b07721a943138acf13be42cc541445d8afa1172232c06114b60f9c2618641039e2a0c23e8acf0886119400583b90a561df44f08609211511961f384430c2a119429589e10e7d11761168293073a1a943049068883b018452d83e70042130c485890707e619042958e690ada097427a8d6715a61b14227872f083a330a165c307059611742b78bd118ae309408684191a5115be28a8fbd00151456085811d184a315c5e8445d8a2a0c1c165806116d634ec11780430d6a1b044108d3d07e6286450e83e71ace14ac859825d08ba15cc6948647088a34dc7fb8bd08a2b0b2c183806100162dac69d822f00861af435a86c1104234f438e83e71ace14ac12e845d1c2234a418a80e90c2a3e92165c3070b860b2c06bcd39142201845b38a0d0986362c3618d330d6e1454005856f01f6035c43c8d2481af3d4406b810d1f923f5a2b7c043044e13bc655451580c22d9c6c586c30d6e08ac0218123023a3494244c41917990b2e2e1830700c21224165800b0a2a0d1c5b045158772130c1a3856f1a4d0b2e03085150bc2042c08e82ca8bc301845b48569845e14e616e80428a2b145408585390832430229cc11d179e15a46c54515845e010c35a86c11b16349c50a8a1308322f3c69a84ef016302c4656448980c2098428a8489023e0434165c2cb160114561dc84c309120434859856f184512262618061216608bc02183b90a721454244815301a23ee2130c00b0c2a048c117826081d3048c02186bb1afa03a22e1c3070b86178423e8d248bc3170c183822f039e19042618e0700c217841dc877d0c4e27e45b083e70b6614ac08289e1178e1ad40578dbb194917861f980610bc239945b045e18016073c2e784490832043a2e7c22f0b65170e18381cf00c2170c5b38c21021a16cc1138cab0a5613bc53445c38986381c2e185cb045e073c0308b13021a110c49783b90efa18242618e0708ca1d247278405073e2c040578b348b9708bc0e7864109860f9c2d98105021a25cc5c6852b015e27844e68bf88b87002c22d81cf021e08bc03085b3162616ee22186150d7e010a2d9c64109860f9c05f804302a61ad480987508adf098c28c857d0042362c2ad86c30c6a36bc41b86a48ad3098c2be822b0d861b246d78df718b60d241494529a1663092244c5290a6a3d4435a86c1091214e635e876709421ad401b8c5b0c121a9431a8209079e2c4a29ac015006e34e45b48c23045e01141f38443070a404435a4529971a2f3c5808bcd0a3b110c1864515817e2da2288c5110085144e68287448a231ad436086bd09421d14244cd8b16cd0e1620286b50d82005401b8b69184600841c24445868a34ec56c8b6b184a08bc01b8015080a008435a86c1070b1d8c680430780d60c1c4c6801e860f0c1c00f84eb005e281c50484131e26112c6bc806107f10c1e00f84eb1a56007c1c284eb060e348a1c2c01f09d634ac0308384873f005c78e4385803e13ac6918385087e13ac5b28c1f004205840868be5000603821c2c41721e613ac01783f914120c9676e825886372da46118d27220a34ba05fd1650085007e00f803119ad019e20f86e2803f007c02e80be803f0c6c018834500ce007c5a28c49095e057c1f589c303f205dc20f86c50d8e1cd4375874f08323354566848b08262eac21e86351cd61874192401f863602fc0188067138226f46248cd1168a12ac21f801f02be002c266903717fe060c08187210efe207429a8f5a803f0fac255843f1f0a007c39f85191ed5007e0af843f1f0a046c39f87490d821cc47b586ed1dfe007402984890a3a066400f8639070a0e7a18dc06b017d0be639f856482d304ec068808516be0c6c7aa83c31cb639e46d440bf82d200c403380bf18922acc17c84af07c6107c20c8bab022237c406380150dc61ae435d8bff1d3a1bac09b8bfb02a633fc04a42f998922acc66884cd16762eac255811907c6107c17c8bff1362))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8c08e82bb154206b441f41af828234cc27780dd028234942598cab0cae01ac0d78ad512ba18cc12d83b10c220e8c09187f2828b05040ea8141028a06c40a18a11141a037432b8d3310f212fc0d9846f16be34b41698618836305040a2806b15aa32ac11380dd12ba096c1d1885112ba195c6e987d7023a12220a2c06b028207540a08ad51a4a03746558227028a12cc0d7cad5044e01847e48b670d6a1b046b381771b1609740a98d390a5627246108515034f110c7b741458cae257430885ba828301ac0a084ef19aa03742c081450cae050427785e7034e1824307800b0286378c0d781b1036a1fec388824108d506c632b84770ce20e343e241af8c12195c252866f0cee197423b88bd071a23aa0d3c0dd028205140d781a70b02195c00583a3036218b42fe846f116210643858dd3066d06c629888de835f03740a28657028213bc2f381af034f13bc5698581028613bc1178a09140e09040d3841911da1f5a0d7c58100160e8c2528657035e18b42fc85fd0bee0cf40d8890905b237243d441af91d222fc21b81b10f6105160a084ef19aa03740a0865703f6051406e81fb028206bc30684ef1a4506be12085810cae219c1178acf0966237c1a384cb035e06d48598379058e0e4a0fdc5810cae18cc005860f074622fc14f81b508ca37d446f41458b9a18aa0a0c06b028a2acc64580171386077c06e8657028207ec2bd8cd919aa106403084e11756285c20985c90846002c0a1911b10f2378c16984a519a6410420f880720060c846b181a50bb907ee0a28ab3191636ec0a0814519162acc00b84191756108c0058143046a037432b86bd0d6a12843988f610a8214ec30483d51bc60b4c5af8cd3101e107c242865911ad05060a28ab31916334406e84b30c1a08d46dd86bd0d6a1aec35b84a10d8235f48658cd900c22d141f3802100a209740a08cd308ba119a0a0c43f028105160a280dd0b0207ec483890b159e088414d8ad302860e6a14dc1430826242c48380dd0cae2b4c2708879223612fc169863b15a107ee03081fb05ea03742c086690a3a08840a180151f021af425085410c12378c6b586571b8a0a6c156439b836621e2156c6571a5e0fe432684ad0ff61f1214dc0dd0b0219a428e80151f021af425085410c12195c6e2814308260ab414d839b208221e47358d630c921fea1cdc14301ba1604334851d002a3e0435e84a10a8218246f1853b0a2e195c27984d7116606cc23b42f583f603742c086690a3a08840a180150cae01847c082f50d7a1ad44d68b35135612843608d61104214ec65683d10a2e3adc02989b285eb050c7e486bd094215043048de305a62d7c17a42d38286104c2ec85e71d8e17ac27082d30766172418f837285eb17c4218839a844319a42c0800b04b60bd41d1860f10ce3f8c42841fb8a3a051433480dd0b0217840fd80c3028a329406e85810cd217847e486b50d721b0474e801500c22d844108d6702ee349c12e81530a56272460d81050ea907ee00a80dd0b0201845b08f810d6a2084693872b0d822d8400a803700420f9c6b381770a5609740a989c918360414775807d1a421aac1f981b90ae2088410d84f506be07ec1e6451d828a14742b7c7e5159d147606e85810cd2195c28e8419174625644ad80ef082615bc6e282f5028601845808f8110421af435a8bcf09421b0444685271ec22f240298b8d00423aea17ac00b04b6183c433886508de0bd22b7c4130832256c4ac858100c22c047c088210d7a1ad45e784a10d82223429385411ec22f24307800b0286014c5c68ebb000e006c6fd8d5a8a3b051433480dd0b0217844fc89fd194a2f1c00b806116c23e0435a86c11042349c28e86090042359c0bb852b1a4609740a984e11392182c60d831f1d761994690451d802e41947c04145828a03742c0866908b617841b684b308b6024430685810cae14741c9904d08cd1476859831d09962b4467a912c86db160429641458cd203740a280d106d9051633480dd028a0db65d18a7106cb12cc2fd414581ba1604334845b0bc204ec41586570c1a1474030856f1216296c541803907ce110c3868ad315ae138430d81451eaa02ac2f584170e360db41b290cc8c371ec421c843111d2236476380b9015515be22d84b30bf62fe40b3856e8bf718342c080171f92382c35d83d51931178632b800b0c1e16ee12d85ba8b87377443945bb8c66219a298c1b5117d14b608f860d080a14c44be41a78482050c2269089063a23747c189870a5a069c5644053889a014c7e2456f9f2637aa28ecc571a3e37d4265862b11bd014e0a9831d0a3a014a2b3cd2118363bac5e345299c220c54450451d84ba24020a2c0110106051403f4515a1da2b521a3c801035e237a14fc29f10010c1e0868c930006159a06ec06b01b904f661081091799037606e8685027a263406e413d81ba0c1c09e80fb068e3f94223800b197e14521a3c13d01ba0c1c23283471a520434294434788ca03ec261862507721aa4275888682cf32940868bf8827b03741838167068e3f9400584bf088e01843118cbf200a04f42758c1f179600548ba807d002a1ad435c86c11d3a026c15d851d1b1624bc59a824519111476017824e82cf03740b3834789d634da0b3c0dd00c2059c2758d2309d62d94165c4eb005e34d46c58f9f1795059e183816701ba) (ReplayFast.packedGroup 6 0x39605684eb00d6037406b818701ca2d8c5b38b61087e06aa072c13f049a03840b480e50d6a051402140e58d82362c18d40e1942a208450840d781ba02b42c584eb00d604fc06b8ad915662b545678ad1049a165206bc0dd015a162c265806109d601ac06b8cd719163344669823516be44dc5d580d10276038206bcdf5027e093407280b1036a035c35d85671afa40547b18bcd17a237ac5c640e58996034409d8b5f01c31ea41878ec700fe02aa058cb0116ce2d841b68b6a815b01ac09f8ad300c23354072806b01ba02b42d580b11fca34aa058cb6501ba02b42d580b1043201ac07082550596348a070c0e103aa09446938bcf0a4a0e12070c6250772307c691810d088603842928249098603a472140b181ca037410c806b011e02c466940e599aa039406e821900d6061c05685ab021e208c60f84191796041403e8cb512623faa087c0dd043201ac05685ab0c4a03941dc84f11a4611e41fc852504920f7c0748b6501de00845f281d5184503a609d8375063e38a2056c06b01ba08647a980ac81cb3354058c06b01ba08647d78129077202b42d58625049240ba056c061005e01ac06e8219016202b40878f3301ca130c32080e916ce2d845898b01045e110c3b681531e561272074c02f01d208bc69940e9824a16cc074811f12b503960178d2d1792348460e822f202a039418a83c6821f00bc01e81b31a5604945b281cf098600bc01e81b3021e03a40a99082824b073c5b08bc7020a16ca074c1cf005e16cc2e5813c815b02c401783ab045e02b469240d7836a1ad436081771ace054c12e852b139102c603580dd04320ee4068813b016203a469584c3036e054c06b84a9017221dc34787a881af00bc01e81b301ad043e017803d036616cc0bb89ef02cd035e5b283e701ad03a60478d2a816301ac01780dd043202c4074869510ee0f8c01e81b316ca348c60f8161060d03a623c80b100d604ec06e821901a200bc1dc81b702a603a425488b70022062a074c3e3007a06cc06bcb651a460c1c60f40b180d603740c38479141205a2035c061016226e408780d7016226e40748cd119b204940358ab2824b13ac66b851901ba15e470440d7816226e406b810f80d603a4277841915662eac1568c8a81af00bc05880dd01d2162c1a28cd100d612cc66b89b901ba15e406b8ab281d302c466a40d79fce05ba058c1d9001602c406b8b6100d613bc20c8a5b166a03bc2118b0081af01ac0ec84eb01622d9c1308a5a8163002c0ec84eb01d20494087806b09de15ac12d82cf09d613bc03580dd0b5a13242868141030e02c406b8bcd195634b45af82bb083e21020a0ca71154a0aec4228433108502c64108a1501622f3a087c06b021e0762092c1d9083201ac087c0e909d6002c0878ad7159e144c56a410f80160a7c0878d251a72048c288410f84c2208469340e981ba07642c58579001603a45b5810f160201ac2778a5b166a03bc211410f89d62d9c116806b0832296c17a8b6081d3002c0ec84eb01ba061c08780e908b601ac277856b04b6143420982cf028215bc4858aa50a4e0aec422842f1df604920a0c56b0016162c2bc814103f62f340d68caa828303bc02086bd094215043078bd1084632ba074c10f03b203a406e858b00d613ac56784ef044103a6087800b05a603740ec84eb053e010c35d8d7d0d6a1b0435e871d007a002c2c58d6704ba0b8401e800b0af203a40fd8bcd0eee12cc0a08d2c85eb12cc0b7ce0907aa034a087c0dd03b2162c20c806b02de2b3c56c84b3001601ac06e858b15b20e8c2758ad50c1e08b420c8acf1216061c2bc8f7f04ba138470883151c6e043c54183551eae40020b7c1d9083201ac00580dd0b1613ac14f82f5021e010c35e86b50d76128438e86c11afa359c12e82e10af242040b742f581a2315c87a8b5f09963b1c3d442e19a4a14a4694416f83f605bc61041d981ba07642d5821900160bd403586230992401420c8bcb16ca2b4c1158015020a0b8402242f596ca07641008d23001608ac091804305c31ad43608d8b1a690b4e03583be83b3080406e821905a610640178d330992002c017829f0af2061c17082f5023a11244ad81d885eb2d9402184c90b9e10a435e84a1212d0b86005802f053e2d94170811d17950b8607780410d7a128426485cf0a821824802848285a7348c017800b053e03742bc812300861af42509081005e34ca110c00b044218cc56a8ad90f86096c30a83a30fe50b1e2228bd0855b0054211429f845608bc4ae429b85760474049424d8cd206cc56a4221844a08b465542198b6200bc2d741fb805e162c69d41b38cd2089c65541b184561c1402141418016119487c40dd81ba1a140a040dd81ba050403081af89d62d9206ec14109e2050427581b101ba01ac01786631a6a098c438800b035e253c38041b1828213c40a080dd00d613ac56984eb05c206c40d981d59b161b0c35b81b581de3f2401f8ca5023e2e8a0d9c3e5007213ac62b8d23183e04342218d8b0966042c23186c28363093469541af87462094149822b154905167e481668283050466b814101ba05146de8d33035e05045088a0d082639ac2708a1708322f342778cab00d62b540308b6701ba195c0d6814310f2446c25284bf034a06d40d982d31a5a086420f87110c921f7c2ee8c20835b089c4ae825b059e)) (q (ReplayFast.packedGroup 6 0x240c0ef84e1142e104c735823d07de2adc7b98b5f06cb12bc1a4c3ff07fa232a192ca610832104c1a48917135e29d448a8ab9018e00646c588890d862a2436786f1064a2e541fe9121158d0d2601083ed231e13cc2db85c5135e29d455c8aed018e0064131857d01a208a44448c41158e2a240fa8fc5075a04dc18e844d00fe27144f8434780ee023a19ec4bb113d0c6e53a8ae50dc62a22047c07115a6023c277841915a62a945388019018e296c5598263120e242c2758ad509c214642be841301a2008450b855b111239ac74c800b0c6a2a0c3108d6907bd023e04782f589de2b4a047c07115a6296c20c84eb011d06de7e287b32291023e0478ad4819f031c067408f920e1384209890b0b922a945388019018e222454181b70016446c11d808e836f08cc08982bb012e1b5436686f50d8244ac6b381b9036d023e18e81371f8a45241d6837706ea0e2c1348089211d01c610082f500de3194038808e85eb080417a8ace8403080418c831a866f3eec005431b863601bc19b40bd9b9202f47df433780da13ac6248c6b0afa2c94131841909de2e5c61d82290032362c7bf86c31b5e1b3c3788fbb0a82002c1a4834316190c6e47c88fb14a62a4c01084ef09d601dc5468a9b0826138454782290a32285c131857d1ace3dfc2ad86c3073a18d46d78e990a820f7c304865f07fa0ffc3528a9e863301d418b4307860e126a100c201063201bc54c431980ea080218bc07300c108061008c68861f1054434430792d6126217ac07515290bc60308c4885df054c88042e1844e0eb45fe41a79f6e069a169c1951fde024a165c2291dd9083e063820e840f3f341218fcb040d0b1e0df824311250a5e0ab90a484c3055c18342558222223a128c23b063233da0a0c2bb018e0502126c1531d5d08fe209892d0b92187423f4053826e014a067c113062e0aec0674221873a0ebc1dd8fd0842718d46b441fd85e2356a0fdc6c103f907662c5801e83ab071480741a983523b5a006c00d00363c3471041cf8ba617542ae41bb8e6210fc2a789f4836f09742da41b5846e255a0d2c25d0349041e03e80190576041c39e8ff30dbd0206040809683670aec3cf41ad889a3b7a0d5c13712b9069e2d184bd1b1e19120d2c4131069068e70c892c816f3f141d6826b016e06220c7c01f0cae13342fa87c5078a0da41b580488317054c07041718d6e1b7482f8cfa82df05e47468e2082db16f43924169838a086a0b3c6c31f3a2f720a2c23702dd03d607a82ee81a708dc0694143a0921b5c7844141822a303c7d4413f887e3daa09ec5e50a0904ee11f8c2e82533e0c1ee86f8824b0c74042812f1cfe3d54711410f9eb209242928d0b063a087c00881c1038a0a041738395215d03a62be874504c61d7c3838e5281cb008c0bc8de50a15038619390ae81bb05e405682130a0501ae08d84ab00d5035e115822d15a903462be8de681630e1c1c59008815b114c62c406b82be22ec68a406181ba01ac056808f09d6061c270850d016216b406883450826035c0308419028604fc66989c3083e12b450b88790b92038440340d1830e138420980d101af050c2238de3097e0fcc70c911a81a3104c270813f030e035c4858a172236034206bc0d700c2104c2708419028613ac0c381fb16ce28445e68d2d095a285c43c85c9083e1f7c61080e1834a03d206bc4ef083203bc275813f049a018420984e1030e15e402086bd0942150430480e11262035a070c4eb09de04fc1268579083203bc02086bd094214ec28b85410c121ad436080211ace05dc12e815301c2281475d89c912ed038620984e1030e035e50b80d18b92157c71c40b18772189c41184c90d46176c50b408f80d604fc0588ab3015a13bc035813f016202b427580dd01ae093404785ad07e6061c4858f34811f018409f8a5b07ce00e42758ad5159e162c0478ad71506110c37740b1815a13bc05880d700c202b4275806b01ba15e46458cd719a22d1400b823508ba011435e8e4f0942150430683450b16023c66c8bff08860a5a058c0ad09de02b4275803701ae0184035813f01ba093406880b101a202b427580d700c201ac06e81b50d6a1b046c580e10b5a349c5e7808f023e14d2070c0ad09d603440da86b50d82359c12e86b91ac21af425080ef004201ac09f824d006e035c06e857901c234945e390b3020a306c03e86af0372389c18a8ec10375038606e80ad0b1613ac03580e103f62f342598f632166110c61040e180c202b4275806b027e03742bc89dd0a76145c85982c681a302b4275803701ae018406e8c5701a22d9c59a8b6116260434221839f0d6a1aec8398d7d16d237ac2c58b6a81a302b406b80dd030e03441f980e513fa3cd2068c06b0276034405684eb01ba061c2d680e10772130c0db816d02e2283c7ba807f1ea9039606b8c5700d602b4275813f049a037407281fb0a2a308425981a681cb0374056858b01ae0fcc03584eb027e09340c380e5089e105c74340e5943a0d944d640b196ce2d840588b010b16023c2028b6916260f3c35a40d7815a13bc05680d700c213ac035813f01ca2acc56a8acf15a2296c56b843f0619039605684eb01ae018401b80e519ae322c6688cd919a6146400b82351c6a3dc2072c0ad09d601ac09f824d01ae039408781b50d6a253c074410f831e2d8a074c1a31a5d) (ReplayFast.packedGroup 6 0xf8c2714375a03e11ca0ded01f03790d5e141856a80630a0c018434f83823ba217cc9a7005d0bce2c3802e8573046c179402987ea00a213bc1291371068e22381a2840309dc5e541858aaa121207ad1332001026e22980f51a39013e0c284eb0402013c04d82b9030a0d3c1ab837506ee01dc17c836718a10be616d80390a3208d4410913703f226e44c58b931cee38d41b182f886ef31ec410807718990d5e275807706ad0dd661e837509d6310a1bacc3f087e00e483886c31b1601dc61c434f8136023c0c282b904022a5c253843f11f223ec1f6803909d62a6c28c907120e60f5c3a6873f124e138c2b281530f1203ec6c18e14830b026c0278185135e01dc1b38c4e85730804027809b05720d3c4d484eb00ee0dd400b835706ee098c2ab8ea100810dde00b81f9131631441a28519046a15ec306852d1bfa3bf45c9836306d339dc4dc435798ea2084625434f809e0ae404d8201011e26a454f84b313522a7c47c88fb07de13ac22784e115361834863875b1afa119c22f80fb08863c5c6d8837f0c160d3c18e86fa85730614027809b07de01dc6278821133a266c6fc8c7e830b026c54c40f787f60f7a062c367135d026e03a804f862e2a4c0278c4910420da4634404f862e31a427583170402026c5498c65187631ac11a85190506005c4c7899307da00e40108dbb0d7a1ad4250871d0d821cac83989f52196359c027843d0886319c12e826502a60dfc6c890091d2603ec18a800b1dfa18542a8835506ae0f3415c84211b31026e18b8079062e31a42758317040230ec54983ed00aa31a41058c65172e08ec6358235080a1af435a84a10d82432c637876321ad01565cb8c651526047c00b898f1326002c1bb815104620aec35e86b50d7244dc37a871d0d823a74633818506d63f7c04d80c506fe01ec002845301ee388418a815306ae3f6402a86110f690e162218f6686f31464005836b046618543ae86d486ef1f0c81c800a86d71f0c6e8800a86cf27bc6c542018832080218dc23112961af435c86f51d3a0a6e72a829a84030c6c100836706d60ddc03a8b93104213ac5ce437784020c6c1b3836b00ea005427584e108260dd41bb83790aae20844cf89a11b16285c36186b7008a03ec43c8e9907fa0f7a1bcc41307da077c628898b004236ec35a89c51d321b04626805308550dde1bb882112ba30444a54377802a108c4dc437598722084621436b85e20184410836989d631aa1b3c07706ce01cc5cb4367863613ac1b3831b00e631ac10080170846002c14181f9132a104c7358dbb0d6a1b0411d8e991d710d9e03b807318750a6e00b829a8637080418d89af002e0d9c1b48c4f133a2e6c4cd82630aae359c41086c318fe1adc2728045142e03ec43a810486d3080418d89af06ce005c1b78c4f17363174131811d1d4d0d9e03a8060863701cc03b8c6885a708dc02241b9826a063400582cf04f2044c15d83a103721f8a13cc13500160b3c13c424d80e209340474067895e019a126c00704e106e68229102800f01bc00340df86ce0272003c41309c21064275806d01be001a0cfc15f1839037e7dd800b074203445088a0d179a1724063811306d60da41268c20800f104c270841909d60fb40fc89c31756335c2e480c719163aac5d589c303f23eec74c82cf00160aec08980970daa1b3437a871d0d82358489590d5000e00240dc83450c3a037c5ff81350b6a0c9c3c98173033e40c206fc15700aa39f406f427185a60c6c138436b8742055c0808369928e2d5a1a3c4af188d0c6e18d806f1f9a002c27880d11a650c6e036806f19a90b4e138806d047b01bc11e919d001626bc66a83a108322f2c063801902260aec1698d95183d0b4e0ab807d05a508f60378cd51a66034419b41b3818e06ca047c08f09de0c6a047c08f14ba01c411e8ab5068e13ac56e434795be2a9c1a3836b15b50d1e56f8add154e15f41318acf13520dd4571431b811e2b7211ec08f00ee2b3a047c071011e08f4277831a864b131488f431b86362982145c15f05150c6e278831b00ee2f145af8bc508322ae45768ae514ea098c2be815f083e031c3d38881033e205a18dc077064a15342d484c5030e0fb420c8413122e2ae45768ae501ce0344257841f0c3a2b1c854831a864b15342d48187017b13141f784471c32104c073863f017a1262145c157150d08f60478071068e0c94275823d14ae298c2be8a5511e623c4192818d0a9a0f9420c8a4f0826031c735828b14be2d7c257841f0dc629441b28a670c6e1c7c52c8137064221e48188493105a3e443d543658b421314465428b91e623c44e2423d864a13ac11e83250826138414590a706ca0da42bf857d15e50da61b4891b123236321b4d0a704c608a41b5836915d60dd61d38f7e86d3111c25d888b1c32061c6d8436584c623fc47e8aad004214642be855b125a449a145c4130832098c1f78b5f05160d942bf857d15e629dc79484c5083e031c0af84af0f4a21fc0cf881486cb0fbc1ed83d906d23ca420f836486d308a41b4836b9d6634521b4c51904c62444489802101a217242ad89e70c420c7c31a86068517098c1f688ff11fa2ab45358aa9004203442e485190afa12bc20f86e3154618842ad821314f908f655d818d083229b4063823d0af215ec5e28345156e3dcc5af84c502be12bc145423d864a))) (q (q (ReplayFast.packedGroup 6 0x1b6a09fc121096a001408c81df082e39cc09f83ef08a636c437c89d304d707944dc413f83be33a44e581e506d2339a090c4b5000a077c4e18cd7191614646dd86db19aa1ad435d8bff027e35f4669844f077502064dc87e70c2a048415d80810a7d09361f78f248473012c22d824c84430014673421f822237c40af86bb0dd62fea101c4f109de35120f6c31b13cd04f60978099027902de09b83ad016e023443440b7816e45220d2c4e10b72106c20590ae828b0dac655413d8476021437c90e11a3e04bc18e83dd08aa09ac078821f05d635d207ac4b9096a34a2065c23b1a050016002807709de13c469981bf04720eac09e84b501ea0464101854d0a321b6c0d28c1f0d7a1ad425086c1218e34dc0df82391f0e0af4504828303f2080c7d68d6704ba40ec4e8800b019615e40a2413d89de348c07a83ab07da008409e41a59be2010c5e582371f32002a09eca09027a37c420c8bca827b1ad436081a500a104ee11d9140800b01dc002409f88a60d3a002c0f5000a04ec1e6801707560fb42a684eb03da349425a8cfb0d6a1b046b0874b18420dac275801719f61ad43608d610e96308404286bb0dd61af438e81191422082c14181f90042359c0bb896704ba054c69690091c42113c793831d001608c415c8d3b0b46088409e82a5005a085404f436b802e349467d86bb0dd61ae474e84b5023200f45e680c71b963d8c0cb836b00f610f460541ed827600141e681ed01ea0eac6dd86bb1afa1bac35a86c10d7a128411a851909d6082c14181f9063200e42a683b3010a0f4426683db023212d41c3813f1a6228142d18221017e41cc0a9843d21ce03e419386530da10f6e8758d2087a303d41d583190a9a114c79386f90016407485e83d1096a3ea21e8c08504160a0c0fc89fd1a5202fc2d181531b2204f406680d5005a3c4404f413d878604f47ba43b381ea0eac6dd86b50d8245f435d8d7d183612d41c38d67184a097468b83b283db0f3410583db063203d41d583f91b761ae474e86b5046a146401e854d07a20fec1c3813f1a622f2425a80c706d60c740f643fb9a42057c05f43db879a0c6407a83ab07f2082c1ed83d087f3044466543db8c0636ec35d8d7d0d6a1b0411a83d7178e12d405f8d6702a6097474983b287af36ec35c8e9d0d6a1b0411a803d018e02fc6b3815304ba3a4c0058151225e01ec71043d181ea0eac6dd86b50d8245f435c8e9d007a306c5c683871ace031c612836b04ba345a1e6cca501ea0eac25a811907da13ac65585190db62fe41e683d106fa329a1e8c4530df20f3e0f2800a879b12d408c80ef17460f1e67d8f630d721aec21e83bf9d3a1bac6be834e8277001469180f5075626bc00b8cfb0d6a1b041f68d610e96307c504828303f20efc69983c71ace097409d8ec5064e1c521e3c0171a4633ec35d86eb0d723a7425a8119007a2f2c10080c708a6065c494836a877f03d41d5801719f61ad436083ed1ac21d2c60f86bb1afa1bac35c8e9d096a046428c813f1a56114c1a78bcb07771be41d9cfa900150d3e25a80c721d2372c0cb8339801601ec60543018dd6095210ec0211a3636ea0d3c0c70635001603b8004807f0054781400581ea0eac1f68005007e13ac20c80171796031c7818c1f1d6a0c6c005403f87da03d41d58005007e03fc0888117001610645c68bcd036e35946dd403f81ea0fb41d58005083203d41d58319009615340d383b30602104c105823b002e0a0c0fc854d007e0ee435e8519046a128429d853f0af218248728e991cd60d3c18f8505043a0ce48ac430184760c747e283ad0f0e04dc1808011011202e4135862108de189c10f856303110ee67818c20876734cc11a80bf220e0eca0d3c0f5002e0a0c0fc83ab0632002c1d882310d7a1ad435c84a10dea1b0474e8413041e2f344ad8bcb004245f46b38177217a3a642708e6b1dfe2e3412e815317a2285c1938bc921f640fc0d343b393d6307a002c28303f226b44d7841901de2e8c27084130222031c50b85c9007e1ae474e8f09012a2fe403d8005064e3fec78043b18016408442443ab80ee0eaa1d7c4f1009d0eae07a803d0096013c1d1c31905890e3e1a0800a858b13bc63442699e7e27ca0edd037001503d603b81db04d20c64025806d011e2a4c25a806d1216080c1f6823909e206fc82b82c520562b5400580f515050df601c8e2c83b701dc0ed4379a26641220edc1db06f209a207ac51901e90de6025837d00da013c552806d09d62b5428c890b050607e41f6802106f20e3c73b8a82871f277c3618bb886f301b42758ad50016146430a8233096a2bfa134c07704d213bc1be426980ee09a21b8c3ed007214640a08c0d13cd09a60ed826900da2632134c06d15aa01b4025804f154a29c422d80c7048a2b641bc8115003212d42a6888915062b4c18e820b03d9091608a81e38a3215ec0f141ed8476168c68b83b704ba09a46b385050d860ce4723914506e1078e3068f3b0e8e128429b41db809601b404741d7848a3e2c6c481bf071e078c140905703b60b5c0f680a303ad06a629282451f1636240df8ef5071e06a2148c5791b7a00c2104c2630a3215f4104853d05220a4c7a487850be50e6e28c85588617115c1854393895e41220fdc3ed03f50e360c6866a871704b44564387802e2ef21a0c1211b990ad61a082b486ef) (ReplayFast.packedGroup 6 0x12c27580e9011e116c27889af14ea2b945e98019194503a6025854d000a02f427584f101d2362c4d786c3002e089c35b804502222efc07f810f171d03a600280bd09d6069205ec37b009604840b283ef0c0602f4047845b0b72106c2e384070816059c12a8aed0096023c25a826307da14642be80e906f200842ad8ac7151218d40df824111860c7481d84a319ca141a0b3c37b009602f40478165024213bc4d4816714ee2bcc6c580c7022a3c1484a41678096023c6c586c31b5e35ac8638229155d02f60b2837b024200142a6882102ce087412a8d45147602f212ac60307de32f210ec37b024205940b3882109de362c36186b70d9e087400a80c702223c0c04a804500f60d5c1708aa6843b257c4b089c517a9059e410821d02ce362a10ec4ef1b161b0c35b8f510439068e0638db721290596090804b02ca023c4108d8b0d861b1c35b86eb0346353412a8bdc8347008427781a309aa08767e48ba683472f6465b801502223c720b2c121096a068c10e816515c9087609081a307da13bc10e85191b160df43618aa91b5e3cb210ec4b51e52059620f8164834739cc4108367196e13bc6a64121824200140ef837b0a9a068c10e83ef0c060f7c8c78265017b2f1405e85a884cb001466f421d8096068c0478121000a06965d880c7022200847858ce68347048400281df06f6153422d81a307de465427483c90c06106c27f85df07be102c0df85170026006c55c81c707de12d41f68119034a00540638f5119923c0435a86bb02ba1b046bb86eb1afa014426085e7033a119c13285d7054d06960028bb08347001455c8e7319cd04861bd84ef000a077c0258121011e06941f789a90c060f7c1a28517043a12ec0d1421d99c22eb4646857b10a50696277800503be0fb40d28413043a0054063811100423c0c7858c0319d2272c6478e6b1b760c6c29786b51372014e3608052843b2ecc5d7821d174108e68b28dba834b08e45d6412186f6001427081df08b60f2420d85df081204844d48599068a145c0d28a6d048a2aea0d2c9a9068a13bc08c86db004206945d98387174106964d4834507de116c0ef83ed0a9a00547a88f010d7a054c25084a3218e3cbc0d28c068243001409f8005096a13bc1f68e73023233a46478baf02420dc211cc0c7022200847858cdc8243048409fcf730d622ada090c45b09de077c7398119049a323c18e8021002e25a40d240c5a21a0a04035c2e505aa0362026c04d00de048409f806b047213c402580c5011d08e6275813e80d7048409f806b009905961f6815f02ca34520fdc119074208ac0d88fcf0d7a1aec6fb86eb09d901ae002854d0096075c27284eb00d603145638917122a182c6c58d1f0d8e2a243a789b11fea2b92035c4eb00d6031448b891518aa2b92026c13f024207ec01e84eb09e208e469189db0016046c1d08263096a01342758739183d07ee09f812103f613ac129c4191a4507ee27584f115a626bc6c581191aca0e7a09fc13f00de04fc090804b03f6023c12984ef0579094e02581fb011e0c6412982bd904210646a2425388322a9c20b8821144a32cc5138e6b04a6444473b8e4a84a7005c02286b51fea1b0468a8d4083f707ec27784e9082e094c25a80050632153402581bf01e2090482b85cd22d63bd40738517147a0fb4410837911ed094e129895d00d628f46a68a3b1375094e0748821158d07ee00281fb1b36463c27984db04a60af40628aec857b12d41f6851910420de4544837d21de2b92129c54d0096096c10d8e6f1abe3df428541fb896a07ec12984e1082e12d418c804b01e20af448c891b1cd63fd44da8f28857b39cc15e8157209239645ab42bd92fe26046188ff51cd503c6042812f063a026466682eb05ce03c2129c1fb06ae25741d0806b04c6362c7bf86c30afe1adc7e78f2913522bca0fdc3ed0a320de41298821082e0af453e88f511ee08a47358d6b1fea1d5c543873303f50af637c843d0619094e1ab8d0c827f0dec09082bd04a6002c09f841901a2349209fc253001612d41d584ef027d0af61bd803d024208e415e8d2501a20eea15ec005063212d41e683b3057a04b402482230776098c1d08f7e87670ecc1e6c3ab0777216400543ab84c60eaa1d9c417009604b404c8085025a2164764800b1cd603a450843ab874203a47ca8c2086f70014025831900f10af62a6837a827f04a409f800a854b040c08c8a8284432fe41cf8a82833f055c0cf413f81d234ca090c12100de09dc09f806f024104fe0908221000a04fa110c00519ae12d428c83ed19aa270c0ef84e10c160de45ff812d1da50486090822109d60a92110c121000a08842758ab88443048411082bc86d70fbc6b64221800a39cc110836983be093462a8a7b12d909367398a7b18050886275824d04410af60908277800a1a12090c00500960484047813f04ee13bc152c0050832337a13bc1df0832105c67089c7191a337c6dd8e6b0d6a3fd436090eb19b904fe20c8cd0824312d400281df07da048455d8ab31206146420b837914fe291c00283ed06fa2ada090c005024204fc1b484ef0a321b6c602413f800a048423e8119096a00140ef813f13a613a420b85c91ce63fd4674413f83ca09da090c121000a04fc20b8e73054a3fd415e836994f6301a15ec1df0a321b6c4b68e6b18090a966748c030a32)) (q (ReplayFast.packedGroup 6 0x3407781f9000a001c66c8bab138604446f886b50d721aec0108f030d823a743758d7d1dfe2ffc6698453069e3adc6684007801a03bc0fc800700123c0c60f400981de00141058009004e163c872801d022237c435a86bb0d821bac4478f031ace306c60e825d07e6138420985c90a4e3ec200ecf03171900260778039096a046467d86b50d721aec3608e9d0dd60f9c0108a7b1ace0aac00e8b8d12ea2fe40638dcb046a067400481fc8123001453d8c22800f00340fc80910196103c00380cb01de002c810823705a61af435a86b90dea1b0474e80211dfe348c29580d11df6083c65340d1978e3bec5e440cb800a2f3c6568d27018e37c411a86bd0d6a1ae437a86c11d3a0a6c0db800a812307e40068007001e01c4207800a801f001469a4007800e082c007858f21ca03bc295840f0016408416986b50d82008477f8091089e3bec65283d7178d02465e481a7194d003e0778005179e32b469380c7022237c411a80bf0d72054c18d8e9d0016025409b8cfe800f082c07780710016103c67d86bb1afa1bac35c8e9d0d6a1b0408c84b5007a00145e780c716763d8c6e581771ace34bc79d843d00f6054c12e8d3d1c42001c86b400d801a34cc006800f19aa2a0400280cb184629ec04840cb800a285481a800b00e20242007c00d19aa094c00781f90232032c6dd8043135a088c11b83d319ee002c0e2831f0c15032e00781f90d6a3584025852b04de01c400590c9027a08ec06581c519ee0c547d389770c15003e0028cad001e024620c8d26804f3c0c611400f9b761aec37586bd0dea1ad411a8091000a012c25a811920c6079430686130016003c09e8c22801f04646b0801702ae3e9c0ff8199057e0742006c1f9000a003469c8cd709de10646928a7b1842021408c802107ce163c5088cab002e33ec4b38f010d7a1ad435d8d2d02a61c7436086eb089e439c6b3800b04ba08c415c8f5f1a75003627781f9001a270c6458419002e334478183e7004204645ff89671e0201c466981531372113c873400d8416106401380c3006a003c00680e9041610640618035001a163c00786b50d821af439b852b04de086c86482230016045c03883fb0b262fc40bb80f51a5218d40c884390c1e1a02006c01b000a32b469380171b760f9c53d86b512ce308c3608d2f001a01c4097800a804f03440168026821704f4005402781a2035406681f9004e1064105858f21ca317c17682510016045c11b807107f6192c5f840d183f2009c20c820b006a003c06880e99b7632947fc8fce81a3082c01a800f03f2009c20c86bb0dd643241e9800b0446045c03883fb0b2603d464f8d2880e3045c027c4b503c9009e20c8005142a32b46938dbb096a046435d86eb032e0a5c0a9815f184634bc22790e7079d001e6e5807b08b612d40a8819706be3fea002c007004e012c0028071007a0eba013c319000e012c0028071007a013c27780e9104231fa002c0070632009c002806f031d0016002802700de001c1d14005804e01bc18c8005000e009c0688c6b02ca30ea068c06f1891009e0258007009e13c418c8027000e0dfc068804b0216013a013c0070096013c18c813301a206fc22d84ef09d216e420d85c70816004c00d802702ce048c18e88c32076141c857412382462a420b3c00706320cac0918a98826704cc0378167000e0c640c7c4eb18d1059e18c8007026603a4635857d132a264422d8859001614243a286150eae1b040b3837f131223320b3c12d010a3b246b7860b02bb006c74a4133800e012c02780050a9a075c18c800701d2012c027815d06fe042e0998557021a042a0aec319000e03a4025804f037e04a4285801b024604ce2778a988247116c1f680390aae35bc36186c90d6e36bc6fb87670086048c88882090a32375a074c007000a0c64624806f01a3001c025804f0632001400384ef189d02f607f81111715020672f8285015501360428f2705020ba40f44001822a031c55580011945001e003804d0101027e7548fef0681020603780bc800f013405e8005000e09dc2758bcb09e208f469180c7096a0acc6c589af183e1b0c3df86cf071d001e074804d017a012c04080071796027c1388d22813f0fb404f802122a234cc60f80d12016002a04fc11507da00846c591511a6626bc36186c7183e006472386cf0dd6027a003c04d010202f4277800709c216e420d85c70816059c6c586c30d9e04cc6928ca501a2371c0059037183504ce6c586c70dd61b243b386c30d9e36bc7238021018e098c1f684b5022a45447548467032e067404b800b02a605740c78c2102660cfa0c7c57d073635ac0e784f704520a9a0b3cbcd1746059628c857d1b1608a42ba4081817a00145d58cd719aa1464063800507da13bc645800719a212d40408379024340dc5ff40e9809a03a427584f11796031c05e8005047a348c25a811500422d4c69540e9809a02f400283190a9a03a41318291024216ac0188657074e12e4268839711620e3431a85ef1f76063a090c04d01d2153414880bd063213bc00384cd0836101c0108d8b0d86043c0908d25194a34840688229095e107c005824710a9048606384b5022a2aac69682cb194d043e5e489b5178d03a605e80051756334c66a800509de322c003801919a2045465140bd86f602f407483ef0c0635e2074c0bd0632) (ReplayFast.packedGroup 6 0x30720e8c3a11836055c8be86c70dd63a7c82840498002043c00382830096069c09680490132073c0058ef7074213340ae838b08ae18c40e8811b0fda1ff452086150f76057c69641d193fa3fdc69141cf800221640d3c1a7000d072680087410a91067e06a85e5041a0b0c1da8312821f10640004031845e27aa000c10f00de043c0188001033e29dc5ec81c91ce62f520e4c001033e043c0b38bdc833f043c099810f0002001c0918c1508d23a8c53a822f13d62e3a087c001021e2f2c1f9895912b63cd2087c001021e00045e4800707d6057c2578959179a256c20f817717961b0c36384ef09c236bc3a78413174620cc4d88acd0916187c1148b8d07aa18d429f86091c91002608a84b5018e3d8c6648f510012110435d81c70dd635f484a819d0a02119a0a2c79b0f2e10bc3ce90190eca1e54146878e8063180c60a400180020fcc3018e38803b045400a81450875000600e8031026634940008d2c82bb12bc25a8d2080630074063800702ba01bc0cf84af02be02f407d8049044600c20cfc0c71a4212d408a80cf1ed20acc60e415d803a001c09981a6828b1ae41df86ba803b0074037801d07e205740918145034a3a8a0a2caed007e30d200ec15d003a1da401083e7141a2844063804b1a5a12bc20f8f0b1a661b8c08984ef09c230840058413028a172200ec0c715aa005408880211e063c2c00e8c2082bb0574037815d07e239940ae8167033d06de0af841f1009067e0ae800702462afc0bb86c30d6e1b7421d8a891e3e2b920aec769000e069c0db84ef02ba067c0bb86c30d9e07246538dc7183907260cf81770d861b74063828300623c7c7558bf882bb13bc20980c700960ea47e5822300622814653815d1cd500c601083e7095e057c20f8eff0d861b1c6d786eb0e9e424c243803107aa13e20dbc0c707ce008469584af083e3c2c371811303b6307a0d3c283009601e20d2c4691c710646488891301cd05760dc81458c420c2a067c3a120e900e61d3860d209d001e0678007007204fe002806f19b100e6003806f00721da4067803919a6120420f802107d6057c25789c303be031c3718bff02ee3c2c66a86c7022613843a7800b082620cc2458e6b2236084a003c039019e001c5598005157a059c55c413984f232b2067c06d019e001c002807715ad033e0368039083201dc0038a71018e00e448581f915a6138420984ef1cd6149c552801911122a0c3bd883315a2057c65180cf01f6160c0054039800e00e409c8cd100de2ad209cc039027e04e466a800519b20fcc4e181df1e6904fe0378039000e001455e8145027e0fc40ef8903082e149c1ef844f157105160028abd0267106c093c409182900e6003803900ee01b45674039800e00e403b806d15a900e6036800700ee09d4003800515ae2a040038ad30072001c0fc800515ae2a942c9890b089e001456b820b096a2b64269860d028a049c099817701861b0c03f8e47170a119c54180fb17823d547ba4145801618cc11983a510be0a8445a4133824e02f420782a4824f054c0ab90e7150500e60038039000a2a0456b40bd9e0e05da01cc00714e2001456b84b5154a050400580c70566103c5414007800e00e405e8ce1000a33cc4e981df08323adc5d9821f19d102f601c8007000a33cc7398ce914f63bdc603400780ee001a01cc00702660fc401c81f900ee02f40ae812709de13a40a28833007e254a093c007007204cc05e815701fe01dc1f8804b024e42b41a284b902ce463c77d83df030611a423687ba82cf3a8c0b2c4691829057603b8419024e13bc0a2ca7b19bd049e03b8a7b024e323205ec07703f225b40a280bd171637c410f86bb180635f47568eb7068a3cec600414580ee25b40fc83f10832105c60083630a4e12d473983df180610f42288f6f01ce08d45fb4133807204cc0038005028a031c00a8df10d723a747848077181104ce00381f9000a106420b813300ee275c67180e71fea0932099c0070832001403b8c0906c6338c64a84b508860bfa05bca7b1a8500e60038039016e01dc0ae813309de048c66f41338246057403b83f103f232345d685b92326465411a8dbb018e044410f900f1d461af435d8cdd07be129425086eb1d5a145c29d819d02660d120aec1f908b616e48c9813da01e305205bc039000e001405b84ef00ee33ba05bc00703f20014025813d028a031c6f8821f0d7a1ae437a8e9d02ba05948c7836b19d602dc0684165882607e403b84e113ae325467585c9046a0a6c1f784bb1e9e42a44dc415d80ee338a0a2c00500ee2ed209ec007000a116c25a81191ce6465403b8c9519d608d44d481c920c504ce33a853e8247113460a40ef9b72010a068cbdb03da32e201cc00701a200e2074c43d055d034603b841909de337c27481f9096a04640f289b9139e375201cc039000e0fc40fc808500ee106420b80d1191a271c6dd8f0f0a4e1ad466e83df0d82403c0ae8efe81a3001c03b804b096a04640f28e731372032c8c7836b19cd032e27080f08073001c002803903f21064274807713ae338c6ea84b5023209aa01cc007000a106403b8c9519c608d425a811903ca0abc19989b8801b04642018e731e763ea41344007801a001c5e6801507722f3408880c7000a34e40108f0b003b3bdc696400988b60512003c00708fa2a04277800e800f)))) (q (q (q (ReplayFast.packedGroup 6 0xc7481d840b080e343c07c89a902a604f62b184a5017902c681b80050002004400380b101b2031c09685b92326106c2e3840b017a054c18e90ae825b12bc25a8d4281b3403408a8ae0816300145eb8be114f22f6c11782108023006c0378419002100c657484af102213142008af50b02204a008c001000e0014008839d006202c40968be0816300c4000800501622bc401f8c368163001400080310092031c008839d0036001c02580d88063004400d8001000e0a0c1928031064a04dc226915507de12ec1b5833d1c320c1c20384d910dd00c63ac804b10523f12008c01b0002001c002804b00222bc45f0801500623c0c61b403197c2031c5788111064a00c41d38d548023006c0008007000a0044058896312ca2e4453c80ff1eba1ad43bf89c517b502c600d80010096031c09e83ef088e06040a38df1002a1ae474e8f09000a02c20a3c04b00360fbc2238181000202ba09ec005000201240038081027208bc05f4139800a01240638a8b068e2ba2096cb9114f2055c07f8f5d0d761bac76140d981120fbc2238181015e37c435d86eb032a055c058c983138902be002808d923a2712044c0490102065437386e50d6e10ec545877f15d102060ab815f1865012608880fd1515004600d8001000e00148aa844d026e00440638049074e0c9457a8a4d043e37c400a8d530d720fbc25d836b067a3a7418385f9080e1724088809512a201ec74a4011826e455402589651f8a0c741d68011011202344348189072a384a024c13722aa006c00080070506001402580c70062044448f804909760cf43138af509721604458887910d90126000800515d212bc0af89e9033500c609b82830f2a446401980c501b219cc18884010279006e0008007050600140258d39003601246938031096a002c1cc81911a5e2f3c04081cf010a02c40968e3c81030a0c03c4049803600040038283000a012c024800b078a185c0d380af028e33f40408c23072204a469784bd02e61a1c6e4849c810311340428bc1010102be0d38005000234e40038049001608b400d82830c2e2f3c88180c7022605d461181350f22090c09c401b800a000469c80070036002c1d0822d015e349c25a811b0732185469781a7143606445e781b7039f072461141b788a63c6419386308323046c25a80c7019d02be00280011a72001c00d800b07420a0c05785ad1a7a12e46de860f071a11bc45f40af834e001c00d800b074200140008a13142a0a0c02580af1846055c08081291a5e12f40ba8bcf028e1edc44f8c190c3a0ca420a90b082eb04040ab83a1018e27a40ca40af834e001c00d800b074200140008a13142a012c2268135015e3c6c7158bc1177633f4042821502ea12f4285841513f600b472d8de1013902be0d38135000a0004003801b00160e84141804b179e031c089879500664114062867301b216ac18287e30576081c656401b800e0a0c025801b006300140008d27015e308c018849710b22f3a018c005000200c2057c0050002349c81b8005000234e40038ad7045e0844697845321de00745e740319a72001c0188ad68093001c141804b00373eec03c4001809201bc00d80af00920004003828308323ab466383c51dee053c5148c150a56064475187ed0bce10cc3f8419187e21004246848f0fd615b42178da30fe104f63f884330fd903ae2c685611cd5006e024806f000e0a0c057801b04b60d5c02480010832105c09e80eb15ce07f46a040eb93ce0fc40c884b5023607940f680cb1222244c29380eb07bd064656d8a21143e27ac6138c151b0634fa09ec007015e2d7c141801b04b60d5c09e819112b904f60038001015e2d7c20c82830036096c1ab813d03230e8402581b7083e2904426413d82be26d456182391935006e024806f0092006c000841909d2080c4da8ae7146628d409e820880370004057804907e207fc05780490002001c2778419082e30540df843d0036064414f82ae832307b422b89b50321006e274801b1442287c56d900f039d006e257815f003630a40e783811585006e0af843d0a16006c77f86c70e9e2b320ffc243037e393471c812d069904a60ab8382821f3f3c5a889e681970a0c1d0861502361f443ec86970fa902be0008859025212d40248001000e012c0878119019607fc53d897f13023054057843d17fa089c7b7420994f630c20ffc22f03fb2924157410f8002012409484b5021e07fc0f6858d09c207f447a8e7083ff12d454481fda0923f0439f41ed896a0a2c0f680a9a09202a439f41ed936a2a1a0f4c52b1c5e0ac405741d782062e143a085a48253012400080070832043c0948adf144e28946158e4b22fa1b0c35b80af154e32cc00b80448253001c0008049021e106409481cf0b1a13840eb803112f239c20ebc049000e000420c810f0252073c2708ea3045e105c1f8804b030610942678b5b033e27ac4bd89790c1607466ee8760839f08bc4f58c2882531064542890f121a45f4363874f13622b6c60a844f15b9043e02580cb9dee04bc04c80cb010a3d542f6841707e21094094918f09e616dc74a84d71cb600b43d484010e1d01260878001000e01240e7800b1312069c0e884b503ae30840ab84430a920f9c2c441d7801608b41cc81d707e6361471c843d1c4a1d24376854912e625dc7fb8c1e83af012c0c184cd0e42) (ReplayFast.packedGroup 6 0x93c0058015076208c435e86b90dea3a7410740899426285489086290922104c6b48f12809b2b5c48f891d0a420daa008c00109d6001c002801109e210640188bdb018e3ad40684031800a057c0bb8bdf06021b1a00dc4eb001d004600084eb000e00360028aee800f000428f802f07e20f7c22a844d000e1ce420d40078002003477c800709d624547398a30801b0004275851f005e0fc41ef844d1446001e28f802f07e20bcc1de8258800303640088001000e0014006801b00620a7c02680891a9230dc25a815702e21b9c2a44089800e00140008011001a006c018829f009a28a402186bb0dd6022425a817a811300142a481e5185901366848655182d00c60028af115c22a2c56584b50391006e20c8031001a004400d8001000e0a0c002804b0296013480380890742023404e8be1186e031c0ab878d07221e5204ec0070002006c008800d0062013414f8005200e052c19e860900861af425090971789023625d844707de1c5c05a849a81132f0c60b895d00ff031c21d80150d723a74784404d8976111c1f78e19015d00c600680110002001c026841900610136002895d186e04a46a84031801a00440008007000a013425789e717b60e840638088805b001409c8a78801b004400d8001000e0014016809d07de114c018807f010a023414f8775001a3524521895d096a3f3c35e86bb0e3a1bac15c8e831aaa054c260900909360c9c20389510a1607142ef400d800a023414f80430d7a1aec250871d1afa00341d080a502a602fa052c45307de00148048e1b05620c5445083550c2a352c19384c10936101c4a887150a1500361f780051a1212d4006836b0af23fc2046caf115c22b2c25a8615045a046c233811b07421d1c3a4871d0dda0d541778f9a80ff023414f807f1a922f844ae84b51f9e36dc754407f8df6054423c80430d7a1aec38e86eb014a0e8405484b9096a352c5eb80c70f221e540ca89a9053a054c03f8e2081530e8437d8ea91d062f5c0a9861520d602b2052cd09178612d485580c704d21e62046caf115c22b2c0c88a788063006c04e804b011a04c4018408d800e0044002800100360274046829f06d612ec22983ef200e02945f08a4312ba031c00a83a1008a1aec375819502a63efc24d85ff09b2177a052c00500220004003801b013a0234803829f06d6145c02186bd094213e45e2408d87de114c25d8e19011902760088001000e0014052809d053e1dd405480ab1a9208446a840ab800a04b402186bb0dd635f4741815f1f52350a054c005021e342204ecaf1013a2b82052c02d0022012c0528085026238ac40f80ab105a02ec16481d3006902960008005014a2bc45f08d51018e12bc05840a5802200040038005009a12bc5ed89e715d228e451b80c7022610ec00a83a10d721aec74e86eb032a054c20980d1012a039c274807b01c101360088001000e0014026829f200e02a402180c70d762f0c5ed86eb09bd01360088001000e001453c8acb15d2044c490402d802200040038005018600b422d84b5009a02f40528af112ba444414f89b71f9d029604284b508b6030c066829f0eea03bc0a980a51c41033625a8acb0236033a05ec0110002001c00280bd013a2bc205ec4b508b600440008007000a0a7c7e782110d76279c37583a10eea067204ecacb07322ba2026c4b508b6004400d8001000e0a0c02580c50cf61acc0a88033028d00b60618011003600040038283000a012c0168085019a035404e8a2b15c228bc09e8d090eea0e8402186bb0dd606740ca812d02a60134804832305da07040f081f113a10276098881f00630264187402d8022006c00080070506001402580c50cf600b4515813d1a12054437d83a1017a096c019814709de13a41e485df1b0e129404e402d803611340168dff00620fbc25d8e19138900c600d80070506004433d80c3000200140258257006202c425284af13ce0e8406884ef1b3a361c04e40b180220004003829f0153001480380ef0086057c35d8bdb13ce1bac7544031800a2bc45658ae90742057c01840118162216407880b10022006c0008007000a05ec0548a7b000a260c61b8985045e084461983ef082e03a46d840a9800a001c000801101e205ec5458157096a02a20bdcae1027a27ac616417582ea040c08c8a8a82eb448c5704173823203ba0a3c67308021fb43ee82870f8d03c6058812f010a0004003828300960c7473f814717de03c20a3c39518c60ba41404145810a04bc7aa8099063a03c473f85b7038a2fbc1ca9022817b1f443e58033050e1f02058c011016202f406cc06f003502f60008007000a02f45eb8f4d17c229e45c8822f04c102f600080050bd2053400d80070096031c05e806b0836101c3cb842d0f3210040a2406b87de1c5c1e486030836101c251849b098201ac32740bd800200142f480c7010204b405e40b1a06e02c4008801b0002001c00280d917ae2f8453c90ab17c626a45ef413d9a9208bc57040d9800200440a380b10036001c00280d9018e114c141804b06d60f2420d831d0816101c1e180f902a605ec140903b232a26a409e41478162114c00d83ef0022000400380050186051c5eb8be114f212d408c90ab045e03bc5f18153063a130407c80b90935051e058804b0002001c14180c50186114c008801b000a03641b583c90836)) (q (ReplayFast.packedGroup 6 0x13c02ac05d1319013e005901d00be002c02a8c49009e335a02ac29f0016010c35e86b50d7612843758081096a3e6c0a982fd00aa01c469c405580460e8425a8745011a0154281408d8e6200dc1488d2d036210fc71a841f03090206636874518d5017e01e805f02a2020462480899756005425a8df116763d8c35c8cd308863a740b78bfe8103002c115805f203a010c35d86eb031e12d4754806b89d62f2a02fc685004637fc005901d0456010c35d86eb031e12d424a815309d6017c28581c51412021471b90ae80bf017c1fa80e91af1017e80a82ae80ab09740fd405380f6385a028ceb5001501360a2819f030611645ad85c103a1012e295821b1c4e096c18f831d1c51012611d8cf68083413479d403f82062e3201cc119198900c6117836c805b12dc01c4027874218541aa4021826e0c74480401b8af2160400f40118cae0762006c11f1afe1012003c16b050607e404d4001800e01d40004007800e0184000400780e60002002c60d09660e22000c001000a003400384eb1901001e0068001000a31b4003806f1539001e0008005001a32146408c6d09de3114003807718a608a44d189a518ee005c7c086bd0d6a12844ee8c87135231f416d9105226e31841bf8e77173d003600680010a56305400884eb13360fc417983bd09d61024789860103dd0046006806f000e003460a843d0a560fc4000804b0022006c01380210aae00b42c68ea3077a12947b780fb021a0dfc04c8d82805b155c1f884f3135e31fc26b8fc90d7a1ad425086c113ba359c641825d0b2215c2010c001001a305420483f1009623ec47c8a9b153200842c6844f01d6360c5af8183152e3d3c1bf841f02c23a2c40d8533102d009e4cc8997152a31d46398c3d1b76113c6c180210d6a31c4370837e803710f403b81f913162a3c6288c4b1872313c11a8ea31b0612941b18f6e8023001c0068c150812106c00084ef09d2004454c899d1336155c0f48d7b201e304c63c805f06fd004600680770002313a007c8c30b850036003800118ca0034007802f18d613bc61d8c49045213844ca89911af6319c2ca81d918dd003e0368011001e00040038c65152600bc63589951322006c624800d09de30ec7e486b50d7614ac3608d7d1ace0974013837f1bd63984637402789c23c54305401b801e0fcc0008007152600bc63589951322003422784ef18760f9c0108dbb0d6a1b04395817702a6164c6c084d31fd10046000800718ca2e5c549811f002a003c4ca8991002231247a885570d6a1ae405f83e700421b0474e815300a2097463484ef089e30ec02a801b070a0dfa00dc31d11210046000800718ca2a4c5cb811f001e00bc635800d09de30ec1f3823500aa164c207823b18de134c0a684b30fa9003e02580790002001c6328c67087e129c549802f18d600342778c3b0042005c0698be51ae6002a003c00f00020014636806f000d003e3b48419000e01bc00780070002012c4c8899518ce2e5c2778c3b082639ac008837f020e0cda008c1351d920c9c19d9032801f001c000806f18d1001e0028001000e31b44d189a5138a00140008007153a268c4d28c7d07d6003c62985570832104c5cf8015190213bc6228041055a3bac35a8c6106fe3a64029400f800a0004003807718d9001e000800709d61064277800f02ce0dfc4c88a93132a31ac5cb8c3b046a3bac75b8c66801f104c27084ef0832059c4c88a93132a2e5c61d888d0b9220cc156800b026e160a003c007001e00341f88e650096060c85685e7083200045af8c7900020dfc3c4841f103210cc3ef8b9a801f048c006c00118d1001e54c8001801a01bc000800d00da003c4ed80270022001c0028c231a4e262400584dd19b10036013800109d6003c0088007000a05d400d84f1082e00b400683ef1e7200c40ab803f009a0da40b884430dce0abc2d28227198100fe002891f123a3152018c983130a32c2006c005001a022405b8c32805b001c008802700ee006e0028ad70122349a008c001002213ac00d4011804e000401783f105e6147c0078007002213ac20b81ef0c7a116471c40278832003e013800f000e0014016806f014900b6013800100da012407d800f000e052409f806f000a2f3c611800b018e055c03e83a1032a1b9c367912f049d009e000800700920534007804b09d6009c209846d005a0fbc5e28181030e32c2016c005005a00c4619803f17b501260008ef3000e003c0028049011a02a4000804b083613ac7d68407013a020479c85e700d62f5c53d8b9080d70124063806b0f3a10bc3cb40a9800a02965e78d27092e308a024c0491b8502360138001001e001c00284eb1f5a0294016808d0101029619e8545178902060078007000a012c0c1808116be1ef41e587b8804f003c003800515ae2f3c00a8026813b00145458a79092e2b82046c0491b81003e007800104da00ba00dc02f05e6147c17c83f122f60bdc2b64011899e0be2007c001005e0fc40d282f8800f0004008800709d601bc00740118002001c00884531a26006a026ca2b145e3152008c011000213ac003800509e21394006804d010a0f9c0108089147228dc6a18cb90c16046400b818b1e0102260028e731a8d0136003800109d600140188d4e802300040088419009a0dac2a18bc4809b001c0028001002201345e78f210112) (ReplayFast.packedGroup 6 0x1cc26283450af62d342758b4a80e7000403a8b2115fa031c5e28b49095e01bc52b8b5f083e044437187f5161e1e9423a90a90ba219ec46789b9112e0d0c4544071800224ac0fc807316960fbc25d841300e239aa039c001169201cc1a28b4b00ea2c84257841f16be0d92039c001169212b41f4808b00e62c3c04f80751641027e0008b49083e1b8c20c8afc811700045a4841f0c6e195c2a6883d1cf6236c20088d080e700040378a571692107c25686370cae15347158afd00e626e408e808b0bc60d24326408b8116131c09587fe811700045a4841f16420f140638ea50f4636744574073800238ac57e844d083e18dc32b854d026e40a46cf8f2f017223443fc84c702222c8201dc001007601cc5a3806519a101ce000806300ee2d8201dc0010506153404580730076019404f84ef0121027e00082830a9a00ec04f806500022cdc16f8a5c813f000402e806f16c102460008b6e811700040458b7109d62dba045c08b09d60194692408b80ca348a039c00100e62d840378a5d045e089c5b884f1166d01ce039806501033494117805d159d01ce011822300e608ac113806513f227f40058ca50b9a230c13981bf1f86004c04584e680e701740328ace808f044c15d87e3008e20fa038c5bf08a201c424f849880e31144441405f9de2092c1678aa080ab3a640b485c8803f010c6ae8c5a801b16ac00f400980022dfa003c00700da00ea003c03b001224bc4988b6116d2296c02a8b01002a01c40038b25096a031c0a18b1300be2d9c0068def1669003600a84b5018e050c589811f048a08d45b58405001a0edc35c86091d3a025c15b813a800f01c400480551602296c01d893116c22da40408b67012210fc2218b631626001c0398b348123024404ecb3509de2d92048c037046a101483986b4810300ec038800916c2296c02a8b01125e24c4040832d0b3a2c4a040c4b31bb62daa039c235226e42cc5b14071801201545b4800b14b62c045b081af16ce146430a823708390156004803b00aa01cc085800916c2296c02a805f16ce01c4592407380122d8452d8055164a12d4589805f16ca2d9c5b084ef166a005c11a81cc80ab01cc01dc00916c22da45a280550102018459284b5007602745808061164a2d143df8090807700245b08061164a12d45b48b130076110c02f80ab16cd02065a28b6116d2018459284b5013e2c4c39c8b6710b20204005409f96c2018459284b5168a2da422181af16ce0eec3a28e031c4902765b3808103b50246005809103522cd2048c4b5013d02067d48e030e8901560048b4516c22da452d803700aa01845928081035e2d9c2be822f0a3238247e7800b0d6a43bc71a8b62810300245b48b6100c22c9452d8037168a2c4c221805f16ce41cc35a8f5c80bf00240d7405580122d8452d8b451602047c00a8061164a12d40638f511ec6050c35c86bb087a2c4c74e86eb1b96065c75483388013018c004404f818e005400ec4b502850026030800900ba31946688d27159e013c5e383f9003a349428c857d045e1dba027ccd1159e27f469389f9009e008c285801d1a4a015404e800a80ab08bc80e8538809f33446328acf1a4e306c00e8d250a3215f4052401d89d6348a004c061009e01540048c4919ae12d400e8bab00be04840568cd880bf3124559803f896a031c00a814317fe04541e3401d80aa335c66c804f003a2ffc42c8ebf19a6312428c89c303be2acc01b8119205a322c4fa8235002e3a4200ec859189212d455984430206270c0de82ff1915002602e8061007e015402f80810012024456b801d179d0246030805500be013c040803f001215f428c84b5063a024408a801d12160dd45528229003202a42b2846115a210f40bc80f900f6372c74086d4815308a42be85191561007625a801d1ec50246004857d0a3229c408c822f1bda010a004c0091799007621e801c807f017402a805f010212d401f8ad7179e0cb4611403f80aa017c0278081012215f428c814d007e12d405480c7015e2a0c00a822f14de3d8c66480ef1bfa1aec80a82b702a618243758503033a0e7483e40af896a02b601d844301574124839873e815315f428c8a71171a02961178ded1eb9024625a8bcd18420cb456a408198da31ac5cb85190afa01745498557023e1dba01fc115007d00260048ad480bf0154027901f00be024469c805d15ae2854011809b0102308a04ec1c10249026e08c822f00861aec6be84b520910246027805d00be12d402a901f0046024475f812f063a1be428584cd1cfe070421381251216281408c8099883e1fd2048c05d012202640de84ef1411026615284b501322fe4110822905b902662218099154a08bc7b740998452110c01d857d0a3241cc0b1409180ba12d45088ad5184206f46558017011b089c0e6405f80aa407c0278c6d18d62654011805f06fe020609281c10a15017e02e8a93132a06f461d80170aae043416e804480ab1a1402a805f09d6407c50491a50401017e027805f13b6263202fc04f031e13ac12484f10a4a008c6ff8a090a8e469460f89af1f921aec6be83931a55013e027903d00be013c005808d010212d402e8ad515ae29c43a28e0321d1023602f804f0016020425a805d02362b5456b80d70e8a14642be875b1c0a39446be8ad1004e400418a913b1505020602e8a9280bf))) (q (q (ReplayFast.packedGroup 6 0x25e003805d0132063408984d30c82001c0c980970d2a1ca204bc02f038e001c031832b04b606e4011818d012e03940a782b5014e3b8401a41938c821a7439441138132001c011827f031a018c19581130782397c44a4113831a001c04c802f00c6071c19581930c6618c431e88b9079207dc02e89890372096c0a7832f0fa2044c1984193831a001c0178063012e039402e832b031a26240e381b904b6053c15a87d10faa044e05381930f21025e0038063038e0cac167807902a206e412d82b48033001c02e8419000e018c0dc801915662eac0e786d30d76355a00cc1c7000e018c19581b304b644fc0dc806b02260aec00c80c7012e1b4c74e86bb0dd2011421a8ad083670cac0e382cf000e018c0dc81c1022e005c0e481b305a61af435c84a10dea3a740e78e0f1ad62f2c4ad825f179d073e0038063039e2eaa0e4c1170656071c167802f227e14940e48bab19a60aec25787cd08e2210a0e4c017022e011435c86bb1d3a1bac0e481cf818e3eaa0e4c3a1022e2f242579055204a2e340a9844d06a2194c5af841f08f611c43e941b3865606345e681b319ad07060dc832b031a29c455981b3857606cc1d0867b107d06f612e817e83730cac1b78225156505fe0bf805a800300045aa41b7800224fa0d8c001128106be0008a4e8357000452941a980022c720d3c00116e106960008b14833f0004133419b80022d320cac0011659062e0008b46831300044954185800229720c1c001126d06060008b0a82f70004583417780022c0a0bac00115ed05c60008af882df000457e416b80022d720b4c00114a1059e0008b1a82c7000458b416180022d2a0afc0011279056e0008a5882af0004599414d80022bea0a5c001166105260008b20828f00045324143800229820a0c00114cd04fe0008a56827b0004479413b80022c6209cc00116e904d60008b0482630004584412d8002298a095c00114bd04a60008b7a824b00045a7412380022e22090c001165d04760008b72821f00045ac410b80022c8a083c001164d040e0008b24820300045a440fd80022ca2078c00116ed03be0008b6c81d700045bc40e980022e02073c0011705038e0008b2a81c3000459a40d98002295206ac001167d034e0008b3c81a3000458f40cf80022d02066c001166d030e0008b86817f000459c40bd800224e205dc001129102e60008924816f000449940b5800224d2058c00114b502be00088f08157000449d40a98002251204ec0011245024e11584af059901e602e800680c3414c005404f9756013c5ff405f8c820042024c3f9022a29c2023c7651b0e00d2013c00700c6283c0f3886a804b00945498105172d00960128a8301fa29c2012c10501fe2e32007c00700c63352003c04900c201e4000800716c23eec000804900c2001c5b0800f004a2c4c5928b450832000459a8b01018e06e2012c001004a2d8c0248061164a056c0038b6108322c0407e8b431e3d0096000800716c20cdc000800716c21064000804900c22c940078101166a2c040638019057601f404986d50e3a2d94000800f166a2c0415d8049168a08940308b2507420d643048353062a001c5b08931125e00945b390d516d613842098f7b047d009611283a10656017c167824b0a4a152c02385970545003e277800116c9001e000804900c22c940078b35000e002c81b8b1300362164580401b896a031c00c8142800f00045b2800100920184592845b000e00bc5b38b45045212d40a08b01126224bc7fb8e311b0a0f5400d8334801f000422d80070a5600bc5b3804900c22c9425a8b451c760c54007800b004e0b1c00d400f800206fc22d8007126224bc00785cd004a3d0c0094027845a046c013871d1ca21d1c3ad851a8093000402480a880db18dc1f484b122510126000809d000201b452d8017046a02ac0248b6108322c0406381111aae1ae41568e9d00163c2404a8b13015b01ec1d64049800201b452d8017046a02ac08c80450d7635f4024800b1f0a2d8c0568b690b2621f45b540ad8002116c2a680068093000422d8007000201b452d8235002e02ac08c80450d7635f435a8d61081e01245898b8516d50126000840f0092164c5899015062a038c5b140ab80020c5c59240a9835e2d9a015c03b1a4d000e0008007005e000c60d8acf1a4232946928dbb0d6a1cc44d8400382ba405415284610e7e1d246b087311c9e000c54189b115a1000e2c28003002e2fe40158ca681330004003408b800200bc0034073978a116c03b803300e6107c257865a80e700040378075178a116c019807114be2ca4039860901162de400f811108322c0a045c001165218a4311838d09722df2039c001178a01cc04f8b7880e7000420183d908ee03ec5e2806f0ad2297a00fc22f003d00ce0008071007615e42bf857d178a01d4039840300de0f64019847701162cb45c38b7914c6189c4ae811716be12bc04c408b800215fc31184eb170500ce01d80710af201cc20183e100de01d45e2857d0a9a023c045809f014a2d7c01940a5800213ac595409f800213ac5bb4033883e12bc20c800100661e9406384eb160900ce062803310fe0a2441c408b80022cb45bc8b7f083213bc257841f160e2cf437180c716320c6c0d54073800215f42bf84c5170613ac5c34071800200ec03280710af22f145a483e90832) (ReplayFast.packedGroup 6 0x360c114841b009a056c12d814f019500660588ea3094a0fc4008812b083e0f8c057813d0832131c0d781ab0dc638740b44011816202bc09e83ef0286004479a814680230364008813f0162050c275812d045226a40a0801907de02bc09e808f219612cc306875b1afa3c5c7fb81af08ce045408481ab216605a200cc0b107de00640c2808f088e38e40a34019816201d40ad8011027e06ac00c812d09d6050a00cc11b01b208940588041028626a40a0401180ee02c2007c14901b60402006d00f1ef1000e00380030022003400c81ad000e0064007802f003e2f1c5e6822f0422377c5e4401f831a0fe400c800f005e001c01186bb0dd6031c00f815302f205740cb401f840a001a00cc00f005e007c00c802f004a2f1c5c6809b179900960c6803d004a001c01780c7002a008c35c8e9d1e12308460d822f096a37640b94023800e01147a88080803f28444ad807f12ed0066003802f203e3adc12f818d007a009401480430d6a1ae43988e9d00322e344d88bc88033031c00a8f09183d003e0038063138600640278cd104be003a00cc00700c62eac0178cd71386407c1fb8e1d007e3342006c023013200640088003000e00340058413003e0444016401f804e004400f809908260064011800700060034005802b005b256c00d402b8826003400580c7002a00ac35c8e9d015a0252015c007001a002c21d8a110035009e04c8019001a014200fc0990826008c00c800700c6003400589c30037453c226831d0035006600380630132004401e8003031a009480f801913862ffc5d5807d018e005404a86cd1ac23c7c5398cd280330634008803d0006009400f800300220064063818d007a009427584f1002a307c4d78f091dde0e7a00cc18d007a009400c806b1799008e001801101f600340058099026e11c400f8475000e018c01184eb008e009c1fa805910e2092441782190ca60d74351402788da35e200fc007203e018c04c801f0032270c66c8bff175629cc28c83e51d12334a00fc007203e284469c8bcd184229cc1f280671a59006611780430d7a1ae42508e9d1ad62f3c3028c228023001c02e801105ea2a92008cad3000e000c00880990826241c485800d00160634735844b003203ec0128321003740a474c80571201006648380110132242c2098e6b000e008c00181c7060600640088099001a002c310800314e2031c56b8ad1095e0fa45af841f0dc62a0c09b832120621e5c0d083728033241c4858a728023000c0038063031a00bc00c807914e2242c5598ad5154a031c569825f159e012400d802d15062b646ef80108007001c006800b004e414c003800d0016007c013802f00ba10645678ad500c62acc102815300063afc01a8a8303ae2b62001c18d001a002c00f8027000e008c02e890b083237fc001802b0df100d6003827b00ba1c24569402b800e09ec0178063031a000c0ea804a803f001c0118dff001a002c00f82230832105c04c827b1c3e0c7c7da8054805334cc117800e803f007c20c8099082e106400380231bfe12d40ae80f513fa1904293800707ee09ec2b9858b1a45007e00f80278832026200fc007001a002c20c801f1d7e00a48298026805327f44bb84431b4d009e00f8007082e0fdc0118dff004e182c228864700520b5c6f9802b00ae0aa2015c2d9210900a6003827b000e008c6ff860b0c8e105c293827f07ee15dc01484fb1b6607ac1a54027800e008c6ff84170a4e007c13f81c50026020c102802b02fa09f427e802703e500ae006800b000e008c6ff802f031a106400f8ebf0b7a071400980a3040a054c03d80a1082e149c6f9827b1d9a01541b0835b005639a42bc8d231926369c5fc8c2107aa278a015c00700c6134c10c85e70ce20c4c6578d291a7630940fa80c0803f0634003841907ee00f40118dff001a002c00c8003025e02142858d1f1eaa007c7da8e230386182a00fc0230a16016c10b8e7e803300340308006801b00640038063005600d480f807900a6021c06b84ef08322b4c08b80891412022c1668bcd179e007c307800c811712e4006ca73001902260c680071f6a407c75b80ec810f13c401a405389e201e400380631566045c0118cd708322eac00a80c7036a1ae474e8053012900d60038063191601e45528117135626b420c8a731746024c653402b800e00640158035194a021c02e8aa4810f001c0318c8b0456084465380e50caa2fe201ac02b065606340038023037e004c043850b1bfe022c02e809907ee03b47da820504f63b343d6816d082236c2015c019012e001c031805d005613c406b8cd7046e2aca015c00700ba00ac538800700c62acc567808b03222b52015c32b031a001c02e815100c600ac0448cd08057001c02e8a0b0032025c02286bb1afa00d4003805d09de022c0038063031a03b4015887d001900d6003805d1416011435e8df707420cac0c681510032025c0538007006a1f42022c0451f9e00545e340a7800e008c04c83c904fe06fc06e8a451d9900d61fa802300c6029c01a829902fe397a053c3f503ea0c2414781bd0781025e6528ba3000e018c6458099005e064465540198032029c0c68097099a0264017800700c6071c195805d141606e412d815102ba1f52053c097031a001c04c802f203e018c0e3832b082e017412d8fb504f6387c02a83270005)) (q (ReplayFast.packedGroup 6 0xc6354019801e007c0078002802f000c54940078aae2a4a002c317000601e46348419013200bc6358a9318ca005c2ab84ef18763f2435e86bb094235f40028c6f000e162c00c400180360002010c9430001001e003805e803f001c178401d840a000200cc7290001005e0038c48802705e4000401180ba0002007c065000100365398000801301a4000400780c60006007800d0002006400880070012057c05580910026167c2cd816101ce13c4259854305f626bc00b8227039a058c1b58d1f01e20b6c08740138002006400880910156057c01b80070012004c07484f11f5a0bec4d7801d07b20fbc0788b5f05b6007c087810d1a3e058a00ec0010032004400384f1135e005c00480ab02be0bec291807704b2100c0b08163094a0232009c0010a3e001c1f880090156057c17d885d05c618f43238650801f13ac000c009083200840038001001202f405a81a7001e03bc01683f1012201d42778ff7020e03346dd86b50e6226c471c84570349003e0008319020e00840d380b5017a02dc0c18007001200b401d8ead082e01dc09c8f0f031612e42c083a7034a08bc7ae80ff0d7a1aec6fb86eb052a0a4c0cc894d03ba05540ac80c90081003620c80088003008400380770002003418c81948003003422d8009001e183425980450292155c4ee875b1afa0004233400f801a01140a48029008a03f425380fd087e155c004845b1ede000600081450071003600e8119031a0024003801303be066c0c48157001a36ec35d8d7d082e0abc011800e802700740c68009004a00ac009895d055e0514013402b8012105c25a8119000e08bc7e782af0d7a10f42508c15006600d405480bb1b7d007625a8009000e00742778417004a00ac1178fcf055e1af421e84a1182a00cc074402b836e06c4650895c804b002420b84b50232001c11581e504220abc0db81b101d6008e21e8dbe803b04640cd818903be002420b8ca104d5004e0cd822701a50036117823502ad00260068009004600b2006c319001a038c0038025001a04d4063802b0026005400e816308a60054063801d02c612d47a88cc90d721aec74e86eb1afa372c0ce819708ce01ec0a9834301f20c74087402b800e04640124027888604ea006c007002626a4013801900220034003803f063213bc275807701a60654061819b03460e7a013c00d00320044003803f00260fbc23c803109de26a403b802b080612947a88f630d7a1aec22184a11afa3cec01383450352089c6b5836b0a56048a015c0070af2163401590ab03c60492015c027068a00ac0914031803200440068013000e0c6403b802900620522006c0130632001c4d484eb00ee06040bd816f001a0092009c009002600b40048013017a02d400383c92326049c2e440138026008e00380090265004e0098129003200440bb803f000e027c075851901e213bc05f82350ede15f403b81008027004c011817b09d604d2011cb3b0041007e2b2873f0e620fa4253843f083e008c0dd84850a2e154c46980f71191004e21f80090836102c2e385b9007a04c401f85650e92393c00c8011006e005489b81b50046007c111822f02d6145c0df8da1058204947338012807f001c08f8024807b129c21f80090836102c2048019002200dc01e80fb023e04340ba907101e61d340a98376807b006400880370a320fa46064033845e35aa006d0ab006205c2004c009001a001c7518165000d00360038009007a04d403a80f1083e0f8c0af80ab000e0fc407184af0dc638740b14009807a2d7c004800c8057089c88e400d800e003422d813509de01dc275814d007e00cc0bd82290032146400880171bda3e02004c009004300640084009801a0f940038413008a00f422d8021083e002425284af095a02e404e80a501c6052c735819509de01dc30e844b0a3203440a4803308ee089c85c4021800e116c07e80f1013e03ac08884ef00ee146405f803f0066089c3b74009800e104c0068045007a116c00480b9013a03f405280e31cd60654277807708961464068814900663244113836502161dbc29d814b020a1d5c31b87331c8a09740104009800e0034022803d08b6031c023847108ea1e9403988cf001213bc03b80430a1a143c059803f018a20e444b887f03960a1c06f88548013044400380f10dc6058c09b810f01260584015859f0011011e0888007001a116c3fa8077000e00cc20087f6801b011401e8007024204c405d80a90252104c1f1841f018e12bc371816700de0044088801501d213bc03b84e11cd60354092839f055a1ae40b58e9d026e1bdc006404580ea001a021c007098a16840394009822203a400480f101ce12c4036863712e2058c087813721521dac3ff404185a21bfc0cf403f800e01c4092403d800e0fbc25d84471c322f140c389c4806b010c7b786bd087e128407581291ad60402016c03b023900ae2d385a102c100a618c8103029626a4071402781c202fc06789a9135d008674c8020803f00dc39f8749003e393c667402580de0042011c3e31819007e83980d4803301bc0034011828613bc0a180b1002201dc09f401189d604b4058801116be04ac00c8147011e10fc20f83e301b208a42be86ef0b2a1e2c2d08140803300440588019030a305420684eb025a3a8c25283f101b202bc09e807500ee06ac267813f0812) (q (ReplayFast.packedGroup 2 0x262004c3190002000c6338017000a44dc6324001801e0c5c0078003058a002400180050022005c00a89951322006c003801918763e0435e84a1001a104c1568c671ad6002c636800100420dfa004c01f0012008e18b801f801e000c0c74001826e0002003c007003100160028b9680270c64009837e8037) (ReplayFast.packedGroup 1 0x632003c000801100110006007800b0002054c001801118ca001400980071f42005a004c0230032005c004822f0035002e0078001003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30968 : (runProg 6 (evenMask 217) (s30968,get4 s30968 0) p30968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h35 h36 h38 h44 h68 h72 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u44 (R u36 (R u35 Z1823 35) 36) 44)
  have u52 := (R u44 (R u36 (R u35 Z1826 35) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have good : Claims4 f s30968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5188,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u68 Z1025 68),(R Z6610 u40 40),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u72 Z2057 72),Z7337,(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z417 1),Z5562,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1199,Z6921,Z1199,Z1199⟩,⟨Z2398,(R Z7484 u52 52),Z2398,Z2398⟩,Z3287⟩,⟨⟨Z674,Z6054,Z674,Z674⟩,⟨(R u91 Z1421 91),(R Z7045 u40 40),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2642,(R Z7710 u40 40),Z2642,Z2642⟩,Z3545⟩,⟨⟨Z771,Z6284,Z771,Z771⟩,⟨(R u27 Z1560 27),(R Z7168 u52 52),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2874,Z3879⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z5329,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6656,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u44 (R u35 Z2179 35) 44),(R Z7374 u40 40),(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,Z3194⟩,⟨⟨(R u106 Z489 106),Z5661,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u72 Z1241 72),Z6947,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2433,Z7519,Z2433,Z2433⟩,Z3312⟩,⟨⟨Z690,Z6098,Z690,Z690⟩,⟨Z1483,Z7070,Z1483,Z1483⟩,⟨(R u101 Z2732 101),(R Z7803 u40 40),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3613⟩,⟨⟨Z809,Z6340,Z809,Z809⟩,⟨Z1620,Z7203,Z1620,Z1620⟩,Z2902,Z4962⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5435,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1126 85),Z6701,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z2284 37),(R Z7407 u52 52),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3245⟩,⟨⟨Z560,Z5749,Z560,Z560⟩,⟨Z1344,(R Z6984 u40 40),Z1344,Z1344⟩,⟨Z2469,Z7566,Z2469,Z2469⟩,Z3382⟩,⟨⟨Z712,Z6160,Z712,Z712⟩,⟨Z1512,Z7094,Z1512,Z1512⟩,⟨(R (R Z2779 u38 38) u50 50),Z7834,(R (R Z2779 u38 38) u50 50),(R (R Z2779 u38 38) u50 50)⟩,Z3743⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z6463 u40 40),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1653,Z7245,Z1653,Z1653⟩,(R u121 Z2941 121),Z5073⟩⟩,⟨⟨⟨(R u72 (R u68 Z384 68) 72),Z5493,(R u72 (R u68 Z384 68) 72),(R u72 (R u68 Z384 68) 72)⟩,⟨Z1156,(R Z6897 u52 52),Z1156,Z1156⟩,⟨(R (R Z2351 u38 38) u42 42),Z7442,(R (R Z2351 u38 38) u42 42),(R (R Z2351 u38 38) u42 42)⟩,Z3269⟩,⟨⟨Z640,Z5849,Z640,Z640⟩,⟨(R u91 Z1385 91),Z7025,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u114 (R u98 Z2570 98) 114),Z7675,(R u114 (R u98 Z2570 98) 114),(R u114 (R u98 Z2570 98) 114)⟩,Z3446⟩,⟨⟨Z739,Z6224,Z739,Z739⟩,⟨Z1535,(R Z7146 u40 40),Z1535,Z1535⟩,Z2839,Z3818⟩,⟨⟨(R u91 Z964 91),(R Z6503 u40 40),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1958,Z7290,Z1958,Z1958⟩,Z3052,Z5115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5221,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1032 68),(R (R Z6616 u40 40) u52 52),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u121 (R u106 Z2096 106) 121),Z7341,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩,Z3158⟩,⟨⟨(R u65 Z443 65),Z5584,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1208,(R Z6928 u52 52),Z1208,Z1208⟩,⟨Z2406,Z7501,Z2406,Z2406⟩,Z3296⟩,⟨⟨Z678,(R Z6071 u40 40),Z678,Z678⟩,⟨(R u91 Z1425 91),Z7051,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u114 Z2675 114),Z7721,(R u114 Z2675 114),(R u114 Z2675 114)⟩,Z3563⟩,⟨⟨Z775,Z6302,Z775,Z775⟩,⟨(R u91 Z1584 91),Z7172,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2889,Z3891⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5341,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,Z6665,Z1108,Z1108⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z7384 u52 52),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,Z3204⟩,⟨⟨(R u106 Z504 106),Z5725,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6954,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2438,(R (R Z7542 u40 40) u52 52),Z2438,Z2438⟩,Z3316⟩,⟨⟨Z700,Z6122,Z700,Z700⟩,⟨Z1496,Z7077,Z1496,Z1496⟩,⟨(R u101 Z2740 101),(R Z7807 u40 40),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3620⟩,⟨⟨(R u72 Z814 72),Z6354,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1628,Z7227,Z1628,Z1628⟩,Z2907,Z5033⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z5443,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R u85 Z1130 85),Z6706,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z2307 101),(R Z7426 u40 40),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3252⟩,⟨⟨(R u44 Z584 44),Z5818,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1355 u122 122),Z6989,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨Z2477,(R Z7639 u52 52),Z2477,Z2477⟩,Z3388⟩,⟨⟨Z717,Z6164,Z717,Z717⟩,⟨Z1516,Z7113,Z1516,Z1516⟩,⟨(R u114 Z2797 114),Z7840,(R u114 Z2797 114),(R u114 Z2797 114)⟩,Z3749⟩,⟨⟨Z885,Z6474,Z885,Z885⟩,⟨Z1658,(R Z7267 u40 40),Z1658,Z1658⟩,(R (R u121 Z2945 121) u122 122),Z5084⟩⟩,⟨⟨⟨(R u72 Z388 72),Z5505,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u85 Z1175 85),Z6902,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u106 Z2356 106),(R (R Z7464 u40 40) u52 52),(R u106 Z2356 106),(R u106 Z2356 106)⟩,Z3273⟩,⟨⟨Z650,Z5869,Z650,Z650⟩,⟨(R u91 Z1390 91),Z7029,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u114 (R u98 Z2577 98) 114),Z7679,(R u114 (R u98 Z2577 98) 114),(R u114 (R u98 Z2577 98) 114)⟩,Z3471⟩,⟨⟨Z753,Z6236,Z753,Z753⟩,⟨Z1541,(R Z7150 u40 40),Z1541,Z1541⟩,Z2843,Z3825⟩,⟨⟨(R u91 Z973 91),Z6516,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1972 37),Z7296,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z3100 u122 122),Z5131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5261,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1069 85),(R Z6620 u40 40),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2109 121),Z7348,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3174⟩,⟨⟨Z459,Z5605,Z459,Z459⟩,⟨(R Z1224 u8 8),Z6935,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2416,(R Z7508 u52 52),Z2416,Z2416⟩,Z3302⟩,⟨⟨Z682,Z6082,Z682,Z682⟩,⟨(R u91 Z1430 91),Z7057,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u114 Z2688 114),Z7725,(R u114 Z2688 114),(R u114 Z2688 114)⟩,Z3572⟩,⟨⟨Z783,(R Z6318 u40 40),Z783,Z783⟩,⟨(R u91 Z1591 91),Z7186,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2893,Z4906⟩⟩,⟨⟨⟨(R u68 Z175 68),Z5365,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1112,(R Z6674 u52 52),Z1112,Z1112⟩,⟨(R u44 (R u36 Z2232 36) 44),Z7389,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R Z3209 u122 122)⟩,⟨⟨(R u91 Z544 91),Z5734,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6971,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2445,(R Z7553 u52 52),Z2445,Z2445⟩,Z3339⟩,⟨⟨Z704,(R Z6140 u40 40),Z704,Z704⟩,⟨Z1503,Z7081,Z1503,Z1503⟩,⟨Z2753,(R Z7811 u40 40),Z2753,Z2753⟩,Z3661⟩,⟨⟨(R u72 Z820 72),(R Z6388 u52 52),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1642,(R Z7234 u52 52),Z1642,Z1642⟩,Z2911,Z5052⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5460,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1137,Z6885,Z1137,Z1137⟩,⟨(R u101 Z2316 101),Z7431,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3260⟩,⟨⟨(R u68 Z602 68),Z5822,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u27 Z1377 27),(R Z7011 u40 40),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2486 u108 108),(R Z7661 u40 40),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3415⟩,⟨⟨Z723,Z6186,Z723,Z723⟩,⟨Z1520,Z7117,Z1520,Z1520⟩,⟨Z2813,Z7846,Z2813,Z2813⟩,Z3756⟩,⟨⟨(R Z908 u50 50),Z6482,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u37 Z1880 37),(R Z7271 u40 40),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 (R u27 Z3003 27) 57),Z5091⟩⟩,⟨⟨⟨(R u72 Z393 72),Z5518,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1184,(R Z6909 u40 40),Z1184,Z1184⟩,⟨(R u106 Z2368 106),Z7474,(R u106 Z2368 106),(R u106 Z2368 106)⟩,Z3277⟩,⟨⟨(R Z665 u69 69),Z6030,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1395 27),Z7034,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u114 (R u98 Z2586 98) 114),(R Z7684 u52 52),(R u114 (R u98 Z2586 98) 114),(R u114 (R u98 Z2586 98) 114)⟩,Z3489⟩,⟨⟨Z760,Z6252,Z760,Z760⟩,⟨Z1548,Z7160,Z1548,Z1548⟩,Z2855,Z3859⟩,⟨⟨(R u91 Z982 91),Z6526,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1987 101),(R Z7303 u52 52),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z3105,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5289,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z6626 u40 40),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u106 (R u98 Z2161 98) 106),Z7352,(R u106 (R u98 Z2161 98) 106),(R u106 (R u98 Z2161 98) 106)⟩,Z3181⟩,⟨⟨(R Z483 u42 42),Z5628,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u72 Z1235 72),(R Z6942 u52 52),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2429,(R Z7514 u40 40),Z2429,Z2429⟩,Z3308⟩,⟨⟨Z686,Z6090,Z686,Z686⟩,⟨(R u85 Z1475 85),Z7065,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2703 37),(R Z7729 u52 52),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3601⟩,⟨⟨(R Z801 u8 8),Z6328,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),Z7196,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2897,Z4914⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5390,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1122 85),Z6684,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z7399,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,Z3233⟩,⟨⟨(R u91 Z554 91),Z5745,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1318,(R Z6978 u52 52),Z1318,Z1318⟩,⟨(R u44 Z2454 44),Z7559,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3375⟩,⟨⟨Z708,Z6148,Z708,Z708⟩,⟨Z1507,Z7090,Z1507,Z1507⟩,⟨(R Z2775 u50 50),(R Z7815 u40 40),(R Z2775 u50 50),(R Z2775 u50 50)⟩,Z3670⟩,⟨⟨Z830,Z6450,Z830,Z830⟩,⟨Z1648,(R Z7240 u40 40),Z1648,Z1648⟩,(R u121 Z2937 121),Z5065⟩⟩,⟨⟨⟨(R u72 Z336 72),Z5487,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1141,Z6890,Z1141,Z1141⟩,⟨Z2325,Z7438,Z2325,Z2325⟩,Z3265⟩,⟨⟨(R Z614 u108 108),Z5833,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1381 91),(R Z7015 u40 40),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 (R u114 Z2519 114) 121),(R Z7665 u40 40),(R u121 (R u114 Z2519 114) 121),(R u121 (R u114 Z2519 114) 121)⟩,Z3434⟩,⟨⟨Z727,(R Z6202 u40 40),Z727,Z727⟩,⟨Z1526,(R Z7124 u52 52),Z1526,Z1526⟩,Z2829,Z3811⟩,⟨⟨(R u114 Z922 114),Z6490,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u101 Z1895 101),Z7284,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 (R u91 Z3029 91) 121),Z5100⟩⟩,⟨⟨⟨(R u72 Z403 72),Z5530,(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u85 Z1189 85),Z6915,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2382,(R Z7479 u52 52),Z2382,Z2382⟩,Z3281⟩,⟨⟨(R Z670 u69 69),Z6042,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1400 27),Z7038,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2616 u52 52),(R Z7706 u40 40),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3510⟩,⟨⟨Z765,Z6270,Z765,Z765⟩,⟨Z1552,Z7164,Z1552,Z1552⟩,Z2859,Z3866⟩,⟨⟨(R (R Z1013 u4 4) u52 52),(R Z6606 u40 40),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R Z2009 u99 99),(R Z7312 u40 40),(R Z2009 u99 99),(R Z2009 u99 99)⟩,(R u121 Z3136 121),Z5171⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5211,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1027 68),(R Z6611 u40 40),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R Z2058 u100 100) u102 102),Z7338,(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z434 65),Z5568,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1201,(R Z6924 u40 40),Z1201,Z1201⟩,⟨Z2401,(R Z7485 u52 52),Z2401,Z2401⟩,Z3291⟩,⟨⟨Z675,Z6056,Z675,Z675⟩,⟨(R u91 Z1422 91),Z7048,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2644 u99 99),(R Z7711 u40 40),(R Z2644 u99 99),(R Z2644 u99 99)⟩,Z3546⟩,⟨⟨Z772,Z6286,Z772,Z772⟩,⟨(R u27 Z1564 27),(R Z7169 u52 52),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2886,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5337,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1095,(R Z6658 u52 52),Z1095,Z1095⟩,⟨(R u35 Z2181 35),(R Z7375 u40 40),(R u35 Z2181 35),(R u35 Z2181 35)⟩,Z3198⟩,⟨⟨(R u106 Z495 106),Z5662,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u72 Z1247 72),Z6948,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2434,Z7521,Z2434,Z2434⟩,Z3313⟩,⟨⟨Z691,Z6110,Z691,Z691⟩,⟨(R u85 Z1487 85),Z7071,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2734 101),(R (R Z7804 u40 40) u52 52),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3614⟩,⟨⟨Z810,Z6342,Z810,Z810⟩,⟨Z1621,(R Z7207 u40 40),Z1621,Z1621⟩,Z2903,Z5011⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5436,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1127 85),Z6702,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z2285 37),Z7408,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3246⟩,⟨⟨Z565,Z5750,Z565,Z565⟩,⟨Z1345,Z6986,Z1345,Z1345⟩,⟨Z2471,(R Z7635 u40 40),Z2471,Z2471⟩,Z3384⟩,⟨⟨Z713,Z6161,Z713,Z713⟩,⟨Z1513,Z7107,Z1513,Z1513⟩,⟨(R u114 Z2780 114),Z7835,(R u114 Z2780 114),(R u114 Z2780 114)⟩,Z3745⟩,⟨⟨(R u65 Z872 65),(R Z6464 u40 40),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1654,Z7246,Z1654,Z1654⟩,(R u121 Z2942 121),Z5074⟩⟩,⟨⟨⟨(R u72 (R u68 Z385 68) 72),Z5499,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1158,Z6898,Z1158,Z1158⟩,⟨(R Z2353 u38 38),Z7443,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3270⟩,⟨⟨Z642,Z5850,Z642,Z642⟩,⟨(R u91 Z1387 91),Z7026,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u114 Z2571 114),Z7676,(R u114 Z2571 114),(R u114 Z2571 114)⟩,Z3449⟩,⟨⟨Z742,Z6226,Z742,Z742⟩,⟨Z1537,(R Z7147 u40 40),Z1537,Z1537⟩,Z2840,Z3820⟩,⟨⟨(R u91 Z967 91),(R Z6504 u40 40),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z7292,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,(R Z3074 u52 52),Z5116⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z5236,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u68 Z1034 68),(R Z6617 u40 40),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u121 (R u106 Z2100 106) 121),Z7342,(R u121 (R u106 Z2100 106) 121),(R u121 (R u106 Z2100 106) 121)⟩,Z3166⟩,⟨⟨(R u65 Z447 65),Z5587,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1210,Z6930,Z1210,Z1210⟩,⟨Z2407,(R Z7504 u40 40),Z2407,Z2407⟩,Z3297⟩,⟨⟨Z679,(R Z6072 u40 40),Z679,Z679⟩,⟨(R u91 Z1426 91),Z7052,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u114 Z2677 114),Z7722,(R u114 Z2677 114),(R u114 Z2677 114)⟩,Z3564⟩,⟨⟨Z776,Z6304,Z776,Z776⟩,⟨(R u91 Z1585 91),Z7176,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2890,Z4633⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5350,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,Z6666,Z1109,Z1109⟩,⟨(R (R Z2221 u99 99) u108 108),Z7385,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,(R Z3205 u122 122)⟩,⟨⟨(R Z506 u66 66),Z5728,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6955 u52 52),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2439,(R Z7543 u40 40),Z2439,Z2439⟩,Z3317⟩,⟨⟨Z701,Z6124,Z701,Z701⟩,⟨Z1500,(R Z7078 u52 52),Z1500,Z1500⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7808 u40 40) u52 52),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3642⟩,⟨⟨Z816,(R Z6370 u40 40),Z816,Z816⟩,⟨Z1629,(R Z7230 u40 40),Z1629,Z1629⟩,Z2908,Z5035⟩⟩,⟨⟨⟨Z300,Z5452,Z300,Z300⟩,⟨(R u85 Z1131 85),Z6710,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z2310 101),Z7428,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3257⟩,⟨⟨(R Z586 u4 4),Z5819,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1356 u122 122),Z6990,(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨(R Z2482 u108 108),Z7640,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3390⟩,⟨⟨Z718,Z6166,Z718,Z718⟩,⟨Z1517,(R Z7114 u52 52),Z1517,Z1517⟩,⟨(R Z2803 u102 102),Z7842,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3750⟩,⟨⟨Z894,Z6476,Z894,Z894⟩,⟨(R u36 (R u35 Z1773 35) 36),(R (R Z7268 u40 40) u52 52),(R u36 (R u35 Z1773 35) 36),(R u36 (R u35 Z1773 35) 36)⟩,(R u57 Z2947 57),Z5088⟩⟩,⟨⟨⟨(R u72 (R u68 Z390 68) 72),Z5507,(R u72 (R u68 Z390 68) 72),(R u72 (R u68 Z390 68) 72)⟩,⟨(R u85 Z1176 85),Z6903,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u106 Z2361 106),(R Z7465 u40 40),(R u106 Z2361 106),(R u106 Z2361 106)⟩,Z3274⟩,⟨⟨Z654,Z5870,Z654,Z654⟩,⟨(R u91 Z1392 91),Z7030,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u114 (R u98 Z2579 98) 114),Z7680,(R u114 (R u98 Z2579 98) 114),(R u114 (R u98 Z2579 98) 114)⟩,Z3472⟩,⟨⟨Z754,Z6246,Z754,Z754⟩,⟨Z1542,(R Z7151 u40 40),Z1542,Z1542⟩,Z2850,Z3830⟩,⟨⟨(R u91 Z977 91),(R Z6518 u52 52),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1973 37),(R Z7299 u40 40),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3101 u108 108) u122 122),Z5140⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z5264,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u85 Z1070 85),(R Z6622 u40 40),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u106 (R u98 Z2148 98) 106),(R Z7349 u52 52),(R u106 (R u98 Z2148 98) 106),(R u106 (R u98 Z2148 98) 106)⟩,Z3175⟩,⟨⟨Z480,Z5606,Z480,Z480⟩,⟨(R Z1225 u8 8),(R Z6938 u40 40),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2418,Z7509,Z2418,Z2418⟩,Z3303⟩,⟨⟨Z683,Z6084,Z683,Z683⟩,⟨Z1446,(R Z7060 u40 40),Z1446,Z1446⟩,⟨Z2691,Z7726,Z2691,Z2691⟩,Z3575⟩,⟨⟨Z796,(R Z6319 u40 40),Z796,Z796⟩,⟨(R u91 Z1592 91),Z7190,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2894,Z4908⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z5370,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨Z1113,Z6678,Z1113,Z1113⟩,⟨(R u44 (R u36 Z2240 36) 44),Z7390,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R Z3210 u122 122)⟩,⟨⟨(R u91 Z546 91),Z5735,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6974 u40 40),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2447 44),Z7554,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3341⟩,⟨⟨Z705,Z6145,Z705,Z705⟩,⟨Z1504,Z7083,Z1504,Z1504⟩,⟨Z2755,(R (R Z7812 u40 40) u52 52),Z2755,Z2755⟩,Z3663⟩,⟨⟨(R u72 Z821 72),Z6392,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1644,Z7235,Z1644,Z1644⟩,(R u57 Z2929 57),Z5060⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5462,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1138,Z6886,Z1138,Z1138⟩,⟨(R u101 Z2317 101),Z7432,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3262⟩,⟨⟨Z603,Z5828,Z603,Z603⟩,⟨(R u91 Z1378 91),(R (R Z7012 u40 40) u52 52),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2487 u108 108),(R Z7662 u40 40),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3417⟩,⟨⟨Z724,Z6188,Z724,Z724⟩,⟨Z1521,(R Z7120 u40 40),Z1521,Z1521⟩,⟨Z2817,Z7848,Z2817,Z2817⟩,Z3757⟩,⟨⟨Z911,Z6484,Z911,Z911⟩,⟨(R u37 Z1881 37),(R Z7279 u52 52),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 (R u27 Z3012 27) 57),Z5094⟩⟩,⟨⟨⟨(R u72 (R u68 Z396 68) 72),Z5519,(R u72 (R u68 Z396 68) 72),(R u72 (R u68 Z396 68) 72)⟩,⟨(R u85 Z1186 85),Z6911,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2371,(R Z7475 u52 52),Z2371,Z2371⟩,Z3278⟩,⟨⟨(R Z666 u69 69),Z6032,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1396 27),Z7035,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R u114 Z2589 114) u122 122),Z7685,(R (R u114 Z2589 114) u122 122),(R (R u114 Z2589 114) u122 122)⟩,Z3491⟩,⟨⟨Z761,(R Z6262 u40 40),Z761,Z761⟩,⟨Z1549,Z7161,Z1549,Z1549⟩,Z2856,Z3860⟩,⟨⟨Z985,Z6530,Z985,Z985⟩,⟨(R u101 Z1998 101),Z7304,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z3106 57),Z5146⟩⟩⟩,⟨⟨⟨⟨Z88,Z5290,Z88,Z88⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z6627 u40 40),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z7371 u40 40),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R u106 Z2166 106) u108 108) u122 122)⟩,Z3186⟩,⟨⟨(R Z484 u42 42),Z5634,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u72 Z1237 72),Z6943,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2430,Z7516,Z2430,Z2430⟩,Z3309⟩,⟨⟨Z687,Z6092,Z687,Z687⟩,⟨Z1476,Z7066,Z1476,Z1476⟩,⟨(R u37 Z2706 37),Z7730,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3602⟩,⟨⟨(R Z802 u8 8),(R Z6334 u52 52),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1603,(R Z7198 u52 52),Z1603,Z1603⟩,Z2899,Z4917⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5393,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1123 85),(R Z6690 u52 52),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u44 (R Z2246 u42 42) 44),(R Z7403 u40 40),(R u44 (R Z2246 u42 42) 44),(R u44 (R Z2246 u42 42) 44)⟩,Z3234⟩,⟨⟨(R u91 Z555 91),Z5746,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1324,Z6979,Z1324,Z1324⟩,⟨Z2463,(R Z7561 u52 52),Z2463,Z2463⟩,Z3376⟩,⟨⟨Z709,(R Z6154 u52 52),Z709,Z709⟩,⟨Z1508,(R Z7091 u52 52),Z1508,Z1508⟩,⟨(R (R Z2776 u38 38) u50 50),(R Z7816 u40 40),(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩,Z3706⟩,⟨⟨(R Z852 u21 21),Z6452,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1650,Z7242,Z1650,Z1650⟩,(R u121 Z2938 121),Z5066⟩⟩,⟨⟨⟨(R Z352 u69 69),Z5490,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1147,(R Z6893 u40 40),Z1147,Z1147⟩,⟨Z2329,Z7439,Z2329,Z2329⟩,Z3266⟩,⟨⟨Z618,Z5834,Z618,Z618⟩,⟨(R u91 Z1382 91),Z7022,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 (R u114 Z2523 114) 121),(R Z7666 u40 40),(R u121 (R u114 Z2523 114) 121),(R u121 (R u114 Z2523 114) 121)⟩,Z3441⟩,⟨⟨Z728,(R Z6204 u40 40),Z728,Z728⟩,⟨Z1528,Z7125,Z1528,Z1528⟩,Z2830,Z3814⟩,⟨⟨(R Z930 u66 66),Z6492,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1896 101),Z7285,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 (R u91 Z3038 91) 121),Z5104⟩⟩,⟨⟨⟨Z406,Z5537,Z406,Z406⟩,⟨(R u85 Z1190 85),Z6917,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2388,Z7480,Z2388,Z2388⟩,Z3282⟩,⟨⟨Z671,Z6044,Z671,Z671⟩,⟨(R u27 Z1401 27),Z7039,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2627,(R Z7707 u40 40),Z2627,Z2627⟩,Z3512⟩,⟨⟨Z766,Z6272,Z766,Z766⟩,⟨(R u27 Z1554 27),Z7165,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2861,Z3868⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R Z6607 u40 40),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z2045,(R Z7316 u52 52),Z2045,Z2045⟩,(R u121 Z3137 121),Z5174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5214,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1029 68),(R Z6612 u40 40),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R Z2086 u33 33) u42 42),(R Z7339 u52 52),(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z437 65),Z5578,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1202,Z6926,Z1202,Z1202⟩,⟨Z2403,Z7486,Z2403,Z2403⟩,Z3293⟩,⟨⟨Z676,Z6060,Z676,Z676⟩,⟨(R u91 Z1423 91),(R Z7049 u52 52),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2646 u99 99),Z7718,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3550⟩,⟨⟨Z773,Z6288,Z773,Z773⟩,⟨(R u27 Z1571 27),Z7170,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2887,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5338,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1106,Z6662,Z1106,Z1106⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z7376 u40 40),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,Z3199⟩,⟨⟨(R u106 Z498 106),Z5683,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1249,(R Z6951 u40 40),Z1249,Z1249⟩,⟨Z2435,(R Z7540 u40 40),Z2435,Z2435⟩,Z3314⟩,⟨⟨Z698,Z6112,Z698,Z698⟩,⟨(R u85 Z1488 85),(R Z7074 u40 40),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7805 u40 40),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3615⟩,⟨⟨(R u72 Z812 72),Z6344,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1622,(R Z7211 u52 52),Z1622,Z1622⟩,Z2904,Z5029⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5440,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1128 85),Z6703,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u37 Z2291 37),Z7409,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3247⟩,⟨⟨(R u44 Z569 44),Z5751,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1347,Z6987,Z1347,Z1347⟩,⟨Z2475,Z7637,Z2475,Z2475⟩,Z3385⟩,⟨⟨Z714,Z6162,Z714,Z714⟩,⟨Z1514,(R Z7110 u40 40),Z1514,Z1514⟩,⟨(R u114 Z2790 114),(R Z7837 u52 52),(R u114 Z2790 114),(R u114 Z2790 114)⟩,Z3746⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6470,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1656,Z7247,Z1656,Z1656⟩,(R u121 Z2943 121),Z5077⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z5503,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1167,Z6899,Z1167,Z1167⟩,⟨(R (R Z2354 u38 38) u42 42),(R Z7462 u40 40),(R (R Z2354 u38 38) u42 42),(R (R Z2354 u38 38) u42 42)⟩,Z3271⟩,⟨⟨Z643,Z5851,Z643,Z643⟩,⟨(R u91 Z1388 91),(R Z7027 u52 52),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u114 (R u98 Z2573 98) 114),Z7677,(R u114 (R u98 Z2573 98) 114),(R u114 (R u98 Z2573 98) 114)⟩,Z3469⟩,⟨⟨Z751,Z6228,Z751,Z751⟩,⟨Z1539,(R (R Z7148 u40 40) u52 52),Z1539,Z1539⟩,Z2841,Z3823⟩,⟨⟨(R u91 Z970 91),Z6510,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 (R u35 Z1970 35) 37),Z7293,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,Z3096,Z5119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5239,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1035 68),(R Z6618 u40 40),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u121 Z2102 121),(R Z7345 u40 40),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3172⟩,⟨⟨(R u65 Z450 65),Z5596,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1219,Z6932,Z1219,Z1219⟩,⟨Z2409,Z7506,Z2409,Z2409⟩,Z3299⟩,⟨⟨Z680,Z6078,Z680,Z680⟩,⟨(R u91 Z1427 91),Z7053,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u114 Z2684 114),(R Z7723 u52 52),(R u114 Z2684 114),(R u114 Z2684 114)⟩,Z3568⟩,⟨⟨Z777,Z6306,Z777,Z777⟩,⟨(R u91 Z1586 91),(R Z7180 u40 40),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2891,Z4904⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z5352,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1110,Z6667,Z1110,Z1110⟩,⟨(R u44 (R u36 Z2228 36) 44),Z7386,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R Z3206 u122 122)⟩,⟨⟨(R u27 Z518 27),Z5729,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6956,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2441 44),(R Z7544 u40 40),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3319⟩,⟨⟨Z702,Z6126,Z702,Z702⟩,⟨Z1501,Z7079,Z1501,Z1501⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7809 u40 40),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3644⟩,⟨⟨(R u72 Z817 72),(R Z6372 u40 40),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1631,Z7232,Z1631,Z1631⟩,Z2909,Z5039⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5456,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1134,Z6712,Z1134,Z1134⟩,⟨(R u101 Z2311 101),Z7429,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3258⟩,⟨⟨(R u68 Z593 68),Z5820,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1357 u122 122),Z6991,(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R Z2483 u108 108),Z7641,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3412⟩,⟨⟨Z719,Z6172,Z719,Z719⟩,⟨Z1518,Z7115,Z1518,Z1518⟩,⟨Z2806,(R Z7843 u52 52),Z2806,Z2806⟩,Z3752⟩,⟨⟨Z904,(R Z6478 u52 52),Z904,Z904⟩,⟨(R u35 (R Z1791 u33 33) 35),(R Z7269 u40 40),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,(R u57 Z2950 57),Z5089⟩⟩,⟨⟨⟨(R u72 (R u68 Z391 68) 72),Z5509,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨(R u85 Z1177 85),Z6905,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u106 Z2362 106),(R Z7466 u40 40),(R u106 Z2362 106),(R u106 Z2362 106)⟩,Z3275⟩,⟨⟨Z656,Z5871,Z656,Z656⟩,⟨(R u91 Z1393 91),(R Z7031 u52 52),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u114 Z2580 114),Z7681,(R u114 Z2580 114),(R u114 Z2580 114)⟩,Z3475⟩,⟨⟨Z757,Z6248,Z757,Z757⟩,⟨Z1544,Z7158,Z1544,Z1544⟩,Z2853,Z3841⟩,⟨⟨(R u91 Z979 91),Z6522,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1974 37),Z7301,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3102 u108 108) u122 122),Z5141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5285,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1073 85),(R Z6624 u40 40),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u106 Z2150 106),Z7350,(R u106 Z2150 106),(R u106 Z2150 106)⟩,Z3178⟩,⟨⟨(R Z481 u42 42),Z5607,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1227 u8 8),Z6940,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2421,Z7510,Z2421,Z2421⟩,Z3304⟩,⟨⟨Z684,(R Z6086 u52 52),Z684,Z684⟩,⟨Z1447,Z7062,Z1447,Z1447⟩,⟨(R Z2698 u100 100),(R Z7727 u52 52),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3579⟩,⟨⟨(R Z798 u8 8),(R Z6320 u40 40),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1596 91),Z7191,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2895,Z4910⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),Z5371,(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨Z1114,Z6680,Z1114,Z1114⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z7392 u52 52),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,Z3211⟩,⟨⟨(R u91 Z548 91),Z5736,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6976,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2448 44),(R Z7557 u52 52),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3372⟩,⟨⟨Z706,Z6146,Z706,Z706⟩,⟨Z1505,(R Z7087 u40 40),Z1505,Z1505⟩,⟨Z2768,(R (R Z7813 u40 40) u52 52),Z2768,Z2768⟩,Z3666⟩,⟨⟨(R u72 Z823 72),Z6394,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1645,Z7236,Z1645,Z1645⟩,(R u121 Z2935 121),Z5061⟩⟩,⟨⟨⟨Z326,Z5481,Z326,Z326⟩,⟨Z1139,Z6887,Z1139,Z1139⟩,⟨(R u101 Z2320 101),Z7433,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3263⟩,⟨⟨(R u68 Z605 68),Z5829,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1379 91),(R Z7013 u40 40),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2503 57),(R (R Z7663 u40 40) u52 52),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3418⟩,⟨⟨Z725,Z6190,Z725,Z725⟩,⟨Z1524,Z7122,Z1524,Z1524⟩,⟨Z2821,Z7852,Z2821,Z2821⟩,Z3792⟩,⟨⟨(R u114 Z913 114),Z6486,(R u114 Z913 114),(R u114 Z913 114)⟩,⟨(R u37 Z1885 37),Z7280,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 (R u27 Z3014 27) 57),Z5095⟩⟩,⟨⟨⟨(R u72 (R u68 Z397 68) 72),Z5521,(R u72 (R u68 Z397 68) 72),(R u72 (R u68 Z397 68) 72)⟩,⟨(R u85 Z1187 85),(R Z6913 u52 52),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u106 Z2374 106),Z7476,(R u106 Z2374 106),(R u106 Z2374 106)⟩,Z3279⟩,⟨⟨(R Z668 u69 69),Z6038,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1398 27),Z7036,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2594,Z7686,Z2594,Z2594⟩,Z3495⟩,⟨⟨Z763,(R Z6263 u40 40),Z763,Z763⟩,⟨Z1550,Z7162,Z1550,Z1550⟩,Z2857,Z3861⟩,⟨⟨Z989,Z6532,Z989,Z989⟩,⟨(R u101 Z1999 101),Z7305,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z3112 57),Z5165⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5294,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z6628 u40 40),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z2170,(R Z7372 u40 40),Z2170,Z2170⟩,Z3187⟩,⟨⟨(R Z485 u42 42),Z5647,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1238,Z6944,Z1238,Z1238⟩,⟨Z2431,Z7517,Z2431,Z2431⟩,Z3310⟩,⟨⟨Z688,Z6094,Z688,Z688⟩,⟨(R u85 Z1481 85),Z7067,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z2708 37),Z7731,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3603⟩,⟨⟨(R Z803 u8 8),(R Z6336 u52 52),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1606,Z7199,Z1606,Z1606⟩,Z2900,Z4918⟩⟩,⟨⟨⟨Z247,Z5431,Z247,Z247⟩,⟨(R u85 Z1124 85),(R Z6692 u52 52),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2276,Z7405,Z2276,Z2276⟩,Z3239⟩,⟨⟨(R u91 Z557 91),Z5747,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1329,Z6980,Z1329,Z1329⟩,⟨Z2464,(R Z7562 u52 52),Z2464,Z2464⟩,Z3378⟩,⟨⟨Z710,(R Z6156 u52 52),Z710,Z710⟩,⟨Z1509,Z7092,Z1509,Z1509⟩,⟨(R Z2777 u38 38),(R Z7817 u40 40),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3727⟩,⟨⟨(R u65 Z859 65),(R Z6461 u40 40),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1651,Z7243,Z1651,Z1651⟩,(R u121 Z2939 121),Z5068⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z5491,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1148,Z6895,Z1148,Z1148⟩,⟨Z2339,(R Z7440 u52 52),Z2339,Z2339⟩,Z3267⟩,⟨⟨Z622,Z5847,Z622,Z622⟩,⟨(R u91 Z1383 91),(R Z7023 u52 52),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2529 121),Z7673,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩,⟨⟨Z729,(R Z6218 u52 52),Z729,Z729⟩,⟨Z1529,Z7126,Z1529,Z1529⟩,Z2831,Z3816⟩,⟨⟨(R u27 Z941 27),(R Z6501 u40 40),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1901 101),(R Z7287 u52 52),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 (R u91 Z3040 91) 121),Z5108⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5540,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1193,Z6918,Z1193,Z1193⟩,⟨Z2389,Z7481,Z2389,Z2389⟩,Z3283⟩,⟨⟨Z672,Z6046,Z672,Z672⟩,⟨(R u27 Z1402 27),Z7041,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2633,(R (R Z7708 u40 40) u52 52),Z2633,Z2633⟩,Z3515⟩,⟨⟨Z768,(R Z6278 u52 52),Z768,Z768⟩,⟨(R u27 Z1558 27),Z7166,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2863,Z3874⟩,⟨⟨(R u68 Z1018 68),(R Z6608 u40 40),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u72 Z2046 72),Z7317,(R u72 Z2046 72),(R u72 Z2046 72)⟩,(R u121 Z3138 121),Z5176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5215,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1031 68),(R (R Z6614 u40 40) u52 52),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u121 (R u106 Z2093 106) 121),Z7340,(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩,Z3155⟩,⟨⟨(R u65 Z441 65),Z5579,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1206,Z6927,Z1206,Z1206⟩,⟨Z2404,Z7488,Z2404,Z2404⟩,Z3294⟩,⟨⟨Z677,(R Z6070 u40 40),Z677,Z677⟩,⟨(R u91 Z1424 91),Z7050,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u114 Z2674 114),Z7720,(R u114 Z2674 114),(R u114 Z2674 114)⟩,Z3551⟩,⟨⟨Z774,Z6294,Z774,Z774⟩,⟨(R u91 Z1580 91),Z7171,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2888,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5340,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1107,Z6664,Z1107,Z1107⟩,⟨(R Z2219 u108 108),Z7383,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3200⟩,⟨⟨(R u106 Z501 106),Z5689,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6953,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2436 44),(R Z7541 u40 40),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3315⟩,⟨⟨Z699,Z6114,Z699,Z699⟩,⟨(R u85 Z1493 85),Z7076,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2738 101),(R Z7806 u40 40),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3616⟩,⟨⟨Z813,Z6346,Z813,Z813⟩,⟨Z1626,Z7212,Z1626,Z1626⟩,Z2905,Z5032⟩⟩,⟨⟨⟨(R u72 Z287 72),Z5441,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u85 Z1129 85),Z6704,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z2304 101),Z7423,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3251⟩,⟨⟨(R u44 Z578 44),Z5752,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1350,(R Z6988 u52 52),Z1350,Z1350⟩,⟨Z2476,Z7638,Z2476,Z2476⟩,Z3386⟩,⟨⟨Z715,Z6163,Z715,Z715⟩,⟨Z1515,Z7112,Z1515,Z1515⟩,⟨(R u114 Z2792 114),(R Z7838 u52 52),(R u114 Z2792 114),(R u114 Z2792 114)⟩,Z3747⟩,⟨⟨Z883,Z6472,Z883,Z883⟩,⟨Z1657,(R Z7266 u40 40),Z1657,Z1657⟩,(R u121 Z2944 121),Z5081⟩⟩,⟨⟨⟨(R u72 Z387 72),Z5504,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R Z1174 u21 21),Z6900,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R Z2355 u38 38) u42 42),(R Z7463 u40 40),(R (R Z2355 u38 38) u42 42),(R (R Z2355 u38 38) u42 42)⟩,Z3272⟩,⟨⟨Z644,Z5852,Z644,Z644⟩,⟨(R u91 Z1389 91),Z7028,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u114 Z2574 114),(R Z7678 u52 52),(R u114 Z2574 114),(R u114 Z2574 114)⟩,Z3470⟩,⟨⟨Z752,Z6234,Z752,Z752⟩,⟨Z1540,(R Z7149 u40 40),Z1540,Z1540⟩,Z2842,Z3824⟩,⟨⟨(R u91 Z971 91),Z6514,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u35 Z1971 35) 37),Z7295,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R (R Z3099 u108 108) u122 122),Z5127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1037,(R Z6619 u40 40),Z1037,Z1037⟩,⟨(R u121 Z2106 121),Z7347,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3173⟩,⟨⟨Z455,Z5600,Z455,Z455⟩,⟨(R Z1222 u8 8),Z6934,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2411,Z7507,Z2411,Z2411⟩,Z3301⟩,⟨⟨Z681,Z6080,Z681,Z681⟩,⟨(R u91 Z1429 91),Z7056,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u114 Z2686 114),Z7724,(R u114 Z2686 114),(R u114 Z2686 114)⟩,Z3570⟩,⟨⟨Z780,(R Z6317 u40 40),Z780,Z780⟩,⟨(R u91 Z1590 91),(R Z7184 u52 52),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2892,Z4905⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z5361,(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨Z1111,Z6668,Z1111,Z1111⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z7388 u52 52),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R Z3207 u122 122)⟩,⟨⟨(R u91 Z541 91),Z5731,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6958,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2442 44),(R Z7545 u40 40),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3321⟩,⟨⟨Z703,(R Z6138 u40 40),Z703,Z703⟩,⟨Z1502,Z7080,Z1502,Z1502⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7810 u40 40),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3645⟩,⟨⟨(R u72 Z818 72),(R Z6386 u52 52),(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1641,Z7233,Z1641,Z1641⟩,Z2910,Z5051⟩⟩,⟨⟨⟨(R Z322 u8 8),Z5457,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1136,Z6884,Z1136,Z1136⟩,⟨(R u101 Z2313 101),(R Z7430 u52 52),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3259⟩,⟨⟨(R u68 Z596 68),Z5821,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R Z1358 u122 122),(R Z7010 u40 40),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R Z2484 u108 108),Z7642,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3413⟩,⟨⟨Z721,Z6174,Z721,Z721⟩,⟨Z1519,Z7116,Z1519,Z1519⟩,⟨Z2808,(R Z7844 u52 52),Z2808,Z2808⟩,Z3754⟩,⟨⟨(R Z906 u50 50),(R Z6480 u52 52),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u37 Z1879 37),(R Z7270 u40 40),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2953 57),Z5090⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z5510,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R u85 Z1178 85),Z6906,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u106 Z2367 106),(R Z7467 u40 40),(R u106 Z2367 106),(R u106 Z2367 106)⟩,Z3276⟩,⟨⟨Z660,Z5872,Z660,Z660⟩,⟨Z1394,(R Z7032 u52 52),Z1394,Z1394⟩,⟨(R u114 (R u98 Z2583 98) 114),(R Z7683 u52 52),(R u114 (R u98 Z2583 98) 114),(R u114 (R u98 Z2583 98) 114)⟩,Z3486⟩,⟨⟨Z759,Z6250,Z759,Z759⟩,⟨Z1547,(R Z7159 u52 52),Z1547,Z1547⟩,Z2854,Z3854⟩,⟨⟨(R u91 Z980 91),Z6524,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1986 101),Z7302,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R Z3103 u108 108),Z5144⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5288,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1079 85),(R Z6625 u40 40),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u106 (R u98 Z2152 98) 106),Z7351,(R u106 (R u98 Z2152 98) 106),(R u106 (R u98 Z2152 98) 106)⟩,Z3180⟩,⟨⟨(R Z482 u42 42),Z5625,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1234,Z6941,Z1234,Z1234⟩,⟨Z2424,Z7511,Z2424,Z2424⟩,Z3306⟩,⟨⟨Z685,(R Z6088 u52 52),Z685,Z685⟩,⟨(R Z1469 u21 21),(R Z7064 u52 52),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2700,(R Z7728 u52 52),Z2700,Z2700⟩,Z3591⟩,⟨⟨(R Z799 u8 8),Z6326,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1597 91),(R Z7194 u40 40),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2896,Z4913⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5372,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1115,Z6682,Z1115,Z1115⟩,⟨(R u44 Z2242 44),Z7395,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3219⟩,⟨⟨(R u91 Z550 91),Z5737,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1307,Z6977,Z1307,Z1307⟩,⟨Z2451,Z7558,Z2451,Z2451⟩,Z3373⟩,⟨⟨Z707,Z6147,Z707,Z707⟩,⟨Z1506,Z7089,Z1506,Z1506⟩,⟨(R (R Z2774 u38 38) u50 50),(R (R Z7814 u40 40) u52 52),(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,Z3668⟩,⟨⟨Z826,Z6398,Z826,Z826⟩,⟨Z1647,Z7237,Z1647,Z1647⟩,(R u121 Z2936 121),Z5062⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5484,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1140,Z6889,Z1140,Z1140⟩,⟨(R u101 Z2322 101),(R Z7436 u40 40),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3264⟩,⟨⟨(R u68 Z608 68),Z5832,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1380 91),(R Z7014 u40 40),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 (R u114 Z2516 114) 121),(R Z7664 u40 40),(R u121 (R u114 Z2516 114) 121),(R u121 (R u114 Z2516 114) 121)⟩,Z3420⟩,⟨⟨Z726,Z6192,Z726,Z726⟩,⟨Z1525,Z7123,Z1525,Z1525⟩,Z2824,Z3810⟩,⟨⟨(R u114 Z918 114),Z6488,(R u114 Z918 114),(R u114 Z918 114)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z7281,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u57 (R u27 Z3015 27) 57),Z5098⟩⟩,⟨⟨⟨(R u72 (R u68 Z398 68) 72),Z5529,(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨(R u85 Z1188 85),Z6914,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2379 u102 102),Z7477,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3280⟩,⟨⟨(R Z669 u69 69),Z6040,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1399 27),Z7037,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u35 Z2613 35),Z7687,(R u35 Z2613 35),(R u35 Z2613 35)⟩,Z3508⟩,⟨⟨Z764,(R Z6264 u40 40),Z764,Z764⟩,⟨Z1551,(R Z7163 u52 52),Z1551,Z1551⟩,Z2858,Z3864⟩,⟨⟨(R Z1011 u52 52),(R Z6605 u40 40),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z2000 101),Z7308,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z3132 121),Z5168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5327,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6654,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u44 (R u35 Z2175 35) 44),(R (R Z7373 u40 40) u52 52),(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,Z3193⟩,⟨⟨Z486,Z5660,Z486,Z486⟩,⟨Z1240,Z6945,Z1240,Z1240⟩,⟨Z2432,(R Z7518 u52 52),Z2432,Z2432⟩,Z3311⟩,⟨⟨Z689,Z6096,Z689,Z689⟩,⟨(R u85 Z1482 85),Z7068,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2729 101),Z7732,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3604⟩,⟨⟨(R u72 Z808 72),Z6338,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1618,Z7200,Z1618,Z1618⟩,Z2901,Z4953⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5432,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1125 85),(R Z6694 u52 52),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z2278 37),Z7406,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3240⟩,⟨⟨(R u91 Z558 91),Z5748,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1330,Z6981,Z1330,Z1330⟩,⟨Z2465,(R Z7563 u52 52),Z2465,Z2465⟩,Z3380⟩,⟨⟨Z711,Z6158,Z711,Z711⟩,⟨Z1511,Z7093,Z1511,Z1511⟩,⟨(R (R Z2778 u38 38) u50 50),(R Z7833 u52 52),(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩,Z3742⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z6462 u40 40),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1652,(R Z7244 u52 52),Z1652,Z1652⟩,(R u121 Z2940 121),Z5071⟩⟩,⟨⟨⟨(R u72 Z383 72),Z5492,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1154,Z6896,Z1154,Z1154⟩,⟨(R (R Z2350 u38 38) u42 42),Z7441,(R (R Z2350 u38 38) u42 42),(R (R Z2350 u38 38) u42 42)⟩,Z3268⟩,⟨⟨Z639,Z5848,Z639,Z639⟩,⟨(R u91 Z1384 91),Z7024,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u114 Z2568 114),(R Z7674 u52 52),(R u114 Z2568 114),(R u114 Z2568 114)⟩,Z3445⟩,⟨⟨Z733,Z6222,Z733,Z733⟩,⟨Z1534,Z7127,Z1534,Z1534⟩,Z2834,Z3817⟩,⟨⟨(R u27 Z945 27),(R Z6502 u40 40),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R Z7288 u52 52),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,(R u121 (R u91 Z3041 91) 121),Z5111⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5559,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1194,Z6920,Z1194,Z1194⟩,⟨Z2392,(R Z7483 u52 52),Z2392,Z2392⟩,Z3284⟩,⟨⟨Z673,Z6048,Z673,Z673⟩,⟨(R u27 Z1403 27),Z7042,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2641 u99 99),(R Z7709 u40 40),(R Z2641 u99 99),(R Z2641 u99 99)⟩,Z3539⟩,⟨⟨Z770,Z6282,Z770,Z770⟩,⟨(R u27 Z1559 27),(R Z7167 u52 52),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2868,Z3875⟩,⟨⟨(R u68 Z1021 68),(R Z6609 u40 40),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u72 Z2047 72),(R Z7335 u40 40),(R u72 Z2047 72),(R u72 Z2047 72)⟩,(R u121 Z3142 121),Z5177⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30968 ok30968)
