import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s35474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16712114409) (lf 792723699739787300) (lf 155653)) (node (lf 125906229436549) (lf 3441021) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 9150395794262824747036) (lf 1728707) (lf 1728707)) (node (lf 15504023779) (lf 8855473108646722584676) (lf 15504023779) (lf 15504023779))) (node (node (lf 663567) (lf 141304359002361) (lf 663567) (lf 663567)) (node (lf 61027123601455) (lf 878300894658461736) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925315) (lf 7822257243650597011486) (lf 1925315) (lf 1925315)) (node (lf 66527500755017) (lf 1112511167039520838) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10268893333) (lf 3326247) (lf 10268893333) (lf 10268893333)) (node (lf 93091568007182266614972436) (lf 1116999922454822970) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832803989) (lf 9150620980841263448104) (lf 14832803989) (lf 14832803989)) (node (lf 110016382146554406048989228) (lf 11006509092) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 122606218043535) (lf 3408215) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860085) (lf 1144046259834699888) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605909) (lf 8265105217603160948794) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303419347121) (lf 693632411967373326) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1335431) (lf 16980598971) (lf 990888681219424304) (lf 1335431)) (node (lf 15503532199) (lf 878300893584719896) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 8265042150715703230492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425509) (lf 11812134960) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14161207443) (lf 141303419248833) (lf 14161207443) (lf 14161207443)) (node (lf 12819226767) (lf 878304193461829676) (lf 12819226767) (lf 12819226767)) (node (lf 7449747535) (lf 9150666011339979096094) (lf 7449747535) (lf 7449747535)) (node (lf 108807751456828358694338600) (lf 120955809267726) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 102815008776339) (lf 3408183) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 1008916274136809539) (lf 1515687) (lf 1515687)) (node (lf 14967038151) (lf 8855337969871575646252) (lf 14967038151) (lf 14967038151)) (node (lf 8855504637150434525356) (lf 13153894460) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 6509830173) (lf 3318163) (lf 6509830173) (lf 6509830173)) (node (lf 1564735) (lf 8264852999531353325596) (lf 1564735) (lf 1564735)) (node (lf 139103053652125) (lf 9298239979323086733370) (lf 139103053652125) (lf 139103053652125)) (node (lf 2007267) (lf 999877188910546958) (lf 2007267) (lf 2007267)))) (node (node (node (lf 107763146588293) (lf 14020088509751603462204) (lf 1062957271447371844) (lf 107763146588293)) (node (lf 128104984289447) (lf 878300893853155356) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 9371909845535072895004) (lf 1646665) (lf 1646665)) (node (lf 8707908163813707907236) (lf 15570722920) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 99516339658901) (lf 3178761) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362477609) (lf 963877534318641198) (lf 4362477609) (lf 4362477609)) (node (lf 7583965257) (lf 8486313014205142695976) (lf 7583965257) (lf 7583965257)) (node (lf 136905372803241) (lf 127553281785876) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 51129505521685) (lf 3522881) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639541) (lf 1080980471888609364) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 7084360467899201519662) (lf 16711852233) (lf 16711852233)) (node (lf 110621361578709332299202606) (lf 17181474884) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1008911880453062808) (lf 3178861) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819325087) (lf 9150341751067296202780) (lf 12819325087) (lf 12819325087)) (node (lf 105785658228184424664186958) (lf 8855446071655795523656) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8121131061) (lf 891794095449096212) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 9740205152083657146372) (lf 14093884496544902529086) (lf 1153051261743759452) (lf 9740205152083657146372)) (node (lf 128654538801314) (lf 878296495940796446) (lf 128654538801314) (lf 128654538801314)) (node (lf 647245) (lf 9298239962830412316700) (lf 647245) (lf 647245)) (node (lf 128108608413863) (lf 806241101328810020) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10268893331) (lf 3424537) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497320616) (lf 1008913530995081268) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 46734814781461) (lf 9150485872852442087464) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846266603) (lf 90170691190816) (lf 16846266603) (lf 16846266603))) (node (node (lf 52229017165847) (lf 3244363) (lf 52229017165847) (lf 52229017165847)) (node (lf 16711622809) (lf 1080987068958376032) (lf 16711622809) (lf 16711622809)) (node (lf 8255168603) (lf 8855392017465150701620) (lf 8255168603) (lf 8255168603)) (node (lf 62129856716849) (lf 129757136912476) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88255274414894044227608610) (lf 3424627) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115288670369) (lf 6641611578635998052380) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457348640) (lf 9372081006510169096264) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 16443416757) (lf 792721500716531744) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 548871) (lf 17249018041) (lf 882795692287361060) (lf 548871)) (node (lf 8412526037914533249156) (lf 3383707) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 7379535384781250838556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 9372063007504822370404) (lf 1876069) (lf 1876069))) (node (node (lf 401441) (lf 141304358969537) (lf 401441) (lf 401441)) (node (lf 91277957943850287122137102) (lf 954870334661230632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6241787981) (lf 9150422816960100646942) (lf 6241787981) (lf 6241787981)) (node (lf 62129454227529) (lf 129754385449040) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12416393365) (lf 3522857) (lf 12416393365) (lf 12416393365)) (node (lf 828761849185206420) (lf 954870336271843392) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134705007206597) (lf 6862999537914772619308) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104396091627) (lf 129753378816036) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 8191210140627843104910) (lf 3539287) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738221977645) (lf 1144052856904466556) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556749) (lf 8486511182484352008250) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153054011731837104) (lf 8560009904213916385294) (lf 1153054011731837104) (lf 1153054011731837104)))) (node (node (node (lf 1597603) (lf 16846250171) (lf 1071953475720052784) (lf 1597603)) (node (lf 15503581351) (lf 954870333587488792) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 9150485866255372320796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134706081112293) (lf 13154803780) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 29139004497941) (lf 9482770506746634698944) (lf 29139004497941) (lf 29139004497941)) (node (lf 131404458745999) (lf 963877534184423468) (lf 131404458745999) (lf 131404458745999)) (node (lf 5302181903) (lf 8412490009113151242280) (lf 5302181903) (lf 5302181903)) (node (lf 128108608659657) (lf 130851414065166) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 981871590655615122) (lf 3359035) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466535) (lf 1035937878545055816) (lf 1466535) (lf 1466535)) (node (lf 15101255893) (lf 9298113870836938735660) (lf 15101255893) (lf 15101255893)) (node (lf 1957999) (lf 14898937916) (lf 1957999) (lf 1957999))) (node (node (lf 88521357631641) (lf 3440993) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523358271) (lf 9297870667660967264284) (lf 8523358271) (lf 8523358271)) (node (lf 9298167940976811278492) (lf 9371846814931498893376) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023651) (lf 990869989521752078) (lf 2023651) (lf 2023651)))) (node (node (node (lf 4764852231) (lf 141304224719085) (lf 999907975236288582) (lf 4764852231)) (node (lf 128105521225897) (lf 954870333855924252) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729796874311) (lf 9150593952646429409308) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 15972810803) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670533) (lf 3326217) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494649641645491191848) (lf 1035935128356700206) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5839167571) (lf 8412553059507934543912) (lf 5839167571) (lf 5839167571)) (node (lf 9150666052579048063144) (lf 87971265249306) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 88521223397525) (lf 3227973) (lf 88521223397525) (lf 88521223397525)) (node (lf 3825541145) (lf 1008923970718318659) (lf 3825541145) (lf 3825541145)) (node (lf 16711950489) (lf 7896107279136445759534) (lf 16711950489) (lf 16711950489)) (node (lf 9372026984762366017742) (lf 127556637229126) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1351843) (lf 3309933) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 6641602571436743295004) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612319) (lf 8486529204579442917448) (lf 140202699612319) (lf 140202699612319)) (node (lf 7852564565) (lf 1071938082557263892) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 3154370575) (lf 141304358985951) (lf 3154370575) (lf 3154370575)) (node (lf 1417261) (lf 878307491057238046) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 9372080982320913285148) (lf 876623) (lf 876623)) (node (lf 9076870068535266394278) (lf 98418102501424) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10671546515) (lf 3195163) (lf 10671546515) (lf 10671546515)) (node (lf 1080969475564863656) (lf 1080971125033140276) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12544308438262509879364) (lf 8412670153098246389800) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1958123) (lf 108862389141536) (lf 1958123) (lf 1958123))) (node (node (lf 88521357615255) (lf 3178833) (lf 88521357615255) (lf 88521357615255)) (node (lf 11585104751533025091634) (lf 1144037463741677664) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 104576584825608357357961242) (lf 7896107285733515526202) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 62129454063665) (lf 129757271130206) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 88255274414894044227608580) (lf 3375481) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 869299194036617376) (lf 7895990175650529263644) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025212065) (lf 8855464092651374805076) (lf 123710025212065) (lf 123710025212065)) (node (lf 974935) (lf 8560172043696106668064) (lf 974935) (lf 974935))))) (node (node (node (node (lf 548883) (lf 8523849851) (lf 999895880608219184) (lf 548883)) (node (lf 3154452519) (lf 3506559) (lf 3154452519) (lf 3154452519)) (node (lf 97926681115943859833552900) (lf 8486340029205837201436) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 64328477483045) (lf 12013699092) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1204243) (lf 141304224751857) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 1035935127954047016) (lf 16040468655) (lf 16040468655)) (node (lf 7315628109) (lf 9150485867354883948574) (lf 7315628109) (lf 7315628109)) (node (lf 57731139051561) (lf 84671925010446) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 32437673631771) (lf 3309873) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098977826827436180) (lf 1035935129564659776) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641470535) (lf 9297969755648862617644) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507057823949) (lf 108863462883376) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2214846493) (lf 3244381) (lf 2214846493) (lf 2214846493)) (node (lf 68723839311917) (lf 9371846792941266337816) (lf 68723839311917) (lf 68723839311917)) (node (lf 105181121531399715726917660) (lf 9371954898024021098554) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 958563) (lf 7231916388498450808846) (lf 958563) (lf 958563)))) (node (node (node (lf 303109) (lf 68727731888189) (lf 8781695110963702595632) (lf 303109)) (node (lf 3288670245) (lf 1116999920173121560) (lf 3288670245) (lf 3288670245)) (node (lf 118210990497927) (lf 8412670146501176623132) (lf 118210990497927) (lf 118210990497927)) (node (lf 134705812644005) (lf 655411) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 83417800140907063963435012) (lf 3195139) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719405) (lf 1080971124496269356) (lf 3288719405) (lf 3288719405)) (node (lf 14966972615) (lf 9297933724652820332584) (lf 14966972615) (lf 14966972615)) (node (lf 136904835915945) (lf 90169885884436) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1286173) (lf 3195197) (lf 1286173) (lf 1286173)) (node (lf 2023615) (lf 1135017065582231563) (lf 2023615) (lf 2023615)) (node (lf 15101255881) (lf 9371954890327439704108) (lf 15101255881) (lf 15101255881)) (node (lf 62129856897071) (lf 2097212) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 106113677893785) (lf 3457381) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228243487) (lf 6641584557038233780252) (lf 4228243487) (lf 4228243487)) (node (lf 53332690034775) (lf 9150539933640156676168) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056371) (lf 1153042460416114702) (lf 2056371) (lf 2056371)))) (node (node (node (lf 13355901063) (lf 1153060609606975724) (lf 1044956066809086032) (lf 13355901063)) (node (lf 1044936279962468516) (lf 1035935127148740636) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436416069) (lf 8855464061865049227292) (lf 5436416069) (lf 5436416069)) (node (lf 61029808136231) (lf 2097331) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7822230220957885309074) (lf 3293455) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783081) (lf 1135014320159031342) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698586323) (lf 9297996775047603634216) (lf 14698586323) (lf 14698586323)) (node (lf 1925227) (lf 107762474844186) (lf 1925227) (lf 1925227))) (node (node (lf 87971467575444) (lf 3162439) (lf 87971467575444) (lf 87971467575444)) (node (lf 12416622761) (lf 1080981571400237142) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253227672) (lf 8855464071760653877294) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9372026984762097385646) (lf 14764703824) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 7822194192156302082076) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9371954918371161194654) (lf 8855473093253559795784) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16712114405) (lf 8117288053041151606810) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 113811198828687) (lf 141304358756543) (lf 113811198828687) (lf 113811198828687)) (node (lf 59927477723173) (lf 1035935127282958366) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695949) (lf 8412471989217083588638) (lf 1695949) (lf 1695949)) (node (lf 1908841) (lf 1112519961656279088) (lf 1908841) (lf 1908841))) (node (node (lf 14429642887) (lf 3326235) (lf 14429642887) (lf 14429642887)) (node (lf 1532083) (lf 878307492936286266) (lf 1532083) (lf 1532083)) (node (lf 14832804051) (lf 9150593959243499175976) (lf 14832804051) (lf 14832804051)) (node (lf 68727060930667) (lf 127554087092256) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 88521357582479) (lf 3293521) (lf 88521357582479) (lf 88521357582479)) (node (lf 16845856923) (lf 1135032463510175844) (lf 16845856923) (lf 16845856923)) (node (lf 14832853147) (lf 9371846811632964010042) (lf 14832853147) (lf 14832853147)) (node (lf 132507192107241) (lf 130857453863016) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 125906229436579) (lf 3473785) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933327044768) (lf 9297942725255005323292) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17248821469) (lf 9372081013107238862932) (lf 17248821469) (lf 17248821469)) (node (lf 2023639) (lf 1062937480238071840) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 1204357) (lf 8523833403) (lf 8707746005082144538672) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 878287699444989976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377182341) (lf 9371783744745506291740) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304280612) (lf 16577200160) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10134659219) (lf 141304224686273) (lf 10134659219) (lf 10134659219)) (node (lf 131404458762415) (lf 1144021519011135528) (lf 131404458762415) (lf 131404458762415)) (node (lf 129757137707204) (lf 9298113863140357341214) (lf 129757137707204) (lf 129757137707204)) (node (lf 66527500509225) (lf 9529950222) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 85232590957989897477251082) (lf 3473717) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 319511) (lf 1144021520621748288) (lf 319511) (lf 319511)) (node (lf 12618104422856248573974) (lf 9150422824656682041388) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104127590605) (lf 127555160834096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 4362346527) (lf 3162463) (lf 4362346527) (lf 4362346527)) (node (lf 68723570745373) (lf 6862900449926877265948) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766813) (lf 8855473085556978401338) (lf 139103053766813) (lf 139103053766813)) (node (lf 811091) (lf 8781442890692871716878) (lf 811091) (lf 811091)))) (node (node (node (lf 4630814725) (lf 14020088513050675347516) (lf 8560181070686570725444) (lf 4630814725)) (node (lf 7046832169) (lf 878288799225069596) (lf 7046832169) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 9371900838335818137628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 14765416540) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 83418980840616371656237060) (lf 3326211) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7583703087) (lf 878300895061114926) (lf 7583703087) (lf 7583703087)) (node (lf 14966972559) (lf 6862999535715749363752) (lf 14966972559) (lf 14966972559)) (node (lf 132506789388457) (lf 108861583835156) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 33537051025429) (lf 3350935) (lf 33537051025429) (lf 33537051025429)) (node (lf 9076653869361316282518) (lf 1144024269602144328) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868569) (lf 9150620983040286703660) (lf 16711868569) (lf 16711868569)) (node (lf 69826438291503) (lf 122058944790596) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1008894837821505688) (lf 3457383) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575599) (lf 8264898035527627112476) (lf 12953575599) (lf 12953575599)) (node (lf 53332690001951) (lf 9298122893429356281928) (lf 53332690001951) (lf 53332690001951)) (node (lf 2007157) (lf 720657309608706068) (lf 2007157) (lf 2007157)))) (node (node (node (lf 335897) (lf 1153060609204256988) (lf 1062977062656868432) (lf 335897)) (node (lf 12550791341) (lf 1134992876326379548) (lf 12550791341) (lf 12550791341)) (node (lf 128106595147973) (lf 8855473069064303984668) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777123) (lf 98417028759584) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1237015) (lf 3227925) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 900818886352863243) (lf 132503030833321) (lf 132503030833321)) (node (lf 8043744303020015894674) (lf 8265042157312772997160) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449960547) (lf 122056126218266) (lf 7449960547) (lf 7449960547))) (node (node (lf 120957017759892) (lf 3293511) (lf 120957017759892) (lf 120957017759892)) (node (lf 12953526425) (lf 1144031966183538774) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 8412616116499787612212) (lf 1794139) (lf 1794139)) (node (lf 62129856946257) (lf 15972810832) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139809902597) (lf 3482023) (lf 29139809902597) (lf 29139809902597)) (node (lf 11806208974138999439392) (lf 8855211860285916020764) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1843297) (lf 9150666034429723279432) (lf 1843297) (lf 1843297)) (node (lf 16980549845) (lf 990876586591354906) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 113261375897743) (lf 9445881521099734106302) (lf 113261375897743) (lf 113261375897743)) (node (lf 130304007577765) (lf 1144001175226662923) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695939) (lf 8264916051025648255006) (lf 1695939) (lf 1695939)) (node (lf 57731273498665) (lf 135802840023108) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2214797333) (lf 3227941) (lf 2214797333) (lf 2214797333)) (node (lf 33538930286613) (lf 1008913531397734458) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510330785941) (lf 9150611973642008690728) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727060930605) (lf 96768029491236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 122608365609119) (lf 3473749) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026781) (lf 1135033563021803622) (lf 35738222026781) (lf 35738222026781)) (node (lf 14698569883) (lf 8855392020763685584954) (lf 14698569883) (lf 14698569883)) (node (lf 132507192074417) (lf 17181818990) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 125906229469349) (lf 3219847) (lf 125906229469349) (lf 125906229469349)) (node (lf 581699) (lf 7379508363183486566428) (lf 581699) (lf 581699)) (node (lf 1153045214564941984) (lf 9298185957018279116896) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 13872496543863466164280) (lf 1153043561135718432) (lf 13872496543863466164280) (lf 13872496543863466164280)))))) (node (node (node (node (node (lf 286725) (lf 16712114361) (lf 8707655926492527198244) (lf 286725)) (node (lf 6641602578041397330052) (lf 3506557) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1859779) (lf 9297969746852769595420) (lf 1859779) (lf 1859779)) (node (lf 15772459235) (lf 9150621013826612281444) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288604687) (lf 141304359002353) (lf 3288604687) (lf 3288604687)) (node (lf 61026184060943) (lf 878304193193394216) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 7896044219945569435678) (lf 1925339) (lf 1925339)) (node (lf 66527500754985) (lf 1112519963132674118) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805780631) (lf 3408169) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 1135014320964337722) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416773) (lf 9298194933431208296488) (lf 16443416773) (lf 16443416773)) (node (lf 110016824881924623630434348) (lf 120957285662756) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7010483411371519295630) (lf 3424599) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064438813) (lf 1135043458626453624) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057749) (lf 8855401027962940342330) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303419314353) (lf 8117261024846317568014) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 1597575) (lf 17114816747) (lf 999895880608383024) (lf 1597575)) (node (lf 11745419427) (lf 878304192119652376) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 8412616103305648078876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681093) (lf 16577331248) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 14161240211) (lf 9482770506747171700960) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 878307491996762156) (lf 16040583343) (lf 16040583343)) (node (lf 5436465167) (lf 9372062969021915398174) (lf 5436465167) (lf 5436465167)) (node (lf 108807751488355205487591464) (lf 122055320911886) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 120409073901723) (lf 3424567) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515671) (lf 1008916280780783688) (lf 1515671) (lf 1515671)) (node (lf 14967038103) (lf 9150485875051465343020) (lf 14967038103) (lf 14967038103)) (node (lf 9298240007368015970476) (lf 13288128572) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 4362346521) (lf 3342687) (lf 4362346521) (lf 4362346521)) (node (lf 4362592315) (lf 8412426952121298173980) (lf 4362592315) (lf 4362592315)) (node (lf 9298167940976811344076) (lf 9298276008120105762874) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2007251) (lf 882783597659455502) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1105927) (lf 141304224768237) (lf 1071964470836330564) (lf 1105927)) (node (lf 101716705222821) (lf 878304192388087836) (lf 101716705222821) (lf 101716705222821)) (node (lf 44535120453701) (lf 8412724189696705167388) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003056068993060733092) (lf 16577790056) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 117108525703317) (lf 3211529) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446953) (lf 1008901980485607470) (lf 62126769446953) (lf 62126769446953)) (node (lf 7584096337) (lf 8855247895680004816936) (lf 7584096337) (lf 7584096337)) (node (lf 132506789159081) (lf 129752305074196) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 51131384602653) (lf 3547567) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543145) (lf 1117009268907638868) (lf 4362543145) (lf 4362543145)) (node (lf 14295834777) (lf 8412526041208705155118) (lf 14295834777) (lf 14295834777)) (node (lf 132507192058031) (lf 13288210502) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1335331) (lf 3195245) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 9297915703657241051164) (lf 17114325179) (lf 17114325179)) (node (lf 105784551419033653416149022) (lf 9150593976835685220424) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389566565) (lf 990873288056635412) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 122891) (lf 14093884496544902398014) (lf 1153049062854688862) (lf 122891)) (node (lf 128655344124076) (lf 878297595452440606) (lf 128655344124076) (lf 128655344124076)) (node (lf 630851) (lf 9372026939125384740892) (lf 630851) (lf 630851)) (node (lf 131407143526599) (lf 98417297031204) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10671562903) (lf 3473689) (lf 10671562903) (lf 10671562903)) (node (lf 1080961229026328744) (lf 1026927929504596020) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 64327672045637) (lf 9298059825442386935848) (lf 64327672045637) (lf 64327672045637)) (node (lf 1941739) (lf 96767761055776) (lf 1941739) (lf 1941739))) (node (node (lf 52229017165839) (lf 3260747) (lf 52229017165839) (lf 52229017165839)) (node (lf 9150449853405299277976) (lf 1117015865977405536) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376087579) (lf 9371954894725486215220) (lf 6376087579) (lf 6376087579)) (node (lf 62129722695761) (lf 130856648556636) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88255274378863047984037892) (lf 3473779) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197695665) (lf 6862972507520915324956) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457250336) (lf 8412724220483030745172) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 991351) (lf 8560081971703559094304) (lf 991351) (lf 991351))))) (node (node (node (node (lf 155659) (lf 16712016057) (lf 990882084149657636) (lf 155659)) (node (lf 8412526040113556504708) (lf 3408255) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 7822257242551085383708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 55531981545509) (lf 9150666050922397696102) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 663585) (lf 141304358904033) (lf 663585) (lf 663585)) (node (lf 11879702695) (lf 963877533915988008) (lf 11879702695) (lf 11879702695)) (node (lf 7315529805) (lf 9297996769550045495326) (lf 7315529805) (lf 7315529805)) (node (lf 62129454227497) (lf 135805658841168) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12416458905) (lf 3408175) (lf 12416458905) (lf 12416458905)) (node (lf 1098979476296319140) (lf 963877535526600768) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510330671253) (lf 7084360466799689891884) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104127639781) (lf 130852890460196) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 8191210140627843072142) (lf 3490139) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221977629) (lf 6641530511643681980440) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 8855446063959214129210) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153054011731804336) (lf 8781370833098833657870) (lf 1153054011731804336) (lf 1153054011731804336)))) (node (node (node (lf 873787397950718084) (lf 16846119099) (lf 8707854091473201627184) (lf 873787397950718084)) (node (lf 15503515783) (lf 1008913529116033048) (lf 15503515783) (lf 15503515783)) (node (lf 98531217785703672605851654) (lf 9298059818845317169180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132933) (lf 16577495108) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 46731190542357) (lf 9482770504547611443392) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 1008913530458210348) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449862223) (lf 8486276985408123666472) (lf 7449862223) (lf 7449862223)) (node (lf 128108608659625) (lf 17181032462) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 981886983952629915) (lf 3391803) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466519) (lf 1080973869248479243) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 8265105209906579554348) (lf 14430150857) (lf 14430150857)) (node (lf 62129856929895) (lf 15570108476) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 106113677910173) (lf 3490145) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341807) (lf 9371657643955939688476) (lf 4228341807) (lf 4228341807)) (node (lf 9298154428528259072156) (lf 9371954901322555981888) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2023603) (lf 1044913185855504398) (lf 2023603) (lf 2023603)))) (node (node (node (lf 10134610055) (lf 141304224719069) (lf 1071965570347958342) (lf 10134610055)) (node (lf 828759099802173604) (lf 963877533110681628) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436416071) (lf 9298167905236374257692) (lf 5436416071) (lf 5436416071)) (node (lf 61029942616135) (lf 15973376110) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 117110136348821) (lf 3162383) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 1080959575597277230) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839151123) (lf 8486340035802906968104) (lf 5839151123) (lf 5839151123)) (node (lf 9150634525732254580904) (lf 90170288537626) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 121506840682651) (lf 3260741) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639529) (lf 1008923977362178134) (lf 8120639529) (lf 8120639529)) (node (lf 16711753881) (lf 8265042160611307880494) (lf 16711753881) (lf 16711753881)) (node (lf 9372026984762366017710) (lf 129755660517446) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 15235063971) (lf 3342701) (lf 15235063971) (lf 15235063971)) (node (lf 9371810785588751483038) (lf 6862963500321660567580) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699579551) (lf 8855464086054305038408) (lf 140202699579551) (lf 140202699579551)) (node (lf 7852564533) (lf 140747421122580) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 81605370723245044522893318) (lf 141304358985919) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 33538393350181) (lf 900827138461597726) (lf 33538393350181) (lf 33538393350181)) (node (lf 876611) (lf 6862945487022662680606) (lf 876611) (lf 876611)) (node (lf 9076843046387410583718) (lf 1044933531652653104) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14429642899) (lf 3244315) (lf 14429642899) (lf 14429642899)) (node (lf 434227) (lf 1116999922052169780) (lf 434227) (lf 434227)) (node (lf 12544200348022960848916) (lf 9298113868637915480104) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1925347) (lf 10738073632) (lf 1925347) (lf 1925347))) (node (node (lf 88521357615247) (lf 3211601) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665754) (lf 1035953271707844708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967087323) (lf 8412616119798322495546) (lf 14967087323) (lf 14967087323)) (node (lf 13577312605488510992432) (lf 130856782774366) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 99517145063587) (lf 3408249) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231119024) (lf 8264925057125391384604) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821471) (lf 9298185950421209350228) (lf 17248821471) (lf 17248821471)) (node (lf 2040055) (lf 8707745996286051516448) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 548899) (lf 8389615723) (lf 7305793455477668479024) (lf 548899)) (node (lf 6912548903) (lf 3539327) (lf 6912548903) (lf 6912548903)) (node (lf 125907840344261) (lf 8855274910680699322396) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 12013748250) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812111379) (lf 141304224751841) (lf 1812111379) (lf 1812111379)) (node (lf 97318524477583) (lf 1080971124227833896) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 9371846796239801221150) (lf 14832738501) (lf 14832738501)) (node (lf 66528037642313) (lf 87970459942926) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 50029859659795) (lf 3375413) (lf 50029859659795) (lf 50029859659795)) (node (lf 516153) (lf 1080971125838446656) (lf 516153) (lf 516153)) (node (lf 52232641372183) (lf 7084387488397454164012) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057823917) (lf 11811815472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 53328528793629) (lf 3277149) (lf 53328528793629) (lf 53328528793629)) (node (lf 33538661785629) (lf 6198817663272125448220) (lf 33538661785629) (lf 33538661785629)) (node (lf 105181121517887267174711324) (lf 8486529196882861523002) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 958547) (lf 792711605111881742) (lf 958547) (lf 958547)))) (node (node (node (lf 565253) (lf 68727329366077) (lf 891820483057057852) (lf 565253)) (node (lf 57727649128485) (lf 1135014318682636312) (lf 57727649128485) (lf 57727649128485)) (node (lf 127007083520135) (lf 8855392004271011168284) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108474179749) (lf 1466448) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 83418980732527781374738436) (lf 3227907) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719401) (lf 1116999921515298860) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 6862972514117985091624) (lf 16040714439) (lf 16040714439)) (node (lf 128108608430249) (lf 96766955749396) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 18143888236565) (lf 3277117) (lf 18143888236565) (lf 18143888236565)) (node (lf 1368215) (lf 1135017070347386952) (lf 1368215) (lf 1368215)) (node (lf 16711950551) (lf 8486529189186280128556) (lf 16711950551) (lf 16711950551)) (node (lf 69826572574767) (lf 108864805060676) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 123708011454621) (lf 3359079) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341871) (lf 6862945485923151052828) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701915) (lf 9298113886230101524552) (lf 69825498701915) (lf 69825498701915)) (node (lf 1859795) (lf 8781650056275731136526) (lf 1859795) (lf 1859795)))) (node (node (node (lf 13356032135) (lf 1153060609606975708) (lf 140752253059152) (lf 13356032135)) (node (lf 1044936280432255142) (lf 1080971123422527516) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7047028805) (lf 9150611967044938924060) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 2097399) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7822230218758660702340) (lf 3326223) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849705) (lf 1144021519413788718) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916691) (lf 9371783751342576058408) (lf 14295916691) (lf 14295916691)) (node (lf 7449976939) (lf 108861986488346) (lf 7449976939) (lf 7449976939))) (node (node (lf 990879889489084564) (lf 3211591) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12416622745) (lf 1117010368419266646) (lf 12416622745) (lf 12416622745)) (node (lf 1117010369560772760) (lf 9150611976940543574062) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9372022478413690945710) (lf 14898937936) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 29139809902627) (lf 3309935) (lf 29139809902627) (lf 29139809902627)) (node (lf 11806208975238779568160) (lf 8264916049926136627228) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9371954918371161129118) (lf 9150620998433449492552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16712114389) (lf 8560009910810986151962) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 95668115988614) (lf 140204578824415) (lf 95668115988614) (lf 95668115988614)) (node (lf 11879686309) (lf 1080971123556745246) (lf 11879686309) (lf 11879686309)) (node (lf 1679555) (lf 9150341752166807830558) (lf 1679555) (lf 1679555)) (node (lf 62129454243941) (lf 135802839924796) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7895918115861830975622) (lf 3522845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466531) (lf 900827140340645946) (lf 1466531) (lf 1466531)) (node (lf 14295916741) (lf 9298167911833444024360) (lf 14295916741) (lf 14295916741)) (node (lf 68727060930661) (lf 129753110380576) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 122606352326807) (lf 3277139) (lf 122606352326807) (lf 122606352326807)) (node (lf 1126004372998078618) (lf 1144039662764933220) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070931) (lf 8265096210403906191418) (lf 14967070931) (lf 14967070931)) (node (lf 141303419363565) (lf 17181769832) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 99517413531813) (lf 3506553) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027619828400288) (lf 9371729701549977747484) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101304993) (lf 9298167937122211463254) (lf 15101304993) (lf 15101304993)) (node (lf 2039929) (lf 140748226428960) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1335429) (lf 17114833147) (lf 8781532981377116962864) (lf 1335429)) (node (lf 11342766243) (lf 878294296514854936) (lf 11342766243) (lf 11342766243)) (node (lf 8412670172896167502018) (lf 8265006121918684200988) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678058756990325784612) (lf 12013830180) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403094675) (lf 141304224555201) (lf 10403094675) (lf 10403094675)) (node (lf 131403519221903) (lf 878297596391964716) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 8412724190796216795166) (lf 1695823) (lf 1695823)) (node (lf 108807751488355205487820872) (lf 107761669537806) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 85232590957988797898440714) (lf 3506485) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 93696104730989123072213014) (lf 954873085252239432) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038163) (lf 7822320301741961707564) (lf 14967038163) (lf 14967038163)) (node (lf 139104127590573) (lf 129754184122416) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6509830175) (lf 3211615) (lf 6509830175) (lf 6509830175)) (node (lf 95509714830349899919622172) (lf 7379409283991684235292) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123709890928797) (lf 9150620990736868098106) (lf 123709890928797) (lf 123709890928797)) (node (lf 111830139851395718072385586) (lf 882783596854083598) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 11074183301) (lf 14020088513050675216444) (lf 990899676335702084) (lf 11074183301)) (node (lf 89464347826477860678582308) (lf 878294296783290396) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486430125394151096454) (lf 8265105201110486532124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705543946405) (lf 16577691740) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 99516071190675) (lf 3514795) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703017) (lf 878307492130979886) (lf 3288703017) (lf 3288703017)) (node (lf 16040714383) (lf 7084360464600666636328) (lf 16040714383) (lf 16040714383)) (node (lf 136904835899593) (lf 9932767252) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 51129237069845) (lf 3375425) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543157) (lf 1008922877850550356) (lf 4362543157) (lf 4362543157)) (node (lf 15101239497) (lf 9150666019036560490540) (lf 15101239497) (lf 15101239497)) (node (lf 110621361578709332567834702) (lf 127556503011396) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8265006124671624773784) (lf 3539303) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575583) (lf 8412471988117571960860) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701903) (lf 9371909869724328706120) (lf 69825498701903) (lf 69825498701903)) (node (lf 8389599349) (lf 7231862348601457147924) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 598041) (lf 2089087) (lf 1071984262045827152) (lf 598041)) (node (lf 12550774947) (lf 1135014318951071772) (lf 12550774947) (lf 12550774947)) (node (lf 15638012103) (lf 9150620974244193681436) (lf 15638012103) (lf 15638012103)) (node (lf 128108608643271) (lf 1112511164489383968) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 2080579607) (lf 3277077) (lf 2080579607) (lf 2080579607)) (node (lf 132504104607917) (lf 900827139937992756) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 8412616109902717845544) (lf 1744981) (lf 1744981)) (node (lf 8255299691) (lf 127553684439066) (lf 8255299691) (lf 8255299691))) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 1026943873429831776) (lf 16711688377) (lf 16711688377)) (node (lf 6376104027) (lf 8855337974269622157364) (lf 6376104027) (lf 6376104027)) (node (lf 62129856946225) (lf 2097232) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 55528894308389) (lf 3539313) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 9150359765465805717532) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051153) (lf 9372026963314640552008) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980549813) (lf 1044919782925107226) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 927837191354310790) (lf 9445881521099733975230) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 129754184655012) (lf 1144021518340046878) (lf 129754184655012) (lf 129754184655012)) (node (lf 1794255) (lf 9150359766565317345310) (lf 1794255) (lf 1794255)) (node (lf 66528037642343) (lf 1112516664463523908) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3825410069) (lf 3260709) (lf 3825410069) (lf 3825410069)) (node (lf 33538661720085) (lf 1026927929907249210) (lf 33538661720085) (lf 33538661720085)) (node (lf 117112149942421) (lf 9298185926231953539112) (lf 117112149942421) (lf 117112149942421)) (node (lf 68726792429613) (lf 11006345252) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 87421577519247) (lf 3490133) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311931) (lf 1144040762276560998) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846119067) (lf 9150539925943575281722) (lf 16846119067) (lf 16846119067)) (node (lf 141303419363505) (lf 5682263785514463297550) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99517413499013) (lf 3375485) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 8264952078723155656732) (lf 680003) (lf 680003)) (node (lf 1859683) (lf 9150621011627589025888) (lf 1859683) (lf 1859683)) (node (lf 1693419988264484920) (lf 1153052357228871712) (lf 1693419988264484920) (lf 1693419988264484920)))))) (node (node (node (node (node (lf 548869) (lf 17249018089) (lf 8781442902787499622436) (lf 548869)) (node (lf 8412526040113757855906) (lf 3539325) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613893) (lf 9371756723147742019612) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 9150666049822886068324) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436088335) (lf 141304359002337) (lf 5436088335) (lf 5436088335)) (node (lf 61027123585039) (lf 878307491728326696) (lf 61027123585039) (lf 61027123585039)) (node (lf 1053962173398220994) (lf 8264979101420431556638) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 57731273269289) (lf 127555362160720) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 101715631349909) (lf 3424553) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702591025317) (lf 1144021520219095098) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295802005) (lf 9150666016837537234984) (lf 14295802005) (lf 14295802005)) (node (lf 110016824868412175078228012) (lf 122056797306916) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 8191075032088930599054) (lf 3473751) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570860077) (lf 1144050657881211000) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767837) (lf 9371909862027747311674) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153054011731837160) (lf 720654011073822734) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1335443) (lf 17114816731) (lf 1044931877553176624) (lf 1335443)) (node (lf 15503515811) (lf 878307490654584856) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 8486403079600620503068) (lf 1630279) (lf 1630279)) (node (lf 130307497681061) (lf 1466428) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 7748434236364146507923) (lf 9482770506747171700928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452239) (lf 900827139401121836) (lf 16040452239) (lf 16040452239)) (node (lf 6375989319) (lf 6862963506918730334248) (lf 6375989319) (lf 6375989319)) (node (lf 108807751488355205353373736) (lf 127552879132686) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 120409073868947) (lf 3506487) (lf 120409073868947) (lf 120409073868947)) (node (lf 2023609) (lf 1026930672914726923) (lf 2023609) (lf 2023609)) (node (lf 14430036119) (lf 9371846803936382615596) (lf 14430036119) (lf 14430036119)) (node (lf 9298226494919463764140) (lf 655420) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6509830169) (lf 3375457) (lf 6509830169) (lf 6509830169)) (node (lf 4362592303) (lf 8855148809891132719132) (lf 4362592303) (lf 4362592303)) (node (lf 8265136760400524181660) (lf 9372062984415078187066) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2007219) (lf 8560172033800502018062) (lf 2007219) (lf 2007219)))) (node (node (node (lf 122887) (lf 141304224768221) (lf 8560280149878373056580) (lf 122887)) (node (lf 128104984289445) (lf 878307490923020316) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259987013) (lf 8486511165991677591580) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074083391570215076) (lf 15839158380) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 99516071190661) (lf 3227913) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583703081) (lf 1008913530592428078) (lf 7583703081) (lf 7583703081)) (node (lf 101553901350691461298487368) (lf 7822257249148155150376) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 136904835670185) (lf 130851816718356) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 51131384569877) (lf 3178821) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362543129) (lf 1135023667417153620) (lf 4362543129) (lf 4362543129)) (node (lf 16711852185) (lf 9150395804158429397038) (lf 16711852185) (lf 16711852185)) (node (lf 140203907735727) (lf 120959567364166) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2617548835) (lf 3244397) (lf 2617548835) (lf 2617548835)) (node (lf 12819226783) (lf 9371702679952213475356) (lf 12819226783) (lf 12819226783)) (node (lf 105785658228184424664121374) (lf 9298167929425630068808) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8389566549) (lf 999880487445594132) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 221195) (lf 14093884494345342271550) (lf 1153051261877977182) (lf 221195)) (node (lf 128655344107682) (lf 878300893987373086) (lf 128655344107682) (lf 128655344107682)) (node (lf 876621) (lf 9298275991627431346204) (lf 876621) (lf 876621)) (node (lf 131407143297191) (lf 882803945067020336) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10268893319) (lf 3490073) (lf 10268893319) (lf 10268893319)) (node (lf 1080969475564880044) (lf 1035935128759353396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 51132995510293) (lf 9371846801737359360040) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040943843) (lf 10737909792) (lf 16040943843) (lf 16040943843))) (node (node (lf 52228882915351) (lf 3293515) (lf 52228882915351) (lf 52228882915351)) (node (lf 1531963) (lf 1135030259721961539) (lf 1531963) (lf 1531963)) (node (lf 6107586587) (lf 8855464075059188760628) (lf 6107586587) (lf 6107586587)) (node (lf 62129722695729) (lf 17181671516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88255274414891845003001860) (lf 3539315) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197695649) (lf 7379481341585722294300) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401323032608) (lf 9150593983432754987092) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 1040503) (lf 1044923081459990560) (lf 1040503) (lf 1040503))))) (node (node (node (node (lf 286731) (lf 9445854497302812360888) (lf 1062939679261327396) (lf 286731)) (node (lf 8412526040113757855876) (lf 3441023) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681079912863791333380) (lf 8264979100320919928860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930430971973) (lf 12013649934) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 663601) (lf 141304358904001) (lf 663601) (lf 663601)) (node (lf 12819243183) (lf 1008913530189774888) (lf 12819243183) (lf 12819243183)) (node (lf 6241755205) (lf 9371783745845017919518) (lf 6241755205) (lf 6241755205)) (node (lf 66527500738633) (lf 1112516666208354398) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 828750302635278484) (lf 3440943) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1098979476296319124) (lf 1008913531800387648) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002017000365523092) (lf 8855247897879028072492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 130307900350637) (lf 11811651632) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 8191210140077751713934) (lf 3178845) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311925) (lf 9297933715856727310360) (lf 68723839311925) (lf 68723839311925)) (node (lf 105181121531399715726983244) (lf 9150593969139103825978) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153054011597586608) (lf 6493992582353198022670) (lf 1153054011597586608) (lf 1153054011597586608)))) (node (node (node (lf 1089541) (lf 9372081034554964132026) (lf 8781650074967428808752) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1035935126880305176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 9371846795140289593372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132901) (lf 13289021510) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 46732801155093) (lf 9482761497348356702400) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 1026927928967725100) (lf 1450033) (lf 1450033)) (node (lf 6375989263) (lf 8855211866882985787432) (lf 6375989263) (lf 6375989263)) (node (lf 132506789404873) (lf 84672327663636) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 981886983818403986) (lf 3440955) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564839) (lf 1080973874818842696) (lf 1564839) (lf 1564839)) (node (lf 16711868629) (lf 9371909854331165917228) (lf 16711868629) (lf 16711868629)) (node (lf 69826572574823) (lf 15838576700) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 106113677910169) (lf 3514795) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341791) (lf 6346436651858344083484) (lf 4228341791) (lf 4228341791)) (node (lf 9298167940976408625308) (lf 8855473088855513284672) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2056419) (lf 8191345238716696985614) (lf 2056419) (lf 2056419)))) (node (node (node (lf 11208351879) (lf 141304224653533) (lf 8781650087062056714310) (lf 11208351879)) (node (lf 8560118009301034123428) (lf 1008913529384468508) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028807) (lf 9371954881531346681884) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 15972884590) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 6641530511650192507012) (lf 3211535) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 1080971124630487086) (lf 106114751783085) (lf 106114751783085)) (node (lf 102157552558725185994768402) (lf 8855274917277769089064) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9150666052579047833768) (lf 96767358402586) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 121506572230805) (lf 3293509) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120639513) (lf 1026938375871692886) (lf 8120639513) (lf 8120639513)) (node (lf 1117015867253227720) (lf 9150485876150976970798) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8855513644349823500462) (lf 130855172161606) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1368227) (lf 3162479) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 7084324429206577840156) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194702) (lf 9150611991234194735176) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 7852433461) (lf 1153042460818767892) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 96217938911367) (lf 141304358887647) (lf 96217938911367) (lf 96217938911367)) (node (lf 59926672416805) (lf 954870333990141982) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 7822176178857304195102) (lf 876635) (lf 876635)) (node (lf 9076870068535266164902) (lf 1062947930162167856) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10671546503) (lf 3277083) (lf 10671546503) (lf 10671546503)) (node (lf 483379) (lf 1135014320561684532) (lf 483379) (lf 483379)) (node (lf 12544308438262509879316) (lf 8412724196293774934056) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056427) (lf 120957017227296) (lf 2056427) (lf 2056427))) (node (node (lf 105014166282395) (lf 3244369) (lf 105014166282395) (lf 105014166282395)) (node (lf 11585104751532957909018) (lf 1080989267981631588) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14832853203) (lf 8855337977568157040698) (lf 14832853203) (lf 14832853203)) (node (lf 13577312605488242360368) (lf 17181687902) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 99517413499043) (lf 3424633) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620231119008) (lf 8412499009715336232988) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101321377) (lf 9298239993616737894484) (lf 15101321377) (lf 15101321377)) (node (lf 2089207) (lf 999887084515360800) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389615707) (lf 882802289357127728) (lf 77978150488493595035746308)) (node (lf 6912532515) (lf 107212584452107) (lf 6912532515) (lf 6912532515)) (node (lf 125908377215173) (lf 9150422815860589019164) (lf 125908377215173) (lf 125908377215173)) (node (lf 64328745918533) (lf 16577151002) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 5570207763) (lf 141304224751809) (lf 5570207763) (lf 5570207763)) (node (lf 131403519221927) (lf 1116999921246863400) (lf 131403519221927) (lf 131403519221927)) (node (lf 15906480325) (lf 8265096195010743402526) (lf 15906480325) (lf 15906480325)) (node (lf 66528037642281) (lf 90169483231246) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 85231410240267290920763402) (lf 3391797) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516135) (lf 1116999922857476160) (lf 516135) (lf 516135)) (node (lf 12618104422856248672278) (lf 8264979109117012951084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104396091565) (lf 120958090969136) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2214846489) (lf 3293533) (lf 2214846489) (lf 2214846489)) (node (lf 68723570810925) (lf 6346391615862070296604) (lf 68723570810925) (lf 68723570810925)) (node (lf 105181121531399715324264476) (lf 8855464078357723643962) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1007715) (lf 8117360104038119899150) (lf 1007715) (lf 1007715)))) (node (node (node (lf 2483200005) (lf 68726792364093) (lf 1044956066809086012) (lf 2483200005)) (node (lf 7046766629) (lf 1144021517937393688) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044231) (lf 9150539909450900865052) (lf 127008023044231) (lf 127008023044231)) (node (lf 134706081079493) (lf 974928) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 83418980840616371656237074) (lf 3293443) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62125695688745) (lf 1135014320024813612) (lf 62125695688745) (lf 62125695688745)) (node (lf 13893165199) (lf 7379481348182792060968) (lf 13893165199) (lf 13893165199)) (node (lf 136905372803301) (lf 9932603412) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 33537319477275) (lf 3309885) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023591) (lf 1144024264971190283) (lf 2023591) (lf 2023591)) (node (lf 15101255833) (lf 9150611975841031946284) (lf 15101255833) (lf 15101255833)) (node (lf 69826438324327) (lf 13153992772) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 123708011454617) (lf 3408231) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 7379454319987958022172) (lf 8523341855) (lf 8523341855)) (node (lf 53332690034719) (lf 9371900862525073948744) (lf 53332690034719) (lf 53332690034719)) (node (lf 1859763) (lf 6493947549655459119124) (lf 1859763) (lf 1859763)))) (node (node (node (lf 891803995751956615) (lf 1153060609606910172) (lf 1071978764487606352) (lf 891803995751956615)) (node (lf 1044936280432255140) (lf 1116999920441557020) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7047094345) (lf 9298185919634883772444) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 806241099852414990) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7822230220957683957892) (lf 3178773) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 878304193998700596) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698602707) (lf 8855301938875533361192) (lf 14698602707) (lf 14698602707)) (node (lf 7315742819) (lf 10335420442) (lf 7315742819) (lf 7315742819))) (node (node (lf 120957017759898) (lf 3227975) (lf 120957017759898) (lf 120957017759898)) (node (lf 16711622837) (lf 1135024762163740739) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253129368) (lf 7084387492795500675124) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1974385) (lf 15570108496) (lf 1974385) (lf 1974385))) (node (node (lf 29140078370853) (lf 3441009) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238779502624) (lf 8412490002516081475612) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 9371954918370892693662) (lf 9298194951023394340936) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16712114357) (lf 792718202181648410) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 113260302033030) (lf 140203773386943) (lf 113260302033030) (lf 113260302033030)) (node (lf 15906250925) (lf 1116999920575774750) (lf 15906250925) (lf 15906250925)) (node (lf 1794253) (lf 7379472335485979164702) (lf 1794253) (lf 1794253)) (node (lf 66527500755045) (lf 135805658841148) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1253401) (lf 3178789) (lf 1253401) (lf 1253401)) (node (lf 1466515) (lf 954870335869190202) (lf 1466515) (lf 1466515)) (node (lf 14295916693) (lf 8486529186987256873000) (lf 14295916693) (lf 14295916693)) (node (lf 62129722662957) (lf 130852622024736) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 105014166282383) (lf 3375445) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026805) (lf 1080990367493259366) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846151899) (lf 8412670162993851039802) (lf 16846151899) (lf 16846151899)) (node (lf 132507192107185) (lf 130857722298476) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 125905692598437) (lf 3539321) (lf 125905692598437) (lf 125905692598437)) (node (lf 1597507) (lf 6862999529118679597084) (lf 1597507) (lf 1597507)) (node (lf 141302345474209) (lf 8855464093750886432854) (lf 141302345474209) (lf 141302345474209)) (node (lf 1693419988264583272) (lf 8191345248612301635616) (lf 1693419988264583272) (lf 1693419988264583272))))) (node (node (node (node (lf 1597573) (lf 16980599019) (lf 891809488611885104) (lf 1597573)) (node (lf 11745435815) (lf 878296495538143256) (lf 11745435815) (lf 11745435815)) (node (lf 7822338331541218279556) (lf 7822320292945868685340) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307766132963) (lf 11811577904) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 14161191059) (lf 141303956250817) (lf 14161191059) (lf 14161191059)) (node (lf 11745419407) (lf 810742495423397932) (lf 11745419407) (lf 11745419407)) (node (lf 5436465223) (lf 9298167906335885885470) (lf 5436465223) (lf 5436465223)) (node (lf 108807751488355205487820840) (lf 108861181181966) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 102815008792731) (lf 3522869) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 963880284506996808) (lf 1515699) (lf 1515699)) (node (lf 14430134471) (lf 7896107278036934131756) (lf 14430134471) (lf 14430134471)) (node (lf 9298240007368016167116) (lf 130853695766576) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 53330676293663) (lf 3244383) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714816837451367415836) (lf 7822131141761518780444) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139103322218653) (lf 9298194943326812946490) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023669) (lf 891790796243042318) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13221666949) (lf 14020088513050138345532) (lf 999906875724660804) (lf 13221666949)) (node (lf 97318121824421) (lf 878296495806578716) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 8855401011470265925660) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229124) (lf 14899634270) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362477613) (lf 900827139535339566) (lf 4362477613) (lf 4362477613)) (node (lf 62128917192777) (lf 7379508369780556333096) (lf 62128917192777) (lf 62128917192777)) (node (lf 136904835899561) (lf 120956211920916) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 51131384569883) (lf 3408193) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639465) (lf 1026937276360065108) (lf 3825639465) (lf 3825639465)) (node (lf 16711950549) (lf 9298239971626505338924) (lf 16711950549) (lf 16711950549)) (node (lf 110620845065368920025317422) (lf 129755526299716) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1008911880453079196) (lf 3211625) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114341567) (lf 8486258964412544385052) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701855) (lf 8412724213885960978504) (lf 69825498701855) (lf 69825498701855)) (node (lf 8121131109) (lf 792714903646765076) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 598057) (lf 69827243663455) (lf 1153043565162250332) (lf 598057)) (node (lf 15772115117) (lf 1144021518205829148) (lf 15772115117) (lf 15772115117)) (node (lf 15638012101) (lf 9298194926834138529820) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 1112516662047604768) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5838675991) (lf 3375385) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607913) (lf 954870335466537012) (lf 132504104607913) (lf 132504104607913)) (node (lf 51132995625029) (lf 8486403086197690269736) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040960235) (lf 129752707727386) (lf 16040960235) (lf 16040960235))) (node (node (lf 18144022454295) (lf 3162443) (lf 18144022454295) (lf 18144022454295)) (node (lf 12416524441) (lf 1035951072684589152) (lf 12416524441) (lf 12416524441)) (node (lf 6241869851) (lf 9298059832039456702516) (lf 6241869851) (lf 6241869851)) (node (lf 62129856913489) (lf 122060555403356) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 55528894341157) (lf 3359091) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744817) (lf 9297933718055750565916) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690051105) (lf 9298276015816687157320) (lf 53332690051105) (lf 53332690051105)) (node (lf 16443547861) (lf 990876586591518746) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 270351) (lf 9445881518900173848766) (lf 270351) (lf 270351)) (node (lf 1433647) (lf 878296496611885096) (lf 1433647) (lf 1433647)) (node (lf 1925327) (lf 9371720695450234617886) (lf 1925327) (lf 1925327)) (node (lf 62129454243913) (lf 1112518863486812228) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10330428900450345598996) (lf 3309861) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 93091568025198314593337380) (lf 1035935129162006586) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832804037) (lf 9371972902526925963304) (lf 14832804037) (lf 14832804037)) (node (lf 110016824881924623630630988) (lf 107763145932836) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 105014032031887) (lf 3539285) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064504365) (lf 1117024662070427760) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675162) (lf 9298113878533520130106) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303419347177) (lf 666610814203101198) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 125906229502117) (lf 3391869) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 8412526031313100505116) (lf 1614019) (lf 1614019)) (node (lf 6913040483) (lf 9372026976508780085344) (lf 6913040483) (lf 6913040483)) (node (lf 141303956283625) (lf 7231916400593078714404) (lf 141303956283625) (lf 141303956283625)))))) (node (node (node (node (node (lf 155655) (lf 141303956185273) (lf 7305793448880598712356) (lf 155655)) (node (lf 8412490009117514285188) (lf 3359103) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 7084387479601361141788) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 9298276031209849946212) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5436219407) (lf 141304359002305) (lf 5436219407) (lf 5436219407)) (node (lf 11142328850567662002214) (lf 900827139132686376) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436448837) (lf 8855274911780210950174) (lf 5436448837) (lf 5436448837)) (node (lf 66528037642341) (lf 135805256138832) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805780629) (lf 3457321) (lf 10805780629) (lf 10805780629)) (node (lf 134702322458773) (lf 900827140743299136) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416725) (lf 9298275998224501112872) (lf 16443416725) (lf 16443416725)) (node (lf 110016824881924623227781164) (lf 127554355527716) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 8191210140627843104918) (lf 3490135) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860061) (lf 1144052852273938499) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 8412724206189379584058) (lf 68725987057693) (lf 68725987057693)) (node (lf 1085498367919587504) (lf 8117288046444081840142) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1597587) (lf 17114816699) (lf 1062946276331094064) (lf 1597587)) (node (lf 11745419399) (lf 900827138058944536) (lf 11745419399) (lf 11745419399)) (node (lf 56630687899719) (lf 8855337961075482624028) (lf 56630687899719) (lf 56630687899719)) (node (lf 125909316706469) (lf 2023484) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1220629) (lf 9482770506747171569856) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 954870334929666092) (lf 131403384938639) (lf 131403384938639)) (node (lf 7449731143) (lf 7379472340983537303592) (lf 7449731143) (lf 7449731143)) (node (lf 136904835916005) (lf 129751902421006) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 837756402579759250) (lf 3522871) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564851) (lf 1026930679290298440) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 8265096202707324796972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298240007367613317292) (lf 14764703804) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6510092321) (lf 3408225) (lf 6510092321) (lf 6510092321)) (node (lf 4362592287) (lf 9150296715071022415900) (lf 4362592287) (lf 4362592287)) (node (lf 9298167940976811344028) (lf 8265042170506912530496) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056439) (lf 8781532962685419290638) (lf 2056439) (lf 2056439)))) (node (node (node (lf 581639) (lf 139105067180253) (lf 1153049061109858372) (lf 581639)) (node (lf 128105521160357) (lf 900827138327379996) (lf 128105521160357) (lf 128105521160357)) (node (lf 4899528773) (lf 8855446047466539712540) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041038983332) (lf 16577822828) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117110136316053) (lf 3293449) (lf 117110136316053) (lf 117110136316053)) (node (lf 7583834161) (lf 1026927929101942830) (lf 7583834161) (lf 7583834161)) (node (lf 1728595) (lf 8264979106917989695528) (lf 1728595) (lf 1728595)) (node (lf 9150666052579048063176) (lf 17181081620) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10478164998020239958036) (lf 3195205) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 8120705081) (lf 1144030866671910996) (lf 8120705081) (lf 8120705081)) (node (lf 15101141145) (lf 8264979110216524578862) (lf 15101141145) (lf 15101141145)) (node (lf 140203773452463) (lf 122059079008326) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11208532131) (lf 3260781) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 6420241642551826022428) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862815) (lf 9371954905720602493000) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389566517) (lf 1062930883168305172) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1171471) (lf 141304358985967) (lf 8781713156148537688168) (lf 1171471)) (node (lf 128655344124066) (lf 878304192522305566) (lf 128655344124066) (lf 128655344124066)) (node (lf 745551) (lf 9372062967922403770396) (lf 745551) (lf 745551)) (node (lf 9076870068535266394310) (lf 1112496871911751728) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14429659287) (lf 3162395) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564880040) (lf 1080962874132037643) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 64327135043605) (lf 8265096200508301541416) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846282987) (lf 107762877497376) (lf 16846282987) (lf 16846282987))) (node (node (lf 52228882915343) (lf 3342667) (lf 52228882915343) (lf 52228882915343)) (node (lf 34638710399003) (lf 1135030264486920288) (lf 34638710399003) (lf 34638710399003)) (node (lf 8255135771) (lf 9371972909123995729972) (lf 8255135771) (lf 8255135771)) (node (lf 62129722499121) (lf 127558247841886) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88255274414894044026257412) (lf 3252619) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197630113) (lf 7822203199355556839452) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321437) (lf 9298167936022699835476) (lf 15101321437) (lf 15101321437)) (node (lf 974951) (lf 882793493264105504) (lf 974951) (lf 974951))))) (node (node (node (node (lf 286739) (lf 2056315) (lf 1071946878650286116) (lf 286739)) (node (lf 1368103) (lf 3473791) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8412553052910864777244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930430971941) (lf 16577052686) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5436219425) (lf 141304358772929) (lf 5436219425) (lf 5436219425)) (node (lf 11879702671) (lf 1026927928699289640) (lf 11879702671) (lf 11879702671)) (node (lf 7315497029) (lf 8412616104405159706654) (lf 7315497029) (lf 7315497029)) (node (lf 66527500738601) (lf 81373390077966) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1269787) (lf 3522863) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 1026927930309902400) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 9150395803058917769260) (lf 1761367) (lf 1761367)) (node (lf 139104396091621) (lf 107763951239216) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1318945) (lf 3195229) (lf 1318945) (lf 1318945)) (node (lf 35738221912093) (lf 9150395792063801491480) (lf 35738221912093) (lf 35738221912093)) (node (lf 105180088500219139439820828) (lf 9298167921729048674362) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1007733) (lf 738668409583337486) (lf 1007733) (lf 1007733)))) (node (node (node (lf 172037) (lf 2072701) (lf 8707908134668730171440) (lf 172037)) (node (lf 1384489) (lf 1080971123154092056) (lf 1384489) (lf 1384489)) (node (lf 113812943986823) (lf 8265096193911231774748) (lf 113812943986823) (lf 113812943986823)) (node (lf 134705812644037) (lf 16577511494) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 46732801187861) (lf 3162371) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941189365801) (lf 1035935128222482476) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731087) (lf 9150359772062875484200) (lf 7449731087) (lf 7449731087)) (node (lf 132506789404841) (lf 87970862596116) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 981886983952621714) (lf 3522875) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564823) (lf 1117002671837872200) (lf 1564823) (lf 1564823)) (node (lf 14430150809) (lf 8855446056262632734764) (lf 14430150809) (lf 14430150809)) (node (lf 62129856897103) (lf 15972810812) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 123708011454623) (lf 3391845) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 6420223628153316507676) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 8855392028460266979400) (lf 1826911) (lf 1826911)) (node (lf 2056403) (lf 8707854072781503954958) (lf 2056403) (lf 2056403)))) (node (node (node (lf 13355835527) (lf 139104664527069) (lf 999920069864292432) (lf 13355835527)) (node (lf 1044931881915957412) (lf 1026927927893983260) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874309) (lf 8486529180390187106332) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808365639) (lf 16577839214) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7822122132367603810436) (lf 3260687) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 1116999921649516590) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 9150422822457658785832) (lf 14430150867) (lf 14430150867)) (node (lf 9150666052578913616040) (lf 10335256602) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 121506840682645) (lf 3342661) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526453) (lf 1035945575126450262) (lf 12953526453) (lf 12953526453)) (node (lf 1008923978503880856) (lf 9371846805035894243374) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9372026984762365821102) (lf 17181491270) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1859747) (lf 3211631) (lf 1859747) (lf 1859747)) (node (lf 35738222010417) (lf 7379472334386467536924) (lf 35738222010417) (lf 35738222010417)) (node (lf 8265145767599913156766) (lf 9371972920119112007752) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980582645) (lf 720660606801412122) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 113811198697607) (lf 141304358887615) (lf 113811198697607) (lf 113811198697607)) (node (lf 59927477755949) (lf 1008913529518686238) (lf 59927477755949) (lf 59927477755949)) (node (lf 99740291233317385855844362) (lf 8264898036627138740254) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9076870067985174806694) (lf 1071955129416925232) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14429708439) (lf 3293467) (lf 14429708439) (lf 14429708439)) (node (lf 1482931) (lf 1144021519816441908) (lf 1482931) (lf 1482931)) (node (lf 12544308438262509764628) (lf 8486511172588747358248) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1941613) (lf 122056528871456) (lf 1941613) (lf 1941613))) (node (node (lf 122606352326811) (lf 3260753) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325083) (lf 1117018065000661092) (lf 12819325083) (lf 12819325083)) (node (lf 16846135515) (lf 9298059835337991585850) (lf 16846135515) (lf 16846135515)) (node (lf 13577312604388730732592) (lf 129757942218856) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 125905692565667) (lf 3449251) (lf 125905692565667) (lf 125905692565667)) (node (lf 1153027620231053472) (lf 9150368772665060474908) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345490593) (lf 9298276022413756923988) (lf 141302345490593) (lf 141302345490593)) (node (lf 2023655) (lf 1044923081460154400) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1106053) (lf 8389615675) (lf 8560172052492199690288) (lf 1106053)) (node (lf 6912598055) (lf 107214463729675) (lf 6912598055) (lf 6912598055)) (node (lf 125908377247941) (lf 9297996768450533867548) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930162274341) (lf 12013797408) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1812127763) (lf 141304224686305) (lf 1812127763) (lf 1812127763)) (node (lf 105015240155279) (lf 1135014319756378152) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906611405) (lf 9150539910550412492830) (lf 15906611405) (lf 15906611405)) (node (lf 62129453998121) (lf 96766553096206) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 85232590831888008332066826) (lf 3424565) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 516119) (lf 1135014321366990912) (lf 516119) (lf 516119)) (node (lf 12618104419007622332438) (lf 8855274919476792344620) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 132507057627309) (lf 122057602613296) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 53328528793625) (lf 3342685) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570810909) (lf 6420178592157042720796) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103053766869) (lf 9150611983537613340730) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007699) (lf 8560081961807954444302) (lf 1007699) (lf 1007699)))) (node (node (node (lf 4630683653) (lf 14020088513050675347548) (lf 891820483728162884) (lf 4630683653)) (node (lf 3825606697) (lf 711654507528044572) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093634) (lf 9298113862040845713436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134706081079461) (lf 2023504) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 83418980840616371454885892) (lf 3318163) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362477615) (lf 1144021519279570988) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 8412499016312405999656) (lf 16040845519) (lf 16040845519)) (node (lf 132506789388489) (lf 107762072190996) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 51129505521691) (lf 3326269) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023575) (lf 1144024264971190339) (lf 2023575) (lf 2023575)) (node (lf 14430052505) (lf 8855473077860397006892) (lf 14430052505) (lf 14430052505)) (node (lf 61030076833839) (lf 120959433146436) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 864779649745649816) (lf 3424615) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575611) (lf 7822176177757792567324) (lf 12953575611) (lf 12953575611)) (node (lf 69825498701911) (lf 8855401035659521736776) (lf 69825498701911) (lf 69825498701911)) (node (lf 9224480056518695862450) (lf 693635711844433940) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 335879) (lf 1139548161054703836) (lf 140752387293264) (lf 335879)) (node (lf 11745468579) (lf 1134992876326060043) (lf 11745468579) (lf 11745468579)) (node (lf 13490512069) (lf 9371972895929856196636) (lf 13490512069) (lf 13490512069)) (node (lf 108203214755541699262988326) (lf 98415820800014) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7822230220957885309060) (lf 3195157) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766697) (lf 878307492533633076) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430134419) (lf 7822320299542938452008) (lf 14430134419) (lf 14430134419)) (node (lf 8255283307) (lf 120956614574106) (lf 8255283307) (lf 8255283307))) (node (node (lf 120956816408724) (lf 3260743) (lf 120956816408724) (lf 120956816408724)) (node (lf 12953526441) (lf 1135024766928781398) (lf 12953526441) (lf 12953526441)) (node (lf 1117015867118911640) (lf 8265042163909842763828) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 62129856946281) (lf 15838576720) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 55528357437477) (lf 3457393) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806208975238511067168) (lf 8486276978811053899804) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9371950412022486253726) (lf 9371981927318366765128) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980549861) (lf 8117360110635189665818) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 113261375774854) (lf 9445881521099734106334) (lf 113261375774854) (lf 113261375774854)) (node (lf 15906218149) (lf 1135014319085289502) (lf 15906218149) (lf 15906218149)) (node (lf 1925325) (lf 7895981169550786134046) (lf 1925325) (lf 1925325)) (node (lf 57731273498697) (lf 107764152664132) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1677910037) (lf 3195173) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 963877535123947578) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 8855464068462118993960) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727060930637) (lf 17181179936) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 122606352326799) (lf 3391829) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738222026797) (lf 1117019164512288870) (lf 35738222026797) (lf 35738222026797)) (node (lf 14967070875) (lf 8486457139288823463994) (lf 14967070875) (lf 14967070875)) (node (lf 141303419363561) (lf 17181802604) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 99517145063557) (lf 3187075) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 7084360458003596869660) (lf 565315) (lf 565315)) (node (lf 17248821409) (lf 8855464099248444571744) (lf 17248821409) (lf 17248821409)) (node (lf 1693419988264583224) (lf 8560280130087163756576) (lf 1693419988264583224) (lf 1693419988264583224))))) (node (node (node (node (lf 1204359) (lf 16980599003) (lf 8707755012281399296048) (lf 1204359)) (node (lf 11342766215) (lf 878297595049787416) (lf 11342766215) (lf 11342766215)) (node (lf 8412634141899923931268) (lf 7896107269240841109532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474425541) (lf 12013928496) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10403111059) (lf 141303956119745) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 878300894926897196) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 8855464062964560855070) (lf 6376005711) (lf 6376005711)) (node (lf 108807456308923179341512744) (lf 9530114062) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 120409073885339) (lf 3359031) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564857) (lf 1008916274136809483) (lf 1564857) (lf 1564857)) (node (lf 14430134423) (lf 8265042159511796252716) (lf 14430134423) (lf 14430134423)) (node (lf 9298240007368016167084) (lf 17181311024) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 4362346525) (lf 3277151) (lf 4362346525) (lf 4362346525)) (node (lf 95509714830349899516968988) (lf 7895918118056491204636) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 139103053717661) (lf 9150666026733141884986) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056437) (lf 990869989521588238) (lf 2056437) (lf 2056437)))) (node (node (node (lf 13221798021) (lf 114852565098911132447113276) (lf 1044942872669454404) (lf 13221798021)) (node (lf 128104447402149) (lf 878297595318222876) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486466157489704943750) (lf 9150548916650155622428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229092) (lf 16577708126) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 7583703085) (lf 954870335063883822) (lf 7583703085) (lf 7583703085)) (node (lf 6510223433) (lf 8264952085320225423400) (lf 6510223433) (lf 6510223433)) (node (lf 128108474212521) (lf 122055723565076) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 33537319477269) (lf 3440961) (lf 33537319477269) (lf 33537319477269)) (node (lf 3825639449) (lf 1035944475614822484) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 9298276000423524368428) (lf 15101239449) (lf 15101239449)) (node (lf 110621361578709332567638062) (lf 130855037943876) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1008911880453079192) (lf 3309929) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325103) (lf 8855193845887406506012) (lf 12819325103) (lf 12819325103)) (node (lf 69825364418591) (lf 8486511190180933402696) (lf 69825364418591) (lf 69825364418591)) (node (lf 8121131093) (lf 8117360107336654782484) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 4899282969) (lf 69826438225983) (lf 8707908158857985982556) (lf 4899282969)) (node (lf 102266259734690) (lf 878294296917508126) (lf 102266259734690) (lf 102266259734690)) (node (lf 127556839325892) (lf 9150666010240467468316) (lf 127556839325892) (lf 127556839325892)) (node (lf 131407277777063) (lf 1112519960582537248) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5838725143) (lf 3408153) (lf 5838725143) (lf 5838725143)) (node (lf 864788446912544936) (lf 963877534721294388) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 51132995624981) (lf 8855337967672552390696) (lf 51132995624981) (lf 51132995624981)) (node (lf 15906726115) (lf 130852219371546) (lf 15906726115) (lf 15906726115))) (node (node (lf 52229017165851) (lf 3195211) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622825) (lf 1080987063388209219) (lf 16711622825) (lf 16711622825)) (node (lf 6376087635) (lf 9371846808334429126708) (lf 6376087635) (lf 6376087635)) (node (lf 62129856913457) (lf 127558113624156) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88253503491431971867082756) (lf 3391859) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744801) (lf 9371720694350722990108) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332555735073) (lf 9372062992111659581512) (lf 53332555735073) (lf 53332555735073)) (node (lf 16443547829) (lf 8560280126788628873242) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 401423) (lf 9408965512754617893054) (lf 401423) (lf 401423)) (node (lf 61026184060967) (lf 878297596123529256) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794243) (lf 7379535385880762466334) (lf 1794243) (lf 1794243)) (node (lf 62129454243881) (lf 135802974240838) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 88520954929301) (lf 3326245) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025198314593337364) (lf 1080971125435793466) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443482325) (lf 8855473075661373751336) (lf 16443482325) (lf 16443482325)) (node (lf 110016824881924623630630956) (lf 108862657576996) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 122606218076303) (lf 3359063) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064504349) (lf 1135039060579942512) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 9371900854828492554298) (lf 1810525) (lf 1810525)) (node (lf 132507057856689) (lf 8117234003248553295886) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 125905692565637) (lf 3416479) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 8855247889082935050268) (lf 1630403) (lf 1630403)) (node (lf 7181475939) (lf 9298276029010826690656) (lf 7181475939) (lf 7181475939)) (node (lf 17249018101) (lf 7305703376888051138596) (lf 17249018101) (lf 17249018101)))))))
set_option maxRecDepth 524288 in
private def p35474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x475677291d39d9e04dc7934f83880212127bfc3fd007e107a7bdcf7f027a05147bd4f7f9efe04e47c151d185e2420a4c9c99313a2252a8e7d1a7025147367ae813d1db1472e0b59154a393209443d51c7906a1c0a8e2c3390216202c2ab51c385420ce28adc0d302ad41fe43782a90e9d0dce17883c106e5119e233813502863b5a234c2a520fd119e776813d1d911186234846708c220d48ad51c18f5a1b9c3358752a37f013403b51bd85e20dca8ddc6e904c146e637687b6a33b45a4254849d233a3a7a8d2c1c904c926de4f789b6a33b46748b484a5093a46940bb8f52a36f06f40dc835907d546968b491a5094e12747ac51b5899e1eda8d9c0f50161456e8ad8702a31717ac8c551b19012229a8d7c27b054a1ba48a049df93be1e6a8d6c6e90e9d46ae0108206a35304bc8d3c01f00e9461615286e92309469624d91a3854a01e28d0c8a117b1467e09a8ed4a33b45a424e80891dd5466e2c79199931e25aa8a8c17f22a1270e4e189f912d5235e4fc88d6a32f0cbc1f4519582b601e246cc9e711b1464e4f689a891cf239c4fb8944930727bc4c15191839208228c7c4030dd612128c6c6ed0dd61eda8c5c7772313201445151878dce1b943db518584ce008403d5183a2720ce440388aca097413482584ab20914136250849f209946060a785a4a2ff15dc095517d839e099a89fc5ef227d45ee43a85d2a2f31e843d68856a2ef1f3c42b50bf892642fa8bac4030f6d45ce3748484a2e30724101493193f224c28b7c10b037d45b61ac83e8a2d700848a95169811a3d0a8b3c30301a5459689c81bea2c7136c2c9493393a224ca8b0c4fd0b49457e0108076a2bb0a9403b498f93f2263a8adc9c7214a16428acc56b0ba5455e15286e92195455604d8858a2a71ba41335151813615dc094514f8fe21fb42e6514d86521ed4334514b8066184c11a89bf937e10328a4c29b00ed451e27f88030aa123b64e888eca28b072413d51438ef61d3a8a0c1c904cd44fe43685d2a27b20242aa513b820e141404d803d019d26564e48994a2730f7c1f28338a26f0bd4179802aa26b197422c843aa26722b43a288a692232684488513182ee173a897c03d0926142c20e512d892e1b8c242512b82e205d419c49c9934227222eac03f084117462ea847b0ba144a623e84830b9d43763f683c321b921ee3f6887aa24f0d7c129512590221f943998860a2470bbc060835306194486191831f0319259e4b3846ea23f251c4b5511d877a0faa462c9e7118943c626d85a2940f43c4503511b93f2270a88cd0df05fd4456360911486d70bb4088836aa22f0bb41b54a099412281a88ac7eb06be2032889c56302ce045a4a3c9f9128d44464a889c0928325044a18a04922f27bc48b4929941224a2887c6af221b0884335510b865e0432884c61d0f6d441e06f84c90a2d44160c482fea2071fac35e880ca20313c43db50e38fc60d0487150ff820e033287ec3c70e9943ee06385a4a1f31f8c3df90870ff225fe878897e923b051476b48bd917a247217fc2eb05fd21de3f6881b10ed25de4ff8976a1ef3d4487ac0811d4143ce177834f0fb60c32878ca0913d1241e4ec8906a1df0d3c10450ed8e2a2152875c93f13db27bc4f6490d80d22432874c8bb13e50c461778310a1cf241c4ec89f0a1cb0bbc1a7830ca1c71fe417e8189922a27aa0c2c185065e06224dcc8bd128123864f788e0930b26144ec89b893bb1fac3ea8355101922fe45f89dd0f35237e48a88dea1c3180433550df927a24564ff8914a1bb209c43d491f917e247c18d4905927e27bc48249b3941226ca4ebc9d913ad436e3d8833891c7241c4ec88e291cb1fb41e3887b10fa1ec414a8338917722ec47250d985e21fb441387b686170bbc185430f85de0c3a1b4c2ed06d142c685890d7810201fc78950d59d2a020478050d3941225fa868c81b10f1433e37190caa19b17cc083814f0381432e0e48260a193071c11650c79296236e4e888da90b315c4094430985de0c2242ac8590f3e2152862c7d710ae430e3d6863e9d271f6442b46479d26022c74f46418fde0894302866887e719043d0864687df0fcc18f83eea1830c7c1968250a17f053c28585a4a17b026c09450bb8fba18f285cc35d04a542de1f183dd067142d62908438a16742a430689bf929a1a7c45bc8b7137d42c674f808d1d2d25264e2892393ce252228cc7e90a312436144831b121a27bc491443b87fe10ea4dec9c313f226f212ac2210cd9093e127832104a942be11486010cd142b61ae9084a1570a443a650a987ee123c30680330819429e1a783eca14b27444c950a387ee123c30b80390819428611282230e99427e3eb87b6a13b00e41fb840d03ce426e4a688fd934223f284cc5730f6d425e1e28338a12b00e4119861303c5424e1ae824c92a327dc4a850918eb61c02465c9f71195423e4fb88e6a11b23a44fc88cc91f3279c47c508b8c1e1c02844c5830f8a20ea4d5c9ad1355421e2648514a10b1fbc1108338a1070f0c4138372a1031f2437a9072a0ff12ec03d507d8fda1d1c83dc2290cdd41e683c8e0b0d16340283cc6730cf2341283bc6730cee376283ac52701ce155a839c6730bfa1862838c33b05d607741c482fca0df09241208338a0db014421f506b86760dd41e850698bfa19523fac7e30fe92e3e19d8345171d) (ReplayFast.packedGroup 6 0x4ade309840ca56b139420552b386a21f8418652b1900a17dc45652af807e18e421152ad88ba107a955c8ad11564aa640d887ea54f0f0c413887ea21318a488452a58c0219a2951c6191342257a950c88110a54a7e238847d0e414a760b58156a53701d40258338a53314142115297a4c6099294ac77f0c854a4e476846ea523024408d528f8972174a946d1350eea0a6c0d582e4a5170a3c86752738ac6259c4788116a4e300fc24a863908461b8c0e492730416081c1a89270a5131b8436f928789e6140c3db52858ab6163a941c28d06714a06214927f081549e6309844524f149fe4a88944a4fb1494079527b8c26114c2065279881a192c4a28951085549de3bf862d0e4149d61df91bca4e7125431a87250fb2108a938c0cb061949be1688260a4db15ac258912ca4d72544460524b892a1dfc315872093cf1ddc4f3886d249549a608391dd8bee4772933c0930276045a932d0b524c720ac1b952618672497e07480ed005549760498116a4b7197421b5259928a157448051a38976468a92bd1bd22f94236846806aa4ab148421b525384c2098c0e18365116623ac08d525183860d94133524f888e102a926c45b0875492e2418748a49317dc2aa5247933226d2922c1492179490e1e99241925624f291fc1c7005548f62ae8118a4770f9c3bd82e6a47324bc5095237807a108a91ac46d0b2148ce0a490b2a463006c130522f8c4e18ec3db522d8aee279a915c4e508211a9e35386010c7d485e01d9216a45309cc103522793a61cf2911d08f0aba488c08b5225a11e157408d922380222402910c55d243f024c08d51db8c9610aa8e7c42b23971cf48e0c9d312b145ee0e6822ca2df124c01e850b0845452e83782e6a28b1164897513f81fe041419c51358536444e25d8078a20f0f9c0de50e3896a013c03d50b58042099a859c09b019d421e3749153228a098a83fc65d087541de0278942a0eb12d40278074a0d70f848b75069848a0ba24dfc3f7137d41363d391c0a097114c8a549ff8fe241d24fec7c121c527e622990b293ef09cc90f49ef897641fa4f3c4b7227d279625b917a93c71fa488349e180ca444a4efc4b1216927663f390688caf1f9c32b46538fce194a32ac7e70ca9102e1fb840a881f0fdc207441187ee1042204c3f7081110361fb840c86db0bb41b645158fd21452431c7e9210d1fde3f187f68ff71f8c3fd47f98fc61fe228bc7e90a2d1f963f2886290cb1f9443248618fca2182216c3f90859045603281148237019408d411980ca0462215c3f90855274633a9076822f019408b42fd85d60bf2180c2eb060101ae031806a88530fe421449cd874641aa4d8c149239525864b0904a935f12ec8ed49ad8972473a4b0c49d2099250e2599134925f250c497490f9286243a484c943121123ce4a188f2927327bc4b042199272086245cc939117124de49c893691ff24e447f48f1927223c2469c93911a524964fc8924802b27e400a48f793f223da2b4c9ad0ad1261e4d6898692f726b44bd49a193b226c24ccc9ff13bd262e4ff89fc92e727fc4d7492b93fe24aa49ac9a1126913364e884cc9167279c459495593ce2552480c9f7120122be4fb88ae92cb27dc4e6496393ee26623cdc9e50f3525864f0879a92bf278c3cd4569931615a2266c973099911be4b1846e92bb2584237492592be11ba490c96508dd24064ae846e8637249418d48b192420c6a10cc901043100564588014917322e400a48b5916a0052459c8b3002922be4578014a4230fdc229860d006647d624791f4a24b0ecc892510d8fde4432887c7ef221d43463f690d0a2070d7c88145d587fa1752870c7ef21c142be3f790ae84ab1fbc12a50a988a642a221fc3ff087d10de1ff8436a0db0ffc8364b8f868e2e3a43fc7ed10fd21e63f6887889b3100426c480d8fd6203220ec3fd083921f63f6887c814b0bd4052430d85de0c32335c7ef0cd541ee3f7907a8cdf1fbc33746678fde199a838c7cb20e119a63f786688cdb1fbc336443d87fe10f221cc3ff0871181e201860688370ff420d442387fa108a210c3fd0841107e1fe841e8a4f1fc429351e987fa48428a6c4bb23d11eae3d5914ca25f0ff489750cf84ee433a90fc28f02d601e423e90caa43b013c25a921b851e01da4cfc9d1133d486613990caa42f0ce408283030199485632d87b6a42709141035211807e124c284863b084545862f99160a3c315bc8f0520f87fe115c897520d82d20ce28b0c49322c1482e238847b0b4948260b58859037a007c04f83db07c201cc903c2930671274e4d089d2a40b187c31787b6a407124c1fe84fd08454806139828f0392097c865847d0dda0dcc03c5131897215ac2f49130a3ff12ec8fec29b0e99452625d9148a3f700ec10351f987b60a6417351f78da61cfa8fac40d23e7252438048c9927223228f8c7d710a147be1fe849309fa00fc20e51ed8dd20a4413051eb906a1642106c24706710816106801b040947a602682a700ed479e3eb8856a3cb0d3c1ac80cca3c705ec19c51e18ada1eda841d08323b5412e82584a5094e41528efc359069e034a8cfd19f1dd5249e18d8943124d45de454917711554776402855691d327e447451db854a46b28ecc35707d145f6375917ca15b155c36790ad0d8d475e36786cd0c0219ba3fec7fd1159473e2bb817f239d)) (q (ReplayFast.packedGroup 6 0x15ac077818d24c60c9c1e2917d23c14ff62b7857108ea11fc23d82a524ca4fec9319086a7f706ec9da9184a7f31b4c2508900a28721b48a153f782b606fa9fac94725694fce2ad849f124916b6024842a8b4f169c23a85aca7e320849d34595a14a16529f7c35d04a14fb60a58858a7d7012421453e98aee05bc2e753e785b24f961698260a7c7488405b83810b254f8641a8592a4cf157493353df8dc609929eec9930b2524de49b8996a7b70f1413353d9a3a2454a9ebc10507c207029eac40b1326163a9e9c04d22554f46243840aa79f011c21453cd8ac649724afc90712bd4f2e12b802aa793008413247278f7a1fd238fc71f08ee1c9a9e3c743278b08a433453c3805644dc1118338920b24141eb50978f621e9c1149096a5ff207440f84848e2300f422b92fe88271c4435b84130c794f061d98860a77f19d44ec42a985524ef60ba8078a7770ff42498484a7731ba490c53b79032445a9dac3b723794ece0d983eca763414c0408fb0a57f013c95f53af90222182874c7bf01fa43a43fb53ad8fb620848de831f077e433c18553ab87520f4a9d4c0ad01f94e9e08e8372a74b4e946708cdd0cea336a9d2d3a50d1e1a0c6e453a59ba619e46e653a3900a17dc2a853a18dba1c8a9cfc81b10f54e4e2b584b70909484e01f81c90c66484a9afd1e1108e168a99fc03f26bd457e791915f1e1948261fc933ea2bf3c948af803124123bea8afc45f08823c948af939309123c9a9c9c047093a0ff49c9808101163a647958f2d1e4e3b94147926504ea1b8c1308f2f00421d748ed807312a205dc4b48f29273b176c2625393808e0ff49048efb0102022c74c8f2b1dca1d8c307823524ca3cbc8ed928d8c964e6a932c28f0dd212ec8a49135090a00840b5939ca41302040458e9924023b928afc45f08823c9490492650102022c74c8f2d1dca0a3c13a86e322c2098423d915ea4cb011c1fc8f250102022c74c8f2b1e5a3b9414782750dc64a340a5814f04c23cbc7678eb50386476c03280931172256a904c3fd088202040458e271c4a3cac7728e990be60a3c9008efb0c1e08d49c99161241211ec241807724ca01e29c9c28f02964e4c3749149097644d40108485273b498c8a953938ec6011c797939323b64e6e34f9399916e2562900c9f724014e5e4108264a72b09cc0e484830ae215bc8658265051a46f29c9cf2f0c963caa9c8c3c910fd4d862f89360a71f20bc2d1538d92022704381532da65a42f29c5c177037d4b263bc92c8a713052c90453818efe17cc9c053878ad64d629c2c4830e414e0e0a585710b494e061f3880526ff2134456537d890616929bdc04b216d4de627884ff25d94dde085810306714dd60a4816f21794dce0b581b8a6e31fac364536f848a09e4174536d897205dc03a536b909a17d42d484830e394da61f381c0a6cf1b8436f850909ee1eda9b2c3e705d14d8e4808968939723fc4e5533fa3b61b4c99f5361909a168a980c63926014d7e31c9202a6bb18e413c842325121c829adc95512d94d6625c85cea6af15744925273812649ca947c177251d425601c8613212a426c20651f587ee18343b291f4a6ab15dc0c553538dba1d3a99dc7df26754b8637492e0a6a3489c490534f904246f2990c26d26414d36282845d08394d2e28280d2a6431b4c9a29320a693426c0f15347a4fe10320c0c18100e94d164e48920a68715d424253418072185c208533f92aa257299ec52508714cee0fe830aa64b14149925285891a139495a899325094ce61a087f8a66f14849988669087d4cd64b1898ca66716a42d287d9103a1eda83fc45b20fd4cc61ff845b13bd4c2e049930aa65f209c1e18878a65b0f0409652b5806e4ad2995c98b10714ca631186350f6d23464e988d0a64f13f4992c45708394c8e3198208a643185c848531f8cb23e0a98ec5e70b4542463699090a6371f5c31f531989562402903c075240e01da98bc35306190a9e15382a906714c560e48277040d470e14e91c2a40f0f1490352858bba4a12989c27d00ed4c460a6809b02594c3e20e841f0c3e4a1a986c1f100554c2e0af93098ac6045a983c5f10b45459e0849166a60b012c0268338a60700fc23a857b0af248bc21151db894e476a8f1c17d23c54c0613c82048a2b132428a84ed12ee260297fc4950a0a1072859c14d21654bf60298338a5f7146c26c5229839248a297cc1cf0c0d4bde1308265043a0efc155507f896641fa21ec66108794bd61458260a5e720841b952f18a020342977c5f50b514bb637086df0f6d4b6e24b92daa5d7033406792e98fc20c2a973c7df06214b963c0884d0e454b8e3468bc0a5c30a9413352df924a266a96ec3fd092a121296dc7210e4a21343c55279894e49e296cc51d09b147ee24a91faa5af072c32d8606a5ab027426c52d3804a081a8fdc6391efd035e8fd830c81a3035c00c80d0a5a315bc2b891bca59f1b8c13a8260a59b042c0e0470b82d601ea20ac4950c4618d420a91e10b561c2c24252cb8af21eda964d135053645340ba8171225641bc1f082e6a58f0a9486752c5936a25cc30c4f83892e1c74427884723c23e0c3db52c382d64912960c4970c5218748f085a90b4a211c880524b8dc609d492552b5891a4ad295fc4b500ed4af627280b2a2bb12ec8ae527184ee49c295dc8490f6d4ae624b884d0e39) (ReplayFast.packedGroup 6 0x182a3cc0f50bb206fa003c007022d51de04f8169025151d61a88308a8e718dc31287b68d371fcc4ee86a30d3608bc3048204a70b11d49c2547186820c02a37c2ed075a249aa36c5fd0cad469613b91a4a5471b4c36d92a2a7271b7424b9393239212128f5c1430bba156c24891eaa7a300cc22893d0a8d7117427e8d54a48f17f430686d7248e2762a34c49709061c242d55467808e10aaa32c82f0df9518e0e4825ea8c3102c4c9858ca8bf01d40df804b009a44e2a2ed377037d516e4a689c90df95166316871ea8af05ac83a545581461362a29c17720e951461ff845713bd4d862b58f7f892e4d823c9c4591efd13be2b5912c89d713bc3c984eaa7530cfc9d4544f81be218aa26c5830f8a13baa25c3410fed10f6029843ca493201492452fd80a24bf2a24c56b09621732a23c9ff0a9951162538428a887009400d80d2a883008412f543f847650f687387f8a323464413d5439899213b2a16c04f096a10e2a09c5bf01be145292dc4b324b54f2e1ac83eca4cb25cc4f5510b86b2442c1f6518583120c02899c493084536ce25493ea9b5f024c4f04d558926106a697c7bf0fed34869178d09807e108a5e6c38f07260e0c6aa4bc99a12347c5e483751799347e684837906fe342a670d41319c219ec66e4d13891e121c7ab4d09979634241c58d128ffb1ff469784c11a3d1ff625f84c31a411c1e42587fc8b2f36bc6d986f91a3503b6383943901da120c23d859707ca221c44c940f0e9e040c151459781da1c1c42585970b3206f265ec5b90a29165e2b8856b24c632f42cb82a501c60632187c0c7061d1c1e9e585710ade50b493280ed226611ec0d6918521611bfe8e8875281c30394070802a88cb1bfc2328706a26722b48998773210d50ee0a7850b007a0352a1cc2f10f4a165c1528291286e395c03f8e68a86f02340408e54a79703b408387eb0ffe03b41b08103286e478415185710ade45f4241847b23a21d3c3bd847508fe4f2a151c29f05460ce2a1bc7ff05e2165ca1ac2a5052242c2a19c63d04ee190aa18c61f0cb24be2a17c8ed12dd50b68e893b5114d49961f3877b115941b6247860d089e1032076c47524ca11ec23f84830ae215bc076814f20da166485883e70ef61ffc456542b9e6a021c74d5429881a509e84d81e8a83b18748f054078fe21fac2a853fd9d22024c74753fb81d600aa932d2650b2e0a440768483029e11ec23f84750ae215bc9e5d06d21614a5e17981cf23c1165e2cb9406a4cb15c42b780ed21074e9c9da81bea0db0a9403b9265002e0084027804d04c2454c17891d1237a420c3a9831f0ee61ddc870827b0cd6094c10487a1061903b62b7857108f603b4152859727fa4fec426941d24c641b4a03504b87ee412a2cbc48308f61fbc3f68752861f1f8418744199e36096e75380871ead095e1358f0881db06e42b8856b08fe106494b80ed0782096c92f818c81db4a5c20c81b901da212c12b85a681db15c42b5847f197a063419b80ed01d24f2ca0342578372106494b8597038215c42b5847f07be0f9c0c6833701da03a401581c904ae09eca03906d28394a5e0dc85710ad6120c931826504c60bcc0e782a3031a0cdca0444198ae206e4241801b08324a5a6decf070c2e3dba20ccdbd083206e42b585710036508c0c683370656120c93191530e8e4be4a04d1e1109613fc2d34dbd837215ac2b8801b2846063419b832b090611ec0ff906d23c218046de87770c3a1d34148827aa80b01140354dbd8ad606e42b8801b2846063419b832b20da4784300847b01de36f42b6856f280a4ca40e0940908be1552a12cf55090e3ceaa02c1ff280910662b581b90ae2006ca11818d066e0cac241847b083207fc83691e10c021d243b9940583820f9c13d506d90961f742d34419837215ac2b8801b28460634077833706561064241847b280a1d3c14894250b2e41b2a12c48308f61d242d388a30fa6478432c942500fe02347d554259f2e02048125423878a0f048a9542190224ebc41d898b1415501600d81b90ae215ac241926322a6070415187431132063497c85a706560cdc9ffc4ff23c110660dc84190b4e212c9ff906d8aa222540e050118b6e218a4d2ca09134932f619883c5280d10660e084ff0b2e06e42b785710ad6120c23f83df07ce4ed49ff818d06560cdc07680e923c2073c132802b197a00fc20c941d04f532f623d856b0ae20f7c0c68337065647846de833307ca165c280830d19793e8602484a900d532f61f383e50ce2094c65e4dbd8cc641b265ec5710ade4ed41f386710ad6117c2aa8889113a50243008cbd1adf1154229844d206d32f665e8f251b7a35bc7d04dbd9b7a33643458dc09adf130c6db8d6b8b6e376a65ecd6b197a35bc6048381185532f66ad868b197935be1cb837f1add35ae6b58c2306fe35627d0cfa1010e4042a01d4052805507e136826f1df5507624184750ee61c7299cc7c12671506e45e8a04a83327b44ea54178d063162a0ac92913f5504e34a867f1ba5504633e86930d2e3402a07c48308f650363f787ed0e91502e01d80cca813120c23d8889113a1d22a03d15322fa0bcc8f05405a80a501c34b868919f1501ea028d050d223812a02c6930d321a3467b5403a80650146e5868f1bb1501634586951b99500e66f8ce10d0e336aa00c019002e03ca9ffc7f10ae2))) (q (q (ReplayFast.packedGroup 6 0x9bc792559184de20d49c6555fab22557a43ec3bd10f9565e27a9596a7b34f643a945958b2a252aacec665087d566e40285f10aa1566604d8186ab2f02742b95595900a1b22a37d46f1311564e0e58606ab170194ac552c58bfa4b1432a5591811a022c771558f88fa01daa9ac0652a69563645f89e8a44f12ec3f687ef054a1ba43a949bf8c9618343ad86d3091e10348f989bf129a0abc913558b8aba4fe2ab2d565098956264a689c908c949ce0329272ab0f0eec1f45585871a27f2ab8c6172ae1560e01c861704da47caac0c2ef05e60822abfc1f328e955f6436957ca56f00e495b557d8bd622aaabdc4b91ddd55e60718338aaef00ac04c91c2824301dc23c847d097200ac133807301d303a4090557590b647daab9c189289555c636991f2aadf1d8c3ac9030a0cf1d843b49066aadb172c4535549878e0ee445352bd896a552292ec137006603e404992bca38f09bc8e351a9897205fc8d44133826649729c6c6d30eb64e32ab5c4471e8555a643685eb0ba54c861fb9320aacf0bdc05c5565a7f225a28c5c86d2315083611f820caac715c42d5530b93921c12949c0650ac64a4c985400d91f200340f148b1925622c2ab0c57102554ffe2f893feaabf3bac0448f12aa670194a9955258aee5492aaec2a5257d04861e08121030d556e2288f55088a3d0aaacc4531ea94ffe2d493ff0b4d4c462b89310aaaf0a5c03c83bb05c94c36100930caaab081487982e8a5a70064969555385de0bcc105555182b254940aa418180960602aa7c47509061c8aaa6c04d240d552e027907502e2481aaa4c7ef0fe2013c21f554782d604aaa34c4970e3e51a43925545852e05d40395543a56a239c933554187ce3cc2a9fc3e104920ba2a9ec6e304ea1c822e3c5c70b961542a9dc4970e3a120c2d1551b88e2546aa9cc4a10eba1312a9bc4a7279d54d624f95338ac62402a2cc77f28b154c6023951682bf158c0af8118aa5f1b8c1478262a34f0bd4178812c90b3052c0b591a710b14b2e2bd92caa4eb099493a8260aa5b082c9d68724aa5712e40bb8078aa53192c8e55527803a00a41015525813604baa91c47108fa1c92a90c7df0615547e3cf87ad0c854a6e895929aa9bf1fc40778338a6e31fbc9b854cf82f641baa4fc2e305ca0d5c1284c05980a2ffc3998be0a6931f5c321531780724d22987c45d261d48960329224a44701949114d1f8f9a4c5a5e6cbcd1a3d4fe624593f8a6d7125c9b550e9869a43a293cc03924f14cde258933693cf12dc4f353eb89524faaa08c7c3299d4ece2f7949e99c3504467040ed8bea03b29b7c77f26dd49ee1a793b2a4ef00c493d44cd84f249da1fdc3fb099948ae01b922a93fb0bac4fe54d58776537aa60c67329a952b61a094c08b5b12a42d65471875e52b2a18c7c128e14ede3759430a42709cc909534d807a4d329a0c48f26814bee1d793b6855312ec15445738ae64bea992c03d264948b60b7922ca44304ec91051f3891e47cc20651a58dc6469297cc6eb25f10c3e1a9830eaa3b1f6c89151038fa2440aa8dc47d0e455466473840c81af035c1025517888a476a936c3ff24d954562b8814b0b51544e1dc82aaaa231d6c39e550f8ab6170aa86c36f0671542e3ef863c93bf0ffc4ef50fda1fa1d22a84c16d07b606f28aac14d22a9541e2b79328aa0b12742259466a63b15ac98e511fa23e1312942c1412509540e32589beaa0312c424254ff8886428aa7ec0bb005553ee83782e8a9f3148489854f7809e41faa7ac04f266145d62009174a61704cc98554f38dd2098aa78c04f28a1463e1fe8485231e1bb494354ef8dd21de485554ed87f2156c2528900a9d711349045299807a4a629bac57726e953a6315946aa9cf15c40a59160a9cb1b8c13052af892a4aba993c493264d498e0919262a6934d2420654e3a56a03f29f5c44727d55386290854ea633156c98c51bd889a476a826d04d2379537e0d693ca8ea30ebc40c8369247221823a5c75108fa1d2aa6ec09b024d48fe1ff8053247d536e29185ce882f105c31e84970a194ee614893b8928320444a093aaa9b3205c41d48398f86205c3798838a3ab119c8ea54d78b72513a98bc0af0b0a50e2063c7e1018e4c5aa6ac2170e622762a69c7bd0d1e53461a587f8a99f0e540ee82fca99b0d3469754cb86961a543fd54c98e522182a55c3af2955531e4f687f6a98b434c4fd54b78f8252daa61c7bb0d2a1fe24a0c941107153063e082fca97f0d3ca5ec7db0615243606f890c82a303040a8544b8f82512aa5dc73310324f02a5cc8110fc952de875944aa96b24eca59ca0910c141a63c19068a9631fdc41d94af931627aaa56c8190fc952ae40c85bd0fc952a61dd83ec920b0d0c482823aa94f0d5418654a586aa1f5418554a38fc2032c87254a19246257288ec35b11124472a4fc87102f2174aa4ed2650ff1526e04b80db022d5266027802aa92f14943328338a92b12043a9529186ca4a42a49c4b5009e41d421c815b0a1e170aa48c35306113fae0478feaa4ab12c492a54498a425122a47c36f04bd4fce24493f2a91b01248ed548b88ee0992a44d1990b21521e240802aa90b0a6c95f5363a6c61312a41c7d5224546ae00b91aaa9030084320843aa8ff129ca3351cb894e472ca33547d8cce19b43d6917d231e0cb42bb91bca8f71804333526ba4d6) (ReplayFast.packedGroup 6 0x438a951c75b0eca416a8fac403039600aa8a3c2ef01a527e6114866c93cb148ca0049bf8fae19124d8ca0710c126963f28949934a1782493c4a129f121763bb88052af91c1e32495048dff1b6495146ad8dda098230ac34f067111a6287854c842b202c2aa402d805a0854aaf8d131eae1ab47898f5908d23b540b590752ad511a63ad95592ad6013c25a94f51ea64c4c8a34237895654ca106c5e90ad62792016c2152abe344c7ab8f13041a0064016827d0c2a1bfc2348f590da61d6cac18f0100763aec11b8ed527da2522234c615002e11a237fd55f042a083400b936d1ea51856016827d02ee05ac7a98ed50e0e08dc7ac402d802e01cc00b86151ea600b41fb815b02d63b540328563257e01dc7a1849b09763d6499095a51e02251401d840b1d76136caa189bf1ea1185625c817700f5083610a8e371c663c4c7ab8d132abe1ab47ac9547041a09f411b8ed502d6185400f804b009a4fb47a88f250dfe3aec08390ef1eb5185610a955f1eae3c4c3568f590da6344caa3820d04fa08dc76a816b23ea3d5483a8075136211ec7a892c313f108de255875b0da600cc7188e3507ee01942b19533228e25744929351118225147a18955139e192c328864f08161034023953723ee3d5426d86150a1e1444289885f10ba3d6c3cd93a3124e03d411b8060841b557c10a8d131eae3c4c3568f592a8e00cc106807900e611ec00f959f1daa4b0c9f68ebb129325247a8559f89561d6c36983f700ca158ca9989c1128a102c26d89bf2b523d424dfc47b08e217cc2d1882f2b663c92106c2151e263d5caaf80330d5a3d64689954709564afc7a189bf1eaa1b4c3ad95831e0238dc71983f702ea05c40b5820d1daa01942b1953324ba25144a9840b081a54dca3384db0c12143c324959f009a4322acfc17522564ddc40593a30f121b22aa3c75b0da60fdc7a984b902ee17b4a29952b1e8609f425395bb1ea256d476a80650aba24044e095a8a3eb00ccacf91f4a28f12ac02786d307ee01942b1953326a2251432490a9249a3d524d8c5af042a1ab47ac8f570da63c4c3ad955f2b063c0471b8e330be656dc4d8814b0ae2009404f80a32a8e149c1df820d053a470c12c9377228e080c87281baab77129c898856b0a1e174ca9b885b12b2274c8fb55b5a6ea27e675d89499e4a1bfe3ad86d3256a25248e346ad8dfe53dc15282152abe12ec03c816b22ba00844fc8023055238dc719914d25361bfc405832326ee10148a986ad06e6498c3d791730a4e12642f985548d5b12ec37486ad22a527e62d0955e8dff557c10a84bb1e263d5c7aa8765047227e48ae82a50c92008403c86e922a605ac37f46ada3a226bc3568752aae31d143a386c8a9f31b4c39e53d3ab6a16429e8c7592ae14cd636995c0a48f2514851518382b641d20dbc075003e03341a781b6a2cb1574272813b0b1d43be2fb91649387270c2624a798fe21fb42e849e784de20d42324707802e45722d0c2a52a550856228808d1e36557c10a8f150b42126c250849d093e3c747888f17009e56f22d0ce1f1c46121c2d087550ec61d6478c8f1f1e3a17dc40284bb0e0e3c5c2ed855b055245349bb929b06460f948c181bf038222ac417815b0262216c2c893350b891c1e40285f702ee21b44f385d11156197cadd45a1890e16842ed855b273a25ac4c7894721464f4495a8ef909b63acc083803b24663b34adf8f0c8b43387c71185999e2e12e40bb85ed1e3e4db40c0952b009a44e40df810b2385085678d8e1f1c4617cc53c82150eaa1d8c3ac8f191e3e3c7425d82a9229a4a6c9bb832307ca460c0e087070b4221142cc917522e529e624e849f1e2253e478b42159e36121c1fb90ef1e2e085478e86d314f23c4402784b5257e216413e8ecd00ca158ca999351128a1924854924d1e3129e678d82151e3a1b4c8778f170be6121c1fb9247098a4f4c4a289512a664f3c76685b70b7216c40b5814b0ae2551c48092a714f14f4e8778f17090e17cc3699247098a3c7c023803307ee4f4485484db1e324f4c238847b08fa482c2d1814b029e20bc4228ecd1d6601942b195330126259c4e088b90e06070c1349274a7a71b4c70f8e2310b23b34032856312ba24844aa89d3279e143c2db959b23ee042c13e807927a601da923c48707ee25ac4b489472a664f4476684db0296482c42c4215842a5574788421589761ca478d90ef1e2e17cc0198e211c3e3874711848707ee011c42c82a9229a3b349bb929b00ca158c1918f1f227243340df81c11d66056c0988093022e23ac476892312aa22cc23793d1081a541410a84e109ce491a877c5f30066387c7118487097205dc898856b0a1e148429185d31e224f3c4a98947214642a42068ef91e3218249b6952b002e008402683c726ee0ce410690ef037d570e325869eab83528485153d9854a07249ec4b1f96562c7c2fb8788ab7f20d409e8590ab7b14840bb85ed0ba210fc3a3807aab77148c89c524d896a4932adcc4db0a1e4e8a9cec49f2739434644390d0ab6f05ac9f655b5905e229aad9c26f271956c6063830d0fb6169aad7c3b907d5569e3f58554a13b00cc07c82fb027e569c84e55ad891e1034ad5c9490e0956a68e38f24ab4f003c058411b86ca046aad2c6d3094e240292ec6d3094e2492863d2b5218e4972ad1c8a107dd56862f885a8ab3f)) (q (ReplayFast.packedGroup 6 0x125ca9d93790e392fe65fc8bfd9e02022c7704bf98e6a2fe45fe564b9de609c47724bf98116112c5fc8ef10c961d7411a926b237a3bcc4ac8495116e1a7c304964b1ded2fe6212872908ba2fe477987591dee1e0c7578ee52c860bec6ad4bf99d5e54c427e8ee502b23bb417d814517f1541e27e85f10f0221347bf953b0ada541ab30c84d0e3d2ff65fe8eeaa37b011c8de523181260054601c1c32c892ff60188735084a3aec07c91db1eaa59845fe4c018836108423b923097fb3d6c75d8f2505f605647a881411eaa1ca41568783100a590c6008bff18063d5c3b7862b13aa2ff4602c9ed0e4d300e3c18f2505f605640a0883518060a3c6028885110e2fec0d38bf6acc311747198e370e52124c27e946b083a18bc30f80191eb647842f88783100a168c2ab854d108a039c3db810d0ae60c7c1ac92aaac870c443ef9642acbf1b8c96e4bf988ba18ac3bf964317f213045ff565d803215cab21d4a506220c241a886c90f420c843375531892a1174a92c62b083553e68f084d8a2f7022c7734e799cf21a8239acee701163cd2350cf3522f654943508f57008e58f493c8f550efe3d4477584470072129c7928143051e54bcb22827506ca009400d94f9021e05548e89531128a254491294670e6a1cdc5f95531881a102c30484db0e3e4eb406a54f9ac8a008413a828f008e49e47aa877f1c66533c76a46a1aa4a3cd48bd86a0a737111c309864b046a4e6ca9846a19eae111c01c84250492117c7aa86130c9608d4a9891db12b203d445b86a10a021fcca7c8f5aa52f1dfc24b84472c8a09d4371953d004a073c39186090c52211c20692970f6e251427c959b89b225442879536aa4b3cd4a928eeb1e4a111c01c8ebb1ea203e409f82fb09ca57ac95a55259e6a45ec7ab8eeb00723aec07c91db04923d52a67c2e505c601cc1dd94cea8ff05fca9242498efe125c147952f04ea1b8c17283b705c61c8c1249642a2f73c0479a947f088e45ec7a8959b0c2e00e436995ad106a3c928bdc447214625144a895370a1e129ca33927f1eaa45ecacdc2711e4945ee28086491c66185c01c86d323e656b43aa882f1eb620142f8959b115a040414790b7009a09048bd565ba736519aa75c047094e53aaa3fcf3528fe3baa93fd0a924fe54c2a3fcf011d76111c84e8f24a4d7192c3ab844d046a183c9cd947ea3b71134023823524d6476ab2cc2711e41595e1a5823aa13b428c4a588db0c2e123c138909cacab1f6c1885653916e1a8a4e5c9cb0e0113be25c84eeaca305ac03a964f88f604baa97c2752a5d59362458f34ac971e04a9e49a391e2268a972c47d08e24b92ae1c4492b85592654f81db1559591e3d7885083cf0bec0f34181897206029e8c03927a1359e17d8d669c2b38547098338ac8b0a3c96755038c26540ab21c84d07d959062ef85db1ddd58fe7758ebb1ea64a147a8563d890e12347a84d358942127c7b54d339e5604d47784ca99a6632a43418d34a84f4adc3099426aa8f551c0c381550646038c975563b87ce41a2b1cd521297a1c7ab1bc9d30e75436e3d390daac6b20149e55633825e055a6ecc4f9013a033a66fcce11bb237443418cdea303125c8c05355a6aa04b2b18c4f109b158be1f382e4ac5b15acae4562b848608f419c548f851a523aa3cc16f037d459695a894b214a236c2729543012645940ad94790165555613c9554ac534f0c1138338aaab1dfc122862d2aaa51629cbd39724e9589e83d86c8ac4b116ca7056238dc649d2a70c5ed29c1588624185aa9f6712847d9561f839a099ab0ec8430f6d586e3bf929eac33565c3db5617ac1e0b8c17483b9216e4f2a4c2c98529ad5856139828d05c5584e19c829505ce0a661de874e852b0a5414c514785ea451ab08c7ef0fd61b32b07c2ef05e6080a855c6e921550a6614c8338ac0b0a3cb02560da0de0b8ab04d3712c11582e61586f318455826104861585de1852b03c29122a5257e4af823aa35b0a448d655958f065652b02c27305c5580e2a385a6ac0312e403c558f848a09cc14792192356563aae2c7832b8957fe071810cabfb11f413355fb8536454c4d7882706e557e6369860d0eae47ca482c3a91209485e0a49216abe71b44af9538baa560a5c2f6817714f24db402684b9271550fe1a5943ea7174ddc94d83e1271557de147952aabeb185cad655f3851e4862af8c16f2b9157be30b8700abdb12b448055eb9296236c05c55e9a14a164aaf3c1790b9d5796ac589c0a4b3496495a411b8126046aaf1c14f29e9578636987570df9577e3f6874a8b1b156c2c655dd8c2e1834783545ba8b6103290bc09b242d576e1398264ab13185cac490a2abb31fac3f688aaabaf4ddc7498556a92f12cc45688a9101221bc97e8439292e10eaae9d5d30381575697e89deaba7038c0de55d18da61d6438155cf8da61d6438055cda59604baae5c8052555572629084b10b9d571eade87d70d9d571640286ceab830a64437874aab7b1b3c36686010c8956ee83786ccab6b185c38255b389661974a7755a98b46440627f9100ab3f21c445551b984ce45f48dc55998bd24562ac1c5f7115155f689c92aaaad720142fb88aaaab3052cab053e189ca156c9f0554781325662a7cc5f10aad53d62f994018a02169a9a8c80b06c50426405810906c5459e01d9166a6431294a995313a3c6) (q (ReplayFast.packedGroup 6 0x47ce17982f104ea4f7a8f4c2f305de4c8a8d4c49508b254928b7d42f247944be14d84bb0dba1dd43a650c78aee46a277bc571234d39e6067835301a9300e93190e2935b596477e495f851e438a327c4590c9d194601f93268c9f18ccb334565811604cc90e8f4289f7123cb26415f8a3a56c2099c56502be0424099864f09f63bca327cef1237a256445b8eeb0eba1254a9d92991dc2182411a95c289f7042477285651de246f44ac89d312a6446c775875d0c96386470b813302be00f4369848b24d6249c770827d0c9e09a40e4921904be048423e84770dda007c0268079253248bc1b993a723c613ec18180d48c9f1c043818609106a45bc776456582be04240998eeb051e492c9098ef31dc23b9424587590896129c1fc82710d423bb441a95d113822724ac589711d9213142b29640839712549a6415f8212257c0af8ef11dce192c3ae927f090e412c779928b1dc1057e328815f021204cc2128e171c323bcc3bf864f0e5200ec13c862d048a081c0e581c70cde565477b465182be257c08481331c2e38647798ee70066121c94b415f92be0424099815f09161d64369844b0ca23b947738eed106a09c40198ee100760914914860928b5194624586d308963b947738eed106a00cc9e895d12b5a3b8477b89c10c1209144a887072b29057e4af848b0896042409984a70ca20a3c1348ee51c2e3864773827100663b8401d81c9048a057c103850f0c124d1c9e7465192be1d64369844b021204cc773803327a247cc7708609007619424afc1091dd523de25383f92669193e147964504ea008400d82e500ee01cca6783bb0972551a27cc62928390426045810886ab00f4282845d0841057e01d81c904e6091490c939504061bb437583070f6e13e496a41098c9e04cc084835502bd0e6eb1b895886ab125492592990c72182401e8f551e0259148de8031046a00940e1895323b623dc07a81e505ee4d2a0afd28b06a904267ab81330c9e3cd40af8f0124d63d543698f2512be3d442488835028609c47198e37007a0a3c9a6850508ba11c423b842100ee01e43048021009a012c3828267138e0d941e0893307360e748378339079a0bdc084495f8266193c3508f3482bf00f41fe828f1c6638dc0e482732432484c12f847709061bb47aa929906ca48bc8de84fb013a13644a9841d005623a4026804b2b2e459c29b83391ea6033ca47813102be3b5246bc639092a4a62350c45d225d193e045864e8ca30914914464f880a193c945813300763c940198447094e344c71b8e331eae1944369927f051e0724139825f24323d447aa836509021bb43758143048a081c10186090c620c0c20687b7128a0274912802b1daa0134025950c8ca3344c01d8033088e38dc7198f5724fe0a3c0e4827324324e547aa86ed0dd6091410386090c6210343db894509f20274acd464f9c6e1a84780456789124fcc4b5939c86ab39e48044249abd6102a099c24918063bac75d80f9008e00bc0998f550c9611348de895312b6235c4a388c900c208bc1aa8f5102824ad479a803f0ace3d5c3698757239609f40e4827324520b7c101863b21c9159e9579567260115960bf960086ab300c0998f55089a3aec77580f9005e011c8de895b11920184117824906aa15949458f568acb3d542b2844d0c9638cc71b87290dde1b4c93f87571e6a472c24991e909fa189c13e91e105c60b7c3c288a11132168a2b2c609237a254c88d8e331c6e09a413c8f5724fe1d5c79a8465092647a427e8627105e47849838f5a86ab3d542268e331c6e1094394920308be3cd493f8f5704f2592c10289dd2cc64e92099cc031d763bac12484250e5219c44d683551eae2ff479a8d13218e18243108631026604fc7924133888e00bc206894512a254dc28784a728ce193c32880f9008e253c46480611296236c8478e351c62074415692931ea6179c9c3815b02fe3b540498133016202cc2b385650f9a257a949c02f088e129c206894512a209cca9b850f1c6e38cc8f086d307f24a4c76a95b10f6e0a3c0e4837104bd56c60519630ab1f0d4cad8495f867a257a863d58f049126b66018ebb1dd63d44b138f35088e58fc86389ad1da9589e9098248a40700fc9014355848a09e4316877f28b2125c10287210fb643cc18686df05c20d54b13566988ba5712b33c03f0926107aab3c4db2acd300e1248c032cce022c778927f25163bcab33c08b04923bdc12287832c095996417885b11454d662bb817f26b159863c09660acc719b4333864106421e8406b564b8f024de2b21c0a30ae5300e04582491dce385c7578e190896300c778864b0eba46f44a9895912aa446c47489d312da54ec77986d30916249ca9c827d0bb2590c77684fd271f124c8f4803f2266182431386fd23c24e3ab21d641097201e40ad817f24ce3b22a9dc03f1c32385c24a935d0f023bda601d2131dcd2ff6319946a97f318cc22e86ce84932ff45fc8405049238dc3504bff91b602c2124c08b04912f86426953a935b05644d6424997f2300cb258487008e49e47788249090e011c93c8ef10efe3abc22184250e523bb495a894512a2541477281592c860bec0a28bff051e1cc45f04c03890e011c93c8ef11d5e110c9e88ef31806598c1248eecacc700e427292b5129a252c47e88db1dca0bec0a280b900b2077a9bcc5f1109a) (ReplayFast.packedGroup 6 0xc343ef83b70f3a18543cf93b52d661f543d190f3036a563c06382ef025211ec23a84830ab215dc981872521960a8c11491c3053e089cb5a854d087e110475f96b91e5a3c9c7918f211d323ad47978491256a018cad28944ad7310641378f151d663c3cb5bc835028a139461b4ebf98ee3ca47ae96b7028a3afab5bcbd317ba160c5e856b58a6e10ec29356b3847a0a2c96990cb090604a28ddc353021903a61db81c9035a062c074804d005600ec08642a3876e0d3c17787ed254e18540e682a3237553f69869520843f0314a7e421b843e086ab00c1071dc9242e4949524850f0eac158828706d224ac48555658916559245ad60111694c5e3098235262d277e134882f2ba110f629089df2b9205e421e472b8e56519ab58c48d22c910f621e92fd2d5f4ddc10a485d87ce2172836d0dd0e9511267908f251e561124791849d0ec6122c7138e252d5e00cc8368945124625444b684c50bb2117c0408e99237a4f3c797850f09760aa48a6929b021615544048f30881324849b189011392251437e858308115abe792808b1dc9113e77280851d311126224844f206553ce14894f2ad5b07cc95456ab86ba1b0c16982528437086c01556a98f7a1a1c3fc41e18efa0782b53c21d05555a9601f81c9243209cc35684770dd658769178d210f6e1f841055165827645929bec5f5109a169a995c47726f94bb63e09339265627aa0f4c6e304c507860f092ed109218a438f41e18e421c8c314861d2c39000e0f4800303c149d64159274a08b185c3079044a1871e7c861457d8f661eb42be5235931e446c91a55e9abd2271aafac0392be95a8e3cf87ad0c895a7e86082e699ff19fc67c4cf7ad3e5a8c67b867519fd5a8e34786831c015a863439419a8321fe2b4fc6950cf61a1c67a569d848219bab4dc6732d2d5a66358910cad2f1cb4b455695ad165a4e394907aad231ccc34a9419180d5a3e40c968d8e665a2e430876d2d13275c5075625865a0c7c12555e78a4212c408385ed2b2e116c998962524aa1554283865b10161edc97e85752bcd5a1e018823503d15a164ee8556ad070eec1f555f18aee5722a87c5ed0aee57c24d1d2671346543aaa5c65b2a954d0e23a9342ad030094097534387fa4d0c987567f80b64ad2b3ec753004243748a954df936e275225ec4bd29965066a0c876ca82b505488b52a986a252f2420c21d29bd20f641e878f108144661778351067144161e392a887b31aa495243d583e65292189c3d906260f52696c33b22324eaa695c371237131f63e09105267131e61e890eb267131de63b8d2b18f216fc6984c779a5a31dc2db8c7c9a5b16e42de8d2ca83f3cb4a0f8f0caca7594c4ac567b846208e478352cd8bee4b32977c49725dd489601f92248213063c084532187f24c82ae7c48b2b9d4a8e3b392a2aba3122cae850678ece419aab7c7672add4e76244939cab0f06acac3550da57a543235ac35b0d694cb604d932ca3d300fc8f44bf58f9a2fd2a92c3af2a4956c62b695b082bf15e40af55db8392576a106c17904194936027924ca8b309e4a2c54c38696530a915c48d245539660f38e589d133914744525380ca494a20ac3fd08291a6e338869aa6bb12549ae5209894e4822999c483266559e64118484accb59942e051db8062476ab3bc5350bad533e2bb817f299d59d601e81070a0a48cab39c4bb229a0aa494d52cd87ca4b32493c759124d544636984ab2a2156961fc95a4a28712dc8a1558387ce560ab38c8e924cd59be402845d0d9958368a4804b05361de4aab960cac9b12ecb26537ba29245349bd566d88a24f42b35c60928d5599e0468f24acc71b4c9a29090acb311f438e565186ca4692b26d15d0dd20a940108023090a01e49319152ac9707249cb5641906a3cc28b2c03722c958fe42d85c0a91b52348e096378eae192c36984a70e7958c61dc83c5037d537e1e294deac4f0b441ab95aea08f101c823560191fa078a6ded6011b79581e79e8f0f04da3bf2b00c60d0c263c2289fc07500f2005c113913f036e4a6a977c84d25dd568642695a0a9eb43340a792f1297e53d2af5c29b247554062bb83ff2a01471e36984910eb6471aad6d451002e4c9aacdc10729c155de11286050cd548d691a8704aad30724abb46b5913a1ad44064c078d2a4ce25fbc1b527960fbc1dc82e297eb0cfc0568300979b546c3a74bc997922f346038bf506ee2fda603c38906fa301a072c0e301ca01d2ab3cf271d6a04ec767554b8dbe181a2a0c52d0a8210e2aa3c077078a01d2a9dcef11ebe0504760552590320da2a86c4b52a95533e25b956881d7135c07580a4a9330bcc178827304bd523e17891a4a8b7013c25a843a9c8b516c72252f1829e041c978545ba3e6387aa17c2f105ea05ac0a48126a44b0bbca0e92249c3f023470f50ff85de0bd487f541d84f2091431682049cdf116c32e86cc9cab39bc9a38e54a7e70bec661539585e60bd41ff94989def052c77b522586520c74912939504f2094a9efc26926014e5617982ef0c7208229c3c2f105ea59429a5c03f04154d1e17982f125c14cd643f88a2a6471254315871ca6030bcc17893dea5ab0bc417782c715d20dd457f52978e36191270bc329064e0bcc178825f04ca1ba415541e78116385a01ac03503cd4a4e17982f12c0d489617982ef0c72082a901c45b00a9))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea4015435581d20a1c1aa84772bb50d560d8828707ce06b41ed81b50c1203a406383531a120d5416d82d523564b4c0398127020e0c34879958f0f3a1e7c30a90c90d1a336429b867108be199443c8d010d1e3cc463bcc7717662f0c1c28bac98ef17448e68c7707320e0c6684d019a0234fc6328da30706338a680cd010ba22e7c5ed8c15070a3ca2680cce307323462671cf2501023a62346c6910d1a32bc6838ccf18e62f041c28d0099b333e4691868f19b2338c2c393b09a4736c46e18585276133e65da868f185133d667a93a48f530c343d180a486ab0a1c3048cff07b61fbc30a822905c609e40638d0903620f9c0da810721e6563c7988ec71eca3ddcb5b8f40850f0d4c18587a10f3a524406094bf294a548433880e905de0d5430a90b7077a0ee43d482691b3a0a1ca798668850f348c1438d93189e0e0c798428799f21a0c6648bbb196e33ec67e88170706085c39c828699f3365c7048cf918a6354c703881707061ce410982869a47348c7984d0182223b3a67accf50cee1a443468d0099eb33d4340868519f133d667a86991c0536761a9867104a132a66548d9d1c021a4c7014d9d8d0219f47024ca99b9a372433d8dca8d131a243468e0a8f530d4c33882512922030405d83bb024e0ef41a9830b0f4252fca5295210ce2031c3d4866b0cd212cc8d682db29e51ea667f82db19521ea46df8d9d1e5a51a48e996009b7f2f6c33a8bd69b3b183c77d435586a6524405d80c5294a5484074835504361c6467f82db05aa5104a4883532a4252940748355039a087a3d4cd190cea1a3c3d44d199a7e2f6c1c38d189a9b316c33c8bc09a47348c1c2839917661a3c60a4d239a460e0c5e1868f18c9348e6ce867919a133be9aa812688cf119c66ecc55181e0e145ea4719844a33721aac02909020d54168826686ab00a40118355045a0b5467f435584521204014826683171a3c3438a9282432a545be868b16dd03a61a983b701d25244a90830b294a52fc06280c10f3a1e7c30a93b5039a336c1aa867119de0a2c38c8479004611cc23f8481217a0984a6a81ad05ae0484116818b228651f238cc28b0ce2073466d80c101760314063821f043608ac67f82db04c211dc24190bd246e53540d6888d1142117c38c4cff99ee41e47028cff1c0533bea488353020e0fa21aac3b701d252441a9830b0f3a18543cf81cd276a03041aa83e9035a42f423f96b3043d336e1a982ef07fe4bf410f4cd78b16161c59d4355876e0d4c074830b0f3a18543cf81cd05164ed4a4880c1018a5294a90810706aa336c13082d705b604840c590bd19ae11fc3648cdd8456087a090c1cd0241336e06084810906336c10f4121809a048266dc04d031642f21aac3b701d2524408393cb06a60c2c3ce86150f3e073414592cf276a0304a5f94a52a42031c17791510bd6336c12087830d920d548c590ad0456110410f848104c209a43238cdd19de340e0408f5699df01f47758ef527a23b8266ec07d1dcd336ea488cd7820e32d6778808b1ea9329e41a844882c7595c3dd81628f532ef465583991a051c662d387190f521a143418c291a9a377c6d88dc31a4637742c383b30e721f1466d47a9994e1ea46ea4ca78d32316c6fd84bf03423baa3d4cc251b7e161c0d08eec8e331ea46538bbd1956340c38c8cee994f1a0465a8cd9176a338c6728ca719ae0ecc39c85850f76336e1cc94208f5332bc5e08d0719e21c661cc81a11dc9104e33c86911ba10a7e14f84130cfe1a5c6e44413853e336c33e8cf4853f19cc345868919b9058e87387f481d30d4c1db829f07d2072413980e921b60a2c35640e986a60edc14f83e9039246ec183915502c64f2c06382ef2d9607e4074841311421c64b02818a8e330edc14f93cb01d217ac20940e986a60edc14f83e923760c1c8aa816305de18548ba828b01d2486437596188827031c1db829f06a60fa48aa816324c61fb43f5833505de07248dd83072d964ed49e584130f02591437188a303161c648a7950108f2015410f4413818e0edc14f835307d245540b192630f520bbc0e491bb060e5b2c20993ca8f53482c995914f24320a3c0c54413818e1fc43f5854d23761fb43d48335060e4ee442b88a30f06104c31e83fd264a087cb64d6c900a95b2e1f4827327724f2c06b82dd05a258ac86792190fd61fb4b6588a32656215ab65d3cb0bd6062cb64ce190aca393a8aac35318770304086416382c60d4c1db829f07d20724139828b23761ab461d93b482c70d4c1db829f07d24f2c30a90db0f3a4ed4186912322aa42f413984830aee432c16a828f2d8a5b2444d954f1c7e386471d8e271c1e391c0b1883517515b26b6287ed0fe25b1e5cf8e3ead8b386471d81431c4d0a7e083829e98770cd418382ef217a11fc41585791876087c3db81fd04564be261dc47f0906087c11390ca973f2e7cb628c3b0b7e3132b62c5bd0b7231025cfcba1173e16dc5d556c3809a0a4c03956c190424ed2b5fcf15010e3a82a15d42b1e1d5af6b5d901b0eb24052b5dc7670eb6410ab5cc04d00e53afe2488f36853f0d4c186879d076e0a7c139825903e618540d696b904563afab5cd0c92d670134858429f83620edc1a9830d0f3e1e7430a93b50fbe06b4b59829f003e4b4c10e8ebf80e642c22accf3d04de3c82151c73125890a7e0d681b106a6) (ReplayFast.packedGroup 6 0x2434a4880c10176031414387df0faa1f6c3cf879d034203a406382ef097a0f7445190ad026e04d4a6e8cef28fe4dec9c84137850e1f7c3ea80c705de0d4c07481a10f3a1f6c4869491018a030414984bd07ba42b485b8421026e32dc66d82251e0e175c13a9638826f308409b8c27098641422ebc5d7196e516c6708fe9207e02147d245d7826e308c822905e897b4f2c25e82d70d9e3dca25ec3b9077a0e8421082ad1a7e3d047988cab097a3372149c2870fbe1f543d0879d01d20bbc0da82930d9e1b1c16882d720de09041dd83bd07ba14d42fc85d7096e12c433745d78bae120c1314293921a068414387df018e524406284211e7624340d08f07036a0a1c3ef80c72922031421080c101761f543ed87b90f3a03a460e83b90c2a088c149822719b633bc10f8cb71996291a60ec1b5018e03a40d080bb0182307469f91d50c2a04b4677847b237d307629a81b519ae4f2c4478ce1183e30b46148c23183a302461587e9099220443fa860b05da563266bc3dd1ee524361438353060e33fc143879d0fb61f543ef830705de0d4c4868ce91a0e031c2ea81a1021a0f6cb158cd725a609e47b78f3b1ebe3cacb5b8ec099af0bbc1a980c703420a1c3ce87db0faa0c1c6838ce9021a0f6c30a962b121a346414581c705c607ec0158cfd1ebe291c66b8b329a330d4c07482870f3a0c1c08683db0c2a089c6764d0786a63416486958f19ff06d4086428786a60c34083828699fb08f491f82e3196e07f42104ce9848a1b3c36681fd19bd0a1e143835301d20c2c67485f1279633ee1dc8ced84e6518a674c0c722460a1c1a980e906164cacaed4ce188a23d5266fc29505c5332e6998eda99931fac3f688a28cfb33241c28c1517c619f45d94cc9975a2f1c5ed867d8422058a143c2870cf904de60e8c2b0b06308209ac1351fca3f6c09b9034826b04d47e9813d1fed19f61a9867d27965854185467da7960ee4074835306160b5ca3144bd880e2f9c6198c3918161304b47428786a60c2c0d082ef07ba0a1c12284bd2c550a1e0d082872c2212f672e808b1d0d0a1e1ee8353061a02ec06291230616068415680e905de42dc0e3923f050e19f4149804d043e11e41fe847f22ea294c5238a3f147601ec0968cb7030e58d42f5886914aa293452e8733097919f60748353061a02ec8918183050e0c2c06282ef216e48fc0d080c70cfa07f416685d52b8a32dc5f28b9b00d23a9265bd55b2072112c81f467d838e0b8c103822729fa291c02e8a3a850f0d4c17790b707ba0c3405d912301d2316209ac143026a3f7a0d0c0e9018e0d4c1778671050e06843f587d513ba152c2a4830d22460f741f390b7113a22542d380bb2c5619f462cd1d5025a33bc612c47b2a9919f633e8c27176a291c33f8719184919f633e8a53177e1c643428c588cfb1a5c33e8a3b0e322ef2655cc2b18120e145e74c9f993e32ac5de867b177d32ae34a9416993f2f0462f867f18b5060e1dd818283430a1c0748cab03420b6ca314c718ba22e7c79449d193a21a0434c8bbc8f0b4abc3c2841c93a32ed43418c248d1b136441687b687571fb41de861486ab06b48dd41a1995606844e88355050e0d4c17181ed03fa07eca018cff199608ac638821f0d1a0eac486c1b102191a360d6810c87570d544e881a1050e32ac17181fd19be0d4c67f81ed03f6500c665822b18e2087c186879f0f720cb434690f301d2031c8bf812b121a14dc2b8810d0a8e19941f38879193e1a546648cb719d233b467d8cfd075616141c387332841327e6f48df5193e37dc2dc858520b931c6547869516d92436655828713a20b8c0f681fb06aa07f4a018cff19965b0c0d08cdf041e19c415680e9018e0d4c3d083070cce1ca4086854707ce14dcac7890d196e33a46388ced00d216147d8490d8fc60d2c34a8d511b2a37d464f83ab05da243266fcc510d2a2eea665c7ef050e19c41778615216e0eec1ed8caf221602ec8fa821f07fe19aa657c43300aa444c3364cab8342274414380e906a60b341dc82d5052a33fc3ef830d224602ec65782270c2a32ac34a86831b3234dc6838c589957337c33d8bbd1956341c6654cdf977e33346838cac995f32bc66f867b15264c3266fca9129f932be34a868316ea53f20d0c9d11a320b5414a8cff0fbe448c0d0429587721fbc114861483430a1c68c82d507720b344e8867101d20d4c17787df061a02ec14a8cdf19c2089c30a8547034234e4657867f1a7506860d08d050cfe316c6838d9a9a0b317c6838d9e83432f046678cf107060684b004ce199c2341433f8a95261934165be930c99c32ddc98642958fde0a548574cdf99be338470586851a09346614380e918763464a31418399de060a69fc3bb07b653748ea4d2398522f043428c5a9a3327441aa82870ce20d4c17781ed03fa09e416d8b6f18a6500c67f8e050fde346438c821f086619ac33680550dca12ecb094d1986aa03a46cb90f31c0e0e1c79687631e4930ee1a981b11875341e1c18e269a031e7466cc10706190d561aa89d185ae03a4168828703d6097a0c8c1911f9d1a26259874f09064b648c3418b93a21a246e986871ba10486304818b02411e163c2847108ee1d4a1aac3550c120a1c1a9810d018a48a248ec91d1d5a04f475e491d82722472346c28706a607b40fd82db19fe1fbc30a822b0e32)) (q (ReplayFast.packedGroup 6 0x7c409a94d50a8e14dc08393cb077a2e7c2e88c1d1ff106465cf85d11ed901b603684cd0a2a074425e81f103420ab407480c7183e06440e4821e80db03a40368c1f85a233b2036c4cd018a01b49144c1d8116415a41fd3711d1901b62668107026a14dc2a380bb018a12f40f880e906a64cec3c882d5044e585c1d5883f00da060a41fca792d8d1e460748cec832328ec52481910f7e0a54a1f821314a1064651f8a3b0322292228ac4cd097a07c409a81a101d2031c2a38537020e152c6248c3f186a305428a83ab18ce16dc41f87910f921f146298c6503f22f0467d93cb0c2a22643f7947118be316c506872d042626dc32a483f81d233ec0f880e9097a04d42a58c150a2a0eac63388190a8e312429b8c3f0b6e0bb40638c3509921fa452a81070176029c1a993cb0c2a1fbca388c5b141628344bb8999130650e42fe94d70b06314c5d38c65267653f40fc818300da2264171451583e203a425e81350a96305452a80c7186a14dc61f85471892041c05d80a7065a071c9e5821f009a060c5d380df29ae16e44c38a1128e2319c4438c650f8a160c28a44cd897a07c409a81a1055a03a4063835305de524418690f318b207443ce87b90faa1f7c2a3810d07b606b41f3853726ee58ac10796c3099a307460f8c65174e30fc5ed8c531892305437d881729ae0e142c194c5107d307ea1f8bb317862eb41c28f30983b30d45db8163186d13360e882ad059a0b6c13c84cd186a2f9c4d68bb6899b133462f8bef18ca2e9c6298c4900d21bcc2c18fae899b13344d6816317e113365df8bbb17862ee4379858320c112f61aa8151836205421aac135034203a4063835305de0d5405d80c129ba4c4409694d5035a0eec0c1847b08fe11d424185790af614dc2a3854b097a307426690b720de013438c94fd2b2913363c1879d0fda0c2c45184cd10ad3076177845f246e54847218d20897b0bbc95e804f183a10fa1aac353021a0d4c186879f03e204d407481b507b606b40d883e722fe21ec29b8b9f1ed907c609a81a101d20d4c1778131183e07c464884bd29220c341aa8c592a761e743ef83db2c56309225ecc91026203a4a6e9311035a12f2648c1f10342332c0da81070d7531d676d8f2b027a3d7a35dc1312b1e24720f8c131183e07c40748c75026a1adc3c194d5184a1aec16a80c718124cac1314c598a8e563a612d4dd024e4b4ca4846bb86a603a40f8878329aa1aec16a8c1f23aa0f6c30a81cd04bd1aee098879d19220c320f8cc75026204d40748353184a1f7ca9086bb0c5a0c340f887a70fda302462c885711465354648d4dd066a0cc471d8e15027a389a62cc35318ea3094a9087df061a07c460487a7066a02ec3168131026a031c2d3920b26562144a0683e717ee4c3422d96c897ef11cc23f85a483e30d4c63a8c250fbe0c34a90862103e2307c09880c705de31648f082e307721854113821f08e645d42d285ab108a2fda62cc35318ea30943ef830d0176307c09880e906a60bbc17183b90c2a041c62c4c75826204d407480c706a60bbc12292a929220c2c2a3879d0b4e34fc8374c25826a30942a586c8984b337c60fc131183e06d461281072b1d30ae0839490984b03a460f81ad07ce3094614c107123b2474ab34c2582625564a6e8ec71eca05147984c1f826203a41a98c1f08ea309409680bb021930968ea8c1f08e611c416d82cd05ae04c409a81a1018e0d4c6658c090b4e563ca5e80c503fa07b410f854b08b61b2438c960900aa0eec03c4c1f983e30948ea8c1f026204d40639602984b04c40639563097b0d4c086813101d20d4c17780bb1a7e5b1425e8614983f04c407483530fb652f487982790176307c988812d0af6215a60fc13106a652f40f68c0904f207f487987db05b60b5c0d080c705de332c8ea93710b4a4cac23f881f23c221443038c1d8e3242da604c547026926b6108943e83230844b2b834b0f7e50f209ac353032203a409a82db05aa518c185490d913a277241bcef502663ba23a8c6470b2f020403e8eea832306840c88f2b032204d43c18f30850f01745dc4191826a1e743ed87df0b2e1d4406282db0182031c210830701760b7416a80e906a60bbc0c88d3f0c2a0a1c25ed4dd025a06b46128182850f04d43ed87df0b2e1d4418380e90182031c062842105b60b5416e8191020e47520c8ccab097a06440f482868ea30b5416d80e928c652422cbc3531a0a031c3ed813505aa0b6c07480c104c613ae23b9620897b337420385f8850f26b479e419180ba2eb209ac1a101d2031c17782870f3a1ee43ed87d50fbe2434a4880a7018a030421081350afe4c440c884bd18be309c6198c51080e13ac4bb89eb0fe912f625e859705ae32ac66e85f9080e130479a45f997a2302c1c28c368b2f15fc367859709823d522cbcbb518523024615960b2986205ca578836897b12f416b86cf1e5512f638f8f2d2c16130479241918b4e06d42bf8ccb0d9e04dc16882d707760ef41ee871f0a6a064425e84c11e62165c1cc83871a2d165e69e83831b4112f68cf8f24832312f40c885f90b2e3dda0c8cde1192635c41cc8111032117e62fc8d491b7236dc6b483990e661d422fcd43912ea25dc86989eb0bae1fd464845d78b7e513a25ecc751a363494a098d1c852736f479d4135921a52440838134826f41bc36741358526) (q (ReplayFast.packedGroup 6 0xae43b5467d982e31a45f88c5518c2319440c873310c2301450642b1845605440c580c5077604d41d5806d01d219f4304883919be0ac448588e50e3e2e545ee8c610dea3c6a5cacb950df63c6a5cacbdf17b21ccc89286f32d121daa485c0c70bf21f242d38c1f1216160c5e88b9517be2f2c2de883f19ba2f6a5e8c6fb03d240aa485cc1718d230ec41f8cdd18c90ac60748135031608ac0a8806d075619f441c8cdf0562242a5d6cc61070a304a485c67d018e03a40c5822b02a201b41d58135107217e43e48cdf018a0eec1d08b95175a242c5e988e505722f62485cbdf0b7a332a41cc0c717aa2f745e88bdf1796205c798890b13f6422441c8cee97ab07a4a31941e978f041c1f74bada94a07441a980c717ba2f445ef8bc70f8a0acc5d682530d621b045eb8bd90e5a085c37992c48cfb08ac0a8818b026a01b4074867d17a93376a3194a497ab3c341a98cdd17da0ac45ea4cdda8c6548233ec22b02a2062c074835319ba1f7c186810706a654840fc818b0456054406283bb075601b41f7867d113e335e40285390ba22e7c7b3467d80da0fbc0e880c701d2062c11581510bf203141dd83a1026a0eac66d867c935b3054632838517b519f666f8cd70cfa31945e189ad17b919f633e8ce9172a2f7c5d685bd056a33be8d08bd299d30e141578bb299bf2f8c5f88385178d335e6658cd717c60e145f84cdb8f7e1f146324cd79996335c60a838518c9335e3fa89ad13d22ecc5e28a0928e1332e5ee8bdf17b652e4503ca070fe926b615789ac99530d2c6974c918d2a534262dc73318b3130cb454c3f9e4a112c8194c3b98962ea42de8c68984700b40414c1f981a31646254c1d9776308c34b8c5093a327446914c09974e01a45f746998d321a44971469998a61a645dd422b818a0eec074822b090630ec09540839812307404180871fdd30767d5808f1f1108ae61d822a98133f8c7cb8085204923960da95a290fb31246068c4d107f1fd450394708c2b33e461144eb9892310c3478bb8845704d407480c5077653748a09490831703141dd8135075601b40748353026208ac0da83ef1142227c27594dd024e04ac1868535003e11ec24185710f421f7c2a3874f087219bc363953b031632a2275c22b00da06d41f7889b114204d407480c706a604c48ea84eb0c2a1ea6131914104f5185695c933b092e1c8a115c131018a0eec09a80e9018e0d4c115861529ba47542d3932b228252f23c8c7910b0a161c6f547919bc6162c6fc4615845646ea266d6bf1ea112f6012826685bb04c4ac7917f123908ae06283bb026a01b40748107045504ee09d82dd099a3dec25e80871f8513367cf80871e4912f67bd8139010e3f7216ecf0d1f7e04e47eb413b85ba04ec04383559e1a051409e8fb482773dec7be813b1f010b767928145027a3eda115c1312b1e1aec093812b003e11ec385822b05ba01fcb3381451d1d0b7678681451d6508ae78a808d1ea107c603f808d1f510686b338f0c83233c3409e8ecc8307473479440c586a601b4062413580da0d4c1dc80c587d2340430a406d81d20d4c0d0813503e20d5425e806d08e211cc23a8c09017614dc2a5822b29fa13340c185cf018a0ee416a82d1052a1b240c883ab0c2a2e7c7464191897a03140368475026a14dc604847101d20d5405d84cd0306173c115847303e20d4c11187a907ce23940c840c580da11d409a8537181211c407484bd06aa02ec26681830b9e11cc1a9822b29fa152c23b81f1034220fc196879129220c2ca5f80c5043e041c38c879f04364f2caca82dd05b6228c850887e85bb11d423885cf05c61dec16e483f80da03a423b883f05b6098a41fc0e900da11dc41f82d704c520fe1d5806d08ee11c43a780e9097a0d5405d84cd030604d429b8c0903e22e7c23a85cf08e60d4c11594fd0a960684177883f216e18541ed87a90c0a1b2483147a986a6087c08646058c0a190422d866e8a2b10fc364845e899b01b41158471243508ae036847701d2576c11542dd9ece2e7c43e83e7196908ae1a9830b0f3a119c3cf9491020e52fc09a854b0a6e0d5405d8c0900da11dc23a8471097a03a416e82db099a0cb4115804d27961d340c188a30b9e21fa266c35306161e7423381350a6e3024036847508e212f40f881a105de0eac85b85cd29aa2e7c03c920320c5119e1dc82270c290b760748021291601b205dc35301761ea20c1c1ad030501b609a8547183e145416e82d505b60d4c036830b0f721e7426680c72a4248dca5f94a50176031425e835503e204d40d082ad01d20bbc23383dd216e117c97e8c1c983f145416e82d505b60d4c036830b0f7252fca529521099a12f41aa81f1026a068415680e9018e1e0c2a384678b4e535429b810727960ef463884670bf231dc61f8c1f181a31661c28bd2987f31945ee8bf103ae26b260fc5d1173e160c82e4c1d85160734a4382668a2b0d4c036830b0f3a0bbc28a90b707ba1e7c26680c72a4248dca5f94a5026a151c29b88a3183a307c43f845f184b014c259959c983f13341a9806d06161e743d0851507ba0bbc85b8c1d297e529409a8547114621b429b8c1f018e548491b8c2519b6117a612c02108be12c421f4c1f844a336c3334c1d8a2a01b41a9830b0f3a0bbc85b83dd2a421334074906f2b2a0a5411287190902099a28ac4cd097a) (ReplayFast.packedGroup 6 0x26ac2f085e5173e12fc1008537185908065cf85bd0a6e2e6a0c5c161026a0d4c03680c5065a0fa40d881ad036a0fac07480c70316080460b8c3718c2336c4468a068403221c44c8c3318be304c5d28c4718c61efc2de883e8317058409a835300da031419683e90362062c0ae820f018e296c5f88c3718ca2f0c113822319b6087c162949103a250fa0c5c353065a0fa40d881ad036a09f4b5c815d17522f0c62580690566130c7c9416186a601b4062832d02a20fa209ac35300da031419683e9026a05463ea8cd8826b04d41a9806d018a0cb41f481b1035a06d41f580c7085e0a54b5c815102bb041c87941518d32185427585a7086610c45d78bbb17862e4c5db86870b0601a45df888d0a6e10d42e88fac826b0d4c03680c5065a0fa43ef8cd8818b01b407480c706a60bbc1d58135018a0cc41dd818b045602ec0a8815d0ce205843ea89dd0a72243444f88950a9631c42d38253050e4cec1008c770d2e2eb45ec42878ce2094c1438c1d053e104c5df416182ba01b4158816084032ed46558be5179e0abc78641ed948e00aa0b0c16102ba19c41158151031603141dd8331026a01b406382ef03da23942d382010d3213ac30a842f195e01cc2198431175e2f0c5c98bb70b0601a40cd8fb122723e1a218c68f18aa2fb45d18c310b0601a42184433986a31945f78c091782160c218c2b31f2910be2178d4d18a510be2178bbb0cea2ef2217c6830d1e313a100c22b02a20584063806d03da23942d3815d0ce202ec0c580c507760cc409a83ab01d20d4ca90933b098e10cc33e8201085e01e402a843118e226b463b8683182231741c28bd6885f10bc22f92af0f0d08061a987df2a42080406382ef29fa47d423f84810a6e1a3233ec3532a4208ac05d80c507760cc409a83ab018e19f4344930d0d9711e4a4a4689a226015233ec7df05de0ffc25987530906461c986843109b110ce87083ff086653f2263c06d02ba19c41158151031603141dd813513a219f487041ed82ba08ac0a880bb031603141988135018e0d4c26387df03da5482263c18b045605440ae9403193e19c406283bb026a01b41a984c7061a1e84335867da1c642c2263c161075601b42a388a3178d05860ae806d02c20ac633890b882c3031c09a80c50662062c11580bb02a205743ed81610ce20eac07482ef193e0a1e8be86690d1219aa0f6c67107560bbc0fc8c9f21c21804344866882c301b48798899178d05761158151031603141d08135075601b4063815d21e607b41588161050e22642638c2f0f7e3122263c78f0cfa1efc6338bef098e317a33ecbe7187230cc263c73305723162158c895178d0586036815d03da43cc1158151031603141dd8331026a0eac07482ef02c20a1c89c8899018e029c3fa89e913d628244bb82b10b5e2e7c85890e30a4e131c274867d17d6303462694bb188d1abe39993c08cfb17740cd84ed173913a6771808d1dd50ac643e82b1216255ec03c42b183362e6441f8baa850f01b40ae8bc721e507b60da889b07dd05860c5822b02a231240c580c5077608ac0a883ab18ce03a460a8819026a2fbc0ae83a100da058478f889918b6317a0b0cc1506a652f4a318ba718ce16f45f796ad0d5d05761158151031603141dd83ab01d2031c1a982b1267619f4485815d02c105962de816482c3303c5d18c571862314c62185bd19b620fa0aec0c7031608ac0a8890b02ba1ef43e48c3482bb031c074806d075603141d083bb031608ac0a882b10cfa04d41a9933b1072242c14381ed07de228c0ae81f3049a1df413d415d818e05840ae84e902ca2e9a274c0c709d2302c5ca8c3689d3059460a8c652956160c50889ab033617820b2c7f5107e27a460b8a09297105766338c39183231a45d58bc50fc61fd41a5858305da205c10889e913e624a448f89ab0bc205741b64161818e169c61d8b9f0a6e10d410884e90b7a319c61c8c190fc61fd41a5858305da27a448f816102ca3f42274c0c7173a2e9c5cd85830fea101c4f889eb134225dca2684e9014e1e64a4881d10c3510d65e285bd172507b606380e900da0eac06283a10776062c1158151056219f409a8353267620e448580bb07be041c78f9491061a07ec0f681f30f461b2c357843505720acc5df46cb85662eca21acb9f086a14dc15986cb0f0a2ed48238bb68d5f0acc5e2883f178110d62d78b9f0a4e0ffc21a802a850f0d4c6178c49189631343e487f510fa27a45cf8a090a6e44949d78c21188e1ce4622828703e61abc1264b95986a2e545db4a0798d230ec41f8c649307125491b490b8cfa0d4c1158151031603141dd83ab00da1f541868cd7178d20e65f38b9717c62fcc5f88bed17d61f242de94b9107e28345f7898329ae14e45f4467d86a60ac499d822b02a2062c06283bb074204d41d5806d01d2031c0da88e507de227c33e883917ce2e5c5f98bef17da1f244858baf29a227a450494b90b7e14d45f4483986a6031c1d0933b0cfa20e462b8c3118a2314c8928cdb140d20e61a983a1267619f43e1883918be304c5d28c63172a242c5df4b95902e0bb43f18211069653444f489291412247ca5c8a0f82ca0db241cc35307424cec33e8a0f10723062507c7c307420bb441c8c6717561f8c4858bc504220d2ca6889e9123e037c29a8c40921707ccb1248398de61ccc8928a0f13ae)))) (q (q (ReplayFast.packedGroup 6 0x133c73082f3099a3992179c42f075a10cc73583ab04d20bcc17786332695133e219842f098e39b41d582711e1910ce1d58269260210cc1d58e8904da09bc7314433875609a49808433085e0eac13482f305de134c35c820b007e133a269c433085e0eac13491e9099f38a4266c02d1c2d10ce21783ab04d20ca418e82530865131e9ef83aa875b0eac13493010ce210bc1d58269075a1e1a219c7b50f4a0bcc1778203040a00fc31e442fa3e63a2421783ab0863386c1388e24885f10bc8f983ab04d21ed43d282f305e20bbc219863d08620812219c3ab04d20bcc178843287570dac1d58435886a0bccb228e8888cf59acae743ab86d60eac217c7831ca1104e25c85e902ee45621d5c42f0eaa0eac3698e29242239021d5ce41075610d4719846706d610bc71691bd24d6254c70d911b08261824ae744678f56115ca2d4433807e10ca21ac3b51c6510ceb07843185a6097a209c03f08260b64aa9442f8756392a209c03f2b010eb69a38e1687570eb43bd83ab1cd24d1ca1b43ad87560eb49498e68876b020470643ad875a391437792930f190eb63948779075639a40408e548757023403f93471cad0dae70f8e3285db250c00b845924b611dc373841d083e133c90242dd8762036c48f42b188ee1bb498742af9d5e3a3c0428eba853f20b48ba4295a52a1912113c3fd08e61c8c3224223877a21ea10fc3b908ce4f0a0fdc6dd1799071e25c80ba831700b485841659ade32da0b0c08f1e690576213901282a31c9c8c985e4828f06b403a413580ea42c2052c0eb014a134c2a641279c32388c0478e3681d30cd4aa640c79e3208d477c40c5892a108a05dc04d00e901b61a980e900da031419683e901760874083949103e6518a05dc35300da031419683e902ba0d4c03680c5065a0fa40a8835300da031419683e9036206d406385a7026a0fac0d6818f01d2058405d81271b1e368c6458cd10b0a32a44f489f321a626aca6b85e10bca16f40a34127826a0d4c03680c5065a0fac1f481ad036a063c074858b024e36346448ccf1e2a0b146cf888d02ca3692093c7c5026a162c1a9806d018a0cb41f583e9035a06d40c780e9024e331c6358f1502ca334c4468ccd09860ae415f85e5196632944d58295267627cc67b87f482cb20442de83b51349049e2c5835300da031419683eb07d206b40da818f041e03a4093816515f23c5415d82c5056634546c58d472676223414a82270446361c6c88d89043e1a3ca6983b5061a27a43d189b314120b74a3694b9084a16fc2938d8082cb03a40368353018a0cb41f583e9031e06d40d6858b024e32a44f489f321a626aca6b85e50bc216f41a9806d018a0cb41f580e9028f130c25f8147111a35b429b8d82828f35c429b8d84824f321465489f3135617942f084c3097e321c63f888d191a16dc29b8c82817705841a9806d018a0cb41f481b1036a031c2d38135035a049c2c587c5070e205c0b28f0d140227ec5028a0313da24a447989ab028e0c343ef81c70176062c63794d3193502eea48806d1e1a04d41a980c5065a0fa40d683eb18e629d415d82c518f632840fd888d0176328c143c10f25f5071e1d6836a8317063c04685e4828f063c0538146824f0bb41a9806d018a0cb41f481ad036a083c0938dff19e632741d6810706961f8c1a9830d0fbe37e4a6989e9123e037c6f9805d0a6e3712093c135024e058205dd491038e02ec015804d0275049e0368353018a0cb41f4810701d201b41a980c5065a0fa40d681b1036a031c2d386bb0b0a049c095801f08f601d42664161826a0d4c03680c5065a0fac1f481b1035a06d410780e9018e05846f38def1afa326467581110696062c1c18d29267637ac34794d313d227c45048907295637c44468ded09860b1411d81d1292253747ea418b9e1a0b146f6888d1be252ac91c92fa82c30d4c03680c5065a0fa40d881b5018e169c09a81ad01d205846738de5192a35cc3dd83ad02220e1c40b91171e1a24b449782bb13da281469394d302ca4cec3c84161826a0d4c03680c5065a0fa40d881ad01d2031c2c38161192e35ec1d68111070e205c88b8fd9125e5374502830d0f7205920b0c1350b0e0d4c03680c5065a0fac1f481ad01d2031c3dd81610696062c3478683050e0594a638a00850f031c1a98af51aea35dc3ef87190619062e3dd8587035a53444f489eb1412262c0b28c81031622346bf822b8b7a0ed4a5c418b8b0e1eeca6889eb131605941438d7882cb0e1ca6c416198da33141d68111070e205ca0a94d8826b0d4c03680c5065a0fac1f481b1035a06d407480c7026a05840c5882f02ca302c5ce8c2f186a2edc3dd94d113d227c450489d7295630e44468c33058a130c786876f0bf21bcc99d8c3082cb0d4c03680c5065a0fa40d881b5018e062c41785a702c204d41f581ad031e083c0748cdb02ca2234157858304560a7c2c187f513e626ac2f284c3097e2e9461385b90a6e30f2157c20f1892311c5dc8c91058a27c4483965703a230aa115c82f19b6063c2c1822b053f317c5e0828789860b14810422b8fea08068c985e082cb20bc66d8201173230646068c15076a0592100c82f19b6063c176881704022e846248c4d17720eb43f1834b29a227a44948a09123e283c3f242018b0608045d38c670b7a2524a5542018b0620bc66d87f513e6) (ReplayFast.packedGroup 6 0x353c3a58d250e62130c0ee900e86370ee41dd8d4f19262614a6042dd833a07bc2a488951bc20b745dd40e18a8a029c0708895221503862a48de101c20cf417c8ce5033a2eec0f7c89d222903866da80af185a029c0ce85490636373c35a84d3033a1ad42a48bbb033a1ad46ed8db506b62ce41ca838105ba34946b88ce5076e1a5c1f687851b8e160c261880501c207bc78386ef0cfe1a9c6eb41ff833601a47c241ef81c2402c7bf900c81c307bc0ff80e0863736d43e6819d0c120ec434c889d113e376c6e386f30b06134c2c482dd19ca1a2c18d4589907a506c17e44d385f62eea267c2fd099e41ca1d8c0a7100a442a18dcdc71bb6130c8288be120b10bae44f8bba85bb0e541c083971a4a35c461682d7076e2f42161c2c307a1093606e93a8833b1f446e787d51abe1f4c6da87cf1bc21e7c3ff8803033a2e442c48da905ba0e541c083971a4a35c461683b7274e0fb45e98c93031e339406f81db0c2906763ea8d5f0fa636d43e78de10a9214e46e38dbb0b8a324ca6b8989137209346d4833b074e0e340ce83d2849b1f4c6da87d51abe171464987cf1bc21ffc40085491b8e160c29c8dbb0f72037c65e80af185a535c4c08915130e16e42e887e905d61f446e7824d0362353c1d885ff28220c6c692821109a633922ffc2f91e5117163ff858929aa36a22c4c7cf1bc21ffc3ea8d5f071a3cc216ec801049a353c3ea8d5f05d61f446e78de10f8a2e44056833f05fe244c48d88bd21a622ec4bd82dd0b1214cc6e38583099916265c887c509b62cd459b8dbb0a9e1fa426480dd10c6145ca1c85d90bfe12942ad85c50b124b7a16ed0d30faa357c19f880105d61e843f381971bae371c2998dbb0fd2278c16e8425041e19aa06fc0db01be2e4429c8dba849b27746af87eb07720d6c34c87a50f421f4c3e88db517c63394168821d07e20ce41269377031e03640e8861517212f8e6e78d5f045e076c5f18f07040a0b34ad74be38d1619e46ed93c71bad2f7e4f6944a97b7067c189471b8e36479a086c05919c90386070810c97b31284ab24bd7904235c25eac2b7074a0f5a5e9c35705ae0faa5e3cbc719c90ad61f7835b113a0fa46ed83b9056a353a5e8c1b122d92f3e1ab82d707d12f361d283d097970d3c1f44bc780b22e425e2c3b9059a0fa25e1c34707ae43acb544bc184b2353a5dfc7312982537c3b64bbb9bb6371c2618f2497730f747984bb7a5fa10fa03dd30500f52ed605780ab14411f9e3f38bb4840308043fb4bb5842e0b7235dc5870d7503fe07f806c97671d24114874e8e43125431c8720975f05040a18eb4975b55dc335840300552eae3be88430e392ea69d38266974f4d3c1334ba58fe2569a4cec5db0ab6127c14d84bb133a46542e2499d893e26744aa842b008645225d1d15323a24132344c21d0d112e862b792ff0b550cae083850506552e7e0e68250973b17d43c188ac97334bbc3be8b98973721fc4534b9989f24daa5cbc2332a050e6e325839b23792e563078464886f1fc43f784368c0f4814a354509892615b42b7920508361424303443d8be615ac21e460788f6120c8f0865b0c0e008421d4b938eea4e82573c0af05fd291e07183c9210928462408029141f0edc503c3b904cd28161a08c7c9407210c42491749403426c00149fb839a0a74a7249d9ac4a4762186c7db06192746049855d09ca4ad44a2894b211e236c85293e2935b084415a9656934b085c39c89d881830304a48481381ce5ad23cdd5b702d6007c03945ff8f86204c2ff879a88130fdc244840893170b3c03b497f8976461c8fe4949ac560b9a4a1c27525ca44b2497c26d1e1924661b7828d04ce120c097490d86ae0874125490b89d2022c78948f38c6611742ea48e7a442239c91548e58dc612548d281c90c7200fca96487daa8e061a41fd2b9272520ee0298665087520e6244919b098920ae0fa86c6901b12ecb0647e3808e49e23e4c763223e42a23dac07700960b8caab962a8f33018caf64797807655a23c8c397015e13323c2c89f27951c66440939e8d770d343dd94b08baf1efc2eb897f0fed1a661ad880c8d2f20ac08f93b4889f113c792468d878a4982344c3c52af119f63e3838d05f918565fa88df275115d62ba85cc8bf31f54a5340f181e24fea275c89507d5134e16b83ee899f268448c419781b6065c9d444cd8f8a0bfc48d88bd12f6281427687971075131e41a95d0886b128c2508ea8885f0eb42178e28875b0eb421a836a8867111ca3344318da612bc4b343ad9c660dac1d692931c950ed6138966c875b0eb470d84312cd90eb61b583ad076910be02a836a865711748ee40559c660154716921d076901561da8055089600fc70d8017093a0fe4722848b03ce0bcc3d88329064e0c741959149270e4db4725887f1c2a38f493587590da601942b18e41124a4d8c4a9845d1ad64f3a02ac49d07f239140f382f305e20bbc21780551c36112c2198e39098e384c863942f02d638f470891351c4a176c2ad8e4b05f61d645739564898f1574032844b03ce12741fc8e4525260a3c725952b0eb255942ed8e3c886701542178e1b03ce3914179832725260a3c725952b24d6390472883e70be2572a02ac42506520cac02a83fd226d10be1fe83ad226e1094194832b00a90eb61479498875706bc03a42f3885e10cc26383ab04d2)) (q (ReplayFast.packedGroup 6 0x514272848d0ab6163c2ed8f5481470ec4316809d1d8218e43048411014623344a384bc8147052c3168e430c4a18dc72091e1234a433c1b8827d22ea028c89681292b6e126c0ad94051d4910463168e430c4a18dc72091e107623cac04e8ec10c72182476d80930272594426687af108e10444a2908f022a056c26484d888233cec760849709a600dca12841089b3423c4a8921f0ac63d9c2f49159082617442588ea50a1e3d2465b8db289a7136c2f985a2899b189431b86390c5a0724a199622897b509479d803719c210321d9c5a3019616a204ec62d013a3bc41d9807d1d490ece316809d1de24a2c0448f18813b18b404e8f730f020eca04ec62d1ee6041c316803b1c86390425e9473013a13d40699167267607e49b283b387663c6225ec62d0c4a18dc3d78843097a3c64ac184c9a1b2469225ec62d076702347aa43b18c5a32d2051c2f5014651ca09fd1bd1d710436246946081fb043407e8143027e3af21bfcbb321c21d221a4c08101163a949b68ef0867f005c00c851d09b211ec21c431b81023a92175ce451d090b763f5854c856b006c9cb42a3875a39da126c2e92161087e32182790c7907de25e812c83df0a3c3cd41eb8dc61c720cec91713da1fe430782fc832f129c8e7419586ba1a220c9c3b305725a32095c3412d51044644c834f05aa56ba086c0fd1d5e051477641019042215a07ecee5175e3c9a070c6a928f5037e1dd83b900f102f616d83ee8157037c05e80ab06b60fbc5dc83ec81bf02f444e82ea81b71bd479640bd817a02ac06f8b9106b606940ca8dc71926227ca5440bd8156037c5c880bd112a378406d8d5f07020e546b88d25076e2f3c08640db817a22746ed88951bc202ac1ad94a501b60fa41db8d71070a34940fe81f31b9e339434582b5100a3f8a06dd4a5017a227c6e3889d1bb622546f080ab07ba04445e781f91a4a1c7c37c84c31fe102f605580df17220d6c0ce869907de52a41f68671055a324c1dc80db1a9e02f46af85f9294a029c0e8824519ca0d2410880fd11c608ea05ec0ab01be2e440f583ee815702ac05e8d5f0202371c0958895113a0f9c6f08ddb17760e042c38583072a130c6b88c2d1b6a34940d5852d192603840c9412b820204ac0e88dc7017a357c055857f031e037c5c8835b033a1a640fb81ab1926036c30a8db50a5a36ec2e885b91e52065c42a8de1106a41920cbc12b03a202f46af819d06b61a6433886ef283a18b408895af1b9e07bc3588d4f0f96376c0cb8dd683ef371c2bf8c2d0372161c1dd8de107d621543bf83b0820302f46af80ab0afe063c06f8b91033a14f40d9889f1b6a30b42c5810106fe3782095c0df172202f46af812b07ce07ae086819d0d3219c40f782d705a2440c3588ddb1a4a353c6e78dd703ba1bd43e58197842e0a8a095c35b022204acb1283ea82572014127411181be2f1a080c33f0a7a14cc6da8dbb0f9a093446f8ae6817b529406f8b91033a01646728101033a037c5c8805919ca07bc6ed81f31a4a0afc0fc8dcf0dea07dc0f5835b0fd62ce42fc8f0d022230b40d981ab294602f46e3854f098603c4813821f253e01e4858411186b60e641c18de11ae20edc275410187ce091434c40ab81be2e440ce81010156376c88a810c8157067408080df172202ac0d981ab1b8e324c2618111014e43946af80ad1b6a14b46dd85d10b72415a088c0ab0366371c26181ab02020d6c095852d05ba04440cb902085bb04041ad80ab036606ac6e384c3025614b40a781111f7a065ead782b91a9d04ae6498dc71b7617442dc904f029e3f12088c1b31b8e130c088814f1d7504460ce869901be0f6c0d98dc709862e447e1819700b20b7442a8ce52886589c96740ab833a040434c80df172230b418d84c31b8e06bc29e85330be6324c6da8dbb015613246f088531042207c6b8812b02223b5a18dcc2d033a040434c80df17220c6c6e3853d0a6617cc6da8dbb01563f0c06884c91bc20b741dc83db1a9e0ae481044c981be2e443e2943912ea25e44d989a100b2339435e86b11b9e375c3799073298207446a783f185a2243218dcc2d033a040406f8b9106363f2c05490e51abd0c6e06f85d903720eec616819d02021a643aa819706360b746af83b197760dfe429837f17ad0b7606f8b9106b60b74a5f431b81be2e441ad94f505bb13ac122810c832f578c829410181be2e4444a85f7113a37845dd8101185a0e5c1cc8d5f1a4a52940f9810c8203063c2fb8dc7113a376c26185e5135223845dd88951bc20f9c06f8b910356324c08085f91abe0e541c081971a4a35c46da80e10a5a064e6dd85d10b72408a080d5e31ea1038615c8bc081bf037c0d68c93036230b42a48dc70a7215140818dbb1b6a01b4a6b8d5f130225dc68f40df8a92371c06f8d5f290601b461680e301ce324c2e88dbb0b72064c2a281011b6a43cc2c285a71fe9037e2a48dc701c20b7467280df063622546f0916d0f8e0cf429c8545100a36ec6da84c90b0613b4266879112ea25f41ca8381185a434c45e8d251ae2535c1808c9303a2076c9d38dcf04ea430a18dc0df06b60fb206fc2dd19ca0cf42a48dc707720eec1db8d4f192635c410885450a72037c6da8dbb29ae1fa4a3742dd85ba06740f78ddb0a92371c1ad86990a8a440c35885391b6a373c6eb8dbb06360fc416882d7048a) (q (ReplayFast.packedGroup 6 0xff410f81d107e614cc1ff816508be2c9c090829387fa0ffc22f83f302ca0a4c593421f890211cc014801d061e0e0c10f820704061c8c5dd43b39dda20d4772421f87060c3c02f82ad08060ff4011847907fe0ecc03b829b0f36059422f907b165a2c1c594821f0686084c11d8903122a25cc33e8adb03fa2c9c3e186f320e50ece13c805f0a660ff41ff867908fe11cc20183fd005200742f885150b5242ec10483b3294617e44564383861e017c299840307fa0ffc3c08383177642eca9386370a2a19e62d58ca721ed16ae6818ea68a2b11fc239930687070c3c00e9228861f14cc20183fd07fe3c1c09082110ef61e0433383f30d0a2daa108c5330242120423983fd04220c3c1f982e30fa61c8a187cb6d0cfe2daa171c40307fa1fa2108c5330902100c1fe847907fe19ac33382290e9e0b9c17188890bfe09d41f941218902100c23c83ff0cf21a44345821102422dd4335866704521d3c44482e68423100c1fe83ff0ef6199c44f405f80be2e0c54b82110a962e42108cbeb152d075e3988f7080bf2a5c1568481004611e40eb853300be01dc5688211061e2dfc17382e30d2a0f8c1f3933b15da301c4f889d700ba2ccc42386a90e9a2de4398876d0102022c7c5430f855a100c1fe83ff0ef61e043c1947b0c7a0fcc5bc87b903a21a0ca1f405f8a66075c1fe8029003a017c3c082cf0f062eec10183f280bf14cc3f9805f059a22b454b805900ba28cc2a38b3280bf2a5c5bf869503ae0ab4240847308060ff455a8723061e017c11383f30f72145202fc53305d22a5c23984810e462ad41878b7f0d2a075c3f982ad2a4e1f7c5dd83831146017c5a287bf0a2b53444f8805d120e2cccb2b86a904262de21c1cb7f0d2a0d2c201840107fe223c83e90d916ce2de458184c304263c94b2b83831212296c4fa94a31a5e2d12187c1d1175d075e2998a9703ae2b441088b710d1e0ab41fe83ff29a627c4483965700ba07440ed805916662bb4519830f05ce1e0c22f430f861e11fc239802707ce01b406080e30b5604a48ea8a5a83af2a5c5b8868f0fe60ab420183ff0a66534c4f889d703ae083c1098b790cde1d0c83e872916fe22943b582cd0dea2ad20ebcb71152e1fcc347853329a627c448382ad08060ff4011847907fe595c0eb805d156a2ccc16782cd114a22b483e85310a2930360a28c0c98174894605429f877a0a7a59bc7d1166d2eae3708baa948f0d7452349ad8d2a26b2472c2f325a9188631092d68f2718cc3c9460584ee2392112c2250c09307e2478ebe983b0874b554c198bce58b241dc4b31075305e1de90d0982b0eb47324bb985a62ee2609d5d9292d06de2469258820b04140db4249806e0922608c039284d303e24693d4981b12449f04c0b807e4d72604c47726653016b0891d697e71d74ae14565831e15925f8c3f924b9105e3ee841697df3bdc9c44bed88060ffcb4c4beb80ba2cca5f4c05900ba289a5dac91b151e2a040ee8a7c8b370ff420080cb0b362ed25f3c17329b52f96541805914452f8e48e8a3c97c307cc1254bd780b22a521d5c3ab21610a7e240847f06620edc14f405f8a7614fc02f4bd388060ffc594910f150d2ed63f0850c815f2b840578b3a81532ed456e80a914512f1e5a080af15d12f0603b90b09777100c1fe950a97730f1c3a296a6975f100c1fe81d503ae2bb45b88ba38fbe19125c8c05914652cde20183fd0c7a191435e9526966b01a43234ae780b22a4a4f1c059145d27764e883ee8d1300a400e87d70d1127463cd87508533120423c83b90531262e0118989a2921d424c3c6f3155926160a683ed29520edcaa842d585aa25f603b875092f71204014826492f32db437d8b7e8bff04842ff43ab804611e41d5497787fa0ffc803844b20111d0e20183ff0e8641ea4bad51d00b2289248dd64903aa075c5714913a026112c80a405f80be2cca486c029003a18b410448e786ea30fa471cabb058e2b32470c165160d237e1db8266917b100c1ff8b11221a2a1245dc847165d227e22f8b288f8b2ddc3438b6a8d4f1a9c3e28b7c90c71fb440d9174908f0ff41ff845e907b2c5433a8b0e903f2b6c33ec33b0cf91a16342845f164d200e7908f0f04d63bf2400c24f04a60c94a3947e98fa2190a3f3c45f150d1f4e10f8b7d16ea1f163418a928f4b0ff41ff81648f37008c23c82cd00ed1e4613a87228f0b11fc01381a92c651ad608380d280bf017c51946b188fe11e4b3b85d2843f19c420183fd0d622a44345869516d6087c5bb46b188060ff433d867f0ce62a5410f8a8e8d4f19ec33f8a94843f1f4410f469980b2151c5174697844219ba344c7db041118de01184791315185656b838115e117fe5b68a8f0d2a2dba1bec5c515460df456b45c586ee0dd454f458b944a0ddc50e45898b122a841ca8b028b130df41c08ab48a93021c323453d801e077a299cf5b09b23c7c01184790102486c75544ed81023aaa275d37726a113660468f5a89a71efc3fa44cd8272123401b89d08993470c03d44bd9e0e09c47954411892613f422b841a87631e8cb23431b85222e8a051d68104c90276316809d1d8218e479d860901463d7c1d88edb06360dc48d243b1aca2239a18dc62d1c863904a398609013a3b0431c8f3b01463d7c1d88f2b099a10447b38f551ee617bc28d935906351046915894b214a) (ReplayFast.packedGroup 6 0x1d432985350a32109c554467989020ff40149607005a4bda1e2c15d0a661df436086c308060ffc887805f004611e434c83c50b5600b403b807504b214d433c8b7916661f4c5ab4679805a19c433c87e7068e1fe44f489290fd22bf457987d315ed1fa640b83a306f60da23f3c02d16ee2cbc5a987d38ca6109c28c46fba02a185c8134657a1d60f5a1e2c15d0a661ddc3be86b90d821b0c20183ff221e017c5878b11160e0f1432987d30cae1bec55d47d387fa0ffc8098617203d195e1fe8427161614d453480691f22110c7c945358a6610041ff85348ca70ff41ff802d12250f163618b0708060ffc8878b110a661df4360805f0802008c23c83c5005a01d428c8427161614d607785270bd655b228cc3fd07fe023481b43c58d722c3c20183ff221e2c442fe86c3160e1b0458a85330eee19c402f85351616109c39389e91366434c329865704fe083c18c8abb0a322ee415583c5163216fc53445358d862c1c29a805b144914d658b847f08e614bc29a85a316122c340f8c58303e11a660ae85330efa1b0c02f87d30d322c1c3f3897708a201fc7c747d387fa00b4804808d1ff91a6634c815d0a661ddc3be86c10d86017c3e98b2f0fce0adc37d8ace8fcf0ff41ff90011ffe110c7fe47d38d8219e433883470ff227d44dc89f11342561435c86c308060ffc88782d70df62ae45648ac7157a0d442fe861b080e4ba455f46fb843a5894155469982ba14cc3bb877d0d721b04361867108060ffc88782f300be120423f840116f22ccc5c18b710bfa0d1c3de87f913d227c44fa8929134226e430d802d080e2d1416b8ad1043a2ee41558259171220b41988b030f6e54943f0837515d90b5e15b8bd5200202147c6415d8a661df436086c30ce205740f982d70b57017c85842d783a2017c1fe802308f20ffc016807704b20b5c58b8b0715ae2bc41c08c3e85af0ff41ff82d716662bb44738b0285af0ff41ff82d72b0a0e3461f8b2e85af0ff41ff8adb15aa0dec61f41d796e22c3c5b7958515c5057612381d10a661df435c86c10d8619c420183ff221e0bcc02f83fd004611e4858802d00ee01d479e884103ae2dac5938aad161e05745a641d783ae2abc5598ab5154617f43dd8347293a186a0ebc3fd07fe1bec58b8b7916662d5c0aec2bd02b9017e0eb805f05b2120401493e483af017c20183ff03ae19c488682d70b561a6433887d30d0a19ec45d47d387fe556a34cc5ab05ae0ffc201805f03ae19c488682e32ab619c43428673108e2c9a342c847165119de33883fd07fe211c0b28b290ce62c9a2d5c3ff0806017c0eb8671221a2dd434c8b7d05c62db433b868485c71204239840307fa0b8c3e881f50b551a661ff840300be075c338910d16ea1a04342c84716590b5e1ff840300be075c338910d090211cc1fe884702ca2cb4594867b0ce62cbc59382d70fa20b2c2d5c7230c790b5e5948b2d08f212041fe802300ee1d3455e87311f4e020482141d78d0a16ac34781d700be0b5c23c8023059601dc34c45ab80be120401485ab05ae49ba3cdc3fd1e7916ae3cd81d70d0a16ac28a86c68b5716ac02f81d7090211cc342871d07fe1b1429988ad0bee1d4441b808b1ead16ae24084730d0a1c7401191490b551e6e02f81d70482100c01183ff0cde452434cc53325621d42348c4c12831075e24084730d0a1c747b7805f0d221a140eb8b7f16da0ff479d82d7162657740f98ae9071a3caa0ebc47909020ffc201805f221a1a44165874d0d0a1a645b581d7158d1a661ff840300be44343798b7903ae2b42348c685090211cc38e8f6f0d1f1a3c55a898715611a3e4bc86f90dea2dc2342c68516fe14cc240847308060ff434786910e462ac41f9863d177607443ff8ae916fa0e544fe468f8a66008c23c868e8d0b14cc01184790d0a1a64347c68b12fa017c240847305961c8c3474699890211cc34887231edd1a4602f81f505ae0b8c45685f719691a1634285328cff19fc55e46858dde017c1fe83ff0d0a0b2c347845f02ca2ccc37c8aa48d1f017c16883fd048a1af434596a3114a22b43a883c70bd60a6c43f46858dde017c011847900ee1a143a8868b87ce4ac2342c3fd07e607d4b178cb48cff0e345e6405f8c6e017a33cc40307fa1ee43e187bb0c8a2dba31bc53307ce17e6011847924361d421c1ca1f20f628b21a4c1d10dde1912108c38d06f62b5202fc53304221e0c173834908060ffc1c188ad114a41f436686990706084402f85330f060ffc20182e7114a41f436688ad05d20d242a38259058701645128a310686530c4fa89b917ca0e8c1bd82c2870714cc40282108693017c29982110f060d241c185f90a2a22b22fcc05f0a6608443c1834907060b9c17482ad100a2a14338853308060ffc54a88a50f760d1c83e87f90d9a27d44dc85471436068c1eb825907462f9228ac8050a650e0e29987830706223c54c83e71526100c011847907fe1d4403b829b0f3641ec53e8a910df21cb47ba438395262a34261838314fa1be47ab43838a660f9c4e8434988e614cc108878309021e42187ca81071a2a12108c211043f0ff41ff81650fcd084629982ad090211cc20183fd00460ffc10f81d1061e1bbc3c082110e3a190ca8f82e30f72059422f8b2d165e53444f889d70ede1dac394866716521cc43968abd16720d241e3887e861f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12040eb872300b60aac12c821100be06820ebc3c51e5a0aac0eb805b0d72017c1a8821104b2095c20ccaa3071a2a7a108c2110c290f1635c821d00be075c12542ab83ae0fc435c42579e5a095c78d41f387fa1b0420c41d788e6054424081d703ea1c8c02f8419005a1e6a0ebc15100b614cc35e86c3078a1204239871d03a21ae410e805f099e07cc0eb835f0ce5075e299840307fe229483e82ab03fe075a361c7eb0fda2292267c029003a082c20c8351099d1af6240815108e61c7435c821d00be0ff41ab86bd2a261b060168e7d099d1af61ab848102a211cc38e86b9043a017c23c940d0ce71064267ce8907fa008c23c8075005a44ac80c8feb20810f16240815108e61c7435c805f004611e426783c500ea10621e2ce890789133e29984cf100a133c35c821d00be449a267c48102a211cc38e8e890a661ae40118479114a1fb40ca807502a21204239871d00be10620ebc1d70f86133c5888b1515ae41cc932812a899f1f0c5c7867316ee2bac1c684ce8ce71f0c3fc958513e22b944d090728c3707fc5be831583fe2dd433a8b6c85572dd45898b7d16da0aac57441ff8f8a19cc33d8b6e80b707fc1ff84030d72016c83e8b7902a22dfc18a82c7162e0afc55a805f090211cc1fe86bd170619ec22f83f10d7e07440f9871d16e22bb499c85fd0f7a27c44d0818b0c351af61fe83ff0d8a117a0ffc3ff08061ae402d907d02a22dfc18a82c7162e0afc55a805f166644741fe83ff02ca20ac1f8405b8d7205445bf8315058e2c5c1ab82bf156a11e4240805b0e52087420183fd07fe14cc5c487490cd62fb40ff86710d56228c5998b7109821af42fb80891fcd1af65c18407168a096458186bd15da07cc974431580b605445bf86b9043a017c24083fd08f20ffc18a874903fe1b0218ac05f07fa05445bf83ff062a1b0659984c1203a111c80a431587fe100c35c907d16f2017c1fe8c1502a211e4240805b281a1ca45bf84730d8219c435f86c50e3a2dc45c187bd0a660c5458b888f16ce130c81386fb28321a3c80083410e4d0c561a396a913d226cc9df83151786068c0cc8a33032a29da360c3ff08061ae483e8b7900be054423c848100b650345bf853307fa305439484030802219c3db87b90ffe2e0c33d87f5202e40944f884c313ae2d9c3b585f70dde308a0ffc40307fe07fa02dc15116fe1ae402f848108e6100c1fe83ff20f62de4360872d17120f1cb53805b0e3a1b0c3a2c02d2d7a4062361cb7f00be0ff43b0875b005a410202dc6b902a22dfc36184790046017c35c840307fe41ec5bc815116fe1b043968b89078e5a9c03a87ed07fa30540ca8a3300b62ccc35f845e8d831ae420183ff20f62de40a88b7f00be1b041718b830cf61d1481886bf1666130481447458d8205445bf86b90d870afc1638ab5162e07d41f846c182a22dfc35c821d00be1204239871d0d820b1c58b86c32a251c9e0f98aec8d870ff47ba802d2d751b0602f8f1c8d7b0ebc40c89b126710b8e35e82e28d771aec5b084bf16591aee26084c316451ae602f847900462f0234cc40307fe1a5a0ffc6b30cd5057647182b705722c4a0a8c1ff02ba2ccc1ff815107fa059233ccac5166a29ba329c341230a512a2c4c589153d161e20083ff01de149a28cc47f08f205bc2e94443970a16dc5b142d78f8e1eec57542ab8cea56120aec15107fe0ff422f815100be057419282d682bb0bcc0a8815d088608bc02f802308f21e945e98b070a321ca439c8787157a1bbc10e8587032a424c03a82ab077e46922c3ca2705ae449c0d1834506a22cbc56d87bb071a250228cc15d0886017c0a887a5160e0ea49d78a0b122a093c16b81d106a2207a221c05f02a20d5c16b43c5835a049c0ca42d7804611e4129821d178105762d5853302a2017c011847900ee05740ff82d7078a1d143c3824f09d246949b692a6878b0ff41ff83c485af0ff41ff82d7078b059459c42d788f2008c03a807705e61fb4445819503d907fe0a8884683db07b40d181a5161907b651281a71455057623c802300ee08741ab825282a3017c858815d02a20edc1ab82f300be008c23c807700ea08741f4929b02d61e9c9da415182a21ddc299415192f61b0c0ae83570d721b04338840307fe443c1798533114222340ff815116f22e0c5b88b0316ce1c9c4f489b314122694a3894ab15a216dc53b884116ad054633886c30d821ae40ae835712f614cc450888d03fe1df402f82d7031e07b45798afb16022be425f872702a227a42c38a09148608acac38a6683db0f7c1ab88a1102208bc0118479078a2f4c5978b27164607b403a8a6b2d4e08ac55e8a0d136e26920f6c029003a008c0139587035a07b451383870d750f1617983fd004611e41e28f0d1e4a021c221807700ea00b40b8821d1ce644e2221c3fd07fe3e6c2218f9c878b0d5c0118479070e0e041e2958702690f1652081f304f50b5e0ae835700be12040148a0707d107fe5c48b8516722c145b98b69097e0b5c5e7802308f20eec1dc954714f607fc56942d7831e054479285870b060e0452e8b4729462bba0aec6b90d821b0c338840307fe443c02f8481005214cc3be877702ba0f1433c8aad155e2acc55187bd068e1fe44fa89b905ae146413242d787fa008c23c8077153650ac20c861705ad1466552805f004611e41df96a7005a) (ReplayFast.packedGroup 6 0x2bfa0ecc05b03ae017c29981d315260174596884707fe20142fb88a30806008c23c86c920fa2f020ebc057069e0bbc02d805f08060ffc1f4832f065a0a7c14c806d0fbe1f5433786c905c5074e23c802303a601dc2d541d380ae0d3c0eb811305de017c1dc83e921620ff4011847900ea05c40e941d7890211cc38e933b0e45074e01687451cce0a9a0d0d1af0e89044e02b805b00be1204239802308f2054428a834f02262a4c15f82b914fa4cec38e8a8f04b2075c5418f2d070e133cac3807504b5044e28a805700b605441a7805f090211cc1fe82bb058a0acc5588acd26760ee438e825915fe044c26783871e4a021c790802d1d31044e28a805b02a2017c02b834f07d211fc239802308f2528cac381b3168201d42d181f116c1015e02d80570a2a058c089838103420b14159841915fe096456641a180b6015c28a816302260e041ca8a9314fa2a0c12c82b88227016c02b8515042219c40d0811300be058c4fe81d103a62a4c15d82b315622b3413d86ef04b24bb440b8afe83a727f40e882bf058a0ae453e827b0dde096497688171505058e54082c515d1044e54a82c516f9015e02d805f00ae2a5c5408113072a0e0453e8a83004611e412c8bc08227017c78640578342017c02b8b8315d6044c58a838d1e19044e0d0805700be01641878a3080af01640898057042219c402f81a100ba0bf416b94d113ea26e41a5805b061e14cc20183ff114a151c3668adb160e41f433f411380ae0844338805f034207fc02e82fd05ae53444fa89b913e2275c299834b02c6016c5108a2f144e07543548a1d0226223c1618a25071a2f3412c8a1e822728b4517848107fa11e451a87490e5a406c3b6876b01021bbc0168f9880af0844338805f034207fc02e82fd05ae53444f889d713e614cc1a5816303a2100c1fe83f507fe22b445183bd067a28845178a15144e28ac0e981d90d52130c51690150ede506480e80570dde1bc437b90a30e521cbc39886452d4600b44a287dd10fe3e4c4658951115e240451485af1f4254dc2658113102a16042b4433d80be0c3e01184792162051c48542fd80be084402e867107fa2dfc5768b33180e27c44eb80591466151c5b384c3202a16243b7416383fe084433881a100b6058c54b8aed1706017459986a916f2084cb2b890913ea4ce20b1c1ff0422068402d86730c62084433881a100b6017c0b18a93152a27f499c839707020c3c4f889eb14762a0c4eb8915076e1dbca188bd10982130c50d8a87151a02b429d8a8882c7068416b863103fe084402d805d02c60cf43388b7d165e1aa45bb82130476240c484891513b60bf43b5839507021cc45598b0104b22b3a0b1c6712672058c4f8805900ba083c10989d70cfa2dd43548b2c8cfb19c420183ff0ede1dac26187290cde3014516854716b919ce3388a8115d22bb4575805d29862b6c4f886a9120e2b9410996568c631bbc30ac05f07fa42c40168f0e8b131bbc0c545358eb23c721f8c7c10ca507fe02f805b03fe1204239871d003a46420ffc029003a082424084730e3a07fa108c05b04220fc228ac05b152e0b145bf42b9858a0ae453f44cf94760b1452943f180be068402d83f106fe3c621f8c40307fe19ac333914d0b550c3e1878a9686ff1a9c5488b750d2a2dda171c05b044f211c5f4821e8343068402d8533100a08461fe83ff108e087c0b282c5165906860d087d10fd6017c20183fd080230543db85152a3e18f40e8847309021c8c0d087d108060ff4a19805b00be243477c41ff8d1e2ed480141d7952e1bcc54941a180b6007424084730e3a017c8c8805b00520074104848108e61c743478bb51e110626240801d004611e401383ff17662eb43a4415182a22a4c1608b1282a30b141638a8480b7017c24083fd08f2054435c821d00b614cc0d086ef03ae089c0e88211031207d417181ff17da22243a49513005a3c82171c2e30de62ba41c0831584b22bfa171cae30702096457d41ff88060ffc17186f316de2b8c4fe8671221a07fa171c40307fe2ba45be89fd0ce2443418a41898d7208441dc8357044e07440eb81a100b614cc10e815100be1a3c17181891146133c1bf8ae916fa27f4338825286ff120423c83ff0df20fc433887650ec61d5c1bf9028899f14cc23f802708320fa437c81b3036a06bc2fa940b02522f8a0c4c68f077207442998473080610041ff907d111e062441a83e908321be45558aaf15661624261867b21b2474431887dd2706414220ccab1072a2ba20c4c18907e21be457489fd16f90fc654f89fd15650626377840307fa19c485d81890df22abc33d8ab283132ba45be8b41068252b40c48d2e8423089c0e881d70342016c29986b902a2100c1ff82110d1e0b8c452907d07e21be45898ae916fa55cc33e43f1953e2abc5588ab3083219ec4fe421183ae068402d86b902a2017c12c8210844f0ffc20186b902a2016c29983f1043a017c125835f114a41f4127867106ba075c0d086ef09020ff4011847904f61a3c11386bf0fba42c403a802d0a6a200c3f38a9f143a2a9c20c80ad140908461088f0d1e4a1d9c0478b1315d22bfc19d83c58746490c3f441d783421ae410e815100be0d445f081d68557100c1fe8ba283af1204201868f03f21f7c11341a182a2120423981d70e3a1c8c0d083512675068635c847302a2)) (q (ReplayFast.packedGroup 6 0x22640578ae900ae226403480ad145e06c41ac95ff00d202b451781b10367008c23c81ae82c7058c011847903660b541f741b3835611e40118075010608bc00e816300d2015c01490b105b6080c0ea90d482c701a404189e306b206c4a6a816307d9034e02b80690106029c06980af88060ff444c889515d22df43e6865303a207540ed80af16d9034e00e802709b6034c0d8802308f253540d7c0750ea1058e1de83b9065a0384034840307fe2b34539829917022d840cd866f02c63fea070c4db00ae11fc00e8027113603840d9859d041e05548ef898481c3136c02b801d004e06bc87980e1019e0cbc03641af803a01a404184db00ae009c06a81b5035e075410841af803a009c06a889b08fe08ac0d781290be643b448e8a5284570fbc16d89e2836b015c44d81b52215084600e84db004e03541088059143108461178029003a080c0548eb083ab08bc014801d0406100c1fe8bb50fae19143878ae903aa2ac2107c057036616740ac40e1a1e6226c00e802724f6429c0da80ce815f1f5c94b406980ae01a444d853280d3020c162875500ae01a434a87bf045632444f88907015e0624070965700ba084c34240e180ae020c1fe80af08060744a5f934900ba211c59381db15b502be04180690f7e015c16283fd042208ac64889f113ae1a5420180af09861dbc37780e103a226fc1fe821100ae1d5404180690d2a0b1411587bf192227c44eb80af09861dbc377822f01c20744ae38441297e0d2ca0c86d30e5214cc4178403004611e41ff86c9123641ec13480772bea5af47d183e700fa3f9a070c2c50d2a1efc1a584c328321ca464889f1120e27a48698755045e100c1ff965700b2083c18c82130cde30145bd8a2d202214dc5a740af810601a43df8057058a0ff42178211045632444f889d7120e27a4504834b0d2a08bc2018b69015e0a7c15380e116ba084c396823b06921daa070c755080610041ff87ef01c241ec3db86bb158a203c0c942a78eaa120423c87290e921db435486ba853f1d54201840107fe4dc436487b7101e20843578af9158a0ebca64907a815f020c03487bf00ae1d541088c9113d624544f88907069608bc26d840307fe1f5c3ed8b5b0d922b840ed8bf5060226b451580af158a29341dc907b0362262c5e8422b910e14ca034c21101060b143aa842f045e136c02b802316c6130c1158887077a305c9cf88630fae1f6c34485ff16de2bac0ed8f07200255c48a48acf1f1e01a453a94d50b8d08ae1088b630986020c1628755085e08bc02b840308022e1411587ef031219c414f825b213e1b3a0c4c40307fe0624333429f81060b14217821116c62e1402b822f098608ac3f78403080219c43548b6f04b61edc3ed868915d6076c780425b88060ffc407882103262c0456783af2d2908ae5c28755090211e43a4822b16ed084602b88950a65058e399873916e9020e02b85331132221c44d8895010619c41088a9315322a3454a84c309a627cc4d58163031e178c0fec1fd0b7a297a0b1c0570a66226c0418211151a19c444c8a930986221c54c848108f2058c3a48a9104571cb47ac41638a66226c5468895152a134c4f889d711322a4c26188871532100c1ff8163055a1db4394873320f629fa0b1c53311322a4c44d8a8d0986221c54c840307fe058c83d8a7f05721ccc81441638a66226c5468895152a134c4f889d711322a4c261888709b6120400e8479004e1ca414c874f0eda0afc53e8bc517960d640b18a1b01a606940568fb8842314cc10884db045642c423c802300ea4db40d68587274508ae29982110ea20d5c01184792a8e0fa2113cb5b16c62b843de86528423008c23c83e7044d020e02b85331132226c44a8887004611e404183e70422089e168897c84230ffc20181890cce2a4c54c8a8d06fe2a4439684c320b5020e02b853311322254443808307ca0f7c10f83ff08060624333853307fa11e4108861b044e08ac12d8b8116fa2dd45b684d313d226cc4d28acd2d4e087494d802d1cf5096e12d90252546416212dd0672ade40ba115c32904a5089e02b86ef1c860bac501421180ae100c1fe84010fae18f43218843291e280c19a880081070ffc20180571132221c0c48667112a0ff4200808306fe186c1ab87d70c7a190c421812728e60c9c1f44083804611e4041954707d20d5c10f41ff96de1a0c5b541fd8b5e16dc2c38a8a82270174583405f87fa0ffc22f88e080af07f402b805f07fa023402dc18b1e69015e0fe805700b6017c20183fd07fe1bbc299877d0ee6087c22f81650cce0b0415d8b2916662c1c552888d114222743898b3916462cbc67a8b270f76534c2fe89e913e228244d0822b0c3229ac0e881db02262b6a0fec53300ae185402f81fd07fa0ffc3be877308be0ffc78c8f1107fe100c3338b290c963c720fec3fd07fe05943be853283e3161c2a8411387760074013834f06160c241f495870fc203fc067405780ae14cc02d81f1022622b440282268227044c02f81fd0a6507c602b85330226017c0f881fd8bee242a0f8c53308fe11cc1fe83ff115a20142a5854502ca1aec591930716662c6c2c1902083b307f415541d79612067c52441d39452068c584405780ae0d3c089805b00be100c2008f0d03ae14cc0e98a9316fe01745968847100a17dc45181d90fbe4cec86c8ab1070a) (q (ReplayFast.packedGroup 6 0x84438a827b03a2044c5878227221e5ab45888ad7107a4ce44f489eb136624a448a89a528622aec053825902ae2bc408783af10320db2113c06900ae00a400e820912ea2a12089c05700d2100c1fe87d7286607d435b811315090846034853304221df402f42118a66049e0938057090200a40d6c10104c9049e0348aa300ae00a400e87d70fb621245878ad70416095ca0f81dd01cb09bc77c40dd835a015c201840101ba0bc409340dd81060554087853301ba01a402b847f2aa203944488883162a2c045c283a310320db44958a0b0fca16bc221813b8b0e2d4a072c13b01c9083e15e82c7156104ee0f38e3281cb01a429995d908fe020caa881ad01ba04ec0aa810f00ae120420180290802218c3db880f04ce03945898aff17020e8c1b6892b14161f942d785b70b0e2d42072c06908060ffc0728b1915e20ebc1b6892b141621840eac7290e5a06d683d8b10827701a402b8b0d16c622445b082c7121503760d6808300d2015c24080290fe614cc0da8e5910c622ac0aa815903aa037408780a715562c345b48715068e0ea4080885704f62be440781d104ce0db43a1892d16ba245c4f6943102c22b840ec8b5a81bb020c0d68533036a396403487f300ae218c455820f080610040ea821101ba2a84093c821024e1eda06ecab7075205640538155021e0d1c02b847f06ca2064aa8813b12564bec2e2951d0196287455390e91a5e03744f48aa91412161c2d787e48423020c0ac80a702aa043c0d68533036a396403487f300ae218c455820f08fe1c54080885704f6554440781d102762454495943104220e8c1b6421180ae2b54a8e96ad17c904ee1a38a0b13d634bc09d8b0507521f942d785b70b0e2bda09dc93d1416015c1d183d307ae0dd4108822728e216dc09d8ade844f2bbc0658b468423269c2c385af02fe15242f1420f80ae218c299806908fe2c640aa810f03aa2a8c38a810110ae5544578880f075e0db44958a0b28e207f62d78587028d07567718e191dca280c1378ef2836b015c041806903da030ca8e81ad080610040da81a716122b5c0cd87bf0682512c53489eb27e224545788159014e194c17f81d106fa09ec42187152bb22c4c3db84c31c6506d602b806903da54745868ae10332512c53789eb13ea4fc448a89b915f227341ba82bd058e52b45558b6103a21c5413d41ad810601a402b87b90fae1f3c3ed84e9035a14cc4248159014e06bc0d38b5b15c2089c0e881dd04f62aaa0d7cb0f15ae194c0e881dd04f62a8a0d6c069162a069c5b1408380d2020c0e081ed09d105863de86750ff1023e12c8aa6810711fc01380830252023c0b590b081cb069c16380e4811f14cc23f8083234e015c1fe90b109d2049c4858a03011e00b479a408380d2020c8ea8a45149a069c27440839852020a0a3cb0b0b6e2c6209dc2c1057a02bcb568aa90b6e2ada057c1fd153102a602b91a510ad020e02b8069037a4bccae98a451486020c05482c1056e0af41638a3b147e28f4529835d043a1c5417990db06721e7442b40a980d2291402b8f0d06ea041c085830d1481020e240802927b501a62408029141e18dc02b806911360eac1f740698c6e015c1fe806907d20fbc0d2831d1406242c274818b02c101a631b80af00d2015c0a38b3b149204ec5a381af07d622645a084c3015206b435880828153007401380cf21e602a475d41af87ca14ca09dc0af028e2fdc0348a490c6e015c0118887273e0fac8db936d02de075409d4147804611e40da8147035e06d402b80af03aa007401380cd03724bac0b596c1234a14040b882ef08f2008c03b80571d261e9c8e141d5803a009c8f241b58c6e42c20d7c3fd0802015c3ec850d00ae1f6431b80af0a660dac23f840307fa100442292ef0f6e062c71541a5864a0cc41f440bd82fe1d42057c0bd015e17e205ec0bd015e015c03483ef1136225459d8b6329461f6403680c315c2029c51587c10ca6074402c89d9151903962618fe0817b039405e897a81cb015c057802308f220849d381ae81c34fc413240bd815e015c03480bd034a03941ac951d178a0384443889501862d0426182b9036a2d1a061c0c301a506d65448add157e5a445a140e181ca015c05780bd00d211fca6a93cb076e0ef4aa8859f168e2d0426180e081cb02bc4ee80af13a2015c05780bd034a06d4201840114220fa45e58325063a280c13d86890f6e208407240bd913202f20dac023015e015c0b18887182e26241f741a5890200a41ab8bcf178a237a0b1ca3500b22a62072c0e502232b9c51740e580ae14cc44a80e5141a275407f8111150607f4a3841118986100c1ff82c50d2a1db4394872d0e6604440d2838282233f8402c82cd143d03964f680e501ff2f5c51840e5a896532c54040e190b6176423f847914da174c0cd85bd1fd9034e3ec806c815f06ac2998479004601d41f390b081072d0453684c30b7a3d4a036c3fd0802167c286406980ae00a4041822f00d202bc3ed90f3297e0d3c036951d01a6053c4f1889921da215438780d681a7008c057805708f2034c088897c81a7020c057805700da547403489e280db015c05790f309b6007423c8027019e01b407f80e50ea102be0578057113214ca057c01d09b6009c06980d501c22fdc034808300ae294c5e38b610b0a02bc7e640d380d2020c02b80d302c6) (ReplayFast.packedGroup 6 0x24544dc9071139a2aac57c825900ee0b9c5628bd52982063c0f68b5d148e19e2047c0ad00ae01b4156842f10c61f6c3eb85330106206c7498881034e036405e8b4316822b7459e84c317863c941d283a307122afc0478af481b3015c21788630fae14cc041881b1d262204011847900ea036443688710ea211fc23c85cf085e01a420183ff037e14dc07386bb215a199c30d8f5481b302b40d380d908f201b4217853300d257640d981bf020e1e141e192a7052242ac173822126ed036623c802300ea02b402b806d055a10bc43187db0fae14cc034808310363a4c440847f003a009c06a81bd025203f422791d11d92294c52a8a4f14860d9c5e140bd815a069c02b806d055a10bc43187db0fae1ee4299808310363a4c440801d0046009c1e480bd10fe1ca48a480d901aa037407e844f055e294c52a8a4f14820be426196a081bb015c40d83c910fe10bc034847903820a448558a4705cd03662c387510352154205ec0ad00ae01b4156842f10c61f6c3eb85330106206c74988810b96036406e80bd02a9037600e8027035205bc8ad40d98b5e007401380d501b203f40b7891c81b3294c52a8a4f14960d1c3438bc3062e43e2056c05700da0ab421788630fb61f5c3dc853300d2020c40d8e9311022c345898b1516122c3c56b84c30d0e0d04095941913d227cc39490d3135602b42d785e3031e15943a840ad88020ffc43f9391065e29a429394d71615020e03480572bb2280a036c06900ae14cc03695d901060dac50140838a6601a406c80dd0106015c1b58127026a03fc40d888110c61c6c7498b150f721f6c5848ad7035e029c0568785144903fe01484810a6601a403680d9161a04d41338b1309860ff423c88ab1e26054410e8bed06be1d240f9818b2d750366034853300da576402b80d91e4a3c341fe80871c4a3c8474c8a030059036602b80d900d214cc03695d907fa04040898a0302c604d407f8afe826b015c041802308f204d20b1c06902ba0b1c18a411387fa058a080c0690a6601b4aec80dd031e015c1fe83a306ea044c0808a0302c7239460a411380ae1f5c3e787db15c62bac57482c7178504061ba805701b201b4299806910ae206c455810102a20f541638ae8820301b402b808301b20dd4080811195d25474b568110820303641b283fd01ff068485840d980d214cc03695d900ae12041fe8029041e305450180d90fb606b206cc06d041e01a429995d900ae0ff460a8f0d140603740c78083005200742e280ff0f9e2cdc080820b01b22a8207fc20f00d214ccaec805707fa305478685c5140600a400e88ab10c61f5c10580a901b22ac455680d3074e2f0a06cc38904ae2ba437a8ae281a72a849f88a6081532bac1c48ab280db14cc06e808300ae1204201802907fe0bcc44888830226034c036910f0152036407f82648187030ca2587f702c31efc56e40ff80d2015c23f8401004611e49f881bf0ba63c34061881302c60e245758aef15ba299407f8ade81b301a402b847f0802008c23c897b27e206fc2e980c310260af40b140a9831e01a402b87db2a3a0d44954823b037e0c340fc93f1014e03840b080d90f4e02a20b0cf0d03b22c0457d8afd068e195c0b041d986ee162c5598aa7068a195ca6640e187520e8c58240d9831e0af415b8ab3154e287454d90e9043a58c406c833880db034c02b80dd010601a4240802900da547407081be82c72acc55b8aa714c22aa407fc3470bad01b604180dd0226034c03680ff0a66015c4418891004611e40ab851902c604d641093a70269058e041815701ba11fc013878503e204ba07fc0dd003a009c35a406d80520074101853300ae220c448818f00d21f6403680c3014e05240df92f301fe058c5da83f116de2acc5c287cb071234b20b1c40307fa1c3c32240ff953e2b5415e85c51e19034e299805711220bcc06e808300d2120420183fd00521c5413d80d30fae1c6ca1981d903ea04043d386b704ce03fc0df8363249203bc8e190b081ff008c23c81a90269034e02b80830e2a09ec08985331106224406e818f090200a400e80d30d12082408088572a3a099c4078743047603fc1a3819d053208ac113816285330d1c5b98a8f167a089c654423b819601b2115d4d302c22a42113c3a913d227d450489b90fca02be1eb82c1015d067654680591455034e02b871504f6074408985331106224420183ff221e5ab40698b6316d22d6c5708b5d068e19d40b089fd13d20dd44d98af9134a096456240d380ae5ab420183ff221e020c38a827b03a209a408985331106224406e818f00d211fc23c80d310424e9c08082591d2606fc2e987b90d9606745678b77170a29d415b87390b7a40b20cec02308f2100423f85d310260d1c3fb89e913ea28244dc8211033a2f54569419d868e0ea42db819d10ca2cfc39c8abe84232f54560419d8b6e175c4328a710e72298a069c18f033a0d1c0698ae315f62dcc1ba93ab21be52b20cecaeb170a2c0419d837527564904a9240d3831e0d1c3de80d316f62b9457e837527563cb40ce893e81a71ef41a3818f105e0ff433a85fd02c227a44f889eb13ea28244d089151372186460f821115aa50c405380d30f0a2bd45fa8a2284230fd41d183d707a60dd450b8aef103251c443085bb0b664e32089c53300ae220c448808300d2100c1ff8b151632)))) (q (q (ReplayFast.packedGroup 6 0xd1c08987c1267250644f584c1122a2c9c8388aa48243009c1a3825905963c34088811395c62b6c3de869082230d1c3e08375283213045794101858e009a071c02700ae008c44b806901c603fe0a896ad041d038e0118057110a009c3f787db0806100417787b7104203841a380d913d227d450489b907ae1fbc3ed840308020bbc3db882101c2203c1ff819f03460664071951d146a1abc4309693143d038e4078a5d143228e4357835301c6425c51f40fd8b3614fc50c40e780d2015c0eb951d03a5036601380c3868e1fea056c06d004e0d1c0118057110a02b2057c06d004e0d1c0118057110a225c0c480ad96f60b1c1d480ad15ca1fec4fa89b907ae067c0d18a512a3a28b2056c347267231e44fa838b06ea26e45288afd07ae4fc40cc8a7080db008c02b8885112e19c434981890d09009e01180571126225c0348b13162a009c338867b0d2a22f2013c06900ae008c44b8b13110a2c640368893162a02bc201840101861edc4108af1015a28344f6884508fe009c99c8ad709a62c242cd8a45025a17dc8ea40c380d2008c02b88851632224c58a889716261f643eb87db16122c3c56b812b13d227c44d98a09134202b457880c31622530455d82591546077484040c380d2008c02b8893162a225c58987db15ae1f5c587812b13d624543ec8b0900da221458c80af14060ff40c480c30d122a14ae381db17ea151c51240c380ae008c44b8885031201a45898b1911262c543ed8ad70fae2c3c09589e9141202b457883410d0e1f6458487b900da02bc501848107fa11e434c86b30e521d3c58382590982101c5518559283102be17782f115ae2bc41a087c1015a28344f68c910ff219c433d88bc815b20641d7840307fe1abc43081d5157501b6034802300ae221458c88971626120423c87ef281a2c4439685f71cbe022c745402380d2015c0368533004622440568b148047015c0118533108a212c034806d161a100c1fe84011626576426182a30f6d02b6034806d0a66036456b87c10682015c011884510962c342bf847f0806100423c83ff05e6220c3db8b190fe21fbc8a78b0b028e2c4474080e70fee109c4f489f3160e28244d58543015a17845fb8af103364fc4534406d8046015c20184010a66212c42280d9085e218c3db806d0b3e02bc713847f08f2453c3f587f10afe030c07f838b01fa38fa07fca551482297452583470f8216dc10040fd95de16dc56f40c395c20e2c52640af833e069c526406d80462fdc29980fd01b2015c23f84790fe20cdc19887eb0fda453c0368ae116762da45a58b630676512c2eb89e914de24a49f881a915f2061c1ba828680db01a429995d90fda1fc407e80d9004615fc02b81a700da0d1c06189f313ea26ac4dc85e10bca12fc07f8b5904222c741d48c1d015d03fe0d38bd50b6e16e45698b3914f630749f88a9901c20b041eb406d88fe11e48a787ed0fd60cc43f88027170a2d4c03685b727e24d3c9f68e5a81fb03f4073c0e7280d03f602b8023108a212c2018401085e1eda073c06903da008c02b88450806167c0e08e591c32440206cc05700462114425840308020bbc3db8325061a0364280940681b311fc239951d21f502f640d87cf254102b640c83af10b652ac3f281fd14d1023e1ba95248107039c574406d95d62c0419d8b8506ea4eac49d8a0928e252ac2d78443027629d202fc38b0625008e036805708060ffc0118083045e023c3eb87cf0a661dec3c1888300bd023e041802300da14cc179805710c608bc20183fd07fe1dec3c08783112218f402fc66700be04840ff405f87fe100c3bd87830cce0ff402f821308be0594594405f8f061e04156806907fa0ffc65a818f00be117c0b28293167207444824083804601b404185330f06087a041c4810052008c9f3806c804701b4156806900ae11fc21785330106023c8bb880f1042008c06c8b0d16c22da457c8a6f01c202f40cc8ae1015a0de407e8a4c81b3009c23f8057085e14cc0348083011e45dc4108023025e11e42e980d909862c4c57f8a73170216f4794818306ea294c57480fdaaa254740df40d9804e11fc02b842f0a6601a4041808f22ee2084011812f01b24754aa88a391dd6066452240d980d206f40df81070f09008e02b806d055a10bc29980690106100c04791771042203c45587cf07fe008c06c8b1316322bc426183af01fa19c40c9968b2d2e2aec39481b481fb2c64589840307fa062431e8b112d362c3a06cc06d011e0ab41fe842f0a6601a40418057080645dc4078821004622ac3e780e101b22bfc58284c3100a062431e8afd2d362bea06cc08f07fa10bc2998069010622ac1ff80d91e5a201422440d980ae0de41ba837701b2294c0888ab081cf2bbc06ec40307fe1abc4308ab90e521cb483d8ae481b301b4217853300d2023c02b808322ee203c41080230986015c03488ab0f9e100c1fe8805031218f433b8f548047015c156842f0a6601a445595d901062c345b08b6915f2038401180bd15c202b41bc8377149a2aaca8e96ad033902b679280ad062502f61ba89cd1e4a02b6796893b0eb252ca011c069161a10bc02b802308f2063c0f6819f06c2038c52692072a3a113c1ba8ae0811f01b4156842f0a6601a402b802308f2220443187d70fb602b40478b6316c22b845ad8347025627a44f589f51366) (ReplayFast.packedGroup 6 0xb9c413817f26f6088a073c4e90ea24ee441b40e189d21d4441b914900420a6c25d8079229a03647748ee701c23b84a7f894512a2541432480e3853612ec37494ef2156099ca11875306361dec0bf90dc81c34ee427440d9803a3ba422581e701c213a43a88ef31de2386441b912f0976453414d87750dba1924870807926a654141e48953128e038c770883f0eea12ec14d935310b644bc32486dd01b23bb495b899d1dce3bbc2e492dc81c709e43da40e183ce13a43a88ef31c3220dc13a880c81bb007427740db8fde577a06cc4891dd9034e1de8887273d030e41a848b0e0611844e140b990864aea047c557011e155205ac747220902be0a494dc815b088435590e0815300744a1408f8fba46d2042c4912469020e1b8930e80db14441fd40018172000405a4069803a0f1cb14405f803a4724b3c887a80bb09c449740578fe20b72014c8692211009e1919196804718b45d5401d8a66015c01188971126007402f87db010a01a4177802700ba0d1c23c8481110a19243a48403080201b41d4808307ae067c0d180fd01ce1efc3fc89e9141200a43968861101e393c3db402987ae00a404740858c92100c1fe86710d4e186c0fc8642810724fc4f6802701860172034c05f004e015c011889700d203fa036c05f004e01741a3802300ae221444b8b81058e01b404189f513720f5c0cf81a314ba547451a408380ba00740118057110a225c5c0867b01b101b602b805f0fb60bbc0138023110a100c20083a7074a038453d8ad310424fc412c87b714ba2adc1c78e2680bf017400e80270046015c442889700da2e04577867b058e4ce44fa89b9139a2c1404183a714f64fc452e819f00bd020e99c89f513722734582834718f20f5c1c5819914ba4fc453d406d80ae008c44b802700da083c0b18819075201741638ae906ea0da45ef892c80db009c1d4805d068e007402b8023112e01b40418085141a284c4f689b926720f5c33d808f811e2bfa042c027075201741a3802300ae225c0428aff011e52dc1eb408f833e066452993f114e5021602e802707520d1c02b8023112e11e42408885003a19243a4872d0cf6218499c8c790f2a27a44fa838b085e26cc4dc865507ae084c10b81a30332021450c8a3b147228fc7278194810b009c1c4805d003a19ec011805701a602140888547144502169f8825914c5020e013805d068e00740118057110a225c5748ad50cf60214041878f0ff227d44dc83d7033e066452093f114c902161a38a0d142627b44dc87f907ae1efc0d18add0a7e2882036c0270752017400e86490046015c449889710320214574806d01b902161a3840307fa0dd44e68c79127e19c430d89170fae190c0e894ac80db0d1c5068a1313da26e44e683d715d2068c33d8a210ff214fc0b0405d803a009c0118057110a224c44b8b7d170a0b1c39683a900ba2bac0368b01103252d44e6406d804e008c02b889300ba2bac19d8885170a0ea400e889716fa1cb41638479090219243a4840308020bc4410806d04b22b3c10b8e4f0f6e1f5c30d8b6f177e53044dd89b9121e0f5c042828880db20841788aeb06760ea4201840101522acc1e8893f122e41c45b787d71cea1eda02ec02300ae22144498b85003a225c5be872d004e0b1c23c84810c921d24034840308020ffc17787db00ba2c0441087b70fe20c947388e8316a652f42138273165e41a4423405d875220644308a13137202b41a18345152a28c4b56951d156629541bb8bda803b009c0118057110a224c44b840307fe00745be8b8516ee0b1c1d481890ce2023c407882104b62c04260806d165e2bac3598a9506860174056c3d107ae0de40d18a552a3a28c2047c02300ae224c00e8b770fde100c200808f15d60bbc3ed87b6811f008c02b8893003a2ddc3f78027112e2df41638885170a100c20082f700da2c041788a030f6e1f5c5b7808f04b202a406d8ab2811f0074011805711261f5c5b78027112e2df41638b77110a2e14034848108f21d3c56786990e661a241738a9503b64012036c3a908060ffc4e6881900bb24ec50494bb10c25a4c567401d804e008c02b8885112e100c1ff801d16ea2e040c483a90ce20174574933913d227ac4fa8929141224544dc806d011e0bc41948aff0cde2064a64408f80ae008c44b8ae9110a1fbc5c080270902100c20084790f6e1f5c5b690711562023c57f816304b21d3c34c812080db009c0118057110a225c5c083a900d2203c410886115fe1ca44e6869902a1017602b8023112e22140c48671004e2e041d487ef068e01a4201840107fe0bbc3ed87b7101e208457f87fb13d227d450489b910c200a4394907b02b900a61e883d706f2068c529951d145d0076013802300ae221444b806d015e02b40718101022600745778a81075200a457194d3178627a40cf819914122904532808327e2206456a402995021aa402e8ada803b1fbc0898101004e015c2018401267227d44dc89cd003a1f5c354842f0f6e2084579805d1505007608980e30202008c02b889700d200a400e8209024e0ba45da8ef8824f0404013933913ea26e43e083470046015c442840307fe048483d82590e520384a0c808b07ad048600e87ef0046015c44b806907fa0b9c60a8a032321044e0718101004e008c02b8885112e120423c86990d661aac394874f0242)) (q (ReplayFast.packedGroup 6 0x124416242e98ade0ba2155d21d055503fe24180fe8713125cad043298f061a2a074c32901d10cd625a8334870f1decae042bf8c4a0afa1c1c03f2c390e0601c942886ff116c21e437d88a61f221bdc75917b10de63d38d2a836f0fdc0db4377810e4b6a1bac4590a110da61f38b9c86cf018c218433388a64c5a074c33301d10d86a4c96a4831b058c0c6431386263d0a1a0c5ed251d0c6628f80f2810f0d0404343158fda20943db84d509a2154a078c4d701e1060e13b872481530c647a1408783060c5405492c7010d03c6078852686bf05ac094435d8bb63db21acd2fd267a0ce218ac34106290d0e1a18f2486a703ac015434b83725a0c0e04349809e0ceca2d4345839209dc105430d861a3c921a1cf51028a3aea186c30d1ea10d069dc81828617184c185433d88a64ad219dc52b087d0cd6027945b0a6210fa198c17910ea17420c4c1450311039e24480e683070cc40c180a91e850cc619a90b103060cc4719877109661b7432e90fd281a0c5a19ad4f706630c54259877504ea0a448558665293d0c56aae90b083070c54aae818321610c5e83f8051062d0c9e0408e9a863f4ca44c141838ea202040c18eaa862f4bf4837880b1cdd060e1f38182862b02a418a83170633023478843178eea022c10f80d8862b02a4189c0811d390c3e43e807486171234915899302010b8613e836503d1060e3ba829104ea0b92043cf431d3a021c78840a98306557c21282e1015244bcabb964485c3060c3a842a5811a3c62151c08d1e1d077e25d914d05524a6c0f8929d259906262728037181d060e0c184bb0dba0a94b26915d00f200840b581890e2e077a0f2ce37011a388a0c1d0b10152109415140db827a2782054c0a903ca1d4414d8771085e036c07e40a983ca10bc05486dd0ee2060c148827505ca0f9c7554289811603620f2d55f03ca42c4124c16b234507ee0468eb283cb1dc485881df854a26bc8ae91d122d5075627282fb0a7a02da054c0a900ce4ee485840a9810202a2056c8ff132d02a6033875121ae02a49258f34815302a47a88f2521ae58f40ea80ad01360524083877104ea47b4a9f801b25d507567808039009212a475d814509ca0bec22392b5049225344a2894b00b223f44a888db085602dc324800f03ca077c30482692c3653ba056c425015902a6033875121ae38dc14484250151060e25d940d259102b63ba829104ea0754a7991d1235a07ec056961a8153125c3ba86dd2a7a4a4c148830b04ea18a430e80a9172653cc0c18291015b5b0405682e0861b04f476a430b8ee211eca078771092e1b740a8874d09f24c7a180c5f3092e4bc40a7810706021404177940708be482c20a9236860317ccaf192f1020e1404426968485ff1384273899885fb088412542f9926e0e72178d67b204a08d4800401d829e041c01f84930a1637642f994072416007469042d1a5860b4423a930309a248bc94c42eb8dc24402174c845260d0b8e8fd853b255d0b768a691350ef60f9c2fb95d92bd6090c89542dba50e21cc2ba42d58dd20b5216bc4890bb6163216ac4bb27b10b462bd92c2858f441417342c58aba56fa161c48709123cda160d3f512a50afe36f9592857b11748fd42bb82723bea140c28110be1d0215cd32908350ace30480c4855f1d743b48f1c855712ec8a49135004201340b5817506350a9e2fb936883070a44a79818320d90a8e3ba829104ea47b4a7982e52aee0f6c1f390ab0e9612dc413887a853f21a442195828533040c0b989e48527122c2448f6085131dfc21785f3092e052c960953c850f15bc09a425b885e38fc9648f6a84af10bc7bc8e532591087e13a821e847724640ab422b9d261532113c5ef0f020f74acf422387ce17dcae5421b8ef2086a10fd52f2c8a0a3c010807700e6546c0b592f2843b1e8ca23421b8536036c964421787f224044a8872a8427042c08184c884230dec1e2420f8a1e58fa0dac953133610b42e08649036908260d891dc84074a1ca98420191fa000a0ffd58d0fed07f688d819c83f3149c924419ba236066a0f9c6bf26c907c62fb84bb229a0aa49bb945e83db177c06c41e7863e0c220f1c78326c9077637482912285076e266954122c907664268cc91731075e8de939917e5075614894f323a21d2a0e9d477242d06d642d874a83671e8c27f9446835f11a49e741ad8efa4de427c8f7e834f21346649378834715ac25c81348053179c42693610efa201466488a309e200a49bc408584e220d40a1808483431d9c29a419f869e0c220cec271098d066e02e84c71e19066614d80da830712dc0a3818283270bec0004189854a09820c1c4b7281a426409a416580ca4d5a00ec01d1741058e00e925e82c3007434640f1803a03c20aec01d0435055600e879682a300748b94147803a4bfa09dc01d225904d600e848480570074015405f8b92017a096c48b0ec6422a095c77b2155049e2ad8838824308bc0014113a7fe502442291010b49030618894a5018213fc2ab4111802611ac4e581e2820313942c740ffa4ea0992073c55b0bb61642071c96f2739038601c8b9681b3039c77080e109d21d4441b914900420a6c25d8079229a386406c8ee903ce47b4b2680e304d2124c32483b32a0a254c88d80fd1de21d8c5ca40fd853612ec03c91490042508c374826700961de483791ad2bf6) (q (ReplayFast.packedGroup 6 0x576409b86c7020619641f6421582160852095c4b705b6115c21b40c387ea1d441d3842f02563a8c2ed80c31d4a063c176845d1d3a112c27683e70bee20146d38dc3068e1fec4fa89b917aa0a446a5412b81863a9442e84ec8187021c753876308aa0c5c1858ea30bb64e744b8896912da22dc4a888c502563a7402393cf0a1e4ee486a82350c1e1a943f980c30062018474780f50a0a1544198c5f709d9030e9dc90d5010e3a9c3b1845519c620d40a28271018504ae0438ea70ec61154751939d12e222dc25984572772435411a860f0d3e192414886e9025659f421d431783ba13b216dc457107612cc2f6852124aa0cc4331937705b65382176c4b308ae10dc3bc865d05da43f418b42a38bb641d40ad9267134623b4287896f054650b21fdc4b5009e1494290830e87eb10bc1fd8403064e022c77383f501163b9c77e84890bb64874799844b080e3cec204896b223610542008f3c882b067479044098912176c25084c50eaa1d6410f8f3c880f46f49ad953888073cfc193857f010e1264b2641e984ea07a2200c77f043d0ffe417832887fb551411143fb864e022c9008ee687eb4e2c79c43ef88aa1d8c06143eb906a0f4e246861726820f4c4a6846d26150f4e24693dd268109be1378f56824f176c09341b3893e06ca1dec30302c10e0618894a506120d3c3cf8b9a86a733045d8866713f21eb4841917c8697185c1c043158f1a021c3c540e1888a0382061c48b01861184236948909890c2e251849f1d450bf61a594f485e31834369840885d34aec38e4201887252041a941df88f64b0a05bc03705f607ac05b860911b6252c20741b389463eca0cdcf5f1db6550c76040b580b64cd2006c00d016a3c6a075c20111dd02ee17d8a00816b003478f83150316557c78980b51e1a3c3c8588493033602a4075827101763be20cdd4e71d9a158c032849309163c340cd82711df259345fe83c329d60a920cdd4e71d9a0194249848b2c9a0f0cad294eb1382119c78c40eb8bea115c8f781b2816b557c2178f13093e02d478a8f0f0ab6176c85881df01521164a49907701d6266c1e1819b1df1077e78a85db1c46112c2fb845d065637040ef81a0816b3c4c786842f1c463c547878f19106a176c3b190b108aa4e744b5898f058a039c7668131028a05ac0fd9245015e00f423d836f01690b4622693ce822717c4089414182820c2a151c4412739091e60689932569016e45683bd1145003602d800d03160a8a02dc00d00b508a627e84930be20ba402b8606837722ac95583c9037507c622b85f71b81074e99681d2836709ec3fe400d811a0032082d39d2332039a05dc457007e107c20e863b017500360068f5681d71e4c23b862108e218cc22c85d5009e516c2a083d30a0613cc3308bf9048e0412006c00d045203aa05dd2bd272a02ea075c1b32abe003418a80eb05a23c947198f551eb63d0c00e8ebb1c6e38cc1378493007e13f4a7382e922663b5469086090272024c2b69307105e11944e0908f12a201fc98491bd1d3e056c0f88f5885a303ac32881b284bb423c8c1930881d70034aaf81b304ba3d547ad90b104723d44792803f08ae17dca16945b0c9203ac28281070baa155c30487f313ce26f434e40eb809e0724015945701d50976006955f03663d547a18f5b21623c947a8825d1eb238dc71982f105a2455c4d791d1235d0bc6792825d1eb238dc71981de84bb46f488891c6836700340d982298eca3d520d9c00d05e2093c12e827b195905460b596b8828f12447a840bb896a013ca16945b0a8214a42978601028e023a006c0bb001904162fb84370f6e0fac1ac40bbaabe42c41b584d903ca4afc2fb83d3249a41dc4028229054255f205ac105017502b625d8150801b557c006832b09b1003622e955f001a00fc31988f3083e13cc23890b106d613640f288050bee07e45fc86c7047e44ac94d807901be552405a956a801b1174aaf831521620dac26c81e5100a17dc006849309fa51ac0d9841d23ba187c00b810b23c2044cb399307035206c403991052ad5003626c88051d76117400684db09e607e47a8855b015a1b1c17e86ce83f30c8c08581f8801b17dc40281e506d642c412e91dd0a9a042c4ff96730f6625847a8802f0ab612447808f431eb208c41fc800d0c121b1c34b86ce801b4244b31800d138902b630480ac87db4a1c8ee40ad892209747808ebb04623c941a1883505f6164c056800287970dbc1e543eba27209b643588aa81e30094078425d84da3c02092c1250055096612e8259180604d21ebc411215e516a18ac3151e2d0f5622d926887a7116c081852524910c560468f52828f051c29488a310460c5409a43d181da05421e3c8571d2618ec21143c5938a248c85442038dbe1b8410143c3811a3c7205dc0bb25350ee695f828887673b1409c8ede875f0f6c074929a8757573401283788753022c77a42ff845210fa01cc03905f6024c17f80b6874f0204754434b829e17cc978810706060d2a161d63d05863cd21d2c6e304ee1c8a1cdc4ed1eb50e5e0408e0e863311c4b2c40a181424ddc18c420584ee4c54102803b21c90e5695e931280bf11ec02f4101891a0402140c4ab05010a7e3c0829e834f17c40d3438d894e0e6a07ed22701f90df6243837c86f31ebc1bc41b780ca06da078c01901e10e2e028927c858b) (ReplayFast.packedGroup 6 0x6ce0408ea91d3a1d442f487590da6112c707848b036643549098ea5237a192c4a991cb223609f49c784f706c106ce74e87510bd2383c249926b1d4a13f422e81b3083a0a341458299238906ce27e8493263a51ac22e862f083a006400d857323722084303403580d2004c04095ad1d41004e034842f002643d424981b3006a122c0408e0f1d523a8c74e844b008e1d4427e94e71d2201942b1920917e23a944a9845d28d613b49e7841d0c3e18bc114850f003253e201ad0f50102383c753950709d9004e0d98069085e0a8c87a875101020e9c75186d308ae47bc74a920f1d1e1044304848b29ce3a4474c82712b9e27044e2953311f2004c01a42a38ea2020487a8ea702b313f49938457082217cc19f815884933a943ae8ea883973d8c3ae8f5e82b3188c31a84fd092a015c9af9328814b03fc2d14083821643ba034c0830546056403480a92abe09242d08087089612742448f170256176c26283ef12d501a60418f0f02b20a8c0418489085e557c0f280a907860fe422582b91d9a01942ae81cb1e361b4c3ac837b29d62fc41af85d91e32254c78b8f1f08ba54dca95818126da05dc0e38805065643bc28780a5002e042c03485d083970794aaf842f0b323b342ae80650896127424485db080e3c64a9881cb09b60d54093858f042e263215cc3c301520794aaf842f02d659d40fd82b91e361b4c3ac835f1e2e12e42bb952b218e071c2f68341077e4ddca2f932e86bf112c1fc84890bb6159c2038f1908ba2c7a15cc35f05723c5a1afc4952cea05ac225849d0912176c2ad84071e32117415e95310c56107c77c84db0a06006400b807508f60d7c09881270b1e3c34188898d05f62b6410b42b9897215dcb2f42a38546020c78742a381060564aae955f057253c41fa812b07fa515c0fd8f171a6a0a8c76643fd86563c7a1fac45928b6196c95e842f092a46a4315928717563c7a1f7cf0d131e3c5c7668f1b0bb60b1215cd55f009e0ae49b686ef07731e1c00642b9a8ae3c6c027936d096a013c95e857f085e115ca2d942d0a3a0ae496e857d278a01da15cc4950dc24a2415c4159810642c2095c7550019014e095805281871b8c3c8408387ea030c0ac921d01050d6624495391ee507c624a9531215e106a0cec7ad24ad05663a88083085e06740f8405382b2014a16bc1cf04c106760408e99106a0b5c9098e95033a271c85281591d46176c07382c502620514748913b1d1d0b5e41a87590da61ca42448ea508aa115c0298ea3273a25ac4c7911b05ae067437e84db1d2a18242ea42db813e00aa0f8c0830e5210bc16d80811d4e3a943ae845500a63a8c2ed81f11d550cc6965924483fb09d4371803f0c72433c0fe872083e31e040f842db8102492c75341fd85a648a20cbc7ef24a9014e22b84b128a214842f69255086e005c02992a50cd2107c3d684752b9217340bc88792baa4ddc89e415988b212c4a2885210bda10dc02982db02f25abc1ac414381023a9a041c083085e065c0a1856501b205649c5920103fa0be67b3926b1e0907f622587590912176c9ce840712d63cac0fe8f0682b3159406c8f491e4611540ac938b1e8d05662b280d90eb2176c9ce896b131e446c162819d1da627dc77f408382b2112c0cb813307f210bc0a187590da611749c582570ace3ca471f828f2426020c7828ed92bca067212bc6ef0afe2cac3c188552c822cc20acc197085e050c217856501b238bc9c58f470bb60a3c90980831dfe3b4c791819d132a0b120a1c159028607b42258133094212242bf938b051e591410f952f00421d543c0836500e60d740ad816b098a101c63a916f1db507b6225813309123dbc20385db27163da20accf4b0512087c3c08f4e8287050c92581332716112c2bf8f2d1c8e3da42ed828f01063b7409e82f91eed020e0b5807300f2007c00b847108f6020c09741438afe095c06c81ed02863d2c79181cb2a620af475c81590a063bfc07c82fb06222e2c29f8bfa84af1174394938b1e9612543bf862b083e005c1fe8f4e845701cc03c801f2c9d065e12b828904560c4c023844b07f202043ac86d3094212247078ea5080e192c8de838d24d617642ed819712a6216c86a8ea304fa0594748816f0ba2146c1b0422b86260cc422e844b01021d6437784a10afe3a640ce89c1139213b44a8897107ce17dc1948783100a4f3c9ce956b0a1e3a8c434822a8663484c86a42578512095c244857f0626112c0408ea7092a383c75284070bb2176c2768ea307ce1e0460590d523b608d407a81d7037e0a9c304816f2532055a12bc28908ba0c4c22580811d4e072ca98877f057a435474785031d320c4417d8d5b09860cc46ab40c387ea030c12b83a907ea0ee4061414382863c8a1dcc29b0772095e2178403085648742168f4d2402112c2ed857f1e1604a476f8f2f106a09c409e83ef1ee2095c17cc45d0bee0cac0ab8c2082533c2c0b58f2f106a09c4147807900e611ec00f92c3025e04a4762836502620bec17c80e68863115ca16442da7163daa215cf75084f087c3c08f7888330a3cb228415804201ca204c017261d100e21783ed84360aaa061c08101850b6e25885ed28a21484ae4801722524d0a09bc5f70ef60f9caec845d100a55ac4378867026e187c047810326ee41bc32f966e826f1dec1f3956b10ce21bc402845d0bee))))) (q (q (q (ReplayFast.packedGroup 6 0x4e74a9c87f31d463aac2ec822709621484a87878107ce2edc74888ad02164b342ae882f0aa204c48b1410da1ea0204323839708a2121c09384c31d560ca40868ce3105e3a3c0a284e50b2a4ad2093d0d50102191c22884ed0efe10d41cb848707ce0ca42fb8ce310920434747831103b613940a282fb1d22049c6b08d5b1d46150ca3c410d8652210c2fb83e70efe20144558107037e0f249c8817320de09d412640ed8dc609d49538262818f004c06380ed021a022c90080d8821b00cc22890f5086a020432383a7062649fc752824502523a440968e8f007605249ba809b020e3a8c06782a70bb6156c26d9641021904b695a8eab129a1e0c9b283291392277a094c03324fe3a943698451090e0fdcac58165036e25144a98e8f08164f3c08395b91d5503b690e801308a20fdc217843501020e5c32383a721ea1b4c3ac80ed1d46176c2b3837d1d4a116c12b40ed8eb21b4ca878e9100ca15740db82f11d1e579c75240c78026114421780ed018e022c06c812d1ec63c2c21690a30bb604a44a58edf214a0b14797412d88a20fdc3698759025a3c0c9c58f050ace4e74032896b1d96251c0b5828f256a01e40ef8eb0825b1d643698451090e59b430b90a304e2253449189c912da1bf441784a1098a0a3ca958f27273a0d747a38329025903b690e8013018f43541d38069acda09c46714013802601a478740a5839209dc8d2813b01fe0dbc9684069802603b403480a50976124caaf83d11e3d029603480ed00260294063955f03ca0f0c0548137267e3c6a09bc44b07f21284217848b0eb21b4c0a18f1709fa17cca73938f067e3b32063c0a500d203b4009842f018e04dc78d40c78c9e4af431c92af26ce09dc1bb40a580d203b4009842f03420564aaf83c301523be478d8229049e0a9406380a5237a192c8ed81fb12a603d406e88e91e2e17cca738ecd1e1a158c04982fb02720d4c08b8309069e4fda114d4e900d105660d0842f2abe056478d41a1892610bc245955f03ca0f0c77c81a109421b4c09b8f11089649ac78c81431e2e13f4a3594e70be6182430f862f1d9a478499085a3138251920a1c413226254ac42d850f04fa47dc8e093ce826f0f0caaf86ef28a60ee4aaf94531e2e12d442c8ecd20ea056c95f827d03ca10bc22c914506ea516c0fd86490126249c4e788e9261204c48b04069802601a478a40ed802642c202fc031005e3eea01ac4fd09264c3cb2e86068027004c034842f006a017c1f6917a80bf004c0348327006b10bc0768035290a0a240439149002e453410d849309fa17cc89990e100be120c37386e50b464c6c3eb82dd10a1017e154913509260a6c25d93bb23fe1d4c3bd805e806b10bc1f6803481db10bc3a88087028643d424984fd29ce0204052813727723a943b18e8f0be6021c86a860f052213b43bd83e701da48ec1728e990b464304abf82fb1096067431f8d64826f04dc27640a5803a53d2009c069085e004c0528228852714a4a1640a59e6e45ec79f8e2b014a3cec1498f3d0be62fbc7688065243a3ccc18083f9008e46f475b8953005e48c2149cf3b0eba38ac24586d305263ce42f98bef1da201942b194eb243a3cca149d45308263ccc42d838c814b02949c08f40814b3cf47158f210be62fbc768938b1e723cfc369848b05263ccc99089c1014a3d0477e878307ce0ca4ab58245058d0a4e7a083e70f06013ca29950d2a8a201c955422980260c9a0ebc5f1115906ce2f39448832f065c1bf411b8f0655aa052c2712ba20ffc7a0401380d2004c0d9842f0452029408d8288825b3d9c782823503ad046e24985f309fa539c20c952f25e6498c2d140a5851210bc1148293025a3dd47278f4d1ee2122c3b180a52be64e2c2f984fd29ce3dac9c782b91dbd02967a6804707f23dc47ba876309263c2c01882350c1e0a3c0f7952b1dbe3dac2b185f309fa53d41518ec501260294368809300ca457c1d9827105f622d400181c311ea099c847811a814b3b7c2b18065093a0fe4245932112ba270445986fd0e02070c4178269014904b6149842f0452480409642b9a6422702096c493271617cc27e94e7025a3dbc7a58f09046a0ae40eb412da9ce13f42f98493025a0be41aa83410573182415c842286ab011c22587590da6122c9358407071a3b2c2d9806524110d06369848b1db64c844e084bd2b9d04b6a738eff1e8e3d247698031046a04b41388f22825b183c3ac86d3091604b4088833f846e270215cc28f002e006caa2921b08f60ad623e8ba70b450a8e14784931aaa107486180170036486c039847d1752482a149c42f045210bc249828f0be613f4a35845d0c3e18bc02b841d23c2005c00d91610b46486c03993f12bf908a61148f451ec6072c7af829305464a2c78142a39e8a3d7c71d823503ae182424a952f2c8a09d4371801b039e1c942118821250d0a4e8de895913a604cc023844b05263d8420386d324d658dc1c68f0304fa54ac7ae85b3241201944fb8ed6845308a47a28f63026638ec15184711eca1e0c1f383292ad6088c40d84092a890a8e7b181331eca1e0c1f383292ad6088c88293bc84533d147b1938b026506ce90e8012818b115c1eb403581163bb2009c069085e004c01a90f5010206cc74e8ea91d4e4cfc3a88e95092609d492586e31d4a08d40eb860909fa4c74a7382b50189) (ReplayFast.packedGroup 6 0x3b340fd8f0d01261b8c1d292b91df213e487880b6813b0204034801500263a5c06e818a812f44e48d84069802a557c00a8f1f002a027478a80691e2e005404383c30bee156c2ed84a12162004c22884871e1a06240fd8107012e3c4420382a50efa036409893730321036640285f70ab6176c0198451181e136c9d1850f279e254c4ab898f133e59940734097802a004c228855b0bb63c340c481fb078612847108e1d216200cc24383f7084a41d40ad816b03223b34607806509b6138c26e83d5054a0abca9c810526c625ac4b488310db223a44b189992612170c4c080970a2d01a600a81e52162004c228842f097205dc2f7818128be071c89c810726ee01a42bb93b2818f00ec86783450606055204ec0150316004a034cf151d9a5ac475940298f022134b3085f10e46553c66485a30c060baa00ac015013a004c014808b243a0364202821f051e4a2c13a86e303de0984a9784190042073c03b847b0be64bcc24b87250b4613fc14a4039892e01a2014c015013a004c21780290116487406c8039018e121c7a58f6f022a0aac7ba41158fc6480478440c784360a3c7bb87830446031c0ba810d88fa01e2063c28f07ce1e0c111956b2a8a4a9c85a4039821a487406c84870072031c24f8115024e17cc15583f71ee2393caf990a917de2514a998ede824f17cc0938bef1c5e49fc72141278da6127c2288487080a0fdc093927f1d823b6c032856301260dec5f8896712a623c49e785b9261204e42244127890e0fdc7698f492a6a25148544115880a117c0198451090e0fdc6de83f3081a2514491896d022a0aac2288487080a3b147b88f0b01ae112208ac951164a127c369875927f254cc26285b50b62323c9e7816b1da5031e7b38f4724fe0aac7b54039a402086c4b086710066114424383f7018e17cc08a8ec51c9e3d347268e491e162fbc02390a31dbe25144a5894f00ca024c4a8953311b622e4a8286d50dae071432a89b51e5e04e401c411583de1b4c2288115024e3b2c1da8ece824f1b4c228848707ee01942b1932106f62fc44a2895321464f3c75885b9057649ca08ac48707ee3b4c77f9535248d031e78280c704b5043690e80d9029e53d428085f3020e4bc4866920b280e0c0c1d740d5896a0352014c08b002a10bc9c58126802b005404e8013085e02043a880291d4e125c75580698f022134061402988a2121c0148ea51d560f9c8668e8f00d23aa474c812901af08d413880d680d33a8c18580291d4a0df475583e7215225344e485d9128a00cc3068e0f08a2121c1fb86d32bf249fc11b80692bc209a41898e91105e15c40a594772a1254542d381c1259a58ac23893770a5e4bf417f82de8053114424380291d524ee41488e9529ea3a3c276877907ce48ec1728e99045e09a406bc2fb069500a6034824504e6078c2764015821a0274009842f01021d4475380871d52125c2b5803308a2121c20283f70bd200a4752824924da3a7422f80470fc646f432590d512a625644ad8279128e22dc464840b081a136c304936123024e0c2d1869b27fa3a444278065002a155c0e180f50216018411780d680533a9c01484ec821b1d440868013013a10bc1d381152772020475290a9128a25444a688b70c1a1d8c25b83970bd21bbc2288487080a43541f9823520961a9432482910dd21fcc97c875310e644040968e9d08be12740d7412d841a306429085c7184a4dda08ac3a7096e020408a8129a772435208ac451214625144a895b329de1c1c74e410d8ea2004c04e8081085e045474e927f1d4a01a4139810c822b020409483970eb21144243837f1d4a338c36980330c1a42a4afc894d128a272484786fd07320e1460c950f02b63a449fe811480d301a486a4129825a53d40408e9d24fe3a94122803b0eb21b4c0198451090e48a43048129081904b61cb80810eb21b4c24395e71d4a18348548129929a272437e882f2bc50436b1d8eaa81c71dfca7d40d5809e41d41fd830f087210fc1128162818f0ed4794409d8026101404e8087093259343a8809d002610bc040839721ea0c5c1858ea30bb6156c0638e9d008e02040438ea706fa3a943bc845105224ee486a90a3128e06d4755850f24760f9cab58329048221bc4338e9326ee4e8a063c0871d4e176c1be95b31d490276009842f018e027404580e301aa109c1d440d5811604340948127271600cc2288487243a0a3c10f952f2c8a1b8c13a84190f020094010801b02b605ac1ae807706b211c44b58969128e2544205840d256a136c3048725275a4fc406a813f033504a60458401024f487406c410d9dda10047af81cb243a4a2c7a2939b1e05038e7ba8f611de6038c0f6921d1e95038e7ba8451051e54ac7b485db0ab6038c76e816b00f23cb423d818925863b0a071c28f2a563da42ed921d1e961144243806501c63cb409e810c81c7156c250898d214a085c071410d8ab6164441783291eed02760638013085e020487a8ea7021a13b404083a70c8e02743ae8279072e1144243878107ce17dc9b282e5047a090c0938e8f03b64ad47488945124625444b691bd273a0c4ca878ea2824f00ec08381bf0392058204ecea5013a0914a0e955526de0c1c102410da1ea0e9c0408647072e114424390d5021a3a9412487e30c2608d493b904b062625344a589230c9222dc852896d0d4a)) (q (ReplayFast.packedGroup 6 0xfc13b81c9040e01f601d80c70096045202ac0870482435c0ee859701d6041c03e803d00aa02040338291277208a42fb83e70ef648ec0df82f922422e7c0c640eb8396020411b809303da059c2b1805503024ee40c8860f046a096c09c82fb04e203ac08b40e5865608a202ac07d0b2e0154176808100061174043816301ca08a2001c45d0be613f43508bfd28d6015c0e5823703da064417186090c5e187c049816723c24584098814311de23ac12d88fd11b209c417d80b100b2000a040c597010248b41144081a1ae020403e859729ce021c02a8163033612cc22b883b045217dc1f3877b182646b443788670e32575a07dc51d03a90206043824121ae02042488049095201f42cb94e72cea043c03181ed049209640e5822907ce1dec0178149088211740c082912772096c12e923b05ca064441a82fb024208bc13488f511f623f44a894ed1266231c16885ad0dae0e7c1ce80610a2619341d180fb06d905262cb807d00aa058c04082292cea072c21294e7010e0a449dc825b01ca48ec0c8883505f60604a3a860f089a35748628d5881cb1dec1f385f7065255ac9db880510ce4a1c10e885681b709c40c8408180fa165ca7381ee80fb435c0ee90d70312021c2cb807d03da344c1208149046e096c072826103de4ee40c882710102060406b8333128a003c84780da8103021c12093b9032209c441a83d309ba138c12c8249055a1ca433895b30336111c04095f50dae1b5449c89d50449052603e8597020e0524153822881cb019c012405d84b6017407240d781ae090203ec08700f9062e13c82de80fb0624120807d03ba062a06bd0a90301034e266825a80fb072c0f6807f00fa035c0c0845301a5035e03e818301ae034e06981ee81af111cad9819a81a7091c12d407d80fe072c03e81830336035cad980d281af114cad9818080fb072c22383ad030601f4069c1812772064406b825a80fb111c0f6807d047a17cc0b184a90ef24ee4148819121462514847895108661924855874b08e211ec069823701262784082c13904b5034e0a5951528ee5424069810483bb0774114413d832204f40f742f9a18247e2090d3b905220644173860f04e20bec09042f184e2096a09ac57102690bae8f5825a85c700c40178eb085c315fc0a3824085bf15e42bd94732709047e08f965e852b20d412d4007a11e001c14a42dd8c2e4d0413895aa828b12448e388352bd1028619b80a0806f051401b42af864a0aba163c03f078d09be247826e84c747cc131408da85e02320cbc45b032d0446231811081fb4d1c07e42c58f620de215dc1cd25e90ae630e954a80bf00cc02f40e9864203a20eac57928a900de01b81d4855f0c74275408f974a023a105c4912b21074e0a481d281c31d7c0704207840e4acc10542ab89220d9a137c3f7095e018c369826e8553192cb294111800a0442152c8ab220a22b20f9c1f32c350a8e2469278852b232c847806b05c20462144c6d3006212bc031860f0eae08d43828111268909bea50934084c71b8c13a94e525ea4a0a0c9c25d0326096a09dc6e3027613e47c140a9839209cc0544013802609ba0a3c013028d0986009830c84bb004c1a1425b80263c9212cc0131c61095e0098f588493004c71a424180263d5a11ec0131dd508de0098ed48453004c7ad422780263a2a112c0130ed9088e00985e4841b004c7e34205802640a20fdc013204107be0098f5083db004c7a941df802640ea0edc013207907660098fc88397004c75d41c780263ee20e1c0131f7906de0099042836b004c82a41af80263fca0d6c013209106860098fc08337004c7a14195802639fa0c8c0131e0106260098f348307004c789418180263d520b1c0131c6d05860098e9e81af123c06b408b891e022a0acc3732b31050e009813102964f3476a413f84ca4a440154029892e00a200ac3e7002904f613884e5028a0faa09bc777001904b695791fb0a860b8c93893730c0903ee07d88b0819f033cb2f4125896a0962067d1a5039200fc0928604804b17cc0a790cd0a02041ca7a803b019e06e4859802507760632046c16b015e4b0c0a4836f08f644fa009c08d002504a637180a504ee11eca91964b029656dca3b80190229049e01d9314822b09dc8d290cf262a0d144fd83bf223104163bc914a81cf20141b440d9a8460c6a05bc8d123ed02a63568ced276a0b7a04ec5f302960f9c4028783044622ac0b692a72ac1022e13895ee810309c4ac44069a41a06fa00ad365054e576417281950379004e00a8f1f002a004c0c58069092e388c0458ee3085e21342fa80811df202742d484830ade15b4a398182813b00540408ef9013a3c5c034808b1dc6004c0c584970bea2134a8a8ecd0ac600cc22884870262053c0fd86e3074a09dc8d2877d06ee0d943049519243d0206034808b002a3b8c2fa80130316213406c80871e3a125c0408e971c46121c21780b70b4e16a45cc847b054a1f8c82580a90c920d2205bc015013a3c5c00980e703f601a40458ee30316125c2fa884d2a2a3b3404980871e3a020474b8e2308a210bc0988f0d020a0a943be81ad09b602da082c451090e1f8c95b80a904ba2512073c06901160054771801303162134af140d9802a004c0c5808700d2125c711808b1dc611442178755055e3c7c152884d0bea0764a8a8131029e) (q (ReplayFast.packedGroup 6 0x15542ab83050c4e147420b918d0359024686b81fd045206240338055085e001c03490d7012206040b1808f0bee0f9c3c082a5031620240228163085e0724146828b04c6074c9bb8169013e072c1c5812303350246a2c910501860e6a034d0cf00d2060400381ed0ab6058c217808f095e018c12082e10da601fc0c180af1242272490c825b08fa11dc24188352bc202443048189231e3422057c24100fe060c11483e70bee001c2bf829507ee06240f680af01a6216c1fc819b02c610bc5b288a70b6e1ffc5aa851d03a902be02a80e3015e2e1a071c3f70312034e0e49219029211dc16340afa54e33b2034c00700aa01fc0c18ced254e030c1144019846e001c04780af04fa0a0c142818300d2060c0698031000e07b42ad808f00c6090417086d3003206241fb861704de4c6426d84e5128a072c2068107045211048ee4019811e090436982e10306034c00381ed0ab612bc02a857f00c659d40e580e300320ca4114401988ba21542fb83e7100a1e0c06192ab103605b4749871b0842006400d891881c71174b3a81d1031e15fc12d8271106a0bec0718d11153a215449083e7100a1e0c4e48d0b1a1e34345e1870481c70c4497385031801034e00381ed011e018c0c080e304820b8436987570c1e034c4e09319046a0bc408840e3800e01a2057c237000e023c05786d30482435c034c069045102be0038067045202bc85880698dc617dc0b1842f00aa09d41f38781057601a413a87812c5d02f63c083e70bee201406182a501d902be11485f703a2063c003808f00aa15fc12090d7055a0f9c05e87550eae0604402832901860a94955881b254e0e840b680af0396595412d885705f61f5c6a28d411786350a05ec229011e090486b83e705c217dc00381ed0ab612bc03180bd0302034c4e088cb12ca4c64a7691f70e7a0fdc004819b031201ac22b815b0b7a16fc0df8ac316422d7c5a482350d020b4c29c8cf081a7183c1788700817b12bc05e957501870f9c08d40bd900a17dc02a806300ce273c49290b107ce1e0c1528aca815318341e295e081330fdc9a2812e81231834af0408f80aa095a029d18d05ae1eda028c48d088e1032003c5970122064402983f700aa095c003824100a2157415588f1011e435a048c053091a0fdc02a8257000e09043698063095e01442ae8901128a185c13790a32456136c22082290396566c934955a811f043c0b1842f04e60724047815b02f205cc933962b039600ec054917105160ef2047c1c904e617b483580ff011e174c2e8847d0a46432c15d9282811f072413985ed23a203fcaed8ced08fa0a341458be70671014686b80070482015412b80530bda15fc11b93752a1e05bc0e5819b0092048c0c08447256a25144a893eb0a1e44a42e8825b027a0914aed827303c64cba003c0672162014c02a8257000e08dc9ba81cb2a1e066c0248123030213940b7842f0bda15fc22392b5128a252c4a888db27d6143c9f485d12aaa0644238877f26ea17b413a953d0186064c30e86291036214c05e80f503e6023a003d0d700a6014406990d70bda09d4371805502c610bc0e58107000e056c0484007a1ae17b402a81cb020e1b8c13a8163085e001c048c1bf07b60262003c57f00a612342ae90d70bda0144079809100aa095c0e582750dc60aec01984af02c610bc0bc817306720f840c68007128a102c26d9167032249dc0718180831b058c217833902624f5a079c2750dc600cc022810f00aa095c25783f701e60984929811704fa4232079c1cb020e0114087816300aa10bc2f6815b04c2494c14681bf0133041c15d85ed07c20f9c19c80990a461744079932f279101460b185ed0882111c229819b03021484998802100a20854131412f84e256d2029c18900ce42c421780530336077402a82570922018c0978191031a08dc2ae94eb242606020c6c42f00a6066c0b1805504ae06349098181089a523413e8360825f10bc029819b00aa095c0ee803124d60604102816f26ea15dc21780530bda072c248857f04b6097441a827105f6081c4e38933073a0e7c1b283cd025e06fc04880f517fd081e22e82570da61bbc381870504521d543048805065259a436391792d39081621780530336015412b81dd24d6060401883f90da612bc24885ed00c608dc2ae890108de235447680e5046e15fc0e5891d0126499c0ad825b02ae0bec8d981b883bb015412b81dd04820604033924b216107762f6857f048210bc0b1805300fe060c10382052b2e077414f8228840b066c325807f030618140c891db01ea08d433880550dc609d415d866d04c2055c10281c106ae2ef2103c42f00a601fc0c185ed26ea05bc83582058396066c03f81830c9619c402a825b04ea1b8c0fe82bb03220c243368251046a0bec66040b7895e02dc03541dd8a0a0c7a0ead18d243106d61028f1924f23be20d6c2730392576c1b8838281f713d407d418d89e6590a0c3c79f0f5a0dc41d541498f3e0b120a1c093244249444594069851a0a949bb880900d1048ea8b84450581026e04d828f04ea54bcb22895f13f60e5408e801b1cf1048611e856504ad045625a952f12be048cb2f410984ae04cc0cd40ef9dde06d408481ac81d74af425a82752a5e59144af89fb0782061c19180ef269e50b45db83d90c821dfc38f40c7807a0622040d2af0c72) (ReplayFast.packedGroup 6 0x136c1088592806f4ad44a6894b11fa236c01b40078efa201422e95310c56001c36740998122136478f4091800612d4043808f0122024e10f87810451024607785dd106d023e25c80028117156c2ee814080ff4af40ca406b89760a3c074921d243603f403c802101b101a6034909d007300e4043824080d3111c0cd400b801602543e586ff2631012e3bd829b0976452403c937b009605f44a4400380060582033c1cb029a08da031c23d0bba07b202ac26b0321014e3258dac808b004439a8053038e011404481c2808b021c377964524960114010801b096a115c08a820080a7021c38880398212557a008c01109d20044044818280230a3c217803902c6072c12080872c8a54bc13a8257004207340e7813303364cdc00880ea808b08340d080870266076201cc4050dde1264b268120806b18b403e4025803e005c066401181f6026c1b8850700a5001626e84e3117d000e03f81830b2e00940cd800303da058c217808f000a00440228189006a06049358039032209f41398054806b000c0f6856b22c2124c27e931d0bce42fc0b18bfd28d6117401a80c10c5e10743d78821103a006c14c826523720a3414582cd05960abc86d403980720042022c08f004a066c022844700c6096c0348191048a08a403383e70f060932034c0110da609c411483ff2be9018e012819b011e011422380110da600141348273032257d4114882f01cd01562f38ced219620a423e84770dd644049c191d102b10116008819b24fe0602012c005000607b42f3804502c610bc008808f0da612bc37784b10a4206cc60c95ad10b60f240ad81890066165ca8781970302035c3ab84532bf2253405b826913a609f439d8649087e2edc01083e10216097c35690830381001600281ee8007165c00185af000a019c01281ee80930f9c04f87832295000e0e585af00220154002825703de165c00190d700921d5c114809d030101262cb800503de072c001814b29ce062400884fb04b6435c1fb85f300aa095c36984ad0b5e1bbc0318049012201a4490895d1392274c491808b0e7e035c0c8827d013a01ac13990cb08ee5452048c597000a07bc0e580030296539c0c4801109f6096c02490d70be6015412b85af012220bc0548181013a21dc6fe8c4d012634c4167806a81270e3c1c98dab21e6358a048c011000a07bca7384fb0312052c2f9805504ae1b4c11483e70652060490880a907320e4460d40698ac2157c00281ef0006052ca738189002213ec12d8049008a435c2f9805504ae1b4c0b1842f04b209242d785b5016e09f403480a90302027403595150b4e11dc26d921905ba0642035c00503de15c402a887700d61bb441081f680d7004437783b104b6058c217800503de21448f887a10fb6302490c81910c2e359a034c14b0ae217cc0c78011000a20bc41995150b4e088c23b89a903ee24e41b885fb2201012686b83f7000a07bc2f9801100aa095c36986ef10b608a41f380c30302035c90880a9128a0e641c887990b66306a001c25b0092062411b842f000a07bc008805504ae16bc09c80031b5e060447788eb11fa25548de819b264e104401f860903220bec1389686809308dc0b3801100aa095c36984ad07ee123c082927280731134a46401989061b7c37087092b51004612090d70452001401c81ee80131b4c3ab838c800f1b1c279822103f2092a002c019021e15fc13080090b2e435c002819b000e07b400c855b011e08a40f68167009200444ad8055017a00568de8180802312bc46988f100d6046413e836503d100262cb90d7000a066c02483f9000e07b400c81670ab6023c257806304820b8436995a517e20aac4e088cd11e201ac933827d0452072c1f385f7020e0704098825b023220d41b28ced032209c404c870303121d5c1958180800b435c047801504821b4c170800703da00640b3810f095e15fc0338011039624749398005030a054c51b4005811e001c0f6801902ce00440e584af002a090436982e1021e15fc48e92730012499c47688cf00d609f49118229000a235404983e70bee01a407a80b104b6055c41a82fb037a29640c892f319d901a60ab82a68023023c00a82410da60b8400381ed0032059c2ad84af00c6019c3a88045020e0044035827d00d2271c23783f70312031c282932508ae108423b825b0c12486441a80db0e0901a6047800703da00640b38045095e00540338751020e0044035827d05c209042ad88ed214a08a4153813104b6046441a83650b2633b426d819107aa09c414481808023023c12086d305c2001c0f68019095e23344748165002227841148131054d005600c810f00d2435c13a8229085e15fc03387510f0217dc0ab801480d315fc033871103120b0c85880670ea21b8c13a82bb008a001c0f6801902ce023c2578055020e01a4466806b04fa08a48678781017a527a034c00703da00640b3855b00aa08a44a388e90dc602f41538181026249dc08c819106ca576a00cc597046e001c02a8019032201a404881810452435c04fc5f7100a1e0c1f382a48123023c04882410da60b8400381ed00aa018c33883b9013e06241fb9319128a035a04fc09105c2090400381ed0ab6018c04794eb033600fcb3a8671045217dc0348163085e0724146828b26ee027c97e82db0671027e1398457007e090c40491712452)))) (q (q (ReplayFast.packedGroup 6 0x12e11c928d2379010e15491bc8053229cb2a83628013000c004823700ca048400f81ed0ac600a40cd80590086012a032c003001201aa021c003039600bc252804707f2010c1208163085e0024147806b2402095c0c886d324d6060422e80630be6124c27e946b083a187c31780170036478403b95450569018e00181cb046e158c03281ef028e2474237895d24e623b40a1815b02190166001819b001208dc2b180430482012c035920104ae064493580e50301012e0018189088e010c12084fb001208dc032806b2402095c47b81908087000c04980428073000c95f8457066a00e40f8404590fe208c14340438006021c090403fa0ea000a01cc0030a760a4a004c009045100a690e8002804b4afc0014009800600242f8802502d6052c8834025800600242b880250e6a124c0568120804b000c004802910962114012842f02c60484a67877b03da00e406b8181128a254401f819b02be1edc8c3866323fd00fe001842f094a0b44219850f0c9256c44bf40398006009409094cf03da1dec0b18241080a0024014884b108a10bc0218039007e066cad88441094a143c9e78953128e428c02581908087000c0af9215249900fe00188050012212c01285f1085e12ec14d803f0086197c85b88ab10de41bc9dc95bc80870e1cadd403980061edc8c3865923fd00a600180390006010c0048571008a1cd4014823c808b13f42499306805302440018025001217c408782410242066c2238029008a064484e825a808b0284001402980ce50040e54025800600242f88571085e043c3c0849700523dfc42681a70712096ca8a827909fa1c3439a813500ce08f40c884b500d10026001800901fa009201fc00306460cbc0bd807a804b000c0048121000610bc00f816b0186086c04f92a70455002601280090006009401cc77b02410096001803f00b200940bf85eb2be200e2012c003004a016439a803f03de08f4120818103da114c942804480b3000c01f842f02d60f9c2fb80592d8657640df9377052e0b9413c8240807f000c012803f00c627dc377873503de08f40f680d71296429417540638006007c031403f8006009402c803f00c7533c090403f807e060202cc003085e05ac1f385f72d86023caec945c807f000c39a81ef047a07b40c8808b002100960018099007e0274a6780a300b200940c0844d03350096012800280b3000c04c803f0087521404e4025a29a000c02c829b0976024421780a907c60b9c001829b097608bc1a893ef229201e40218025007207bc11e818100c606440e582e30c1e03e403088c3010a096a054c00323c601ea051c003013200fc04e8091014310bc025405980060cb44f78059070d00fe001842f02d60f9c2fb96c32bb206fc9bb8297011e0b941738079007e07d423884230a86107a04ec12100050266001877b0242002600187810ef605ac1f385f7037e000c0b596c328ae10bc0b1800926ee216c14b83ca8123000c03f81330332089a047c003052e0f74b4f4083889a54a2038c8052ad64aac1369391037d01761908357180900960108025023a4b8202cc6e50cd501460f38380809b2eac174404980664f74927401f803e000a01bc033088e4a02004c257033609040048180803f57dc00f8f1f09b2007e217804902ee17bc53c84b9006e01240bb85ef14f212e400f8049009a17bc2ab810b0a4605dc53c91c32a55013602481770bde29e425c853928bd01260bb85ef14f212e4a2f81770bde174443884b914f2084a01bc52f28bd007e29b945e800b023c0318005011e11c400184bb003e0644900802d07720624319803f2559007e00184bb096a001404784710bb2090400f8037005a0ee49a68188806f041c217822907ce01340df817502e2012412b819b24d6060200fc4bb096a11f4120857f006e08a4217804d003e4b3494e906a809b1fb403f8227018649ac721401f87ce0a3c02892a7018601348958073037a06fc00f802104764dda026c28f00a20f9c196804d2d8605440e682bb033a4bcc33388a905b208b201bc4bb03a211ec23e8241001a07941b58789006e05ac12d827b00ba20d4051836f00b20a740a8405980de07441259377037e22646588059171901be1918321010500de25d80370f110146b0f82672256105201bc57f04b609740ab827b00ba20d49668bdd061222645e492f3037900c61508071053a5172002c08f00c6024400184b50bb202640cd8047006200140c14031896a11c40cd808704ae058c2178277219e02044fd82a100e201bc0c49377037e43bc1f280a102aa07840e581230301001600184b503360644023808708e2095c04781ed049209641188005030211348de864b0ebe0a8c8ed895912b606244e988b705021a7c35186090c220d343fb929913d2072c07b891f04fe071410c4005810e000c12b8091096a023c0038189011e07b42bf8447091a08c401880470006092412c847b04b609ac01b81cb020e4b0c1308237013600144a6895900a1026e22380471296255c028d24f2b725112002c93512220194135855b088e12341188031008e0fe40c7849b11da026c460894500c20144927949b0c16136c2c193a30a1e10a44a989250db6001446e94e327520f3c1cf409ba14a23b4032855b088e1234023818f0936254499082170866511439b850f0b720b249d1923d079e) (ReplayFast.packedGroup 6 0x6600c80210efa08a200cc02101420154202802700b2125c0108087009e035c06682f30be2006408d8045026a00fc012884d0006024c02d804101aa01a404b80bc80b701640524055804e021c0c480c50049009e0c0819b089a00440238065004e02240108087092e000c050816304ae004c11e884d002a46f4325801f0bea5454304895b046e03ec464825b00a2064403d806102720bec07a8352804f00bc00940238be217cc0d7402180460084402822880470604011849700060194043825b04ae004c3af83a503d64b9c0c8823305f601ec6614023909a08a2010c05f092e021c114884d01ba00842fa805b26fe228c05a83e5254e0114370802300b200740428c04804308a4426808700be125c371871d2646187439a81d701da0eb401080590275008602a80ed004e0eb40578091076e0eec133802100e5017e03284d90be2213412d8087092e016c451805f01ba011202fc84d0882125c23d847d2a360c642d1932304d2182431684db0006017c0328013031206442078231017501c637194e501fa099a037c0df07ca02f2024c4e5009101363be804c80bb029c0c94049891a012200cc47700310146b2a805080871d7c021405586b60172025c32500dd00f63d381868077028c1e84035810e0422019c00304b900ae02c9480803b024cb0f40138006072a008c23900c9003e0c780f28007000c009819a800703cc00780c10022004c001800f003a13640154011803a003c22d80d30a4a1474061865b0cc2004c001877d085e0042015c45b01a6149428e80c30cb6198421780e70efa004200ec00f003e00741ea809900190076016801d001e030c324801f0a0a047404f81db036e077c01589cf2a2209f4012402b813e446c8e3825a802344e405c92b0801f003c0168013033606240638059009e141422b80db0842180407f93c500ed003e01a8013014e003c0cd87110021003e009800f0e22066a007c035020e007c161802b031201940c081ed03de156c0198191001e015412d400f88a64adc4a2908f00ca08e4009819b0006304484a82f7001e034401f808d0262056c08b82368067007c0f6803503de156c01581890302114c009819b009e10bc01982c3020e000c01d923304c208dc37181c900fa09dc3049519027d00ae043802b007a08a2015c013019202fc0cd804f00961904015404b809e016419d80da807b17dc08381b9259a10bc00980030152066c01bc093004900d60328089006a004c8b44035847a00769078501031200b40a7937d021500460088734802b1d7c025401381e600540c48035003a00f40e8801f084a029c46b967506560034130825b021a1d540f7824100ca060441a919d0026113411c81c901de03dc324836528ce254c4ac8931116e0e741f886a2806b005401e801f006a235c7a040359e82003428288f3014100561148107003a101401682c3003e10940438961088e00cc01e803b008e17dc00a803508be155c2a788090a1e03c403f842912a6251c2068609024d00d601e803b020e17dca03914700690056016803d003a1014161801f084a021c4b08447006600ec02384db0a0e00dc205894512a210cc03880cb002a18b41a240158066111c205894512a200b4043801504ad01c60168649057e101428785f7020e00ec87f807108be15545d2808b04c2308400f81c103da02c42db80aa80e317dc043801f0c5a1df440281bb0d920f9411f8163015206e200ec03d029e00740c4802d045214049be401d80e2007201ed4f5007901c617a82ef287500f601e8189008e00f4038809b005a021c0c882c30302038412b409b813a027c246802d010e0442038c229007a039408e801f084a021c4b082c304ae07bc0f6855b0dc606242238033085e058c08385f7100a1df404d88ed214a267c08c813100e206ac0748005181e164426d882f2746083c8c44119803e06ec1f281ef003e07b42ad842f02c602340dc823704c2056c03480a9023202bc1b2961e823b00b479e40e5807a1bbc056c02d031100f607281910302113400f81ed094a0194118803d0a0a59d408e82570146021c12081050c1e596ca1a86e90c921d4c8e880ac823b1134032926b0ebe0904159804a811701ac198407f82ba022a021c2390085000e03f8002806300c4001400980121ea208dc1a30005001e0048006822b10c40014111801206d201ac035000500460088002821b00241dc410b80120bf203ec07d0005020604080028213002409b4105801204aa07fd55d000503f6092800281f704a400140f9825a000a046c08d0005035606a8002818b031400140f7a5c2000a006c009001903ce004955e81df0b5400140278012009a076c009034903ae4fd800281bf037c00140e9a8be000a073c0091e3d038eb39800281bb037400140dba8b6000a06cc70b0005035eaa3800281a750b4001402d8006002401640cda57a000a061d24d00050306a7b8002817b4a6c00140b7a1c6000a058c009223902be8e18002815b002484340a9a256000a03bc077000501ce0398002814712ec00140a180120c5204fc0091e1d027600481fa813300243c44093853a000a048c00907d1023e15080028117002412940858012092a03dc009049d01e603c800280eb01d4001406b82d6000a034c1710005019e0ba800280cb00240c14059896a000a027c04f0005)) (q (ReplayFast.packedGroup 5 0x7b412c8249058619c44c6899111b2248c00080b300ba002c9154003802a005c0068009010e000c032818102c608a412b80110ebe008c66a802904aa014c0cd402380ca000c0c0808704ae1d7c0088163002610bc12d808100f606440cf93f2802f00240438021085e0604009816303da062411482570ab6114c19e9285128a252c11e8951214a009c01191bd02020f7c1f2819b000a00dc05e400d802e09a400680a105e6002404380210302004c0b181ed0312095c2ad8453067a03ac942894b047a42940138023020200140374017802a00240068755010e008403281810026062412b8011067a25344a2891112a20b248de827d004a066a006c015000600240c0801102c6004c050808701e617dc179802100461b8c07c807b0322096c02882fb006232ec65f836507be0f94002801d01790026079803b00320034016802100ca005c04c81ed0ab609040c4825701e600d422e84ab0012066c44c83f904b600cc41a81450416136c1048a56802b003c00a4029807200a200ac019047a007c1e6800300ca00ac01d80870452092412c81ef0026058c0f68257030217dc3af82b7004e0624014819b237a020c4ab86db007e113402180150db21ef41a381fe807f156c26f809500d9009e00c801303de114c19e96b1128a08dc4a8806b237a009a01ec019105e00cc2c9403b803e003408680a1286a006400f800d05e6058c07180a3000601e40358157259900ae00f81ed003200ac11485f7100a007c1e6803b0efa07bc009803325560a94958855b00ce20bc05b819b000e01240c4403b879a0026015822904ae12ac12086d3002600bc0168189003e0034179803503360fe4023803b007a002411b403d80320904001810f00c500ee00c802b0452090401a819b07f2095c25586d303de156c1708013003e04142fb880504fa00ec130823724e64c840b2898d139e47dc42d85bd27a500ee1148163003e003417985f700d606fc0258103015d00d600c802b04ae004c0f780650186009401f864904fa056c0359511046e59c44e7402b803e005e01a8228801301ac05b845d0bee201400f803d0056229c3f692a7001211f4158801701b100ae00c88571d260872003c2bd000d00a624a804f00b2115c08a80cf0056036c292807b00e21eac0f893c5015e023c296852f0f5a21fc01440318032043403280032cf601ec0288cb9176232fc0ab8005023d009e01f819a80470064019402183de006603284d9001e08f401084fd0926009c22e841d002e003c01188050aae015ca35861f0032007c00682f3022606a40d88075006201ca013c01901e6007c086802101e6124c01d4021815a) (q (ReplayFast.packedGroup 2 0x107c00d953109e610bc0b18229047a080c02682b9000d00060108013031200144c88001124659fa002c0190012000c043822901e600cc2fb88050efa004c010818909ca07b42ad8163085e0b0c2c7803d000a462495880b5254e01bc370801c800300640048003010e00cc0098021031213941fb802f04ae) (ReplayFast.packedGroup 0 0x3c000801f0479000600780090006000422e862b092a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35474 : (runProg 6 (evenMask 217) (s35474,get4 s35474 0) p35474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [4] 0 0 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [4] 0 0 (by decide))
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
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h6 h8 h64 h68 h70 h85 h94 h104 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u108 Z3092 108),(R Z7504 u104 104),(R u1 Z5 1)⟩,⟨Z929,Z3876,Z929,Z929⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5124,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2516 121),Z5853,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3291,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨Z1157,Z4264,Z1157,Z1157⟩,⟨(R u101 Z1899 101),Z5249,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2655,Z6584,Z2655,Z2655⟩⟩,⟨⟨(R u108 Z595 108),Z3506,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1331,Z4504,Z1331,Z1331⟩,⟨(R u108 Z2156 108),Z5409,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2776,(R (R (R Z6951 u6 6) u70 70) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z768,Z3718,Z768,Z768⟩,⟨Z1507,Z4720,Z1507,Z1507⟩,⟨Z2335,Z5680,Z2335,Z2335⟩,⟨Z2900,(R Z7057 u94 94),Z2900,Z2900⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z3138 121),(R Z7661 u104 104),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),Z4072,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1762,Z5150,Z1762,Z1762⟩,⟨Z2571,(R (R Z6055 u6 6) u70 70),Z2571,Z2571⟩⟩,⟨⟨(R u65 Z447 65),Z3310,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1188 85),Z4324,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1961 37),Z5307,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2671,(R (R Z6895 u6 6) u70 70),Z2671,Z2671⟩⟩,⟨⟨Z656,Z3574,Z656,Z656⟩,⟨(R u91 Z1380 91),Z4563,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2201 108),Z5469,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z2802,(R (R (R Z6982 u6 6) u70 70) u94 94),Z2802,Z2802⟩⟩,⟨⟨(R u8 Z792 8),Z3756,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1553,Z5066,Z1553,Z1553⟩,⟨Z2375,Z5703,Z2375,Z2375⟩,⟨(R u121 Z2932 121),(R Z7123 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z3184 u64 64),(R Z7745 u104 104),(R (R Z87 u68 68) u70 70)⟩,⟨Z1022,Z4140,Z1022,Z1022⟩,⟨Z1818,Z5171,Z1818,Z1818⟩,⟨Z2590,(R (R Z6086 u6 6) u70 70),Z2590,Z2590⟩⟩,⟨⟨Z497,Z3351,Z497,Z497⟩,⟨(R u8 Z1218 8),Z4392,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2030 8),Z5347,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2691,(R (R Z6913 u6 6) u70 70),Z2691,Z2691⟩⟩,⟨⟨Z684,Z3619,Z684,Z684⟩,⟨(R u27 Z1398 27),Z4608,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2263 108),Z5510,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z2831,(R (R (R Z7000 u6 6) u64 64) u70 70),Z2831,Z2831⟩⟩,⟨⟨(R Z829 u72 72),Z3810,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1591 91),Z5085,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2403,Z5770,Z2403,Z2403⟩,⟨(R u57 Z2950 57),(R Z7257 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z165 4),(R Z3233 u64 64),(R Z7841 u64 64),(R u4 Z165 4)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4196,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1873 37),Z5188,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2630,Z6354,Z2630,Z2630⟩⟩,⟨⟨(R u91 Z541 91),Z3434,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1249,Z4444,Z1249,Z1249⟩,⟨Z2126,Z5379,Z2126,Z2126⟩,⟨(R u101 Z2734 101),(R (R Z6932 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z731,Z3665,Z731,Z731⟩,⟨(R u91 Z1430 91),Z4660,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2290 37),Z5621,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2869,(R (R Z7024 u6 6) u70 70),Z2869,Z2869⟩⟩,⟨⟨Z905,Z3837,Z905,Z905⟩,⟨Z1649,Z5102,Z1649,Z1649⟩,⟨(R (R Z2458 u44 44) u64 64),Z5788,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨(R u121 Z2982 121),(R Z7426 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u108 Z3097 108),(R Z7523 u104 104),(R u1 Z11 1)⟩,⟨Z933,Z3881,Z933,Z933⟩,⟨Z1733,Z5128,Z1733,Z1733⟩,⟨Z2541,Z5861,Z2541,Z2541⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3297,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1173,Z4280,Z1173,Z1173⟩,⟨(R u37 Z1907 37),Z5255,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2659,(R Z6618 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u108 Z607 108),Z3515,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1354 u94 94),Z4520,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2160,Z5431,Z2160,Z2160⟩,⟨Z2781,(R (R Z6956 u6 6) u70 70),Z2781,Z2781⟩⟩,⟨⟨Z774,Z3724,Z774,Z774⟩,⟨Z1511,Z4732,Z1511,Z1511⟩,⟨Z2346,Z5688,Z2346,Z2346⟩,⟨(R Z2909 u104 104),Z7078,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3149 121),(R Z7665 u104 104),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),Z4088,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1787,Z5154,Z1787,Z1787⟩,⟨Z2578,(R (R Z6062 u6 6) u70 70),Z2578,Z2578⟩⟩,⟨⟨Z471,Z3314,Z471,Z471⟩,⟨Z1194,Z4340,Z1194,Z1194⟩,⟨(R u37 Z1971 37),Z5321,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2676,(R (R Z6899 u6 6) u70 70),Z2676,Z2676⟩⟩,⟨⟨(R Z666 u69 69),Z3589,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1384 91),Z4572,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2250 108),Z5479,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2806,(R (R (R Z6987 u6 6) u70 70) u94 94),Z2806,Z2806⟩⟩,⟨⟨Z804,Z3760,Z804,Z804⟩,⟨(R u27 Z1560 27),Z5071,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2379,Z5716,Z2379,Z2379⟩,⟨(R u121 Z2936 121),(R Z7146 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3195,(R Z7771 u104 104),(R u1 Z101 1)⟩,⟨Z1033,Z4156,Z1033,Z1033⟩,⟨Z1824,Z5175,Z1824,Z1824⟩,⟨Z2594,(R (R Z6093 u6 6) u70 70),Z2594,Z2594⟩⟩,⟨⟨Z503,Z3359,Z503,Z503⟩,⟨Z1223,Z4404,Z1223,Z1223⟩,⟨(R u57 Z2067 57),Z5357,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2695,(R (R Z6917 u6 6) u70 70),Z2695,Z2695⟩⟩,⟨⟨Z698,Z3635,Z698,Z698⟩,⟨(R u27 Z1402 27),Z4623,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2268 108),Z5543,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2853,(R (R Z7005 u6 6) u70 70),Z2853,Z2853⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z3816,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1598 91),Z5089,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2424,Z5774,Z2424,Z2424⟩,⟨(R u57 Z2954 57),(R Z7270 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3240,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1095,Z4212,Z1095,Z1095⟩,⟨(R u37 Z1880 37),Z5192,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2642,(R Z6462 u104 104),Z2642,Z2642⟩⟩,⟨⟨(R u91 Z550 91),Z3443,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1253 u72 72),Z4456,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2138 u44 44),Z5384,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6937 u6 6) u70 70),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z751,Z3689,Z751,Z751⟩,⟨(R Z1469 u21 21),Z4672,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2299,Z5664,Z2299,Z2299⟩,⟨Z2878,(R (R Z7028 u6 6) u70 70),Z2878,Z2878⟩⟩,⟨⟨Z909,Z3858,Z909,Z909⟩,⟨(R Z1653 u94 94),Z5107,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2465,Z5803,Z2465,Z2465⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7449,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z3106 57),(R Z7638 u94 94),(R u1 Z16 1)⟩,⟨(R u27 Z941 27),Z3885,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1737,Z5133,Z1737,Z1737⟩,⟨Z2556,(R (R Z6034 u6 6) u70 70),Z2556,Z2556⟩⟩,⟨⟨Z406,Z3301,Z406,Z406⟩,⟨(R u85 Z1178 85),Z4296,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1913 37),Z5274,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2663,(R (R Z6885 u6 6) u70 70),Z2663,Z2663⟩⟩,⟨⟨Z621,Z3550,Z621,Z621⟩,⟨(R Z1358 u94 94),Z4536,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2181,Z5441,Z2181,Z2181⟩,⟨Z2791,(R (R Z6973 u6 6) u70 70),Z2791,Z2791⟩⟩,⟨⟨(R u8 Z779 8),Z3745,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1515,Z5020,Z1515,Z1515⟩,⟨Z2353,Z5692,Z2353,Z2353⟩,⟨(R u57 Z2916 57),Z7108,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3168,Z7683,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z1001 4),Z4112,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1800,Z5159,Z1800,Z1800⟩,⟨Z2582,(R (R (R Z6069 u6 6) u70 70) u104 104),Z2582,Z2582⟩⟩,⟨⟨Z480,Z3319,Z480,Z480⟩,⟨(R u8 Z1204 8),Z4356,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u101 Z1995 101),Z5325,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2682,(R (R Z6903 u6 6) u70 70),Z2682,Z2682⟩⟩,⟨⟨Z671,Z3599,Z671,Z671⟩,⟨(R u91 Z1389 91),Z4581,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2254 108),Z5493,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2813,(R (R (R (R Z6991 u6 6) u64 64) u70 70) u94 94),Z2813,Z2813⟩⟩,⟨⟨Z815,Z3780,Z815,Z815⟩,⟨(R u27 Z1570 27),Z5075,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2383,Z5758,Z2383,Z2383⟩,⟨(R u121 Z2941 121),(R Z7162 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3206 u94 94),(R Z7804 u104 104),(R u65 Z129 65)⟩,⟨(R Z1039 u68 68),Z4172,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u4 Z1831 4),Z5179,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2613,(R (R (R Z6098 u6 6) u64 64) u70 70),Z2613,Z2613⟩⟩,⟨⟨Z508,Z3388,Z508,Z508⟩,⟨Z1232,Z4416,Z1232,Z1232⟩,⟨(R u121 Z2096 121),Z5361,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2700,(R (R Z6922 u6 6) u70 70),Z2700,Z2700⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z3642,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u91 Z1422 91),Z4636,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2272 108),Z5573,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z2857,(R (R (R Z7010 u6 6) u70 70) u104 104),Z2857,Z2857⟩⟩,⟨⟨Z883,Z3823,Z883,Z883⟩,⟨(R Z1628 u64 64),Z5093,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2431,Z5779,Z2431,Z2431⟩,⟨(R u121 Z2974 121),Z7301,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨Z346,Z3247,Z346,Z346⟩,⟨Z1113,Z4236,Z1113,Z1113⟩,⟨(R u101 Z1889 101),Z5202,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2647,Z6488,Z2647,Z2647⟩⟩,⟨⟨(R u91 Z558 91),Z3449,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4472,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2144 108),Z5400,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2755,(R (R Z6942 u6 6) u70 70),Z2755,Z2755⟩⟩,⟨⟨Z755,Z3694,Z755,Z755⟩,⟨(R u85 Z1493 85),Z4688,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2311 101),Z5671,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2886,(R (R Z7032 u6 6) u70 70),Z2886,Z2886⟩⟩,⟨⟨Z918,Z3862,Z918,Z918⟩,⟨Z1657,Z5113,Z1657,Z1657⟩,⟨(R u108 Z2473 108),Z5816,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7465 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3118 57),Z7649,(R u65 Z21 65)⟩,⟨Z959,Z4052,Z959,Z959⟩,⟨Z1758,Z5137,Z1758,Z1758⟩,⟨Z2563,(R (R Z6044 u6 6) u70 70),Z2563,Z2563⟩⟩,⟨⟨(R u65 Z434 65),Z3305,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1183,Z4312,Z1183,Z1183⟩,⟨(R (R Z1957 u70 70) u104 104),Z5283,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2667,(R (R (R Z6890 u6 6) u70 70) u94 94),Z2667,Z2667⟩⟩,⟨⟨Z642,Z3568,Z642,Z642⟩,⟨(R u27 Z1374 27),Z4552,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2195 u44 44),Z5451,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2796,(R (R Z6978 u6 6) u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u8 Z785 8),Z3750,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1520,Z5061,Z1520,Z1520⟩,⟨Z2365,Z5698,Z2365,Z2365⟩,⟨(R u57 Z2926 57),Z7116,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3180 u64 64),Z7737,(R u1 Z45 1)⟩,⟨(R u4 Z1008 4),Z4124,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨Z1813,Z5164,Z1813,Z1813⟩,⟨Z2586,(R (R Z6078 u6 6) u70 70),Z2586,Z2586⟩⟩,⟨⟨Z485,Z3327,Z485,Z485⟩,⟨(R u8 Z1211 8),Z4372,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u101 Z1999 101),Z5340,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2686,(R (R Z6908 u6 6) u70 70),Z2686,Z2686⟩⟩,⟨⟨Z677,Z3613,Z677,Z677⟩,⟨(R u91 Z1393 91),Z4588,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2259 108),Z5500,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2824,(R (R Z6996 u6 6) u70 70),Z2824,Z2824⟩⟩,⟨⟨(R Z825 u72 72),Z3789,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1584 91),Z5081,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2389,Z5766,Z2389,Z2389⟩,⟨Z2946,(R Z7194 u104 104),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),(R Z3210 u94 94),(R Z7812 u104 104),(R u8 (R u4 Z158 4) 8)⟩,⟨(R u85 Z1070 85),Z4183,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1847,Z5183,Z1847,Z1847⟩,⟨Z2621,(R Z6318 u104 104),Z2621,Z2621⟩⟩,⟨⟨Z512,Z3415,Z512,Z512⟩,⟨Z1240,Z4429,Z1240,Z1240⟩,⟨Z2112,Z5375,Z2112,Z2112⟩,⟨(R u37 Z2712 37),(R (R Z6927 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z3649,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u91 Z1426 91),Z4648,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2276,Z5611,Z2276,Z2276⟩,⟨Z2862,(R (R (R Z7014 u6 6) u70 70) u104 104),Z2862,Z2862⟩⟩,⟨⟨Z897,Z3830,Z897,Z897⟩,⟨(R Z1632 u64 64),Z5098,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2435,Z5783,Z2435,Z2435⟩,⟨(R u121 Z2978 121),(R Z7347 u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3259,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1134,Z4249,Z1134,Z1134⟩,⟨(R u101 Z1894 101),Z5215,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2651,(R Z6540 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u4 Z576 4),Z3491,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1319,Z4488,Z1319,Z1319⟩,⟨Z2150,Z5405,Z2150,Z2150⟩,⟨Z2768,(R (R Z6947 u6 6) u70 70),Z2768,Z2768⟩⟩,⟨⟨Z760,Z3712,Z760,Z760⟩,⟨Z1503,Z4704,Z1503,Z1503⟩,⟨(R u101 Z2320 101),Z5676,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z2892,(R (R (R Z7036 u6 6) u64 64) u70 70),Z2892,Z2892⟩⟩,⟨⟨Z924,Z3868,Z924,Z924⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5117,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2485 u104 104),Z5841,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R Z3076 u44 44),(R Z7482 u64 64),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u108 Z3094 108),Z7509,(R u1 Z6 1)⟩,⟨Z930,Z3878,Z930,Z930⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5125,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2519 121),Z5854,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u8 Z361 8),Z3292,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1158,Z4268,Z1158,Z1158⟩,⟨(R u101 Z1901 101),Z5250,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2656,Z6596,Z2656,Z2656⟩⟩,⟨⟨(R u108 Z598 108),Z3509,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1347,Z4508,Z1347,Z1347⟩,⟨(R u108 Z2157 108),Z5410,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2777,(R (R Z6953 u6 6) u70 70),Z2777,Z2777⟩⟩,⟨⟨Z771,Z3719,Z771,Z771⟩,⟨Z1508,Z4724,Z1508,Z1508⟩,⟨Z2341,Z5683,Z2341,Z2341⟩,⟨Z2903,Z7062,Z2903,Z2903⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z3142 121),(R Z7662 u104 104),(R u65 Z27 65)⟩,⟨(R u91 Z973 91),Z4076,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1763,Z5151,Z1763,Z1763⟩,⟨Z2573,(R (R Z6056 u6 6) u70 70),Z2573,Z2573⟩⟩,⟨⟨(R u65 Z450 65),Z3311,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1189 85),Z4328,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1962 37),Z5311,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2672,(R (R Z6896 u6 6) u70 70),Z2672,Z2672⟩⟩,⟨⟨Z660,Z3575,Z660,Z660⟩,⟨(R u91 Z1381 91),Z4564,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2203 108),Z5470,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2803,(R (R (R Z6983 u6 6) u70 70) u94 94),Z2803,Z2803⟩⟩,⟨⟨(R u8 Z794 8),Z3757,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1554 27),Z5067,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2376,Z5705,Z2376,Z2376⟩,⟨(R u121 Z2933 121),(R Z7129 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨Z88,Z3186,(R Z7746 u104 104),Z88⟩,⟨Z1026,Z4144,Z1026,Z1026⟩,⟨Z1819,Z5172,Z1819,Z1819⟩,⟨Z2591,(R (R Z6088 u6 6) u70 70),Z2591,Z2591⟩⟩,⟨⟨Z498,Z3352,Z498,Z498⟩,⟨Z1219,Z4395,Z1219,Z1219⟩,⟨(R u8 Z2031 8),Z5348,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2692,(R (R Z6914 u6 6) u70 70),Z2692,Z2692⟩⟩,⟨⟨Z687,Z3620,Z687,Z687⟩,⟨(R u27 Z1399 27),Z4612,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2264 108),Z5515,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2839,(R (R (R Z7001 u6 6) u70 70) u104 104),Z2839,Z2839⟩⟩,⟨⟨Z830,Z3811,Z830,Z830⟩,⟨(R u91 Z1592 91),Z5086,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2404,Z5771,Z2404,Z2404⟩,⟨(R u57 Z2951 57),(R Z7266 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z3234 u64 64),(R Z7845 u64 64),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4200,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1874 37),Z5189,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2632,(R Z6358 u94 94),Z2632,Z2632⟩⟩,⟨⟨(R u91 Z544 91),Z3436,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1250 u72 72),Z4448,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2134,Z5380,Z2134,Z2134⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6934 u6 6) u70 70),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z733,Z3666,Z733,Z733⟩,⟨Z1446,Z4664,Z1446,Z1446⟩,⟨(R u37 Z2291 37),Z5637,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2871,(R (R Z7025 u6 6) u70 70),Z2871,Z2871⟩⟩,⟨⟨Z906,Z3839,Z906,Z906⟩,⟨Z1650,Z5103,Z1650,Z1650⟩,⟨(R (R Z2460 u44 44) u64 64),Z5796,(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7430,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u108 Z3098 108),(R Z7540 u104 104),(R u1 Z12 1)⟩,⟨Z934,Z3882,Z934,Z934⟩,⟨Z1734,Z5129,Z1734,Z1734⟩,⟨Z2551,Z5863,Z2551,Z2551⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3298,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨(R u85 Z1175 85),Z4284,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u37 Z1908 37),Z5256,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2660,(R Z6624 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u108 Z610 108),Z3538,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1355 u94 94),Z4524,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2161,Z5432,Z2161,Z2161⟩,⟨Z2784,(R (R Z6957 u6 6) u70 70),Z2784,Z2784⟩⟩,⟨⟨Z775,Z3739,Z775,Z775⟩,⟨Z1512,Z4908,Z1512,Z1512⟩,⟨Z2348,Z5689,Z2348,Z2348⟩,⟨(R Z2910 u104 104),Z7080,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z3150 121),Z7675,(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z982 91),Z4096,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1788,Z5155,Z1788,Z1788⟩,⟨Z2579,(R (R Z6064 u6 6) u70 70),Z2579,Z2579⟩⟩,⟨⟨Z472,Z3315,Z472,Z472⟩,⟨Z1199,Z4344,Z1199,Z1199⟩,⟨(R u37 Z1972 37),Z5322,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2677,(R (R (R Z6900 u6 6) u64 64) u70 70),Z2677,Z2677⟩⟩,⟨⟨(R Z668 u69 69),Z3591,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1385 91),Z4573,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),Z5481,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2807,(R (R (R Z6988 u6 6) u70 70) u94 94),Z2807,Z2807⟩⟩,⟨⟨Z806,Z3762,Z806,Z806⟩,⟨(R u27 Z1564 27),Z5072,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2380,Z5737,Z2380,Z2380⟩,⟨(R u121 Z2938 121),(R Z7148 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3196,(R Z7774 u104 104),(R u65 Z125 65)⟩,⟨(R Z1036 u68 68),Z4160,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u4 Z1825 4),Z5176,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2600,(R (R Z6094 u6 6) u70 70),Z2600,Z2600⟩⟩,⟨⟨Z504,Z3382,Z504,Z504⟩,⟨Z1228,Z4407,Z1228,Z1228⟩,⟨(R u57 Z2080 57),Z5358,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2697,(R (R Z6918 u6 6) u70 70),Z2697,Z2697⟩⟩,⟨⟨Z701,Z3637,Z701,Z701⟩,⟨(R u27 Z1403 27),Z4624,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2269 108),Z5544,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2854,(R (R Z7006 u6 6) u70 70),Z2854,Z2854⟩⟩,⟨⟨(R u65 Z866 65),Z3817,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1603,Z5090,Z1603,Z1603⟩,⟨Z2427,Z5775,Z2427,Z2427⟩,⟨(R u57 Z2955 57),(R (R Z7271 u64 64) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨Z326,Z3241,Z326,Z326⟩,⟨Z1106,Z4216,Z1106,Z1106⟩,⟨(R u37 Z1883 37),Z5196,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2644,Z6478,Z2644,Z2644⟩⟩,⟨⟨(R u91 Z554 91),Z3445,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4460,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2139 u44 44),Z5388,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z6938 u6 6) u70 70) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z752,Z3690,Z752,Z752⟩,⟨Z1470,Z4676,Z1470,Z1470⟩,⟨(R u101 Z2304 101),Z5666,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z2881 u64 64),(R (R Z7029 u6 6) u70 70),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z911,Z3859,Z911,Z911⟩,⟨(R Z1654 u94 94),Z5108,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u108 Z2467 108),Z5805,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7450,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3110 57),Z7643,(R u1 Z17 1)⟩,⟨(R u27 Z945 27),Z3886,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1750,Z5134,Z1750,Z1750⟩,⟨Z2557,(R (R Z6038 u6 6) u70 70),Z2557,Z2557⟩⟩,⟨⟨(R u1 Z411 1),Z3302,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1180,Z4300,Z1180,Z1180⟩,⟨(R u101 Z1936 101),Z5276,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2664,(R (R Z6886 u6 6) u70 70),Z2664,Z2664⟩⟩,⟨⟨Z631,Z3563,Z631,Z631⟩,⟨(R u27 Z1363 27),Z4540,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2188,Z5443,Z2188,Z2188⟩,⟨Z2792,(R (R (R Z6974 u6 6) u70 70) u104 104),Z2792,Z2792⟩⟩,⟨⟨Z781,Z3746,Z781,Z781⟩,⟨Z1517,Z5057,Z1517,Z1517⟩,⟨Z2354,Z5693,Z2354,Z2354⟩,⟨(R u57 Z2917 57),(R Z7110 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3176,(R Z7688 u94 94),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1002,Z4116,Z1002,Z1002⟩,⟨Z1801,Z5161,Z1801,Z1801⟩,⟨Z2583,(R (R (R Z6070 u6 6) u70 70) u104 104),Z2583,Z2583⟩⟩,⟨⟨Z481,Z3321,Z481,Z481⟩,⟨(R u8 Z1207 8),Z4360,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z1996 101),Z5328,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2683,(R (R Z6905 u6 6) u70 70),Z2683,Z2683⟩⟩,⟨⟨Z672,Z3602,Z672,Z672⟩,⟨(R u91 Z1390 91),Z4584,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2255 108),Z5494,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2815,(R (R Z6992 u6 6) u70 70),Z2815,Z2815⟩⟩,⟨⟨Z819,Z3784,Z819,Z819⟩,⟨(R u27 Z1571 27),Z5076,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2385,Z5759,Z2385,Z2385⟩,⟨(R u121 Z2942 121),Z7165,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3207 u94 94),(R (R Z7807 u64 64) u104 104),(R u65 Z130 65)⟩,⟨(R Z1040 u68 68),Z4176,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u4 Z1834 4),Z5180,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2615,(R (R (R Z6100 u6 6) u64 64) u70 70),Z2615,Z2615⟩⟩,⟨⟨Z509,Z3390,Z509,Z509⟩,⟨Z1234,Z4420,Z1234,Z1234⟩,⟨(R u121 Z2100 121),Z5362,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u37 Z2703 37),(R (R Z6923 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z719 u70 70),Z3644,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u91 Z1423 91),Z4640,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2273 108),Z5574,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2858,(R (R (R Z7011 u6 6) u70 70) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z885,Z3824,Z885,Z885⟩,⟨(R Z1629 u64 64),Z5095,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2432,Z5780,Z2432,Z2432⟩,⟨(R u121 Z2975 121),Z7303,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3251,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1122 85),Z4240,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1890 101),Z5205,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2648,(R Z6496 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z560,Z3458,Z560,Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4476,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2145 108),Z5401,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2764,(R (R Z6943 u6 6) u70 70),Z2764,Z2764⟩⟩,⟨⟨Z757,Z3703,Z757,Z757⟩,⟨(R Z1496 u94 94),Z4692,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u101 Z2313 101),Z5673,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2887,(R (R (R Z7033 u6 6) u64 64) u70 70),Z2887,Z2887⟩⟩,⟨⟨Z920,Z3863,Z920,Z920⟩,⟨(R Z1658 u94 94),Z5114,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u108 Z2474 108),Z5821,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3052,(R (R Z7467 u64 64) u104 104),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3132 121),Z7650,(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4060,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1759,Z5141,Z1759,Z1759⟩,⟨Z2565,(R (R Z6046 u6 6) u70 70),Z2565,Z2565⟩⟩,⟨⟨(R u65 Z437 65),Z3306,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1184,Z4316,Z1184,Z1184⟩,⟨Z1958,Z5292,Z1958,Z1958⟩,⟨Z2668,(R (R Z6891 u6 6) u70 70),Z2668,Z2668⟩⟩,⟨⟨Z643,Z3569,Z643,Z643⟩,⟨(R u27 Z1377 27),Z4556,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2197 108),Z5464,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2797,(R (R Z6979 u6 6) u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u8 Z786 8),Z3752,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1524,Z5063,Z1524,Z1524⟩,⟨Z2368,Z5699,Z2368,Z2368⟩,⟨(R u57 Z2929 57),(R Z7118 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3181 u64 64),(R Z7742 u104 104),(R u65 Z69 65)⟩,⟨Z1011,Z4128,Z1011,Z1011⟩,⟨Z1814,Z5165,Z1814,Z1814⟩,⟨Z2587,(R (R Z6080 u6 6) u70 70),Z2587,Z2587⟩⟩,⟨⟨Z488,Z3337,Z488,Z488⟩,⟨(R u8 Z1213 8),Z4380,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z2000 101),Z5341,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2687,(R (R (R Z6909 u6 6) u70 70) u104 104),Z2687,Z2687⟩⟩,⟨⟨Z678,Z3614,Z678,Z678⟩,⟨(R u27 Z1395 27),Z4596,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2260 108),Z5503,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2827,(R (R Z6997 u6 6) u70 70),Z2827,Z2827⟩⟩,⟨⟨Z826,Z3792,Z826,Z826⟩,⟨(R u91 Z1585 91),Z5082,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2390,Z5767,Z2390,Z2390⟩,⟨(R u57 Z2947 57),Z7205,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3211,(R Z7813 u104 104),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u85 Z1073 85),Z4184,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u108 Z1852 108),Z5184,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2623,Z6332,Z2623,Z2623⟩⟩,⟨⟨(R u27 Z518 27),Z3417,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1242,Z4432,Z1242,Z1242⟩,⟨Z2117,Z5376,Z2117,Z2117⟩,⟨(R u37 Z2714 37),(R (R Z6928 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z724,Z3651,Z724,Z724⟩,⟨(R u91 Z1427 91),Z4652,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2278 37),Z5613,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2863,(R (R (R (R Z7015 u6 6) u64 64) u70 70) u104 104),Z2863,Z2863⟩⟩,⟨⟨Z898,Z3832,Z898,Z898⟩,⟨Z1640,Z5099,Z1640,Z1640⟩,⟨Z2437,Z5785,Z2437,Z2437⟩,⟨(R u121 Z2979 121),(R Z7349 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3260,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R (R Z1147 u70 70) u94 94),Z4252,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨(R u101 Z1895 101),Z5219,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2652,Z6556,Z2652,Z2652⟩⟩,⟨⟨(R u4 Z579 4),Z3493,(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1324,Z4492,Z1324,Z1324⟩,⟨Z2152,Z5406,Z2152,Z2152⟩,⟨Z2771,(R (R (R Z6948 u6 6) u70 70) u94 94),Z2771,Z2771⟩⟩,⟨⟨Z761,Z3713,Z761,Z761⟩,⟨Z1504,Z4708,Z1504,Z1504⟩,⟨(R u101 Z2322 101),Z5677,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2894,Z7037,Z2894,Z2894⟩⟩,⟨⟨Z926,Z3873,Z926,Z926⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5120,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2488,Z5844,Z2488,Z2488⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7488 u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u108 Z3095 108),Z7510,(R u1 Z7 1)⟩,⟨Z931,Z3879,Z931,Z931⟩,⟨Z1712,Z5126,Z1712,Z1712⟩,⟨(R u121 Z2529 121),Z5857,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u8 Z362 8),Z3293,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1168,Z4272,Z1168,Z1168⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5251,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2657,(R Z6614 u104 104),Z2657,Z2657⟩⟩,⟨⟨Z603,Z3510,Z603,Z603⟩,⟨Z1348,Z4512,Z1348,Z1348⟩,⟨(R u108 Z2158 108),Z5412,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2778,(R (R Z6954 u6 6) u70 70),Z2778,Z2778⟩⟩,⟨⟨Z772,Z3721,Z772,Z772⟩,⟨Z1509,Z4728,Z1509,Z1509⟩,⟨Z2342,Z5686,Z2342,Z2342⟩,⟨(R Z2906 u104 104),(R Z7074 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z3143 121),(R Z7663 u104 104),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z4080,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1765,Z5152,Z1765,Z1765⟩,⟨Z2574,(R (R (R Z6058 u6 6) u70 70) u94 94),Z2574,Z2574⟩⟩,⟨⟨Z455,Z3312,Z455,Z455⟩,⟨(R u85 Z1190 85),Z4332,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1969 37),Z5315,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2673,(R (R Z6897 u6 6) u70 70),Z2673,Z2673⟩⟩,⟨⟨Z663,Z3578,Z663,Z663⟩,⟨(R u91 Z1382 91),Z4565,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2205 108),Z5472,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z2804,(R (R (R (R Z6984 u6 6) u70 70) u94 94) u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z795 8),Z3758,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1558 27),Z5069,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2377,Z5706,Z2377,Z2377⟩,⟨(R u121 Z2934 121),Z7133,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3187,Z7755,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1028,Z4148,Z1028,Z1028⟩,⟨Z1821,Z5173,Z1821,Z1821⟩,⟨Z2592,(R (R Z6090 u6 6) u70 70),Z2592,Z2592⟩⟩,⟨⟨Z499,Z3353,Z499,Z499⟩,⟨(R u8 Z1220 8),Z4396,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2032,Z5354,Z2032,Z2032⟩,⟨Z2693,(R (R Z6915 u6 6) u70 70),Z2693,Z2693⟩⟩,⟨⟨Z690,Z3632,Z690,Z690⟩,⟨(R u27 Z1400 27),Z4616,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2265 108),Z5518,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z2841,(R (R Z7003 u6 6) u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z833 1),Z3813,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1596 91),Z5087,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2406,Z5772,Z2406,Z2406⟩,⟨(R u57 Z2952 57),(R Z7267 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z3236 u64 64),(R Z7847 u64 64),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4204,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1876 37),Z5190,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2639,Z6454,Z2639,Z2639⟩⟩,⟨⟨(R u91 Z546 91),Z3437,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1251 u72 72),Z4452,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2135,Z5381,Z2135,Z2135⟩,⟨(R u101 Z2738 101),(R (R (R Z6935 u6 6) u70 70) u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z737,Z3668,Z737,Z737⟩,⟨Z1447,Z4667,Z1447,Z1447⟩,⟨(R u37 Z2294 37),Z5639,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2872,(R (R (R Z7026 u6 6) u64 64) u70 70),Z2872,Z2872⟩⟩,⟨⟨Z907,Z3841,Z907,Z907⟩,⟨Z1651,Z5105,Z1651,Z1651⟩,⟨(R (R Z2461 u44 44) u64 64),Z5799,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7440 u94 94),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3100,(R Z7543 u104 104),(R u1 Z13 1)⟩,⟨Z935,Z3883,Z935,Z935⟩,⟨Z1735,Z5131,Z1735,Z1735⟩,⟨Z2553,(R (R Z6030 u6 6) u70 70),Z2553,Z2553⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3299,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨(R u85 Z1176 85),Z4288,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1910 37),Z5257,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2661,Z6676,Z2661,Z2661⟩⟩,⟨⟨(R Z612 u68 68),Z3539,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1356 u94 94),Z4528,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2168,Z5439,Z2168,Z2168⟩,⟨Z2786,(R (R (R Z6971 u6 6) u70 70) u94 94),Z2786,Z2786⟩⟩,⟨⟨Z776,Z3742,Z776,Z776⟩,⟨Z1513,Z4964,Z1513,Z1513⟩,⟨Z2350,Z5690,Z2350,Z2350⟩,⟨(R Z2911 u104 104),Z7083,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩⟩,⟨⟨⟨Z35,Z3155,Z7680,Z35⟩,⟨Z985,Z4104,Z985,Z985⟩,⟨Z1791,Z5156,Z1791,Z1791⟩,⟨Z2580,(R (R Z6066 u6 6) u70 70),Z2580,Z2580⟩⟩,⟨⟨Z475,Z3316,Z475,Z475⟩,⟨Z1201,Z4348,Z1201,Z1201⟩,⟨(R u37 Z1973 37),Z5323,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2679,(R (R Z6901 u6 6) u70 70),Z2679,Z2679⟩⟩,⟨⟨(R Z669 u69 69),Z3593,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1387 91),Z4576,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2252 108),Z5487,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2811,(R (R (R Z6989 u6 6) u70 70) u94 94),Z2811,Z2811⟩⟩,⟨⟨Z809,Z3763,Z809,Z809⟩,⟨(R u27 Z1565 27),Z5073,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2381,Z5743,Z2381,Z2381⟩,⟨(R u121 Z2939 121),Z7158,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3198,Z7789,(R u65 Z126 65)⟩,⟨Z1037,Z4164,Z1037,Z1037⟩,⟨(R u4 Z1828 4),Z5177,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2604,(R (R Z6095 u6 6) u70 70),Z2604,Z2604⟩⟩,⟨⟨Z506,Z3384,Z506,Z506⟩,⟨Z1229,Z4408,Z1229,Z1229⟩,⟨Z2086,Z5359,Z2086,Z2086⟩,⟨Z2698,(R (R Z6920 u6 6) u70 70),Z2698,Z2698⟩⟩,⟨⟨Z704,Z3639,Z704,Z704⟩,⟨(R u27 Z1404 27),Z4628,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2270 108),Z5548,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2855,(R (R Z7007 u6 6) u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z3818,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1606,Z5091,Z1606,Z1606⟩,⟨Z2429,Z5776,Z2429,Z2429⟩,⟨(R u57 Z2956 57),(R Z7282 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨Z343,Z3245,Z343,Z343⟩,⟨Z1108,Z4220,Z1108,Z1108⟩,⟨(R u37 Z1885 37),Z5199,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2645,Z6482,Z2645,Z2645⟩⟩,⟨⟨(R u91 Z555 91),Z3446,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4464,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2140 u44 44),Z5397,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6940 u6 6) u70 70),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z753,Z3691,Z753,Z753⟩,⟨(R Z1473 u21 21),Z4680,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2307 101),Z5668,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z2884 u64 64),(R (R (R Z7030 u6 6) u64 64) u70 70),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z914,Z3860,Z914,Z914⟩,⟨(R Z1655 u94 94),Z5109,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u108 Z2468 108),Z5812,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7463 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z3111 57),(R Z7644 u104 104),(R u1 Z18 1)⟩,⟨(R u27 Z951 27),Z3898,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1752,Z5135,Z1752,Z1752⟩,⟨Z2558,(R (R Z6040 u6 6) u70 70),Z2558,Z2558⟩⟩,⟨⟨(R u1 Z415 1),Z3303,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1181,Z4304,Z1181,Z1181⟩,⟨(R u101 Z1937 101),Z5278,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2665,(R (R Z6887 u6 6) u70 70),Z2665,Z2665⟩⟩,⟨⟨Z639,Z3564,Z639,Z639⟩,⟨(R u27 Z1371 27),Z4544,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2193 u44 44),Z5447,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2794,(R (R Z6976 u6 6) u70 70),Z2794,Z2794⟩⟩,⟨⟨(R u8 Z782 8),Z3747,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1518,Z5058,Z1518,Z1518⟩,⟨Z2355,Z5694,Z2355,Z2355⟩,⟨(R u57 Z2923 57),Z7112,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3178,(R Z7719 u94 94),(R u1 Z43 1)⟩,⟨(R u4 Z1005 4),Z4120,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1811,Z5162,Z1811,Z1811⟩,⟨Z2584,(R (R (R Z6071 u6 6) u70 70) u104 104),Z2584,Z2584⟩⟩,⟨⟨Z482,Z3325,Z482,Z482⟩,⟨Z1208,Z4364,Z1208,Z1208⟩,⟨(R u101 Z1997 101),Z5330,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2684,(R (R (R Z6906 u6 6) u70 70) u94 94),Z2684,Z2684⟩⟩,⟨⟨Z674,Z3603,Z674,Z674⟩,⟨(R u91 Z1391 91),Z4585,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2256 108),Z5496,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2817,(R (R (R Z6993 u6 6) u70 70) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z822,Z3786,Z822,Z822⟩,⟨(R u27 Z1572 27),Z5078,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2386,Z5760,Z2386,Z2386⟩,⟨(R u121 Z2943 121),Z7176,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z3208 u94 94),(R Z7810 u104 104),(R Z139 u68 68)⟩,⟨(R Z1041 u68 68),Z4180,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u4 Z1837 4),Z5181,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2616,Z6122,Z2616,Z2616⟩⟩,⟨⟨Z510,Z3412,Z510,Z510⟩,⟨Z1236,Z4424,Z1236,Z1236⟩,⟨(R u121 Z2102 121),Z5369,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u37 Z2706 37),(R (R (R Z6924 u6 6) u70 70) u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z3645,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u91 Z1424 91),Z4643,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2274 108),Z5587,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2859,(R (R (R Z7012 u6 6) u70 70) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z894,Z3828,Z894,Z894⟩,⟨(R Z1630 u64 64),Z5096,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2433,Z5781,Z2433,Z2433⟩,⟨(R u121 Z2976 121),(R Z7335 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3257,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1125 85),Z4244,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1891 101),Z5212,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2649,(R Z6528 u94 94),Z2649,Z2649⟩⟩,⟨⟨Z565,Z3488,Z565,Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4480,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2147 108),Z5403,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2766,(R (R Z6944 u6 6) u70 70),Z2766,Z2766⟩⟩,⟨⟨Z758,Z3707,Z758,Z758⟩,⟨Z1501,Z4696,Z1501,Z1501⟩,⟨(R u101 Z2316 101),Z5674,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2889,(R (R Z7034 u6 6) u70 70),Z2889,Z2889⟩⟩,⟨⟨Z922,Z3864,Z922,Z922⟩,⟨Z1659,Z5115,Z1659,Z1659⟩,⟨Z2477,Z5824,Z2477,Z2477⟩,⟨(R (R Z3073 u44 44) u64 64),Z7474,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3136 121),(R Z7652 u104 104),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),Z4064,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1760,Z5148,Z1760,Z1760⟩,⟨Z2568,(R (R Z6053 u6 6) u70 70),Z2568,Z2568⟩⟩,⟨⟨(R u65 Z441 65),Z3308,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1186 85),Z4319,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1959 37),Z5296,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2669,(R (R Z6892 u6 6) u70 70),Z2669,Z2669⟩⟩,⟨⟨Z647,Z3570,Z647,Z647⟩,⟨(R u91 Z1378 91),Z4560,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2198 108),Z5465,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2800,(R (R Z6980 u6 6) u70 70),Z2800,Z2800⟩⟩,⟨⟨Z787,Z3753,Z787,Z787⟩,⟨Z1525,Z5064,Z1525,Z1525⟩,⟨Z2371,Z5700,Z2371,Z2371⟩,⟨(R u121 Z2930 121),(R Z7119 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3182 u64 64),(R Z7743 u104 104),(R u65 Z70 65)⟩,⟨Z1016,Z4132,Z1016,Z1016⟩,⟨Z1815,Z5168,Z1815,Z1815⟩,⟨Z2588,(R (R Z6082 u6 6) u70 70),Z2588,Z2588⟩⟩,⟨⟨Z491,Z3339,Z491,Z491⟩,⟨(R u8 Z1215 8),Z4384,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2028,Z5342,Z2028,Z2028⟩,⟨Z2688,(R (R Z6911 u6 6) u70 70),Z2688,Z2688⟩⟩,⟨⟨Z681,Z3615,Z681,Z681⟩,⟨(R u27 Z1396 27),Z4600,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2261 108),Z5504,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2829,(R (R Z6998 u6 6) u70 70),Z2829,Z2829⟩⟩,⟨⟨(R Z827 u72 72),Z3794,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1586 91),Z5083,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2392,Z5768,Z2392,Z2392⟩,⟨(R u57 Z2948 57),(R Z7230 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3225,(R Z7836 u64 64),(R u8 (R u4 Z160 4) 8)⟩,⟨(R u85 Z1077 85),Z4188,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u108 Z1858 108),Z5185,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2626,Z6336,Z2626,Z2626⟩⟩,⟨⟨(R u27 Z522 27),Z3432,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1245,Z4436,Z1245,Z1245⟩,⟨Z2122,Z5377,Z2122,Z2122⟩,⟨(R u101 Z2729 101),(R (R Z6929 u6 6) u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z725,Z3661,Z725,Z725⟩,⟨(R u91 Z1428 91),Z4656,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2285 37),Z5615,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2865,(R (R Z7022 u6 6) u70 70),Z2865,Z2865⟩⟩,⟨⟨Z901,Z3833,Z901,Z901⟩,⟨Z1641,Z5100,Z1641,Z1641⟩,⟨Z2439,Z5786,Z2439,Z2439⟩,⟨(R u121 Z2980 121),(R Z7371 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),Z3262,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1148,Z4256,Z1148,Z1148⟩,⟨(R u101 Z1896 101),Z5221,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2653,Z6560,Z2653,Z2653⟩⟩,⟨⟨(R Z588 u44 44),Z3495,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1329,Z4496,Z1329,Z1329⟩,⟨(R u108 Z2154 108),Z5407,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2774,(R (R Z6949 u6 6) u70 70),Z2774,Z2774⟩⟩,⟨⟨Z764,Z3715,Z764,Z764⟩,⟨Z1505,Z4712,Z1505,Z1505⟩,⟨Z2325,Z5678,Z2325,Z2325⟩,⟨Z2896,(R Z7042 u94 94),Z2896,Z2896⟩⟩,⟨⟨Z927,Z3874,Z927,Z927⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5121,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u57 Z2490 57),Z5849,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3089,Z7502,Z3089,Z3089⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3096,Z7522,(R u1 Z9 1)⟩,⟨Z932,Z3880,Z932,Z932⟩,⟨Z1726,Z5127,Z1726,Z1726⟩,⟨Z2537,Z5860,Z2537,Z2537⟩⟩,⟨⟨(R u8 Z363 8),Z3294,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1170 u21 21),Z4276,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1906 37),Z5254,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2658,(R Z6616 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u108 Z604 108),Z3512,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1353,Z4516,Z1353,Z1353⟩,⟨(R u108 Z2159 108),Z5415,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2779,(R (R Z6955 u6 6) u70 70),Z2779,Z2779⟩⟩,⟨⟨Z773,Z3722,Z773,Z773⟩,⟨Z1510,Z4731,Z1510,Z1510⟩,⟨Z2345,Z5687,Z2345,Z2345⟩,⟨(R Z2908 u104 104),Z7076,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z3144 121),(R Z7664 u104 104),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),Z4084,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1773,Z5153,Z1773,Z1773⟩,⟨Z2577,(R (R (R Z6060 u6 6) u70 70) u94 94),Z2577,Z2577⟩⟩,⟨⟨Z459,Z3313,Z459,Z459⟩,⟨Z1193,Z4336,Z1193,Z1193⟩,⟨(R u37 Z1970 37),Z5317,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2675,(R (R Z6898 u6 6) u70 70),Z2675,Z2675⟩⟩,⟨⟨(R Z665 u69 69),Z3579,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1383 91),Z4568,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2222,Z5474,Z2222,Z2222⟩,⟨Z2805,(R (R (R Z6986 u6 6) u70 70) u94 94),Z2805,Z2805⟩⟩,⟨⟨(R u8 Z797 8),Z3759,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1559 27),Z5070,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2378,Z5710,Z2378,Z2378⟩,⟨(R u121 Z2935 121),Z7135,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3192,(R Z7765 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1030,Z4152,Z1030,Z1030⟩,⟨(R u4 Z1822 4),Z5174,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2593,(R (R Z6092 u6 6) u70 70),Z2593,Z2593⟩⟩,⟨⟨Z501,Z3357,Z501,Z501⟩,⟨(R u8 Z1221 8),Z4400,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2064,Z5356,Z2064,Z2064⟩,⟨Z2694,(R (R (R Z6916 u6 6) u64 64) u70 70),Z2694,Z2694⟩⟩,⟨⟨(R Z697 u6 6),Z3633,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u27 Z1401 27),Z4620,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2267 108),Z5525,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z2850,(R (R Z7004 u6 6) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z859 65),Z3814,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),Z5088,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2418,Z5773,Z2418,Z2418⟩,⟨(R u57 Z2953 57),(R Z7269 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨Z300,Z3239,Z7849,Z300⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4208,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1879 37),Z5191,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2641,Z6456,Z2641,Z2641⟩⟩,⟨⟨(R u91 Z548 91),Z3441,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1252 u72 72),Z4453,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2137,Z5383,Z2137,Z2137⟩,⟨(R u101 Z2740 101),(R (R Z6936 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z739,Z3670,Z739,Z739⟩,⟨Z1450,Z4668,Z1450,Z1450⟩,⟨(R u37 Z2296 37),Z5642,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2875,(R (R Z7027 u6 6) u70 70),Z2875,Z2875⟩⟩,⟨⟨Z908,Z3854,Z908,Z908⟩,⟨Z1652,Z5106,Z1652,Z1652⟩,⟨(R u108 Z2462 108),Z5800,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7445 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3105,(R Z7544 u104 104),(R u1 Z15 1)⟩,⟨Z936,Z3884,Z936,Z936⟩,⟨Z1736,Z5132,Z1736,Z1736⟩,⟨Z2554,(R (R Z6032 u6 6) u70 70),Z2554,Z2554⟩⟩,⟨⟨(R u8 Z373 8),Z3300,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u85 Z1177 85),Z4292,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1911 37),Z5271,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2662,(R (R Z6884 u6 6) u70 70),Z2662,Z2662⟩⟩,⟨⟨Z618,Z3543,Z618,Z618⟩,⟨Z1357,Z4532,Z1357,Z1357⟩,⟨Z2170,Z5440,Z2170,Z2170⟩,⟨Z2790,(R (R Z6972 u6 6) u70 70),Z2790,Z2790⟩⟩,⟨⟨Z777,Z3743,Z777,Z777⟩,⟨Z1514,Z4988,Z1514,Z1514⟩,⟨Z2351,Z5691,Z2351,Z2351⟩,⟨(R u57 Z2915 57),(R Z7087 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3158,Z7682,(R u4 (R u1 Z37 1) 4)⟩,⟨Z989,Z4108,Z989,Z989⟩,⟨Z1798,Z5158,Z1798,Z1798⟩,⟨Z2581,(R (R Z6068 u6 6) u70 70),Z2581,Z2581⟩⟩,⟨⟨Z478,Z3317,Z478,Z478⟩,⟨Z1202,Z4352,Z1202,Z1202⟩,⟨(R u37 Z1974 37),Z5324,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2680,(R (R Z6902 u6 6) u70 70),Z2680,Z2680⟩⟩,⟨⟨(R Z670 u69 69),Z3596,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1388 91),Z4580,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2253 108),Z5490,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2812,(R (R (R Z6990 u6 6) u70 70) u94 94),Z2812,Z2812⟩⟩,⟨⟨Z813,Z3776,Z813,Z813⟩,⟨(R u27 Z1566 27),Z5074,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2382,Z5757,Z2382,Z2382⟩,⟨(R u121 Z2940 121),Z7160,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3201,(R Z7803 u104 104),(R u65 Z127 65)⟩,⟨(R Z1038 u68 68),Z4168,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1830,Z5178,Z1830,Z1830⟩,⟨Z2606,(R (R Z6096 u6 6) u70 70),Z2606,Z2606⟩⟩,⟨⟨Z507,Z3386,Z507,Z507⟩,⟨Z1231,Z4412,Z1231,Z1231⟩,⟨(R u121 Z2093 121),Z5360,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2699,(R (R (R Z6921 u6 6) u70 70) u94 94),Z2699,Z2699⟩⟩,⟨⟨Z710,Z3641,Z710,Z710⟩,⟨(R u91 Z1421 91),Z4632,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2271 108),Z5550,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2856,(R (R (R Z7008 u6 6) u64 64) u70 70),Z2856,Z2856⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z3820,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1617,Z5092,Z1617,Z1617⟩,⟨Z2430,Z5778,Z2430,Z2430⟩,⟨(R u121 Z2973 121),(R Z7296 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨Z345,Z3246,Z345,Z345⟩,⟨Z1110,Z4228,Z1110,Z1110⟩,⟨(R u37 Z1888 37),Z5201,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2646,Z6486,Z2646,Z2646⟩⟩,⟨⟨(R u91 Z557 91),Z3447,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4468,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2143 u44 44),Z5398,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2753,(R (R Z6941 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨Z754,Z3692,Z754,Z754⟩,⟨(R u85 Z1487 85),Z4684,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2310 101),Z5670,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z2885 u64 64),(R (R Z7031 u6 6) u70 70),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z916,Z3861,Z916,Z916⟩,⟨(R Z1656 u94 94),Z5112,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2471,Z5814,Z2471,Z2471⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7464 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z3112 57),Z7648,(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z3922,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1755,Z5136,Z1755,Z1755⟩,⟨Z2560,(R (R Z6042 u6 6) u70 70),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z417 1),Z3304,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1182,Z4308,Z1182,Z1182⟩,⟨(R u101 Z1939 101),Z5282,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2666,(R (R Z6889 u6 6) u70 70),Z2666,Z2666⟩⟩,⟨⟨Z640,Z3566,Z640,Z640⟩,⟨(R u27 Z1372 27),Z4548,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2194 u44 44),Z5450,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨Z2795,(R (R Z6977 u6 6) u70 70),Z2795,Z2795⟩⟩,⟨⟨Z784,Z3749,Z784,Z784⟩,⟨Z1519,Z5059,Z1519,Z1519⟩,⟨Z2361,Z5695,Z2361,Z2361⟩,⟨(R u57 Z2924 57),Z7114,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3179 u64 64),(R Z7733 u104 104),(R u1 Z44 1)⟩,⟨(R u4 Z1006 4),Z4123,(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z1812,Z5163,Z1812,Z1812⟩,⟨Z2585,(R (R (R Z6072 u6 6) u70 70) u104 104),Z2585,Z2585⟩⟩,⟨⟨Z484,Z3326,Z484,Z484⟩,⟨(R u8 Z1209 8),Z4368,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1998 101),Z5334,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2685,(R (R Z6907 u6 6) u70 70),Z2685,Z2685⟩⟩,⟨⟨Z675,Z3604,Z675,Z675⟩,⟨(R u91 Z1392 91),Z4587,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2258 108),Z5499,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z2819,(R (R Z6995 u6 6) u70 70),Z2819,Z2819⟩⟩,⟨⟨(R Z824 u72 72),Z3787,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1580 91),Z5079,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2388,Z5764,Z2388,Z2388⟩,⟨(R u121 Z2945 121),(R Z7180 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),(R Z3209 u94 94),(R (R Z7811 u64 64) u104 104),(R u8 (R u4 Z147 4) 8)⟩,⟨(R u85 Z1069 85),Z4181,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u108 Z1846 108),Z5182,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2618,(R Z6138 u104 104),Z2618,Z2618⟩⟩,⟨⟨Z511,Z3413,Z511,Z511⟩,⟨Z1238,Z4428,Z1238,Z1238⟩,⟨(R u121 Z2106 121),Z5373,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u37 Z2708 37),(R (R Z6926 u6 6) u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z3647,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u91 Z1425 91),Z4644,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2275 108),Z5610,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z2860,(R (R (R Z7013 u6 6) u70 70) u104 104),Z2860,Z2860⟩⟩,⟨⟨Z896,Z3829,Z896,Z896⟩,⟨(R Z1631 u64 64),Z5097,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2434,Z5782,Z2434,Z2434⟩,⟨(R u121 Z2977 121),Z7337,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3258,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1128 85),Z4248,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1892 101),Z5214,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2650,(R Z6538 u104 104),Z2650,Z2650⟩⟩,⟨⟨(R u4 Z567 4),Z3489,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1307,Z4484,Z1307,Z1307⟩,⟨Z2148,Z5404,Z2148,Z2148⟩,⟨Z2767,(R (R (R Z6945 u6 6) u64 64) u70 70),Z2767,Z2767⟩⟩,⟨⟨Z759,Z3708,Z759,Z759⟩,⟨Z1502,Z4700,Z1502,Z1502⟩,⟨(R u101 Z2317 101),Z5675,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2890,(R (R (R Z7035 u6 6) u64 64) u70 70),Z2890,Z2890⟩⟩,⟨⟨Z923,Z3866,Z923,Z923⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5116,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2480 108),Z5839,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7475,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3137 121),Z7657,(R u65 Z25 65)⟩,⟨(R u91 Z970 91),Z4068,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1761,Z5149,Z1761,Z1761⟩,⟨Z2570,(R (R Z6054 u6 6) u70 70),Z2570,Z2570⟩⟩,⟨⟨(R u65 Z443 65),Z3309,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1187 85),Z4320,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1960 37),Z5299,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2670,(R (R (R Z6893 u6 6) u70 70) u104 104),Z2670,Z2670⟩⟩,⟨⟨Z654,Z3572,Z654,Z654⟩,⟨(R u91 Z1379 91),Z4561,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2200 108),Z5466,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z2801,(R (R (R Z6981 u6 6) u64 64) u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u8 Z791 8),Z3754,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1526,Z5065,Z1526,Z1526⟩,⟨Z2374,Z5702,Z2374,Z2374⟩,⟨(R u121 Z2931 121),(R Z7122 u94 94),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3183,(R Z7744 u104 104),(R u65 Z71 65)⟩,⟨Z1019,Z4136,Z1019,Z1019⟩,⟨Z1817,Z5169,Z1817,Z1817⟩,⟨Z2589,(R (R Z6084 u6 6) u70 70),Z2589,Z2589⟩⟩,⟨⟨Z492,Z3341,Z492,Z492⟩,⟨(R u8 Z1217 8),Z4388,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u8 Z2029 8),Z5345,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2689,(R (R Z6912 u6 6) u70 70),Z2689,Z2689⟩⟩,⟨⟨Z683,Z3616,Z683,Z683⟩,⟨(R u27 Z1397 27),Z4604,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),Z5506,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z2830,(R (R Z6999 u6 6) u70 70),Z2830,Z2830⟩⟩,⟨⟨(R Z828 u72 72),Z3799,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1590 91),Z5084,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2401,Z5769,Z2401,Z2401⟩,⟨(R u57 Z2949 57),Z7232,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3231,Z7837,(R u4 Z161 4)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4192,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5187,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2627,Z6344,Z2627,Z2627⟩⟩,⟨⟨(R u27 Z531 27),Z3433,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1248 u72 72),Z4440,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2124,Z5378,Z2124,Z2124⟩,⟨(R u101 Z2732 101),(R (R Z6930 u6 6) u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z728,Z3663,Z728,Z728⟩,⟨(R u91 Z1429 91),Z4659,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2287 37),Z5616,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2866,(R (R Z7023 u6 6) u70 70),Z2866,Z2866⟩⟩,⟨⟨Z904,Z3835,Z904,Z904⟩,⟨Z1642,Z5101,Z1642,Z1642⟩,⟨Z2450,Z5787,Z2450,Z2450⟩,⟨(R u121 Z2981 121),Z7384,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z359 4) 8),Z3263,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1155,Z4260,Z1155,Z1155⟩,⟨(R u101 Z1898 101),Z5248,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2654,(R Z6572 u104 104),Z2654,Z2654⟩⟩,⟨⟨Z592,Z3496,Z592,Z592⟩,⟨Z1330,Z4500,Z1330,Z1330⟩,⟨(R u108 Z2155 108),Z5408,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2775,(R (R Z6950 u6 6) u70 70),Z2775,Z2775⟩⟩,⟨⟨Z765,Z3716,Z765,Z765⟩,⟨Z1506,Z4716,Z1506,Z1506⟩,⟨Z2329,Z5679,Z2329,Z2329⟩,⟨Z2898,Z7047,Z2898,Z2898⟩⟩,⟨⟨Z928,Z3875,Z928,Z928⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5123,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2493 57),Z5850,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u108 Z3090 108),Z7503,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35474 ok35474)
