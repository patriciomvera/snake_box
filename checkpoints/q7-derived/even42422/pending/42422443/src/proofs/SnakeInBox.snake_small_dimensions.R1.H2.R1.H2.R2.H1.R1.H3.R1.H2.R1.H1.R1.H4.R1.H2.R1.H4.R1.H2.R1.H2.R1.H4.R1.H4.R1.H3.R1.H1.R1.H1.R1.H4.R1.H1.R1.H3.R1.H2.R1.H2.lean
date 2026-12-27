import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s23580 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026927928028200990) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 98417028366348) (lf 15503515783) (lf 15503515783)) (node (lf 14967038103) (lf 655396) (lf 14967038103) (lf 14967038103)) (lf 141304359002361)) (node (node (lf 147336437276682) (lf 1117002671837872200) (lf 147336437276682) (lf 147336437276682)) (node (lf 1564839) (lf 9126903816) (lf 1564839) (lf 1564839)) (lf 9371954918370892693662) (lf 3326241)) (node (node (lf 10330428896601853558792) (lf 131953878761530) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228243487) (lf 7248330764) (lf 4228243487) (lf 4228243487)) (lf 1639378441399517284) (lf 3178845)) (node (node (lf 122608365592719) (lf 9371846801737359360040) (lf 122608365592719) (lf 122608365592719)) (node (lf 647235) (lf 1153002877057810452) (lf 647235) (lf 647235)) (lf 974935) (lf 85771571191836))) (node (node (node (lf 1597587) (lf 1144021519011135528) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 84670381867034) (lf 1433647) (lf 1433647)) (node (lf 14295834777) (lf 15972810800) (lf 14295834777) (lf 14295834777)) (lf 141303956250817)) (node (node (lf 10738606222) (lf 131955758227542) (lf 10738606222) (lf 10738606222)) (node (lf 8120639513) (lf 8191237149027105013768) (lf 8120639513) (lf 8120639513)) (lf 1859683) (lf 3473717)) (node (node (lf 1269787) (lf 6198817661073102192664) (lf 1269787) (lf 1269787)) (node (lf 70922862583857) (lf 693632413309550606) (lf 70922862583857) (lf 70922862583857)) (lf 8855513644349823500462) (lf 3359079)) (node (node (lf 53330676293657) (lf 9371846808334429126708) (lf 53330676293657) (lf 53330676293657)) (node (lf 1925339) (lf 882790194729222170) (lf 1925339) (lf 1925339)) (lf 8389615707) (lf 16107724944))) (node (node (node (lf 1105927) (lf 1026927929504596020) (lf 1105927) (lf 1105927)) (node (lf 1369129474381430824) (lf 974884) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 745499) (lf 122052099571782) (lf 745499) (lf 745499)) (lf 3178761)) (node (node (lf 46732801155093) (lf 1117019164512288870) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414197357163462682) (lf 9529573388) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 13134604257418382426148) (lf 3408193)) (node (node (lf 15944730714125) (lf 1080956280014962716) (lf 15944730714125) (lf 15944730714125)) (node (lf 581699) (lf 78072573902862) (lf 581699) (lf 581699)) (lf 2007219) (lf 3342703)) (node (node (lf 123708011454621) (lf 1080980472223924296) (lf 123708011454621) (lf 123708011454621)) (node (lf 130856783569038) (lf 882793492458536992) (lf 130856783569038) (lf 130856783569038)) (lf 17249050875) (lf 1026927927625547800))) (node (node (node (lf 92918464454789) (lf 954870336271843392) (lf 92918464454789) (lf 92918464454789)) (node (lf 16443154581) (lf 2023494) (lf 16443154581) (lf 16443154581)) (node (lf 69825498701911) (lf 1153043558988234832) (lf 69825498701911) (lf 69825498701911)) (lf 3375385)) (node (node (lf 5838675991) (lf 864776900026302492) (lf 5838675991) (lf 5838675991)) (node (lf 12953493661) (lf 87965628104716) (lf 12953493661) (lf 12953493661)) (lf 135255434215590) (lf 3195211)) (node (node (lf 17044242358287) (lf 9298185919634883772444) (lf 17044242358287) (lf 17044242358287)) (node (lf 56630151028807) (lf 84672327663636) (lf 56630151028807) (lf 56630151028807)) (lf 7852564533) (lf 3391869)) (node (node (lf 55528894308389) (lf 1135043461646352504) (lf 55528894308389) (lf 55528894308389)) (node (lf 5704818709) (lf 1153009474127659040) (lf 5704818709) (lf 5704818709)) (lf 140203773386943) (lf 1008913529384468508)))) (node (node (node (node (lf 286727) (lf 1144021518340046878) (lf 286727) (lf 286727)) (node (lf 26940786647049) (lf 974860) (lf 26940786647049) (lf 26940786647049)) (node (lf 16711868629) (lf 14898937892) (lf 16711868629) (lf 16711868629)) (lf 141304358969585)) (node (node (lf 9961593097067773902854) (lf 1144024269602144328) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2023591) (lf 666607517010395144) (lf 2023591) (lf 2023591)) (lf 8657838175) (lf 3375401)) (node (node (lf 10268893333) (lf 131954818285640) (lf 10268893333) (lf 10268893333)) (node (lf 12953575599) (lf 655372) (lf 12953575599) (lf 12953575599)) (lf 200119438647396) (lf 3342685)) (node (node (lf 8191210140627843104910) (lf 1080987067146305576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 876611) (lf 1071938082557263892) (lf 876611) (lf 876611)) (lf 2023639) (lf 98965710725172))) (node (node (node (lf 872488965) (lf 963877534318641198) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 1071955127940530202) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16711950489) (lf 107759387852868) (lf 16711950489) (lf 16711950489)) (lf 9482770506747171700928)) (node (node (lf 1812111379) (lf 1026943873429831776) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 1071931485487415304) (lf 16711622837) (lf 16711622837)) (lf 15504023779) (lf 3408183)) (node (node (lf 85232590957988797898440714) (lf 9150395792063801491480) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806492703664705568800) (lf 78070023487502) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 1974510) (lf 3506535)) (node (node (lf 88521357631633) (lf 9298276008120105762874) (lf 88521357631633) (lf 88521357631633)) (node (lf 6376005711) (lf 84669643669530) (lf 6376005711) (lf 6376005711)) (lf 16980599019) (lf 139651064135806))) (node (node (node (lf 4764852231) (lf 1144021519816441908) (lf 4764852231) (lf 4764852231)) (node (lf 417827) (lf 1466416) (lf 417827) (lf 417827)) (node (lf 14967070875) (lf 140746078945350) (lf 14967070875) (lf 14967070875)) (lf 3178765)) (node (node (lf 83418980840616371454885892) (lf 138554572824700) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2056379) (lf 882786895388639244) (lf 2056379) (lf 2056379)) (lf 15369781444) (lf 3178821)) (node (node (lf 2214830101) (lf 1080969474154692636) (lf 2214830101) (lf 2214830101)) (node (lf 1613893) (lf 9530114062) (lf 1613893) (lf 1613893)) (lf 1859795) (lf 3473779)) (node (node (lf 123708011454609) (lf 9371972920119112007752) (lf 123708011454609) (lf 123708011454609)) (node (lf 184723389923400) (lf 87966299324448) (lf 184723389923400) (lf 184723389923400)) (lf 70927023726687) (lf 1116999920173121560))) (node (node (node (lf 110512261243017) (lf 1035935129564659776) (lf 110512261243017) (lf 110512261243017)) (node (lf 466967) (lf 135805658841158) (lf 466967) (lf 466967)) (node (lf 105785658228184424664186958) (lf 130849266565200) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3490073)) (node (node (lf 14429659287) (lf 131951865495580) (lf 14429659287) (lf 14429659287)) (node (lf 16980123805) (lf 5369004044) (lf 16980123805) (lf 16980123805)) (lf 7449976939) (lf 3211601)) (node (node (lf 86441664369572614550798350) (lf 9298275991627431346204) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 98531217821735768226848834) (lf 87970862596116) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16712114389) (lf 3359103)) (node (node (lf 10773348927598900822020) (lf 806225706286743560) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14295916693) (lf 130852622024736) (lf 14295916693) (lf 14295916693)) (lf 9445881518900173848766) (lf 131954482839580)))) (node (node (node (node (lf 1106053) (lf 900827139132686376) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218145800) (lf 12013649934) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15101255833) (lf 13153894448) (lf 15101255833) (lf 15101255833)) (lf 141304358904001)) (node (node (lf 96217938927759) (lf 1035944475614822484) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825639465) (lf 720650709586149384) (lf 3825639465) (lf 3825639465)) (lf 6510223393) (lf 3359023)) (node (node (lf 10805780629) (lf 1117015862554853472) (lf 10805780629) (lf 10805780629)) (node (lf 12819325087) (lf 14898937868) (lf 12819325087) (lf 12819325087)) (lf 61029808201775) (lf 3342687)) (node (node (lf 18144022470681) (lf 1117024660258488360) (lf 18144022470681) (lf 18144022470681)) (node (lf 1679555) (lf 9932996628) (lf 1679555) (lf 1679555)) (lf 1693419988264583224) (lf 109964250185800))) (node (node (node (lf 2483134469) (lf 1116999921649516590) (lf 2483134469) (lf 2483134469)) (node (lf 16040583343) (lf 87968916832288) (lf 16040583343) (lf 16040583343)) (node (lf 1117015867253227672) (lf 13153992772) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 9482761497348356702400)) (node (node (lf 14161191059) (lf 1135030264486920288) (lf 14161191059) (lf 14161191059)) (node (lf 12416524441) (lf 1152996279988125704) (lf 12416524441) (lf 12416524441)) (lf 1876069) (lf 3522871)) (node (node (lf 981871590655615122) (lf 8412724187497681911832) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953575585) (lf 78070694674446) (lf 12953575585) (lf 12953575585)) (lf 958563) (lf 3195245)) (node (node (lf 106113677910161) (lf 1080981571198697536) (lf 106113677910161) (lf 106113677910161)) (node (lf 7449731143) (lf 10335420442) (lf 7449731143) (lf 7449731143)) (lf 17114816731) (lf 878297595049787416))) (node (node (node (lf 10134610055) (lf 963877535123947578) (lf 10134610055) (lf 10134610055)) (node (lf 1466531) (lf 13153894451) (lf 1466531) (lf 1466531)) (node (lf 6510256157) (lf 15972810822) (lf 6510256157) (lf 6510256157)) (lf 3293453)) (node (node (lf 6641530511650192507012) (lf 1144052856904466556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953542813) (lf 81371108376588) (lf 12953542813) (lf 12953542813)) (lf 1892455) (lf 3293509)) (node (node (lf 10805813403) (lf 9371846795140289593372) (lf 10805813403) (lf 10805813403)) (node (lf 11953940565910645915652) (lf 122055320911886) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8389599349) (lf 3408249)) (node (node (lf 8265006124671624773776) (lf 9372081006510169096264) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 102157552558725185994768402) (lf 87966299504672) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 115457138711701987074490430) (lf 878294296783290396))) (node (node (node (lf 7379454317793297612932) (lf 1135014321366990912) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93696104730989123072213014) (lf 974928) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025162911) (lf 130856782774366) (lf 123710025162911) (lf 123710025162911)) (lf 3277083)) (node (node (lf 14429642887) (lf 810740301567524904) (lf 14429642887) (lf 14429642887)) (node (lf 2072733) (lf 393228) (lf 2072733) (lf 2072733)) (lf 8255299691) (lf 3342673)) (node (node (lf 122606352326811) (lf 9150341752166807830558) (lf 122606352326811) (lf 122606352326811)) (node (lf 1646665) (lf 9932406804) (lf 1646665) (lf 1646665)) (lf 16980549813) (lf 3539327)) (node (node (lf 6912548903) (lf 74772159815688) (lf 6912548903) (lf 6912548903)) (node (lf 1098995421161226388) (lf 107756837699620) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70927023841345) (lf 878294296917508126)))) (node (node (node (node (lf 1204359) (lf 131952669949963) (lf 1204359) (lf 1204359)) (node (lf 101166412513416) (lf 81371847065620) (lf 101166412513416) (lf 101166412513416)) (node (lf 15101239497) (lf 7248412720) (lf 15101239497) (lf 15101239497)) (lf 141304224751809)) (node (node (lf 927837191354318991) (lf 1144030866671910996) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4362543129) (lf 9127100424) (lf 4362543129) (lf 4362543129)) (lf 15101321377) (lf 3326257)) (node (node (lf 10805780617) (lf 138554572406908) (lf 10805780617) (lf 10805780617)) (node (lf 17114325151) (lf 666610814874189838) (lf 17114325151) (lf 17114325151)) (lf 140203907735783) (lf 3539297)) (node (node (lf 53330676293663) (lf 9372080988917983051816) (lf 53330676293663) (lf 53330676293663)) (node (lf 1794255) (lf 84667093254170) (lf 1794255) (lf 1794255)) (lf 1153058410315284664) (lf 125357412974692))) (node (node (node (lf 4630814725) (lf 878307492533633076) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 107764152565796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 122058944790596) (lf 1794139) (lf 1794139)) (lf 3416479)) (node (node (lf 29138736029715) (lf 1117018065000661092) (lf 29138736029715) (lf 29138736029715)) (node (lf 1531963) (lf 130851011411976) (lf 1531963) (lf 1531963)) (lf 64328745918533) (lf 3506491)) (node (node (lf 1286173) (lf 8264852999531353325596) (lf 1286173) (lf 1286173)) (node (lf 141300197695649) (lf 107761669537806) (lf 141300197695649) (lf 141300197695649)) (lf 111830139851395718072385586) (lf 3342701)) (node (node (lf 106113677893785) (lf 1080990367291850816) (lf 106113677893785) (lf 106113677893785)) (node (lf 7449731087) (lf 122056126218266) (lf 7449731087) (lf 7449731087)) (lf 8389615725) (lf 900827138058944536))) (node (node (node (lf 9740061028098481635332) (lf 131954483085370) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11363716797751741530148) (lf 12013142086) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1567305452923551772) (lf 1153052355081388102) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 3260687)) (node (node (lf 7822230220957683957892) (lf 131951597060120) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1532061) (lf 84667093172236) (lf 1532061) (lf 1532061)) (lf 13208400238163494748198) (lf 3375433)) (node (node (lf 1302559) (lf 9371909845535072895004) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 5903651739295679725588) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8389566565) (lf 3506553)) (node (node (lf 1368227) (lf 1117024664016584800) (lf 1368227) (lf 1368227)) (node (lf 8043744303020015894674) (lf 999887084515360800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141304358985919) (lf 878307490923020316))) (node (node (node (lf 122891) (lf 1008916280780783688) (lf 122891) (lf 122891)) (node (lf 1515671) (lf 15973376110) (lf 1515671) (lf 1515671)) (lf 9371954918371161194702) (lf 3490079)) (node (node (lf 18143619751945) (lf 131952670801960) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592287) (lf 999906875724562444) (lf 4362592287) (lf 4362592287)) (lf 1958123) (lf 3408215)) (node (node (lf 122606352326799) (lf 1080969474959999016) (lf 122606352326799) (lf 122606352326799)) (node (lf 44535120437257) (lf 81369229738004) (lf 44535120437257) (lf 44535120437257)) (lf 9298276040562678857908) (lf 109964249595915)) (node (node (lf 11342766215) (lf 16577003528) (lf 11342766215) (lf 11342766215)) (node (lf 12618104422856248672278) (lf 5369282596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889590881) (lf 900827138461597726))))) (node (node (node (node (node (lf 155653) (lf 131954482855966) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 122057803939852) (lf 1384489) (lf 1384489)) (node (lf 1108007568553951382) (lf 7248412708) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304359002353)) (node (node (lf 1206980094170578948) (lf 1135017070347386952) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564823) (lf 78074452492296) (lf 1564823) (lf 1564823)) (lf 9371950412022486253726) (lf 3195173)) (node (node (lf 10330428900450345598984) (lf 900825488254632000) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8523341871) (lf 130849266253836) (lf 8523341871) (lf 8523341871)) (lf 200118431989860) (lf 3195229)) (node (node (lf 7010483411371519295630) (lf 8265096200508301541416) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 745551) (lf 999880487445594132) (lf 745551) (lf 745551)) (lf 2040055) (lf 107212853870620))) (node (node (node (lf 1597603) (lf 878307492130979886) (lf 1597603) (lf 1597603)) (node (lf 26941189316623) (lf 84667764465690) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711852185) (lf 17180917808) (lf 16711852185) (lf 16711852185)) (lf 141303956119745)) (node (node (lf 87970662170760) (lf 1117010368419266646) (lf 87970662170760) (lf 87970662170760)) (node (lf 12953526453) (lf 107761266884616) (lf 12953526453) (lf 12953526453)) (lf 6913040483) (lf 3506485)) (node (node (lf 32437673631771) (lf 7379454317788934766616) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737953509409) (lf 720654010402734094) (lf 35737953509409) (lf 35737953509409)) (lf 9372026984762365821102) (lf 3408231)) (node (node (lf 10625756950164884652056) (lf 1135039059573309492) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1053962173398220994) (lf 107762474844186) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8389615675) (lf 136349106503747))) (node (node (node (lf 1006706695) (lf 131954483036212) (lf 1006706695) (lf 1006706695)) (node (lf 167130062790696) (lf 2023460) (lf 167130062790696) (lf 167130062790696)) (node (lf 6376087579) (lf 655430) (lf 6376087579) (lf 6376087579)) (lf 3211529)) (node (node (lf 46732801187861) (lf 1135033563021803622) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564859) (lf 78072573444108) (lf 1564859) (lf 1564859)) (lf 13134604253569890156580) (lf 3440961)) (node (node (lf 1946378261) (lf 9297915703657241051164) (lf 1946378261) (lf 1946378261)) (node (lf 1614019) (lf 1071934784022298638) (lf 1614019) (lf 1614019)) (lf 2056419) (lf 3482023)) (node (node (lf 106113677861009) (lf 9371900862525073948744) (lf 106113677861009) (lf 106113677861009)) (node (lf 53331750412361) (lf 87966299226144) (lf 53331750412361) (lf 53331750412361)) (lf 17249050869) (lf 1035935126880305176))) (node (node (node (lf 92919001391241) (lf 963877535526600768) (lf 92919001391241) (lf 92919001391241)) (node (lf 1098979476296319124) (lf 130849266253875) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690001951) (lf 884816) (lf 53332690001951) (lf 53332690001951)) (lf 3408153)) (node (node (lf 5838725143) (lf 954848892573876252) (lf 5838725143) (lf 5838725143)) (node (lf 16980123829) (lf 87966299193356) (lf 16980123829) (lf 16980123829)) (lf 135255904018598) (lf 3293515)) (node (node (lf 34636696870927) (lf 1117024659453181980) (lf 34636696870927) (lf 34636696870927)) (node (lf 56630687899719) (lf 9445426601454356086804) (lf 56630687899719) (lf 56630687899719)) (lf 7852433461) (lf 3416479)) (node (node (lf 10773132748219717271556) (lf 1144050660901109880) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7852433429) (lf 122056528871456) (lf 7852433429) (lf 7852433429)) (lf 9445881521099734106334) (lf 1026927927893983260)))) (node (node (node (node (lf 548871) (lf 878297596123529256) (lf 548871) (lf 548871)) (node (lf 31338833158153) (lf 2023436) (lf 31338833158153) (lf 31338833158153)) (node (lf 14430150809) (lf 884772) (lf 14430150809) (lf 14430150809)) (lf 141304358969569)) (node (node (lf 9961593105863866925062) (lf 963886881576763476) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2023575) (lf 81372987424776) (lf 2023575) (lf 2023575)) (lf 6510338081) (lf 3424553)) (node (node (lf 10805780631) (lf 131955623592020) (lf 10805780631) (lf 10805780631)) (node (lf 12953575583) (lf 7248412684) (lf 12953575583) (lf 12953575583)) (lf 1957999) (lf 3162463)) (node (node (lf 8191210140627843072142) (lf 9150593959243499175976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 876635) (lf 1153002877057892372) (lf 876635) (lf 876635)) (lf 2039929) (lf 107214464483380))) (node (node (node (lf 2483101701) (lf 1008913530592428078) (lf 2483101701) (lf 2483101701)) (node (lf 11745419407) (lf 98417028677664) (lf 11745419407) (lf 11745419407)) (node (lf 16711753881) (lf 1071964470836248644) (lf 16711753881) (lf 16711753881)) (lf 9482770506747171569856)) (node (node (lf 1812127763) (lf 1035951072684589152) (lf 1812127763) (lf 1812127763)) (node (lf 12953526441) (lf 9127460872) (lf 12953526441) (lf 12953526441)) (lf 15369789603) (lf 3424567)) (node (node (lf 102815008792731) (lf 1080969473886257176) (lf 102815008792731) (lf 102815008792731)) (node (lf 11806492703664705503264) (lf 78070694576142) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 17181843694) (lf 3539303)) (node (node (lf 123705863954589) (lf 1080973874617188416) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449747535) (lf 1071941381092065306) (lf 7449747535) (lf 7449747535)) (lf 16980599003) (lf 878287699444989976))) (node (node (node (lf 9597689991) (lf 878307492936286266) (lf 9597689991) (lf 9597689991)) (node (lf 417811) (lf 107756837699635) (lf 417811) (lf 417811)) (node (lf 16846119067) (lf 14898937926) (lf 16846119067) (lf 16846119067)) (lf 3195149)) (node (node (lf 117108525703317) (lf 139654084452478) (lf 117108525703317) (lf 117108525703317)) (node (lf 16845856923) (lf 81368558239756) (lf 16845856923) (lf 16845856923)) (lf 134155788370116) (lf 3195205)) (node (node (lf 2214830093) (lf 7822320292945868685340) (lf 2214830093) (lf 2214830093)) (node (lf 55531042054213) (lf 78072573984782) (lf 55531042054213) (lf 55531042054213)) (lf 1859763) (lf 3539315)) (node (node (lf 7084274890716363292816) (lf 9371981927318366765128) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 184724396580942) (lf 10737811488) (lf 184724396580942) (lf 184724396580942)) (lf 115457138711704186634747998) (lf 1135014318682636312))) (node (node (node (lf 6198790635083801870468) (lf 131954280783936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 516135) (lf 140749501890630) (lf 516135) (lf 516135)) (node (lf 105784551419033653416149022) (lf 140746079174736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522841)) (node (node (lf 10671546515) (lf 1116978479159509020) (lf 10671546515) (lf 10671546515)) (node (lf 1482909) (lf 294924) (lf 1482909) (lf 1482909)) (lf 7315742819) (lf 3244369)) (node (node (lf 86441664369572614550765582) (lf 7084306415907579953182) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 98530627489893313900199942) (lf 882786895388770324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712114357) (lf 3383707)) (node (node (lf 10773348927599102173188) (lf 806232303356608520) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 16443416773) (lf 140748226822176) (lf 16443416773) (lf 16443416773)) (lf 2105473) (lf 1116999920441557020)))) (node (node (node (node (lf 1204357) (lf 954870334661230632) (lf 1204357) (lf 1204357)) (node (lf 101166412513416) (lf 806229005626982420) (lf 101166412513416) (lf 101166412513416)) (node (lf 16711868617) (lf 5369282608) (lf 16711868617) (lf 16711868617)) (lf 141304358772929)) (node (node (lf 783713206245908614) (lf 131955624009812) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825639449) (lf 87970057289736) (lf 3825639449) (lf 3825639449)) (lf 8657838113) (lf 3178801)) (node (node (lf 101715094446217) (lf 1144037460319125600) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325179) (lf 884748) (lf 17114325179) (lf 17114325179)) (lf 13503516619794991923246) (lf 3375457)) (node (node (lf 35736342749213) (lf 1144046258022760488) (lf 35736342749213) (lf 35736342749213)) (node (lf 1794253) (lf 130851816718356) (lf 1794253) (lf 1794253)) (lf 1693423836756623416) (lf 116561319952468))) (node (node (node (lf 4630618117) (lf 1135014320159031342) (lf 4630618117) (lf 4630618117)) (node (lf 16040452239) (lf 1112511164489383968) (lf 16040452239) (lf 16040452239)) (node (lf 1117010369560772760) (lf 107759387934788) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3162371)) (node (node (lf 10403111059) (lf 1144037463741677664) (lf 10403111059) (lf 10403111059)) (node (lf 16711622825) (lf 122054918258696) (lf 16711622825) (lf 16711622825)) (lf 59930162520133) (lf 3359035)) (node (node (lf 981886983952629915) (lf 1080989265095852056) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 141300197744801) (lf 9529851918) (lf 141300197744801) (lf 141300197744801)) (lf 958547) (lf 3244397)) (node (node (lf 123705863954577) (lf 8412724209487914467392) (lf 123705863954577) (lf 123705863954577)) (node (lf 5302181903) (lf 84669643751450) (lf 5302181903) (lf 5302181903)) (lf 17114816699) (lf 878300893584719896))) (node (node (node (lf 11208351879) (lf 1008913531397734458) (lf 11208351879) (lf 11208351879)) (node (lf 1466515) (lf 13154803780) (lf 1466515) (lf 1466515)) (node (lf 8389402653) (lf 17180917830) (lf 8389402653) (lf 8389402653)) (lf 3326221)) (node (node (lf 7822122132367603810436) (lf 702645114417414168) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1532085) (lf 1153002877057400844) (lf 1532085) (lf 1532085)) (lf 61029808365639) (lf 3342661)) (node (node (lf 10537361557) (lf 8412670146501176623132) (lf 10537361557) (lf 10537361557)) (node (lf 125908377215173) (lf 9530343438) (lf 125908377215173) (lf 125908377215173)) (lf 8121131109) (lf 3424633)) (node (node (lf 8265006124671624741008) (lf 8412724220483030745172) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14430150867) (lf 10737991712) (lf 14430150867) (lf 14430150867)) (lf 115457101795695841518534718) (lf 878297595318222876))) (node (node (node (lf 7379454317793767399558) (lf 1144021520621748288) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1515699) (lf 2023504) (lf 1515699) (lf 1515699)) (node (lf 140202833862815) (lf 140752387571806) (lf 140202833862815) (lf 140202833862815)) (lf 3359007)) (node (node (lf 7895918115861830975622) (lf 837761899331797032) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1135012671697354908) (lf 7248150540) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 13355992209000642732130) (lf 3342675)) (node (node (lf 88521357582479) (lf 8412724190796216795166) (lf 88521357582479) (lf 88521357582479)) (node (lf 44535120453701) (lf 81369229557780) (lf 44535120453701) (lf 44535120453701)) (lf 16443547861) (lf 107214061027339)) (node (node (lf 6912598055) (lf 98415418146824) (lf 6912598055) (lf 6912598055)) (node (lf 1761367) (lf 107757508788260) (lf 1761367) (lf 1761367)) (lf 70927023808609) (lf 878297595452440606)))) (node (node (node (node (lf 1335431) (lf 131954482937896) (lf 1335431) (lf 1335431)) (node (lf 12349415560) (lf 12013699092) (lf 12349415560) (lf 12349415560)) (node (lf 16711950549) (lf 130849266335792) (lf 16711950549) (lf 16711950549)) (lf 141304224686305)) (node (node (lf 927837191354310790) (lf 1008923977362178134) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8120705081) (lf 1152996279987765256) (lf 8120705081) (lf 8120705081)) (lf 141302345490593) (lf 3375413)) (node (node (lf 12416458905) (lf 139654084034686) (lf 12416458905) (lf 12416458905)) (node (lf 9371810785588751483038) (lf 666610815545278478) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 132507192058031) (lf 3375461)) (node (node (lf 35736342732825) (lf 9371846805035894243374) (lf 35736342732825) (lf 35736342732825)) (node (lf 1925327) (lf 84667764342810) (lf 1925327) (lf 1925327)) (lf 2056315) (lf 126456924602470))) (node (node (node (lf 10000343173) (lf 900827139937992756) (lf 10000343173) (lf 10000343173)) (node (lf 35737416622121) (lf 12013060132) (lf 35737416622121) (lf 35737416622121)) (node (lf 778331) (lf 13154222148) (lf 778331) (lf 778331)) (lf 3514795)) (node (node (lf 29139004497941) (lf 1135032463510175844) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371814629402) (lf 140746616209416) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 64328745918501) (lf 3522875)) (node (node (lf 18143888236565) (lf 9371657643955939688476) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231119008) (lf 78070694854670) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 2056437) (lf 3211631)) (node (node (lf 123705863938201) (lf 1117024661869101120) (lf 123705863938201) (lf 123705863938201)) (node (lf 16040845519) (lf 10335649818) (lf 16040845519) (lf 16040845519)) (lf 8658067565) (lf 954870333587488792))) (node (node (node (lf 9740205143286557491204) (lf 1116999922454822970) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11363716797751741530132) (lf 7986610246) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1567320846489042972) (lf 14898937936) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 3293455)) (node (node (lf 7822230220957885309060) (lf 711654512695427100) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2072763) (lf 84667764260876) (lf 2072763) (lf 2072763)) (lf 13208400242012120989734) (lf 3457353)) (node (node (lf 18144022454287) (lf 8412724189696705167388) (lf 18144022454287) (lf 18144022454287)) (node (lf 8412634141899923931268) (lf 7231817312605183361044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389566549) (lf 3539321)) (node (node (lf 1859747) (lf 1135039062526099552) (lf 1859747) (lf 1859747)) (node (lf 1744981) (lf 10738073632) (lf 1744981) (lf 1744981)) (lf 141304358887647) (lf 900827138327379996))) (node (node (node (lf 221195) (lf 1026930679290298440) (lf 221195) (lf 221195)) (node (lf 1564851) (lf 16577839214) (lf 1564851) (lf 1564851)) (lf 8265145767599913156766) (lf 3178785)) (node (node (lf 84626873552489231146975240) (lf 1134999474738790440) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8523358271) (lf 13153894412) (lf 8523358271) (lf 8523358271)) (lf 1925347) (lf 3424599)) (node (node (lf 122608365609119) (lf 7822320299542938452008) (lf 122608365609119) (lf 122608365609119)) (node (lf 1477224663142137864) (lf 9932685332) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 991351) (lf 123158389325835)) (node (node (lf 15503532199) (lf 1071955126732570632) (lf 15503532199) (lf 15503532199)) (node (lf 12618104419007622332438) (lf 573476) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70926889590849) (lf 954870333990141982))))) (node (node (node (node (node (lf 286725) (lf 1116999920575774750) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 417804) (lf 26940786663433) (lf 26940786663433)) (node (lf 15101255893) (lf 130849266335780) (lf 15101255893) (lf 15101255893)) (lf 141304359002337)) (node (node (lf 1171471) (lf 1144024264971190283) (lf 1171471) (lf 1171471)) (node (lf 2023615) (lf 666607514862911496) (lf 2023615) (lf 2023615)) (lf 1843297) (lf 3227941)) (node (node (lf 10330428900450345582600) (lf 131954281414720) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8523341855) (lf 140746078863372) (lf 8523341855) (lf 8523341855)) (lf 200119438647402) (lf 3277149)) (node (node (lf 8191075032088930599054) (lf 9298113868637915480104) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 876623) (lf 9932767252) (lf 876623) (lf 876623)) (lf 2089207) (lf 107212988088350))) (node (node (node (lf 873787397950718084) (lf 900827139535339566) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 34637904994319) (lf 84670381948954) (lf 34637904994319) (lf 34637904994319)) (node (lf 16711950537) (lf 107757508804676) (lf 16711950537) (lf 16711950537)) (lf 141303419248833)) (node (node (lf 10738606216) (lf 1135024766928781398) (lf 10738606216) (lf 10738606216)) (node (lf 12416622761) (lf 74772159971336) (lf 12416622761) (lf 12416622761)) (lf 7181475939) (lf 3522869)) (node (node (lf 85232590831888008332066826) (lf 8264898033328603856920) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 70922862469153) (lf 720654011073822734) (lf 70922862469153) (lf 70922862469153)) (lf 9372022478413690945710) (lf 3424615)) (node (node (lf 10625756967207516225564) (lf 1080973874214535226) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1679556) (lf 84667764621338) (lf 1679556) (lf 1679556)) (lf 8523833403) (lf 136352529252472))) (node (node (node (lf 4764803079) (lf 1116999922052169780) (lf 4764803079) (lf 4764803079)) (node (lf 434227) (lf 130853897093156) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 7248412742) (lf 14967070931) (lf 14967070931)) (lf 3227913)) (node (node (lf 83417800140907063963435012) (lf 1144040762276560998) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819325083) (lf 693635708220506124) (lf 12819325083) (lf 12819325083)) (lf 134155788370116) (lf 3522881)) (node (node (lf 1946378253) (lf 1080959578549895196) (lf 1946378253) (lf 1946378253)) (node (lf 1728707) (lf 1152999578522927118) (lf 1728707) (lf 1728707)) (lf 2056403) (lf 3359091)) (node (node (lf 123705863905425) (lf 9371909869724328706120) (lf 123705863905425) (lf 123705863905425)) (node (lf 1513262256791076936) (lf 10737713184) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 140754468946164) (lf 131951596429336))) (node (node (node (lf 110511187435657) (lf 1008913531800387648) (lf 110511187435657) (lf 110511187435657)) (node (lf 516153) (lf 130853897093190) (lf 516153) (lf 516153)) (node (lf 69825498701855) (lf 15972810832) (lf 69825498701855) (lf 69825498701855)) (lf 3424537)) (node (node (lf 10671562903) (lf 1008892088102420508) (lf 10671562903) (lf 10671562903)) (node (lf 1581213) (lf 10737680396) (lf 1581213) (lf 1581213)) (lf 1108016365720846502) (lf 3342667)) (node (node (lf 52228882915343) (lf 1135039057962696732) (lf 52228882915343) (lf 52228882915343)) (node (lf 56629748359175) (lf 720657308937617428) (lf 56629748359175) (lf 56629748359175)) (lf 16980582645) (lf 3441021)) (node (node (lf 10773348927599102173218) (lf 1144052859924365436) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12544308434414017740820) (lf 9445732852826087604256) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9445881521099734106302) (lf 1035935127148740636)))) (node (node (node (node (lf 286739) (lf 878304193193394216) (lf 286739) (lf 286739)) (node (lf 31339370061833) (lf 130853897093132) (lf 31339370061833) (lf 31339370061833)) (node (lf 15101255881) (lf 15972810788) (lf 15101255881) (lf 15101255881)) (lf 141304358969537)) (node (node (lf 9961593105864873598986) (lf 1008922877850550356) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 9076653869361316282518) (lf 693629114774667272) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 53332689952801) (lf 3457321)) (node (node (lf 10268893321) (lf 1026943870007279712) (lf 10268893321) (lf 10268893321)) (node (lf 17114341567) (lf 130849266335756) (lf 17114341567) (lf 17114341567)) (lf 69826438324327) (lf 3211615)) (node (node (lf 8191210140077751713934) (lf 9298167911833444024360) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12175328519692063621130) (lf 122055723565076) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1693423836756623476) (lf 107214867136570))) (node (node (node (lf 4630585349) (lf 1026927929101942830) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 87966299349024) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867253227720) (lf 1153029265336877124) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 9482770506746634698944)) (node (node (lf 10134659219) (lf 131956429316192) (lf 10134659219) (lf 10134659219)) (node (lf 12953526425) (lf 74774039101448) (lf 12953526425) (lf 12953526425)) (lf 15504007331) (lf 3473719)) (node (node (lf 102815008776339) (lf 1080973871932833816) (lf 102815008776339) (lf 102815008776339)) (node (lf 96718788228421268019740704) (lf 9529753614) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 2097393) (lf 3441003)) (node (node (lf 88521357598865) (lf 9371846814931498893376) (lf 88521357598865) (lf 88521357598865)) (node (lf 5436465167) (lf 1153006175592693786) (lf 5436465167) (lf 5436465167)) (lf 16980598971) (lf 878288798956634136))) (node (node (node (lf 10134560903) (lf 900827140340645946) (lf 10134560903) (lf 10134560903)) (node (lf 1482931) (lf 107760126050372) (lf 1482931) (lf 1482931)) (node (lf 8389402715) (lf 1071978764487606342) (lf 8389402715) (lf 8389402715)) (lf 3244301)) (node (node (lf 117110136316053) (lf 1135043458626453624) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953542837) (lf 81369229328396) (lf 12953542837) (lf 12953542837)) (lf 134155788370116) (lf 3227973)) (node (node (lf 1946329101) (lf 8265042150715703230492) (lf 1946329101) (lf 1946329101)) (node (lf 11953868501719538221060) (lf 1071934784022380558) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9224480056518695862450) (lf 3252619)) (node (node (lf 8264866511433774596240) (lf 1135039060915486792) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 184724396580936) (lf 882793492593016864) (lf 184724396580936) (lf 184724396580936)) (lf 115457138711704186634747966) (lf 1144021517937393688))) (node (node (node (lf 7379382255801213173892) (lf 131954483134528) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 516119) (lf 655411) (lf 516119) (lf 516119)) (node (lf 105785658228184424664121374) (lf 1153052355081388112) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3162395)) (node (node (lf 14429642899) (lf 1134992877669023772) (lf 14429642899) (lf 14429642899)) (node (lf 2072757) (lf 4698013708) (lf 2072757) (lf 2072757)) (lf 8255283307) (lf 3260753)) (node (node (lf 88521357615247) (lf 7379454321087469649950) (lf 88521357615247) (lf 88521357615247)) (node (lf 98531217785703672605851654) (lf 81368558370836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16980549861) (lf 3441023)) (node (node (lf 1368103) (lf 882803942382665736) (lf 1368103) (lf 1368103)) (node (lf 14295802005) (lf 4698013732) (lf 14295802005) (lf 14295802005)) (lf 70927023841401) (lf 1135014318951071772)))) (node (node (node (node (lf 1335429) (lf 1008913530189774888) (lf 1335429) (lf 1335429)) (node (lf 12349415590) (lf 81369229582356) (lf 12349415590) (lf 12349415590)) (node (lf 14430052505) (lf 573488) (lf 14430052505) (lf 14430052505)) (lf 141304224751857)) (node (node (lf 927828394321764486) (lf 1117009268907638868) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8120639541) (lf 74770012209160) (lf 8120639541) (lf 8120639541)) (lf 12987084341976450596896) (lf 3211569)) (node (node (lf 10268876937) (lf 131956831551590) (lf 10268876937) (lf 10268876937)) (node (lf 12819226783) (lf 15972810764) (lf 12819226783) (lf 12819226783)) (lf 13503584176538449985582) (lf 3440993)) (node (node (lf 35736342749209) (lf 9298275998224501112872) (lf 35736342749209) (lf 35736342749209)) (node (lf 1925325) (lf 720660607472500762) (lf 1925325) (lf 1925325)) (lf 17249018101) (lf 117660831580246))) (node (node (node (lf 2483200005) (lf 1144021519413788718) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 12013797408) (lf 131403384938639) (lf 131403384938639)) (node (lf 1117015867253129368) (lf 1071964470836330564) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 1035953271707844708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 9445732839631948070920) (lf 16711622809) (lf 16711622809)) (lf 59930162520101) (lf 3391803)) (node (node (lf 981886983818403986) (lf 1135039057694261272) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526433) (lf 882783596988366862) (lf 12953526433) (lf 12953526433)) (lf 1007699) (lf 3260781)) (node (node (lf 123708011454623) (lf 1080987068756918336) (lf 123708011454623) (lf 123708011454623)) (node (lf 7449862223) (lf 1071941381092147226) (lf 7449862223) (lf 7449862223)) (lf 9372081034554964132026) (lf 878304192119652376))) (node (node (node (lf 1122313) (lf 1026927929907249210) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 16577495108) (lf 1482805) (lf 1482805)) (node (lf 8389304349) (lf 130849266565190) (lf 8389304349) (lf 8389304349)) (lf 3162383)) (node (node (lf 7822230220957885309074) (lf 864774701003046936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550840477) (lf 720660604922314764) (lf 12550840477) (lf 12550840477)) (lf 61029808136231) (lf 3162439)) (node (node (lf 10805813397) (lf 1080980469271134236) (lf 10805813397) (lf 10805813397)) (node (lf 125908377247941) (lf 130851414065166) (lf 125908377247941) (lf 125908377247941)) (lf 8121131093) (lf 3449251)) (node (node (lf 8265006124671490523280) (lf 9298185950421209350228) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14295916691) (lf 87968178552864) (lf 14295916691) (lf 14295916691)) (lf 141304358985967) (lf 878300893853155356))) (node (node (node (lf 7379454317793767399556) (lf 954873085252239432) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1564857) (lf 16577708126) (lf 1564857) (lf 1564857)) (node (lf 140202699612319) (lf 15972810860) (lf 140202699612319) (lf 140202699612319)) (lf 3408159)) (node (node (lf 1253401) (lf 864783497096069160) (lf 1253401) (lf 1253401)) (node (lf 4362592315) (lf 107756837699596) (lf 4362592315) (lf 4362592315)) (lf 16040943843) (lf 3391829)) (node (node (lf 122606352326807) (lf 9298275992726942973982) (lf 122606352326807) (lf 122606352326807)) (node (lf 40136939708425) (lf 882786896194338836) (lf 40136939708425) (lf 40136939708425)) (lf 16443547829) (lf 107214866432011)) (node (node (lf 11342766243) (lf 74774777298952) (lf 11342766243) (lf 11342766243)) (node (lf 52232641470535) (lf 999906875724562468) (lf 52232641470535) (lf 52232641470535)) (lf 70927023808577) (lf 878300893987373086)))) (node (node (node (node (lf 1597575) (lf 1116999921246863400) (lf 1597575) (lf 1597575)) (node (lf 1532079) (lf 882803943590625306) (lf 1532079) (lf 1532079)) (node (lf 15101239449) (lf 14898937904) (lf 15101239449) (lf 15101239449)) (lf 141304224686273)) (node (node (lf 88520417992841) (lf 1026938375871692886) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825541145) (lf 74772159791112) (lf 3825541145) (lf 3825541145)) (lf 17248821409) (lf 3391797)) (node (node (lf 12416393353) (lf 1144052853481914492) (lf 12416393353) (lf 12416393353)) (node (lf 1581121) (lf 81373390077966) (lf 1581121) (lf 1581121)) (lf 140203907735727) (lf 3391845)) (node (node (lf 53328528777241) (lf 1080969475765305396) (lf 53328528777241) (lf 53328528777241)) (node (lf 1794243) (lf 10335059994) (lf 1794243) (lf 1794243)) (lf 8523849851) (lf 16107307019))) (node (node (node (lf 13221568645) (lf 954870335466537012) (lf 13221568645) (lf 13221568645)) (node (lf 167129056133160) (lf 417828) (lf 167129056133160) (lf 167129056133160)) (node (lf 745555) (lf 130855037943876) (lf 745555) (lf 745555)) (lf 3547567)) (node (node (lf 46731190542357) (lf 1144039662764933220) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414197357364863026) (lf 78070023307276) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 59930162274341) (lf 3350935)) (node (node (lf 18143888236557) (lf 7822176177757792567324) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 999877188910628878) (lf 1597507) (lf 1597507)) (lf 2007267) (lf 3285391)) (node (node (lf 106113677893777) (lf 1135039060378615872) (lf 106113677893777) (lf 106113677893777)) (node (lf 14966972559) (lf 130852219371546) (lf 14966972559) (lf 14966972559)) (lf 8389566573) (lf 963877532842246168))) (node (node (node (lf 9740205152082650513412) (lf 1135014320964337722) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93091568007182266614972436) (lf 122057803939910) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1567320846086340636) (lf 122053039210576) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 3326223)) (node (node (lf 1237015) (lf 756690508969213980) (lf 1237015) (lf 1237015)) (node (lf 16980074653) (lf 10334978060) (lf 16980074653) (lf 16980074653)) (lf 135255904018658) (lf 3490121)) (node (node (lf 52229017165851) (lf 1080987066340999196) (lf 52229017165851) (lf 52229017165851)) (node (lf 8412670170696942895236) (lf 693635711173345300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8389566517) (lf 3187075)) (node (node (lf 29139809902627) (lf 1144046261780856928) (lf 29139809902627) (lf 29139809902627)) (node (lf 5704933445) (lf 87968178634784) (lf 5704933445) (lf 5704933445)) (lf 141304358887615) (lf 954870333855924252))) (node (node (node (lf 1206980094170578948) (lf 1035937878545055816) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466535) (lf 74770012012552) (lf 1466535) (lf 1466535)) (lf 9371954918371161194654) (lf 3211553)) (node (node (lf 10330320810210796666888) (lf 131953073455150) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4228341791) (lf 5369282572) (lf 4228341791) (lf 4228341791)) (lf 2056427) (lf 3490135)) (node (node (lf 122606218076303) (lf 8265042157312772997160) (lf 122606218076303) (lf 122606218076303)) (node (lf 13490495625) (lf 81371108786196) (lf 13490495625) (lf 13490495625)) (lf 1040503) (lf 107212585435160)) (node (node (lf 15503515811) (lf 98415820259340) (lf 15503515811) (lf 15503515811)) (node (lf 12618104422856248573974) (lf 7248330788) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 70926889394241) (lf 963877533244899358))))) (node (node (node (node (node (lf 155655) (lf 1135014319085289502) (lf 155655) (lf 155655)) (node (lf 31339370061861) (lf 1466380) (lf 31339370061861) (lf 31339370061861)) (node (lf 14430150857) (lf 140746078945316) (lf 14430150857) (lf 14430150857)) (lf 141304359002305)) (node (node (lf 9961448981879698046982) (lf 1144024264971190339) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1368215) (lf 666607516339306504) (lf 1368215) (lf 1368215)) (lf 6510338129) (lf 3309861)) (node (node (lf 84122774184073) (lf 954873081829687368) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575611) (lf 122052099571724) (lf 12953575611) (lf 12953575611)) (lf 1639378441399517284) (lf 3293533)) (node (node (lf 8191210140627843104918) (lf 8486511172588747358248) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 647179) (lf 81371108868116) (lf 647179) (lf 647179)) (lf 2023655) (lf 107214061830190))) (node (node (node (lf 1089541) (lf 954870335063883822) (lf 1089541) (lf 1089541)) (node (lf 61026184060943) (lf 135800021450778) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101141145) (lf 13153910852) (lf 15101141145) (lf 15101141145)) (lf 9482770506747171700960)) (node (node (lf 1204243) (lf 1144031966183538774) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 9127378952) (lf 12416622745) (lf 12416622745)) (lf 7181492323) (lf 3359031)) (node (node (lf 85232590957989897477251082) (lf 9150341748868272947224) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11806492703664705568816) (lf 87970459942926) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 17181843694) (lf 3457383)) (node (node (lf 88521357631641) (lf 1080987068354265146) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436465223) (lf 10335338522) (lf 5436465223) (lf 5436465223)) (lf 17114833147) (lf 138551552508028))) (node (node (node (lf 1543626759) (lf 1135014320561684532) (lf 1543626759) (lf 1543626759)) (node (lf 483379) (lf 122052099334192) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 130849266335814) (lf 16846151899) (lf 16846151899)) (lf 3326217)) (node (node (lf 83418980732527781374738436) (lf 136355549569144) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1532059) (lf 720657306387382284) (lf 1532059) (lf 1532059)) (lf 16376439010) (lf 3547567)) (node (node (lf 18143888187405) (lf 1080966175619760156) (lf 18143888187405) (lf 18143888187405)) (node (lf 1859779) (lf 999877188910710798) (lf 1859779) (lf 1859779)) (lf 2056371) (lf 3391859)) (node (node (lf 123708011454617) (lf 9371954905720602493000) (lf 123708011454617) (lf 123708011454617)) (node (lf 1513262256791076936) (lf 87968178274336) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2089087) (lf 131954482806808))) (node (node (node (lf 110512261177481) (lf 1026927930309902400) (lf 110512261177481) (lf 110512261177481)) (node (lf 466983) (lf 130849870561350) (lf 466983) (lf 466983)) (node (lf 69825364418591) (lf 17180917840) (lf 69825364418591) (lf 69825364418591)) (lf 3473689)) (node (node (lf 10268893319) (lf 1026906486611935260) (lf 10268893319) (lf 10268893319)) (node (lf 2072769) (lf 4697915404) (lf 2072769) (lf 2072769)) (lf 1925227) (lf 3178833)) (node (node (lf 86441664369572614550798358) (lf 1144046257217454108) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 56630687948871) (lf 720657309608706068) (lf 56630687948871) (lf 56630687948871)) (lf 16712114405) (lf 3539325)) (node (node (lf 10773348921001831055364) (lf 9372081032898448162936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14295916741) (lf 10738303008) (lf 14295916741) (lf 14295916741)) (lf 9445881521099733975230) (lf 131951864864796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878307491728326696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724715757726105608) (lf 98415820718094) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16711950551) (lf 17180917796) (lf 16711950551) (lf 16711950551)) (lf 141304358904033)) (node (node (lf 87420906365063) (lf 1026937276360065108) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362543157) (lf 9445426594857286320136) (lf 4362543157) (lf 4362543157)) (lf 8657838161) (lf 3522857)) (node (node (lf 88520954912905) (lf 131956428898400) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819325103) (lf 140746078945292) (lf 12819325103) (lf 12819325103)) (lf 69826438291503) (lf 3318163)) (node (node (lf 1318945) (lf 9371954888128416448552) (lf 1318945) (lf 1318945)) (node (lf 1695949) (lf 9445732846229017837588) (lf 1695949) (lf 1695949)) (lf 13872528070710259515448) (lf 107215269789760))) (node (node (node (lf 1409392645) (lf 131954482987054) (lf 1409392645) (lf 1409392645)) (node (lf 12819226767) (lf 98417028759584) (lf 12819226767) (lf 12819226767)) (node (lf 1008923978503880856) (lf 999906875724660804) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 9482770504547611443392)) (node (node (lf 10403094675) (lf 1117015865977405536) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 1071931485487497224) (lf 16711688377) (lf 16711688377)) (lf 8634112179769926238370) (lf 3506487)) (node (node (lf 837756402579759250) (lf 9371846792941266337816) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11806492703664302850080) (lf 78070023585806) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 1007733) (lf 3178861)) (node (node (lf 106113677910169) (lf 1080980471687053376) (lf 106113677910169) (lf 106113677910169)) (node (lf 6375989319) (lf 999883785980477466) (lf 6375989319) (lf 6375989319)) (lf 17114816747) (lf 878294296514854936))) (node (node (node (lf 11208302727) (lf 954870335869190202) (lf 11208302727) (lf 11208302727)) (node (lf 1532083) (lf 107764152664132) (lf 1532083) (lf 1532083)) (node (lf 8389402709) (lf 884806) (lf 8389402709) (lf 8389402709)) (lf 3260685)) (node (node (lf 117110136348821) (lf 1144050657881211000) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581243) (lf 9932275724) (lf 1581243) (lf 1581243)) (lf 16376438980) (lf 3260741)) (node (node (lf 88521223397525) (lf 1080973872201269276) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953940559313576148996) (lf 1152999578523009038) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2007157) (lf 3375481)) (node (node (lf 8265006124671624773784) (lf 1144046260170244168) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5839167571) (lf 107762877497376) (lf 5839167571) (lf 5839167571)) (lf 115457138711704186634616894) (lf 878288799225069596))) (node (node (node (lf 7379454313395251101828) (lf 1116999922857476160) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 319511) (lf 1466448) (lf 319511) (lf 319511)) (node (lf 140202833862871) (lf 14899052638) (lf 140202833862871) (lf 140202833862871)) (lf 3195163)) (node (node (lf 14429708439) (lf 1144000076923781148) (lf 14429708439) (lf 14429708439)) (node (lf 16980025501) (lf 5369102348) (lf 16980025501) (lf 16980025501)) (lf 7449960547) (lf 3293521)) (node (node (lf 105014166282395) (lf 8264898036627138740254) (lf 105014166282395) (lf 105014166282395)) (node (lf 98531217821735768159698950) (lf 81369229459476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16980549845) (lf 3506559)) (node (node (lf 3154452519) (lf 98415418064904) (lf 3154452519) (lf 3154452519)) (node (lf 16443416725) (lf 393252) (lf 16443416725) (lf 16443416725)) (lf 70927023841377) (lf 1144021518205829148)))) (node (node (node (node (lf 1597573) (lf 1026927928699289640) (lf 1597573) (lf 1597573)) (node (lf 11342758024) (lf 98416223453204) (lf 11342758024) (lf 11342758024)) (node (lf 16711868569) (lf 655408) (lf 16711868569) (lf 16711868569)) (lf 141304224751841)) (node (node (lf 927837190414786694) (lf 1135023667417153620) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4362543145) (lf 74771488604168) (lf 4362543145) (lf 4362543145)) (lf 17248821471) (lf 3309873)) (node (node (lf 12416393365) (lf 136355549151352) (lf 12416393365) (lf 12416393365)) (node (lf 17114325167) (lf 17180917772) (lf 17114325167) (lf 17114325167)) (lf 13503584176538181550126) (lf 3514795)) (node (node (lf 53328528793625) (lf 9372062974519473537064) (lf 53328528793625) (lf 53328528793625)) (node (lf 1695939) (lf 87971265249306) (lf 1695939) (lf 1695939)) (lf 17249018041) (lf 123158389719136))) (node (node (node (lf 4630683653) (lf 878304193998700596) (lf 4630683653) (lf 4630683653)) (node (lf 131404458745999) (lf 1071955128343183392) (lf 131404458745999) (lf 131404458745999)) (node (lf 1117015867118911640) (lf 1153029265336959044) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3326211)) (node (node (lf 1220629) (lf 131956697751652) (lf 1220629) (lf 1220629)) (node (lf 9150449853405299277976) (lf 9127690248) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 55531981545509) (lf 3440955)) (node (node (lf 981886983952621714) (lf 7895918118056491204636) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17248559265) (lf 882783597659455502) (lf 17248559265) (lf 17248559265)) (lf 811091) (lf 3309933)) (node (node (lf 88521223381137) (lf 1080989267780206656) (lf 88521223381137) (lf 88521223381137)) (node (lf 6375989263) (lf 1153006175592775706) (lf 6375989263) (lf 6375989263)) (lf 2072701) (lf 878307490654584856))) (node (node (node (lf 40134926082057) (lf 1035935129162006586) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325255864357) (lf 5369282611) (lf 64325255864357) (lf 64325255864357)) (node (lf 1567320846489043028) (lf 140746079174726) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 3211535)) (node (node (lf 7822230218758660702340) (lf 1008889889079164952) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16980074677) (lf 882790193923571724) (lf 16980074677) (lf 16980074677)) (lf 13208400242012121219110) (lf 3227975)) (node (node (lf 87971467575444) (lf 8265105201110486532124) (lf 87971467575444) (lf 87971467575444)) (node (lf 8412670172896167502018) (lf 140747018862606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8121131061) (lf 3473785)) (node (node (lf 1335331) (lf 9298185957018279116896) (lf 1335331) (lf 1335331)) (node (lf 14430134419) (lf 1071944679626948640) (lf 14430134419) (lf 14430134419)) (lf 141304358985951) (lf 878304192388087836))) (node (node (node (lf 106507) (lf 963880284506996808) (lf 106507) (lf 106507)) (node (lf 1515687) (lf 1466476) (lf 1515687) (lf 1515687)) (node (lf 140202699579551) (lf 140753461313646) (lf 140202699579551) (lf 140202699579551)) (lf 3440927)) (node (node (lf 13745439023113) (lf 1008898685172187176) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592303) (lf 107757508788236) (lf 4362592303) (lf 4362592303)) (lf 16846282987) (lf 3359063)) (node (node (lf 105014166282383) (lf 7379508369780556333096) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535120453641) (lf 107762072190996) (lf 44535120453641) (lf 44535120453641)) (lf 16443416757) (lf 107215269134347)) (node (node (lf 11745435815) (lf 12013600776) (lf 11745435815) (lf 11745435815)) (node (lf 52232641372183) (lf 13153894436) (lf 52232641372183) (lf 52232641372183)) (lf 70927023611969) (lf 878307491057238046)))) (node (node (node (node (lf 1335443) (lf 1135014319756378152) (lf 1335443) (lf 1335443)) (node (lf 128655344124066) (lf 98416626024474) (lf 128655344124066) (lf 128655344124066)) (node (lf 16711852233) (lf 884784) (lf 16711852233) (lf 16711852233)) (lf 141303956250849)) (node (node (lf 9731948680) (lf 1035945575126450262) (lf 9731948680) (lf 9731948680)) (node (lf 8120639529) (lf 9127198728) (lf 8120639529) (lf 8120639529)) (lf 140752589668512) (lf 3424565)) (node (node (lf 6789122479188201341064) (lf 1080949682676662296) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356162593) (lf 693632412638461966) (lf 35738356162593) (lf 35738356162593)) (lf 9372026984762366017742) (lf 3457381)) (node (node (lf 53330676293661) (lf 1080973873811882036) (lf 53330676293661) (lf 53330676293661)) (node (lf 1925315) (lf 84667764441114) (lf 1925315) (lf 1925315)) (lf 8389615723) (lf 16107307075))) (node (node (node (lf 13221666949) (lf 1008913530995081268) (lf 13221666949) (lf 13221666949)) (node (lf 167130062790702) (lf 1466404) (lf 167130062790702) (lf 167130062790702)) (node (lf 1007707) (lf 140750642741316) (lf 1007707) (lf 1007707)) (lf 3383707)) (node (node (lf 46730922074117) (lf 131956831969382) (lf 46730922074117) (lf 46730922074117)) (node (lf 11585104751532957909018) (lf 78070694395916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 64328208785445) (lf 3375425)) (node (node (lf 2214830107) (lf 8264898035527627112476) (lf 2214830107) (lf 2214830107)) (node (lf 565315) (lf 9530032142) (lf 565315) (lf 565315)) (lf 2007251) (lf 3309935)) (node (node (lf 123705863938193) (lf 1144046259633373248) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040714383) (lf 140747824168986) (lf 16040714383) (lf 16040714383)) (lf 14020102025499227619436) (lf 1008913529116033048))) (node (node (node (lf 84122371432583) (lf 900827140743299136) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416622741) (lf 1466438) (lf 12416622741) (lf 12416622741)) (node (lf 1826911) (lf 1071978764487606352) (lf 1826911) (lf 1826911)) (lf 3227925)) (node (node (lf 2080579607) (lf 810733704497758236) (lf 2080579607) (lf 2080579607)) (node (lf 1581237) (lf 84669643309068) (lf 1581237) (lf 1581237)) (lf 1108016365720846502) (lf 3162443)) (node (node (lf 52229017165839) (lf 9371954881531346681884) (lf 52229017165839) (lf 52229017165839)) (node (lf 8412670172895966150788) (lf 693635711844433940) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852564565) (lf 3219847)) (node (node (lf 55528894275619) (lf 1135039062794535012) (lf 55528894275619) (lf 55528894275619)) (node (lf 5704933397) (lf 1071944679627030560) (lf 5704933397) (lf 5704933397)) (lf 141304358756543) (lf 963877533110681628))) (node (node (node (lf 147335430619140) (lf 131954818703432) (lf 147335430619140) (lf 147335430619140)) (node (lf 1466519) (lf 74771488407560) (lf 1466519) (lf 1466519)) (lf 9371954918371161129118) (lf 3277089)) (node (node (lf 10330428900450345598996) (lf 131953476108340) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8523341883) (lf 573452) (lf 8523341883) (lf 8523341883)) (lf 68726792478821) (lf 3539287)) (node (node (lf 122606218043535) (lf 9150485872852442087464) (lf 122606218043535) (lf 122606218043535)) (node (lf 13490487432) (lf 1071938082557181972) (lf 13490487432) (lf 13490487432)) (lf 974951) (lf 85771570872331)) (node (node (lf 15503581351) (lf 98416625664012) (lf 15503581351) (lf 15503581351)) (node (lf 14967038163) (lf 122052099571748) (lf 14967038163) (lf 14967038163)) (lf 70926620958785) (lf 1008913529518686238))))))
set_option maxRecDepth 524288 in
private def p23580 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1c27d83a294cf08cc5334a638bb6298a340c6f109ef1af434044f589ee13d42a64d5d82f22dfa6aac21f0036026a661c01b043d31363a28c47076a31023a2c3ab0752313237ac7450de92f5e01083a297ab11240994b9583b6087a5bfc49b1ab917862f0847e96cb176c2914b35868e1532591c48908b52b8612a81ea9553043c0364a6987b61172329c6bd0ca519fe39e867e8e071d7c3814a6789f2148a532c4f90745298e24b847e938302644a5c09b120f012c052473781c61bda379c04b013a0252377c02907a119b627c821e894300a403f44158d2e1bba1e8c3851aad0f0e2c4858509050e1e2c4858508f106060c08317013503de07b83a7091e314a1c0c02900b903de6aa8b35074e0ea41e183ab075a0e1c1c28383070212141c9838f092203dc55e8ae11abe2c0a07bc48507260e3c07b83d1010204e40a68145082a11fc2ed8b7f197e2eaa1e8c3931646330c04040f7890a0e4c1c786510e1e1cdc07b8453028a0f442ed847f082a330c591441582f205f45ca43d18a0a315207bc64d0e9a197c324875d0cda194c35e86f30ca21c3c39b848507260e3c4838a6317ae31545a18a6914ca299c19b817908fe11ec2eb83f307fe141428185b7089e16e42de84b1082a027455480291382252c20583ed07d6073c5bf854d02a212845d580a9024a0f4409480c70a720bf407b874702d61d8c33a49c1882614a4318494b9382252c30481b7086d10561c8838f012a074c008841508160d72483c48507260e3c2ed847f120e2d040bc8bd4920f0e4c1c784850bb611e423f86490eba19b4328870f0e6e0e4428285030b6e113c2588b6516460cdc31584130812241c6a0809e96cb05640bc817d172a049405380a916ca0fb401f835d0826105431580d305c2035a6b0c13d1ac12cd659a8d549ac335140548d248ce31cf43384d5f82f235762ed847e9ab700f40384d598b82170c2a642c9859216d26abcd4b00fd35561d383a91895354e0888d5187da034a6a7c11107da02bc01f80d286670ccc19c828c9a9b094c12880249a97322c2824d498c6214743154d478466025a5e6c59708611a5e3878696966b0e9c1d6848507260e3c6a385db08fe2cd40bc84911799351e1d383ab185534860198d209a8b01dc017814700f905ce0b98177051931e60f88c7889031c3c39b447d89020e6423e4d4387360e8423d4cdd8b0a0c4c66e45e78b0a179a6a0c03d06fa0d72372c6e5071934fe36586e89a7b01fc69dc3c719fb194c35e86f08c8b1d34322476999fa1da269cc75f0e613386670825a9a6f032c0ab4d35886a10bc30485690b3134ce186861106750afe1238123057d34c609f8d2f848e0afa696c76b0ed116662c182b30b3134ae2218165024934a6141833a9a4f1b4c03f46cb8ebe1b2a692c1251a47323c3244d2180fa0d34369c6530d7a1b4a68fc57f18f11b1636286c70ecd347608a806c8d3f1d5434f4d1b8182096a359c76b0d652d6e0a28b5a9a33305c60a837318211a760fd84e08c7318e434e825a9a2f03045bb4d1581c60f3c1fd4d138312096a688c58508de179c141840299d333a412d4d0f8b061662686c11900d9342e08c81ce9a1315b42e24d0786160cea679c57b052a33ca682c11101a133562c182b319a9340e18b85208def15ec2aa8c870b221a9667e86f68c7b18f4352425b848a096a680c5850b4e178a67fccf70201338e2c38ce299fb1dac3a74cf5853e15ec67a468d8e861a3267dc6c30ea71d543a94cf9820633de31d875899eb08442c8868d0e861d5a679c59104b2062666f8750830b0614141818895ab050c56a467d8346192c3af867c99e318f43624cd799ae040a332c7550cc933be05b80fe8e4f1d0c3934ced8b06159c67182770b3133ae2c1856b05521662674cce501fd1d163b186628c7f18fc3a2853899cf33243304ce599be198a671c4a909c133863608cdf8ec61a7266ec5b30bcd1a9e31f86a704e11a2e36187550d151c863b5872099b7015c5454c9584e232543304cd983fe146c2714cd78cca1d543614cd58aca16625acc14b16b1334e2ba826299a30dcc4f7466981e60a3231dc63b0cd1333e12785850b661532131c24d04c5333608a80709997168c15e4cc98ed61bda663c5a70bc933162a184c6899f0bdc1968271192a1afa264c4c90a7a133a4f1c9bb13c217c44f14cc3827205340a28b19163e33060b88cbf815e04c265ec573098932ee309830d0bcd32e639986cd8e9a1b321fec58107f9320e12980eb1905086e0fd84e2842f085c13b821a996f00c465ac07f196708f4325875f0d2918d603f864d0c6a1b341a74cb188b632be3278cad8e7a1c12655c33f097a00e41a74ca9821e0342343c70f0d0d0b16222854c82df0b140b7812e994f089c0454ca588920e8a644c031191201fe03b807e994700e410483751943011402e408b80f2022a64fc2b104293276156833a993714e437c8c998ec61d1a36ac75d0da9325e138869b192b1dac3534c938092022a642c3190b4e3212648c6490cab1d7432a4c8f8eba19b2646c66f0ebe195a645c7370e1e1942644c1e70c9a1a163a68684857b091c15e4c87879e0fe2642c58508e618142f34c838b0e07ec1464c81877e026a272c1ff09c931fe0fd84de98fb100c074843698f70a3c1934c798946135a2c6c57b0b1924a614782991251) (q (ReplayFast.packedGroup 6 0x369c3204e29828a110422c4e27995a115a712c14f1981388e1de81790129388632e86f09c3f12441e346478c8e1bc270ec5db08f91b5e36b86ea9c3733f40414e198052140c645cc8b00fd385e67e807e9c2b11041c64db382f236ca709c193047d384632a86929c1f19547014e0d803201c2705c4490315382627c8dcc82ff05fc04a4e078032035a27ec44709f91abe24086ae9c0b00e425e83509c0701241d980889c03089c0464ca78772329a6ffc3e11b861b3c6d84dfd852a163a6fdc0a91bdd0c4e2d983130bc9370e01b8dc29bf31c2c2df4df79b62379c32e870889fb13f41d14df5897a375a0f1c25503c537ce08e810d05190ed61da86ac9be30d2c4334d6b845635aa6d8c48b1b6137be0ae8443024907760ee86329bdb0144029828c8cb311040ad86590249044e0898d789bd71a9c34482108213045c084828c999b00ec6664de7876e379a6f4c0a9018d379e0af808887b30ffc1ec4de580920ecc0ad813d1bc736fc0444dd789d2140a6b9cdd70105329627c8ca48da71b4c6b94de183b612ba6efc1650e7d37566ea8c929bbb05e41de86f29bb702741df823502e61bca6ecc09d0096351e1df8d469baf1b4c1a74dd58cae192c03f4ae187b60d2c57080d49b9b08cc10f4dc7871a1c326a8c03f1aa132661db8dc681b708246e68c9881ab036c00980d48e7b08241c0c4a10e7a0e026e9c11b03a937460b6809a89831c8c37184c09b9f05b46c54ca39946373639e84a09b97192c2504dc9829a0f845334d53807e354a6e3c1650111371615982149b870f841a64dc18c92020a1adc37106b536fe64880829b7b025c0d4809a8e3f130438f86de9b771c9c3554db9812a01441464db787da0d7a6c7c3b91b1d36d608c806a9b670ef423f43e787ce0fac2a64db1887611626d7c653010536b636a836c9b2f00f41f68d969b57176c23c4da98152050c0924da78caa022232cc6710cb202226d2c0a90249368e2dd85089b4313fc22e4d9f83ae19b2652c3bb194936761b88d9b87da0d626ccc3590ae6131a6cbc37d06b136562dd85049b27074c07a80c69b2318ec0814d8f8086329a6c6c71d0e45362e0a78cbe9b130ca435a86c09b0f149423e84d11b0b0fcc1b74d838882049a6c0c6bb0ee135fe0a6802f010535f601f835e99e7053c6794d7b88921d326b9c3e106a135be2b38d698952131a6b0c5db0c59357622080a90251355629c86bb057934ae221873e9a43010c0444d158086022a679c0af01a5321e03f8001011531f61138c9298f705943a38007011131e627482270a29313602186490caa022a5bfc3bf1aa9299e03b8d208ed701ec6b04635806618d23b1c58918f91cfe017873e8ec30e9c6b94075874e01d23afc55719e51d7619f8d7a8eab0efc6b4474d87762dfa3a5c3bf1ab917861dd85e08e93160468a474780f634aa3a2c57f18f113662bf84d889b715fc26d44d78afe135a1a6c33f06990d4619f8350869f0cfc1a742bb848e0aea1fcc58107f11d0e2c08c868b2715ec2c9458f8af6163a2c8c57b0b210fee2c083fa8b9f15f42e745d18afa17422e5c57d0b95174e2be85d28b9b15f42e6436f86820dba160c247058104a603d8128824f01ec093436986820da21b6c34106d9049603d8124811b01e40464259848a096212ec24504b9021e03c8086811301e4044436b86820daa396c2f518f5020603b8080810701dc04146bd8d7a313238bc3bf14cd1b1e1de8d6e8d7b0e9c3a246bb8d8e1aea347c6c70d1d19ae363866a8c6f1d5431b400f8d7a003a32ec6bd0cb90e363af838c8d071d7c34146fd8e2e1bf236ec7170db91c7e3a1871e8db71d0c36d471d8ec61d1a385c7630ec11b8e3b1871c8d6b1d8c35a46918ed61a42339c76b0ce51b5e3a686d68d5b1d7435646338eba18ca370c75d0e1514e63a585388dbf1d2429c44f38e5a13ca1c6c6e107191abe371838c8d5b1b7c1c642718d5e09c2355c6ad04e118de3558270801f18dc00746338c66003a649c3b300f2324a6a0c03d06b534961a18d408d3b161c34e4cc78b0a331a66cc58719b132ee2c28cba8437161c10d45e38b0a178a494c29b125117962c285e487b30d141ec435986860d622f4c5850bd102d612980b489c3161c27044e58b0e139226ec58709b931fe2c38c7e89bf161c26f44e38b0e138a257c347095d0d5e1a1835686bf0d0c1af435d86860d721adc34306b5100e2c48402846b0efc11a4cd58c2a335239fc077028202a46928082895712ac012470f8e1e1cfa0eec1dd018935ee01984bd0c6935e60268d789ae701dc6b94d79809e0a326bbc4b10a1135d665c850280fb0dcc019807d079135ce0148d728c8f1af43234d7380ea01f6374864b00f901d61bb83c880e701cc0088074993301141c046a984e214e464c86a8846b014c11a8096989b31341d783b118bd1ac613886c70d6119be3af866e972b13ec5ca4d71851a014c115809a9adf11240be8d6e8e7b190c325c75f0c951c1643288730be621ba367c7050e7a1b3a6b7c1311333006404a45b18b62179a4cac995131a17cc4cc4d6d97220f8461d4d6b845e0a326b4c5dd046e148a6b3c23319013596249845a9ac704440e647258eaa1c9234cc6bd0d311d1e3a385389aab08cc27c8d548cf31c5c33c4d5f9abe1532398c7310ebe1ba232fc74d0cbd1bee3aa86fa9abf) (ReplayFast.packedGroup 6 0x3c2632280589e0f1e5c0124d1d80763472782c5df02f611fa781c5670b311c46388846a882b105411f4f018296020277fc23d052e08fa77ec209048539a60a98e689c23384411e4efb89220f2a77cc39f0a493bc602283771de201d277bc5610c713bd627c85249de712a426e47118e22197404441d382b203d424281d29de3191c02e41278882056c0934cb399660202777c4410e7d3bb632b864b1afd298e1dd8a629dd702b408380d69dd305140924ee7877a0252772ce811afd3b8e04d81b3012d3b862438edf87520f2a76ec03d06b93b6e14a825c9db3091c17e86b09daf07c426cc4a309b12f5e1d583ca8e3f112c1658bd686d70ecc1b544f189d213c438f4e9f888204fc0924d8d894613b46c68d1e86d71b5432a804906d602241f98e9e86db01141b64503870a140a76acc971ca13b4e22d8daf9b5e1c2274bce970101390e1498e42820b038c3a140fd820a09a407e42198b3a172a031c06305623b4414382189da3018c158811e9d9f05f409b4ecd81ea10c2765c75b0b213b266318ec786e6313a762c115086d3b0e3b1842c9d83007c00a80d69d7f1a8412e4d3b9a76020a75ec4a30d512f5e5eb81349d770eac1e44eb9807a0d7a75bc3b306d53ad62aa858e9d6711cc18c85e89d632cb459c84bd16a53abe2bd82a101be18da6d3c0431b4e0172094c0a9005e19c40944ead8232027a755ca7306e62982754c33703a13a9e019807e9d470eb4045422d845a08c41464c7b991e19541db8c7a9d3b192c37483c899ef33dc0814e9b8b12160c2184d73806635ca74ac0ed004919c6338864f0105021e02180868d170bdc11d81ef0d153a461d683c89cf70f2401b8e6e9bfb155c6fe434d8066349c1a64e75874e0f226c5c3a10732353e2c385850a3d3236015804300b918d619f86348e8f32343a3474b9af201c207bcc0101ee2f14248874b0dd23a4265fc3db1d491d2e6a78ea281ef362c6008e75090e302407b8aeb197e2dc46bf864b0dd20f243a58b2d1bba2a64660c37717f51d2e6c58aeb197e2dc46bf8c011cea03dc3a58c0d090e3024328870f0c9233046058393071e3a5423f85c718f22fba3a5cd8b180239d42438c09091e303c07b8aeb197e2dc46bf864907261d343a58e95165939d65758cbf16e235fc32586e90c9e32b46a78c0b18020e4c73a845b0b76303c1e583ad07520eac5968c090e96303273acaeb197e2dc46bf864b0dd230041c183ca997f353c6608c0b197e2e742208e7502aa39ec3278cad1d3a116c2dd8e9a9d4313a41d586ac9d3b055473a8cc11802123c74dcc0f02223a7273acc011d3632fc5ce8e751cf53a6e1d683a9165a05e46044e7b9a9e02045754e7582b211046a78c010c92192c32a8c8f0dd204940038089165a05e473a8c08997f353c5758c010726053c65f808102e23a6c3258c090dd239d624383ca9a9f2bac0a681451cf62dc2660caeb0726353c7508139029a39d40a28cc116e13a961e6850306e212c41ae4ea39d462baa750caeb1d421ba4751c64b01013a862428c011d233a441e54d4f9812362c5fb8aeb1d4204e40a68e75028a2dc45e28d4f17393a862428c0115d60ea474080809b17362c6004e9f82b211ea171c2e311d93a7619b81ce9d3705b40b88b2d076e302274acc8f0caa05640b88089173a001c744c145088204926c5ce95178a3a447448c091d1a362a744ce8916e23a4424383cb0dd21b2c7468dc29d3305346bf8e97995e116274ace8916e23a445fd8e7f06e63a4e37486cb1b851bb622c8cad0dda0f2a744ce8d1d123a461d38bfa9d133a24374864b1d222bac7368e7b9cf62e72748c64b1d1f39ac5754e75872604e40a4813f1ce93a361b98bfa9ce710ec1d4838c9b173a2437386551ce6362c0ac8179165a02240248bfa99832e746608bc49d1701241b64e899ce60f1a743c13d010139de32586551cee020a64fc06d00de07dc64f4d4b9a96020a1b5c04906d53a16224817108f536a62208da89d070d34367c6cf08b13a0667e83ca9cff0dcc70f4e7d84be034273dc139072639a273cc6510cb601fc73bc001011139d65b88e691739362e1c98c0115d60f1c374864b1afe2dc46c58b9d028a0202739c393090e12446048bc507921ba4373864b0cde1b2c32a8dc316e239cc6c58b9d1cda2baa739c15902f205c45968b9d011211040008007069a11440924e71808a0daa737cd3f069939b60a28e6b8066020a345c2970d1539a60578e67858e04d2732c25d19ca0402731c1f1041d146e2a9858c89cb146c2724e6183ee085238cc66b0e31397e070829301fe19843318cc919be0fe4299825a8d170844345832c8b57037c0cb81028b5316a42d583a29cbb06b4048818a9cb70c0c2e64177846e05dc04c4e5986e60f1a302c5a70c0a171272bc5570b2139562d28d2e9ca716742e64e518ab60a6468d4cc78c060c5c28e8cc69c9f155407f8cf799ee163a726c5f11c970bec1944e498a3217a2723c2f90651391606f8e43818203fa720c5fb0536163c71fccfb065138f61c286eb079138ee1d683c91c42022a71cc5a70bcd2c8e21d8b229c6f00c403f4e35890e0f1236bc6d700e9386e0a58e1b1c3d38ce22685008a6f1c9437d84d70a6e0fe2350c68d0d4138c61108c929c5f38bc67e8e1e9c5f00a4716c14b010538ae08d810b051936ae1dd8daa9b4f))) (q (ReplayFast.packedGroup 6 0x5440e746a985ea1aa2338c0ad1f3914560a685bb1a9504b65c28c5b1a562ec200ac12d078e00547b48f7b0a2a18d200ac3c71ed219c4294812d002a046402580330692132428a89331aea0dc45548c651bae1ccc39c86cd0ca60d4404180bd170919c66ec801481d703ac10f43cd827a19c41e64015878e00545ed413b849a035a00acf690276005408a812d006601fc3278cad078e3dfc5c24015825a00cc03f8649078e01dc00a8c65188613a47984015825a00cc03f864d0d9a1924647804b078e14541a78371180208cc00a8203191200340eb83cd138219b200ac071199a00545c2866d1bf627061638bb08a2b12f4600413b825a3da402a83c70276310c62d83bd1382088428a823318c91456019807f0ca21c3c34b848109d20ec46fa85150a0a3bfc11f8513047a3c3c26a8f0b041d04ee7b48159025a00cc03f8649191e0f1c09d820318b605f45d88c01097a32240068e88827704b4019807f0c9a1b3402583c702762e1466683711956300209dc159006601fc3248c8f18b605f45d8844102753da61e38c62879b04f46f743c7879a0f1c1b98c14879b04b41e3837906e20dcc1e68aa7013a04640398203013a012c0198c4f00fe19442408697047a088404b83bf17f637d46284e1787563e9a651c37306f22a9a281c3ab1df50f360968033079a01fc32586e90ca212041e383731ed22fec25e85031df50f3676383c7825a0f1c60f875d17dd0f1e09683c700660f321e3c12d078e2adc6058ca3189d0f1e0968033079a0f1a637c64b0dd239d45fd43c7825a0f1c6ec8c6f07921ba43258e371815315673986e8878f04b401983c7079b01fc1a6864b0dd20f241e6844f07a10f1e09683c71c2e315475d86e90c9638dc5fe4e17825a2f1e0198bbb9c2e39d21e3c3bf025a2f1c11989c100662eec0be807f0c961ba41e38be6978f04b462783a700ee39d403e86e9027a192c71b8bc69f570ef40bc809a9f5305441d081329f4f13a428944f18b12161423e44ef89de13c27d2c21d05e53e8e2c1843499730d3c65c85069f4313a41d886ac9f3f1bf41fc43e9861a17a21ecc3e907b13e76057818687b302c41ec4f9b841206221ffc3ff1b553e3e03d8f8e9f3313a428244c18946130426b4f259e4a3e5e39387569f2b1c7439187449f271c843a785908b0f0efc2c285871deb08cc77a4d7598ca35d46004f918b8e1492096c12d16113e3e2208ea0878b3e041e24d7589d235d2368c6d1090214226bac039097a35d2637c3ab074e31521e3c3c718dd3e360258d66825b04b45894f8b82a604d26d6c0e505190e6e37380011b5904b67bc8aeb15fe32ac1d386cd0dd63d82083c107015a03ca049c097072e0e6c1de8025043e024c075c0eb025938f66558039097a1b3471e8d749b4b11dc3154999877a05f44cc8136827704ec6d24f8588823e127c4ca6f06e6297a7c3c483082211fa6cfc2b91b3d3e1609f84589f0701ec2208efb1f033a843734f7f82920f846d84f7d858e061a096c311025a061a7bccf7916113dee621837515553de61b98afe96b305340a28b589b5f00cc0a28daf1ef105fe028817e9ef311040a2845a9eef0dfc3c84f7582da04ca367c3e10d9e370a55ac487091e2ad27b9c3e116e13dc60198f6f9c2e0f227b6c47308ee10c25f2c487091e2f927b5c14d16d13da61b98bd29ecf052c6d84f65888210ec5d74f6384a6093c09a4f6186e60f227afc3731ce93d7627386ac955302745544edf891a3b7a7acc64b1eb13d6e00f812e9eb31ba47704f579d02020a2a1c3bd0135132e29d8543099536e60b98db89eab1624077828c9ea73cc43734e658526399232cc13f0cb1321e1d68c8699af065466b4d23828a348a73fc3a71cfd377e2218dde825305040944e4f8542393a722c2931c89062614a8188824f04fc0934f0589363c1278bc5530b21397618a8e5c9b930cfc6e4475f848a1d7a775c03b1dd53c4614a8f169e1f0bec7884e8b87663a2a76dc2ff1e1d395e2ab8eda9cab0a5472b444585fe39520bbc3bf02ed0f6622283d89af705c46bd4d5d828635726bacd75069d06061de81809bc313ec6f04f51879234fe69f834e88d710ec2354f4f8c961ba477d4e7d87b63d3208bc1171cf93d3601d810f19e5340e681851e9e97092c122802f029a0322369c0330da635fa7a4c48f0795366e01f8d9a9e8f124422c4e939d26387a7a2c3a706ee0db26ffc1491bfd05be0a8816e9e8705c4224815102613d062458f3f88763a6279ec6531afd2aa601d8aa89b0b13446c2847a99fb3bec67e8f009e77012c04e8d0c9e730e6404a4e35875238d21e3c3a9078d3cde0218de69e6b10ec22d4b35868a2cd26fdc13b1bf537a609d8de89e6700ac1048ef083cf00240f34f31868210ec1d786ac9e5f11cc2f34db7807e36da712c4491c493cb621d845c878f12341e3471182be0edc245843b0e210ed621d83b49b030bfc2d282bd1b0217320c4cf17031237f2795c0af025d3ca6200847a9e4f158412d4f258aa60a7c2c74f2385423ad2790c0ef0319335e06f829919ae391a78fc6b319953c76359869a9e37157412c4f198aba096a362c3290d8a16fa78bc55704b13c562d18d2e9e270c5c2f44f118be23ba62ce85ce9c8315447204d2388823ba469180809e1f16942e74cd3854a334a786c12507060222785cd2d0d11) (q (ReplayFast.packedGroup 6 0x238c73480ed1739062657580290e3600fc1a180f707da0d7c2588439074613ec2ba8567031239a45ce418981ee0e8c60584e715d608346068a3900ee110407686510c92120435685010f1206243d1443995d600a403b820d181a28e421c8449173a302c07684e90c921ab41a08bfa92271ab432480ec91cf1c6c01f80f71b391c6e07b8b711802239c5fb891306e2330454c871b1a81244e5b88c0115d631bc6bf48e795d635fc32586e9041a303479a8eba91c7192c37483bd165a3a44600471b89622dc45758d7f0c961ba432884810c9201dc1068c0d181613a46008bfb17ae0d047198fa089f713ec263436b8e362f12171c17d08fd08365f782e3173a11041b58a4f178a2bac38d820d11c6302c0408e970c9e1214656845d0b6e16ec60785db066e0754211862a85c70b8c1a180f7194908365278bc515d6083438dc145029a2e747128b70841b0b8c1a180f714ba2bac106864901010836220836b0f020b8c5758077149e2f1451c8c8f0d5a08342588c0b010219442408da3181e126c472844f0a1108361ed834901ee28f452088e706be3ae46be855f094a004454c821716e2130c71188dd1aba36a438d8b2d041a081417e81610d4d0b8e575807706d6293c5e28a3917ee0cfc01989131c4a2e7422081451cda1924326864f0d5a1b34656891d07b6126408888e503aa035422782e2923b0d4422e84ff1815244e5fb8b711e6a372239fc2b91ab90dae575836b087204e451c80810ca2193c3258481195a1ba4605873f0b6e1174284891307923002489c4b107b603dc1b8834b06ae2fda39fca6b02720204326865f0c92323c1b58449173a10e45278bc50a1605545b8802f1aba1cfc05481590a5a17ac24d85db1b02244c48e844f066e364a535cc0b149e2f1417882e514ce35d46074a67893635821b5c3bb149e2f1409c836b01ee29921b5c01d06860e745fd8e2317ee2cb479a8a6709320daa533c6491d1d29766528b9c949f3004524ca3919fa2baa499cf010ca2193c2408cad1b2a0e2c4994a3994722fea51dcd97153128e61d38c0080eb01d45fd45438096150a256c1fd095a13821eec14500ee0cfc7368a6707ba35ca51bc0df1db23b2a51ac6211a1d28ae2fd81888d430654723425984b21a841074a298afe128c7ca40e781ca039c04a4a0d89d216ec6ab4a0193fe3dac57249ff8292052c56745a58b4a0af2076c145010502d61eb80ed016927ee0138a4e8daf1b5c7a241258cde04924f9c03b195127be1dd8b6493db08847d549eb841232da4f4c10f027523de11c89f28a07093c129816d02a204ba046c4871e7d009e04680270a0600547e58a38804f281c0468015049a094c47b86e90c9602046bf84a100fe04e44f489ed004e0fb406c48f794be3a4c0464503940e38dc32586e913f6140c1d38075079612444f545038a06023452489fb014a09cc13e8213140e38dc32586e90c9a19143288697006228ac51d89ef1dbe090c52e8325077a29ac24b809711ee01047e849fb811a00544fd4503811a005428189fb9f96294a281ca49140e088465b82091c6e192c374808d13d608cc28189fa93fb09441278e08811b2924128824f011a08844ff89fd044e19b450649ff942202341108a4904a2093c113866d146e27fc7438e0b145127fe1d68f4e8cb71ba4373864b0caa321a046ca35149227fc50883ad0cb6321c04686510c961a5c374823f03320f2a32dc6570cb6195432586970dce020411f819f079527fe50089fd075a27fc7b1808c93ff27f40ad89fe9e171d442c74907877e320448380989d2739d413e827b04e609fc7c48a5f14a60ddc7e58f0a9d07124401b8e9307c20e0c7414a4586f238f24fdc9fb0412291251dc9ef041228ea7e7c38b08b919666f280030cb139de3748e770dcd382e1d68e0b02723f3a044c0890caa1b9c1d68efa9ec719543738efa940700f41ac49ff82b2093c12989fd13fe057c09b84491405382e13d827f049e094c0978e0b1ec5383e70786489fc708843364cd186f2334269dc02f1a75266622489989f97012c7e54fe18076045409d4fdf8242055a7eec48d18713f6e1ed835c9f1702bc1658f8a9fb30ed43244fd78aea1532277c48b18c10f76324855f07ba13bc3564fd599920fe27e9c65301013f460d080589bf711fc20284828e1b05f404d444389223b920aec15d1bf6110c3864fcf9e9e0202280c5bb0a013f3601e837d1e751a0634081a29f970d0c01e8d4c9f930df468e4fc78e62375a7e2c37318a105fe1de817e8e1b19bc386846c9f8705145b041cb82da072a7e0c0e5030d3efe740807e9f7b0bac06b4fbb83ae18ca7dcc3a71cb13ede16381369f6b051463d4fb38cd603fa7d8c15d16413ebe0ec821e9f5b02bc0a780d09ef705145d94113807601bc08980728277094c09d4ca39a5a173a52ccca31ef5072e0a881ca93e7093c128821e86eb29641ba89f29f4f1c045914c8b991614227cec3b70d593e062dd8f989eff32b422e4f698a8a171279ace8d18013c2e4fc89f7051938664a485fb12c51406274850082832c840a08b1a9beb3e0475d4d758b76246222bc38b08ad1b4625e86d1195535962748e1897ab05c40a882c717a9322e0198c8a9a5700cc03f864b0dd23a42554c44d17ad270673783c89267052c2dd8d64878f122c79a4015878e005460b4733866e) (ReplayFast.packedGroup 6 0x17ec4da4e4f9d0238da725c5190c55391603f8c91194d38fe061825a9c673ef406946dd852a1b7270fc3a706ee387a074c0e908051ae617e8d2f02ce19e633c86b89c4f1a9c3a785929c470bdc72044a58ab2167c25285389c3710ec6fc472f9bae1cbc39c86550ca6329c000807e9c2310ec76940db86ee036a0e9c1d303c9382e2d182be824b049432b4989890e2622700c44d1f311cd621d8da30b76122471387349bf301e47ce4df78536064e0c98e468d4b066c72041058aaa0414352858e9ba70a6c2aa81951c8a33966728d1a9b5b17fc6d64dcf833602f42fd8e4104da393a6dcc2af1a1d017e02f80a49b5b0a6c0cf8e3f1d6936762aa83cf0e391dbe2308f0f0ede0ff218ac3151b59364e133826b0bfa36360d083289b0f00f40fa8d5a9b03068417d85f701fe173c69686609afb03840814d7588ce0c140828ee90edf1bf43b740fb80ae03ea6b9c12b012206126b0c1b700c534ee2b582a904c503c60788e949a6b037c0cb8e429a5703840804ce781c20f3c06083fb19ce0402107c56103c23afc1074d2787563d22129c4e907721b92127c24f04a611247674d13883e10643184c4d989a1282235c48b08d51b8e11383b90871130e25187230dc6130a4f9c24d04a627ca128c2510a5133ce02483b3044e10e2662c7a90cb717d43d2425193fa28445378cc5140e09441278253004e196c748866d0442297c7c48c9314a6195c08c864b010235fc09c8d511435196e128824f1fc6196a662ca0714de27f4128824f13ee284425080430c9219546624ce182861172662cfe31d45330639883ca8a8b11dc18c80ef0bce15142014b598602037c3534a8593b617b44ee4a7d94fa05345424ad78bf2164a56ac04f00dd0d460198d2706a1258e1a2834307e1255e4ae895712c52b262da8b34958f0a0419d4ac586120cea4c6c473093d2616186860d0675257e5ac895e93072b5c0a18ac892bf257c56a8ac692bf052409f8ac492a718942964943802a028249fc98312a524f64a1893f08a6113c49e4943930a26342288942927f257c49f4cb19ef22bea02fc0a100be026a4b0c96115ba052c5cb4ad382962d9a4b0c13f028a2b924adc14502862b4a4a9c96112a6113c4ad42bf85fa0afa654c465060a3ba24ebc7e3004927563ed802493a70e5c77c498f8ed216324c1c98308a2114c4ea498393a611544eb495f930611544c64959871e0e4c23f49578bf22592082c467020924de52c8937184e0ddc618493b8686131249cc5ed131d076622a84531119024e0ec8053012524de52c8aa283f307e449b895708ce257a49bc46508c625620fcc939126e118449d41f583f207d238dc1f701221c6a652cd3508f12c8e2dd8b22994332446f34089875a056c0444c8d9f76087a0fac1f50049321e2c988ea98f3154c2c74c6f9a5a1742607c3ed1d8930360fb82388aaf155c6fe81eb9bf21d420f2c02b00b100160f5800503c9302e29d8cc4981311cc0c34c0183c201d25fdc07700f92fde7018e211f712fbe0b686f297cb1acc2d24bc59f8e2f5a5cec48b1d3108de11b8c809457078451544fb83ee13ea5b8c24d054a0a32197c2fd19950cae197826506552d9630485e493c70a3c6708e4a8dbb155c6898dfc8a031b744f18501137d2cb66f38e211dbd2bae015820919412b861048074955312f403a4339893a0ce236ec5c70db91a8614c86a0953312445f24a6b877231e251ac2af1469169617f85a493d300ec4f44107809a041a517c0e51cb907760138a2e806b00d40ee4a638776361a25cc4b91b19297601c8ae08b5f16bc1d14a4f8c9638da524c209005238dc644864d00123c22521c3a71ec631f2520c44902fa298a51fc04b013a05b479c8dce846b00fc08883ed19e505de11a81771b710ce619c8dd2947b0d047d04a3b9d2e194432583db09021ba47524543846605f42a14a3986e634aa501c02b0412017248ec2091919244e3748aa88d5f13a43578dd691cf152426345079a8200f425883590a0e0f6c7e748e3877238023d1c14d196235fa2f2c51d062e17923c4c29104b11b764f185010db91c6e18a82388a0317d428046dd8bda26f2280c5fb13c913ee18a8f5489531b743ac44399c22022a03ac07518010dae7b3814b1bee1c2400086531c5903de2258f8a811b051c33e8d4480eb10e45ce836b153201d46048a3901ee121c0468d9717ee2bac0198a49178a3d341ed8bfb1e6a39bc72c408d86d62a645758b7100ea30242438a3901ee02340a68d3b07b63dcc1b88a0317ed10e61b58a9900ea302407b8aeb087200f41be8d9706b22dc41ed808c887301d46048aeb17ee3d64736436b86d61ba432584a115d50dae03a8ee1181101d603a8bee841b00f46a083590ae613ea03ac07515d506261dd85250a42176c2964075831228e403a8a9918020dac596809d178a3d3c106436b841a0dac324865519262fea1b5c075153230041b58bf7007a0d0c51c80f7148628fc1108227181a0eec27c84fd041a192c37483cb0792123c1b88c0f1a820d642ed83e7095214921b5ca3900663a347b7435f802a027a03ac4a10c961ba403a8c00841b0204780836a831330040c48bf71d1a2bac019871b041a303451c8a3d14820d7c5ce8e251c362f121eec033067e01dc220891286bf11041ee418981ee1c6c51d88e70e362bac01481890732)))) (q (q (ReplayFast.packedGroup 6 0x69c2cc8343002e00842b488970ac21f2c7198d168ac30d1c1a1842b082e1a746a28882834f211c44388bb0ac2207c0f0893b00fa0e741a18397085222c420b848909262fd45e081a708f524ee1a183450f9624ec204856907e2229405b80e1083e2efc732493b8f960d0c00b8021112e38cc5b54887868e0d0c443473785e20712302c347127507167d1807d0fb207143f586050bfa17dc3f687ef0aca169c2e246058c0a1f540e287eb0fc210a401080170836034c69d46058fc207143f58fa30fb20d0c00b83450042095414787370f5603447f287ed0aca0fc42e286050fba16b43f785631a361f5c5f2869a9fcb01f41a18fe38b7630ea39bc1c508521faa0e2cfa30fb201f414d85fb0bfe17d43f687e10fde1814642856f0ae21f3c3ee87d51ba61eac0e2849f08be11bc39b87de838b1f840e287829fbf231c46585ed11913f462f988c69f9f15a44b14fc780fa005c01080d101b2071c2118cb49f4714b47d14fbd8fda1fac2fc87e09f7711cc66e4fa39f461e827dcc0170042034420e80d89e1b0d1c78649c3903e22ec60088469307270c4c14fa380fa0e741a1802118763e8c0de81b1038604c45d18343002e008416f82e701a22ddc0a185bb0fd93e8e1a182e515f63e8429687e89f430d0c0a58bce9f3b3e747d088b30bda22c27d0c5f30bf223427cec8cd119e17bc4574e938ffe1f844298e930f7d3e562b783f09f170d1c2724f87868630425dfcbbf11053dde7bb88d10bee22c27bbc5fd0be222ca7b9c5fd0bfe2332792cf25119a17fc4584f63919e17c44664f5980fa3c942fd85f11d66233a7a1c1bf0f493c962fd85fd115d3c6e3e485fb0f6d3c5e43e869d10213c3628c84dc9d770d1c45a869d102d3ab62c285a71669397e1478f1a925f0e7c1cb892f05562b142924b6b81822daa703c0c107c937c622787e09b8f0d0c033837e85c70b8c4114db59b6a207a2a0c34314a909ce13985411a1d36566ca88c29b6b203c2fd881c9b2b23042fd88689a8b230c4528363184d34a642f88810bf6220a686c8cb118e17d44364ce99192231c2fd886c996b32d44564ce58f4e06fc4584cb5919217e44634bbf80ae1f2a51ac15f1bc501f658b8a35002a314c5ab807d146a3a9c3248655006637947018159177e272e1ce89ca995f0e741cb8f8696c72d8c3ff81a10fed2fee2208a3c971f37c4430407d80fa2faa5b1c197032a21924adcf250e8901f658b8c6700fa008451a8caf18a62fec09c8017196a0f6c069814d171e256c5b14b8f946a0e7401081311e8605645c78bf7890e2fda65ac373076600cc4e04bfb87662fea03eccaf010a3ab403e4caf946a00545ab4ca185b2342a03ec017003a01f45ad8d0d002e00746da8055031e01a4212840d08321df43d287950f263c8c15080e119f12d6e1a18b5a80fb01f458b4b5b926e3dda03ec343187e005c010801d00463c1c019807718ce314c1d3837300fa11444e04a35868630fa4e3ccaf08b900260068009191e19544e34a1b81c20a8467f858e93a309e469449cf95b6050c566420d872a083238cc71901f9272e0108fb69393381c66649c782b63c324e2cb8b09122e0a4e1c14d16b526b62c1842c8b9f286c5038dc914a512ae1a384aa8a5f14bc2e749a1877e08cc6f646e38dc6089c0008cb4933708c427c82c3043d26066508d4488af34e4381848f0b76115c6ca431585620c524a8c0c11d9d24be1558d32910f159c26242e3906617ec418426d8aa239042c7826d19f109761508cff0de9083e22483bd05c503ee149856103c2097410786a304de18ec07d46f58aaa164214ec29d1e2d0f961e78d2b0dea0f92442c29301761574674453d8c3236e2252c4a5146a273a252c569138615942ca8885094a14f44d644a58ad62684442892f0ad2270c2ca82450ace27242b289d112a2394434d863d19921292442c569138615944e88429110914f64c0899b0ad626841228567139227442ad892f01820a4c12d869b0d4618f4664863b0a7a1296252840f110b113c4e344a5925e0f6c4428887138a10bc2c083cf01c21d0c1fd8485094a0ebc21d8dc708d914f62b589a10526091429e8ebb1a6a272c4e3840f138a16045ac81ed09c1254667589a11eb205640ca8ce51386106c20489c7138a11f4231895113a217f463949519cbe02ec178895099cb33ac4d082930ac633947214f5981be038c49784171389260667582af1b72159c7ac8e6113013d664e48c0113413d3e0d5809101413cfe09f83289e730bd466543c58aee10da1d5c3ab07893a7624e8cea9bef063c7ef43f981c6118c2ff8df705361b0c3a986fb07f1356e1be8d5a8a673a7404043f987f214cc2c74e819d023b3a78fcebb0cc216aa784c5691b713be62c082710dfa0ff276cc2a11e2d1ae609186b89bdb37b404d425980ae0962767c2931e313a4e0918e929d97030c05e87b28fa31f443ea81e10fc509662b081e104b13b1600f866c9d7f18442964ebb8afe07cc5ac4eb99f2e135a64ec1c319393a8e28e852a9d2b015410b4e9381be1ae2747c0df1db13a3667c85909d0f00e44e04e819e3e1a6a0ffc51f03fe148a6afc4fd1abd39be25684e1068e00926f5c2f703de0a5c6f543d18b76123c1e84da38b123e8a660c48f1982368a18ac1f7062939b60bc81ce9cbb0eb47df43d187a23efa72cc9d913b6) (q (ReplayFast.packedGroup 6 0x136e466807d1a520d1c34e8d9513ae136c4c6889689b715542c8874f0e42332420888a506c6136c3a4850b1275275e466857b0f96263444b86f50eb610cc237854519ba201c747885c931b0d1c1a18cbc8fb7017c0dd88cd00fa3c9418e8ce911a20d0c786837f084e103420c8d9500aa1f2c452889701c21f6c6da8dc70f4d1f6e2aa829b03e21bd467a8759064a36420ddc88700be069c03e88bb03761f6c50e41bb80be22ec0d381bb11621f6e21288830696106c44b41bb80be234478688c30afe33ac4238245051e03fc441841f112e270c2cc8413085614ec45287cb16ca03840d088331c860bdc0f98c9481ff33ac45d81a70696225c2b485991385017e03e85fd01fe017c0dd87db1eee28742f2853b0b32275a3edc1bb01fe017c0d3841b110e1f6c2128f8b17ea103c18b851d0bca3acc2f4853b0b3616cc22f84290b32263413182f91782204c44887bb111628a44274bc18696205c45a87c1113a2154514c29703e203841b182471df12636408887510f61ee443b884d10fa0a5c0f8855b01c216041e7824705ea3af23edc887034e2d843ed41bb81fe017c0d381bb131a106c6008a29084a221c5fa4a29834e103c7dd8eb31e5e166c2148425110e142c5e0887f102221d443d8877109a14642ad83cf048e28a443e4bc196c21464665834b105a205c45a87c1113a2f0442a4ccb904e204c44887bb1116213c5e0c23b0afe015c0708bc09803069c781842517ea3cbc29d859897eb222445e834b1131263603e85fd034e0d1c7bb882b0a8a0bdc44d858113ae3c0c67585990d3a22a441f856911560914147888d03e60d2c43c842b0f7e038476a41bb81fe017c03e85fd037620ac3ff898d13af275c44388a89783091c6f549d7902a33ac600883e931b0bdc03e85fd034e0d1c7818ceb0b321a74454883f0ad222ac122828f111a15fc0f9834b10f210ac3df8e5101be325a3edc42510fd06ee07f805f034e008c00b801d004210940dd87db110e275c1a5841b0fb906ee07f805f084a00741cb809b034e06ec20d8bc1131a3c0c050879306961e625e0c0a10f2126362128017003a2f0433cc343126d098e400834b0ff506ee07f805f084a005c00e81bb037e01b40d38a590f2106ae1a38f1680bf01f42fd831d003a0e5c3f58ce91e4a399c0d5805f10b616cc2f2809b1e8602843d2405f835601f418e85fb04c63c6c03e805f063a0af62958ce880bf3c940dd8e67063a33a41cb851d00be1e92131c5a3048e0c7403e85fb1e4a399c4c681ab100a0be46748299032a037c1318637047308e428c851d1b2a07cc171423983da01f41a384df1b2a07cc17183171e26117c11c808502d619e415e498d80fa33a41a3857f0b023654451851909be11bc14085e884c701f42fd81ab100a0be435b8cca835701f47338f250356263207fc2630272005c0108f7301fe33ac5fa40ff9ee602dc03e85fb063a0d1c1a28ce91e4a399c7868d950afe0fbc20e8405199e1f24451885b0532066c070824705ea03fc33086b30d4e382c0f9880505c614747ac4f2f86323cba7b9c13900fa0c7400b802101b2034c6758f250686045421389371a51098e03e85fb04c63dcc22a88949ee701f479285fb1d961014422841d11461f240cd80e111092f06214807096c322dc1a5889284c72d841318ace96c3098c7e7813903b211540a2889902622d82131cbc119d601f42fd831d034e3c947658895017a3c6c131857511720d2c2138d2884c70a9c1314ecb86860d14672c57707e12f0603e85fd17823f3c39b8429107e030c4464bc18bf60c7479288450176030c78d841d11291cde765883d01761eea0d3c737034e04e46728bc11f460bcc1638d169a8b3ddc43988710bde21925dfcbbf10d91cde39b856519ca069c09c839f07220d0c1cb85c50e3e260a672cbc10e6e069c09c80170042321606c8bf588460342139c2731d592f066758736943b23242fe88ac8e6f3e8c03e8f7319ca069c7f28d4510b61cdc0108139073a04d403e834317ea32144028123143a3ab42b88bc09a8b3ee46a24dcd8ae23ab26a2cce500fa17ec67281a71fca217403e8f25004204e41ce813506862e8c57d81231f42201c0d987a699cb3e8c03e834319ca3f8c4384ce59f4621bc39b8dcd1d5a15c46a247378042069c09c839d1fca04d47d1807d0686339443788730bda21c47f3873713053f9e03e8fa319ca21bc43985ed05da21c27dcc2ed1a89339603e8e671f461c140d38fe505da2f0609c8343068a33942b78fb907e11c165e087049fcb0b6c7d1807d1ee714b46744f63883a1eda098c39d004204d47dd81309ccf3d8c2fd85f511a1351639b8d449ccb16142d3825116691cde0d38139002e008406c856f1f4601f42e28fb90b4e2f0439b88649b9b09444364d45834e0d0c4c181a702720e740108e669a2f0d0c4c148599006048c42c4ce58272005c01080d9068604e41ce8021026a260a5facbc1115e16142d38bf504a22cd42b7845111292fd62ff88c697832f0445985f5115d2f062ff85f7119d2efe46585f711592dae45485ff11711cde2f98872838b0c5c28e8c0c834f07140d38fa31fca0bc443841a79fca069a2b0c363117d069e39b81a70ac2071249dceb3100d158603e8fa319d20e7c01185610f4e028429582d91b9915867b98ce4834f071439b82eb108e) (ReplayFast.packedGroup 6 0x219c2b98860836b017c07f887300fa21bc2fc886508de218c23987f701c6117c0c38839052a107437b8860830f03fc02f88730b0a01f41a38345049a33ac43785f910ca061c3ec81b5166a333c2cd884b038e218c11c845f08e61fdc0f782bf01c6064435b87b70df610743a188608473017c0798ceb10de01f42fc849f10c9071e1a2834701fe017c43981b5199e33ac437807d0bf221940c387d90a8a10443fb81ef03221eda0dac05f19d621bc03e85f910ca061c3ec857708aa21820c3c05f10de01f407f887301f621840c38d29081a218c0da853b0aea3cbc43387f701c6109c3db82a10dea1bdc3a7845f0e420c5c2f141b59a520d141a38ccf1096091c2c2824d166a166c206886319d221bc2bd8f0d1b2a109c3db82a1036a219c25186f51b3a1d420dac3430995061e02f80fb10c2069c1a3834b10ce15d426340fb86860d140678ce481e7061c675805f030e03cc0da88650382063c07d41c1910e219c0d3842310c20d2c215885e81f720e43db80fb0373113c43040fb910e219c1a183450ad2107c1f8859910be02dc407805701f506d602f80f3047203cc02f81870836218422a87d881e7061c0dc81c9036a03cc2a38499197506d607f87a881e70cc40e080210836071c0e481b5055e160c00e840f01e60a340f682cf0f1a33ac17e87d508aa20f217ec24706161cdc22a87bb0ff6222c14980df1d9e0bf4184430b848e1f743e787ab0fbe0bf414980df12a20c262c08c968373061c00b802103720b9416f8c8505ca061c7e782cf01fe0e7c011821f03b23a8c3f741b9830e0b9416f8fc71f9e07643f4418780fa061c2fc80ff00be06e443988650612126466e430980fa061c2fc805f0372219418481b30f1d0c2602f81b900fa061c2fc8865031e07bc11cc1bf0f1d07be02f87f71096168c03e85f910ca1f6415f86b708aa21847b182fd048e03fc02f887300fa33a406f82391d5d06e603e81870bf2063c07f8023002e007401081b9027207bc7ce8cb51e0e0c340d88c9d0ffe1efc1678853048e168c17e8e0b1d261adc22f8eaf07d2392428e88ab03e620aa0f7c07d0bf206e40c781b50392071c3c287a90efa07bc167878c83df037c18687a1048e168c17e82bf0d721adc22f8eaf07d2392428e879b03e61e1a0dcc1b9038207243c141b98046005c00e80210fc206f4783418780be21bc16f805f10de21140f7818703721f2476780bb0fd606f43d241b9915e017c43781b9035f114c3f5418780be21bc34d86b3030e1f240d781b9100a1fac70582cf10b5061e07f88cf030e037c07088050a8a228a0c3c05f10de21140c787a5037a22143f540ff80be01f42e380ff1f3a3f7c31e85ed10de1a3c0c381ef83921e920c3c2cf00fa17b4422859d0afa0e7c1ce80230042216c17f82e50fd604d40c3881d05562b1410f418793a215741228291061220c40f7818706760c2c40282bf02461adc5cb869f0c6e064471f80e30f92225420588a2830f091413a82ad0f9202ec78c869b16b2061c3534309852209141848f8b158a230415681f10f9202ec78c869b0d661a9c15f818781c220144518471030d1a3e07f805f00fa18f42f6886f0b8e3e741cf802305461a3c56282cd043d1a3e03e85ed031e06d40e381c1100a1f243f580df0d1e0b3442d468f8b3a1ae423388a308aa101444a463d80be21c416f863c860f0e7c1ce8285060e2b2231ec05f10e201f407f85c71f3a1bfc31e868e8dff0d0c26489c28d1f017c43882ab042918f63d3828104ee0af60e4833a81ff171c15e80ff0a63093431e40ff80fa03fc298841b1126069c421840f084a10a4450887f0f8e2d841498f0319da206c45f868980ae0d8c6734531919217bc45640ff80fa14c407f842b084a107c3e58413116233ac44b88a5108e118407080c105261d0c37f84931f6503fe443853101fe220a298c88704a20af42e3807d0bde14c4454863d0852221c42084250836005c01080d70836223c3e080c110f6103c44e86891d760d8c5bd4689802e0074101807119b514c603e85ef0686005c01085310856109420f8ceb111a035c2dd8d6c8a6301f42f782bd0a621a24784888c8d13094415e85c70c7a10a420d883d055e005c00e807503c2204c10a8217158e072403645318b3a01f42f7857d034e0d2c29888788c7b160c1cf839d0ad62cd416685b48a63069c1a583db0ab20d0c00b8021085233ac20787b91076035c43b8245079e14c429c84b31ad914c631e8950857b171c02f81a700fa351420d88610423221c21288670696217a02fc1a700fa0c7402f85c70be2351473384250836221c44181bb912e0d2c45d405f80be234403e81bb063a233414d82111176154c15e8f93062d0af60dd831d057a01f226dc07d068e07b426f8d9503e60d8c17183fd08be3c4a18bcce90a16147428c82e31b2a07cc68f421180be06ec466829b00fa3c9418e8ce911a2069c3ed8d2909b636d43a48f0d1b2a0c5c171823b0d12142c298821100aa2962344c345182a0d8c452846f08060a0c2f4431780fa0c740dd805f11a233a47868d951e4a233414d87db09b636d43a48d29062e14742f285e91d6616cc22f846f100e217445282f9048e0d8c0718ef88a631a3c3ad86890e42135c29885908e9333a40f881ef1b2a3e2c17144db80fa33a41a3869d1b2a136c0f98ea305c5))) (q (ReplayFast.packedGroup 6 0x15d419383db0efa136c0d3807d0f322fd41a585f5110115d626d806f00d20d142d38d10864f1df426d807d0cb61e84034856d0e4d075606183db09b601bc298843281871df40378425084e030c14c829b0f91030e03480c303aa15b43cc41d58efa136c03e8347068607542fa83268ae315b42b8884083ab1e8412880691d5a181445e40c380d207542ba80c301820bc43d5457583aa01a42ba88450f9202f417787ea8aeb1df426d807d0bea15d43d0825100d21ecc6e687cc8aeb01a405e878305de1e2a0eac7a104a201a42ba87a50dfe075475646ff89b601f43be85f50f5115d63d2855f0b223bdc3a844db80de01a430d87a0894709342b8854c83bb1ae46fe858f0aaa20f2082c29b020901be03782f100d107562b8878a80df01a42ba85c30aea01bc37f84a303aa0774034839d072e3ab43cb87a90e92136c1c38a328e930d1c1a28d588aeb1e5c03e806f0dfe075425180690efa17fc3a485750bee07740348ead0fde114444c474980fa01a42b787488efb01bc3c746ff8dfe09443d046ff8046008400b801d1e0e1bfc3a4807d00de1e3c3c1819f00d20e741a38345072e35647568583070e1ea43d282fb09b636b4519879302223b2c37c474980de1e3c03485f70f421c9e73287a88dff01bc3c780690b86159403e85ff0f491bee00a8af68df30d0c00b8345004234141f846f79fa222b237ac5651d591ae606586ab8ade258a347c56f1d591a2642281e1117118f61a384cd09b915d62b287a48a63069c44384250371136e29884da80df0b9c034406b9196143c45f406980d2005c00e8b5b00d601bc21087930f4e113c0348b5b002e0074035806f084e1e5a2b4c815115220fc0f881e10f11157610e8f391019151e22f846101de227a2a2c45f08ca118440380ef114914f6226838c8a63117c23080ef0f29147616c88548a2b206c0f0884289b711943c244cd873e005c00e8397004207fc737851e898f0bd46c48f3889730d1c1a2824d1fad11c646388a10f8e210c2388892894b00546194473868e31fa034c7a100d21e9a238c0c1143503be1a280ef08050c564678461115d0716150858e81d30a8414c886e812f15742a8884480db03cc2f588950f760a6c239406980da071404b85c701e6008c00b801d004201a43158f07083e113c3c94069838a1e3c03680690efa0d0c1bf805501e617ac30f840d08321e943ca87930aa2373c50d878301820bac3c5406d812e0d1c34e82510b8e0e7c1a18017003a0e5c3cd879116b601b423880e9062a14943c3850f032230f2074c79b0b8e0d143c28caf01d21e541b18467189511c62c4879506c629820e2c0970b3a171c07985eb068e1a74128839d0046005c00e839700420aac3108625038a2d6c036879b0f4a3c1c2a8858d0e9e34b413881830f0a1e1c27d83150f2a11e42308a74838b03cc31286210556025c2ce85eb068e1a7412883430046005c00e802106fe01a402a879b0f4a3c1c3be82a115ae1d3c3ac8d2d0c7609c40c187850f0e13ec3ca84611afa3b6c0ce878d05a21e0a0c1c50f1cb5025e0798471012e03cc25287a90c12183c0e284a30f1e063c07985eb0046005c00e80210f4a3c1c3c3829b0aa206640cf82f70b1e1e143c1874f063203943598183024204ac78a878c80d30d0c03444a38046005c00e8021094501a6034837e894b025c3d481c501e618243d2878f1c461e1a04bc397003a025c3d4851d0a51128e3c78f0703421df2239c55101c233da238c6110f51118e4668c7911750ff602f834501de100c24b8da480bf017c079887081ff03cc07f88d0869f0d1c1a1854f0ab21544193c4cd11710c5e23188a686171b74421430785ea0c9a09ec30d060d002609e80088613158c71f42fd835235ca171c2931a35024e1158092855b0df4607429180660d3a138c5ef1951096615086f4848f0abc4c242398aca14f2079c5b701e5084627484b8838300bc28a41b582923a0a0c8cfc518c9061e1a3869c81e7061c03e81b503223e7465a80f3073a005c01082e505be34cc7de82ad059e034409a895e832306444a981868323070410841238322048c5cb4211836a231a0f7c015014507060c380ff11960c34079833b055a0a8c3e388431caa1d441728cdf0fd202ec76741b5836a10940da841b030e03fc0d381c10a6212945fa889910923c0c676840f0852208446288a70f9a0a4434441c1830e0abc079898483731e643c8834b0f2506d60798187055e03fc0da8985119506d60c380f301fe06d40dc88b3094a107c227889883730abc69941b5830e03cc07f8db906e2221c15781a70ad234cc5fa418781fe017c0d38873030e20e40da886d110e3c340e0886710d21edc14981b9069621842b48599101e07c412c41b980be06d40f7886510be107c0dc41ef836a017c20d88610422069a0dac07d00be03cc43785f910ca06d424f41c782ca2e5a0dac05f00fa21bc2fc8865030e20e42ae80ff10e6117c237847310c61fdc07181b50f6e071c69482390e8607ba11cc05f10de0a5437c8cdf1a3607be20c8860838f017c4378245052a071c42581ef0dfa1d6472a41ef80be21bc071857b00fa33a407f887307fa0d8c4348a370a32136a0e3c0e300be21bc2bd807d19d203fc4398347068a16cc66783130bca142c28c82e31b2a0c040f986ab04e21c9c37e8d1f0e86) (q (ReplayFast.packedGroup 6 0x215c137836306c20d9442886e50816003c05c87b484df1d6c678874f19921c8426c826f1b260fec3da840b10a10b763858cdf115220fc72f84bd0b7e168c16c885283730b440d581930372039412881dd089e0f8445786dd107d06e604b80e504a2077403e86030b0a0d0c44a883d0536163c3a88cdf0e16397c2648097068e0d142bc888f0a9a12f42cd85be832706ac072825105a20774183819301f606e444a829b0aa20b720dcc0e50372155414d82dd8b1e1d3c3598f3905aa213c1a58854843303a46c64193835606bc072825105a2077403e8603060e06ac14d85510b1e1d6c6788193078a0d1c1a28ccf05b9064e14d80e5019a0cac0c9821886571f741a587e2860f06ac072825105a207742c284b90b660bac0d782dd060e113c22987dd019b033476543078aa20a6c2cd88530fc20bd42c78e410e9e1acc69842dd85ba214c3df87e105ea1a9216ec4530fae1eac17a81a11c8106be0d788ae8357039412882d103ba01f430181ab119a0a6c2c987510eb6337c67882dd060e217417a8329031e0c9e4a18068860f0a6c03e86030b0a01a41a383450b66333c25c854f0ae6211c44b86dd06120b8c05b87ed0f9606dc031881f0476087441942dd81ca09440ee807d0c062334458829b0b261d6c678875119be1d3c3598585068e0d1445d834b112e0b744238577199e153442e859b0bae176417a8d2f065204840c781990342201c7e087ca85bb0a6c03e86031e221b740f080b7103e0b7419482f705ea20cc10e885c85bb01a40c781a100c61f2a168c25101ca0b44438868f03aa2e3a168c86501ca21bc0d585f9060e219c28d874f0ea2337c385832705ba0b42193c72110ce0d2c43085f90aa21ddc1a3833d068a333c2bb8839043a208c78881e1097a203c12185bf0d3a1a542cf88690a7a07cc2888d1e860f21941a38343089e32f443042dd88a60bac3ec42d19072212c2d18f11097a155a138c3fd08161eb210cc32704c507767928ead0d1e15b45b5834b111a17fc44a41d58ada3ab20d5c0e506863462072c1d510f206ac42f887f01ca086444085ff053601f40ee8603110609c419586c30ea62b5a138c88310be220414d85ff0046005c00e8021033e275456b875b19e20c1c16c884c83bb217c43c8219110217fc03e829b0046005c00e80210c5609c40cf81a113aa1ee417782dd107607744268cfb0e5909c644482fb10f222042ff807d053609441a38345065a09c42c48d5884e31afc69686c30ea6220443b84610a5e163a10cc85f035a086444441ad84a206b2072c87f04a206ac0ea827101ca06b630486f500bd03960ea81ab10fe09c442f8879110217fc14d807d0c06220c16883f915ae1d3c3ad86b319e213140728e470ff103960ea88790356217c43f8271110217fc03e860311060b441fc829b15ae1d3c3598023002e007401080e508a62752072c0e500d206b40658422898b01a40118017003a00840c7819f033227543fc80cb01ca108e76888110476209410e8f3910990fe64418879089e21d2193c3fd08590c0e22f8ec285a321e4440885f0bfe01f430188830aa21ee40e2875b19e2068414d8e230652209417a821d109909c6128885f10f20d1c1a188890bee0bec03e8219110218ac14d82710f7210dc0d0856f06521b0c3a981c50aa6131443d427190f222242fb807d00d20e741a38023002e0d1400e8397004209c443a86b90816275423c8877033e11841fc87f91ab206b4519427185360bec2fb8023002e00740108eb51b5a1d3c4ea82dd17ca213210cc5f700fa185444182190ee233c4227887505a239340d0827085a30a64138c4230f710866787827108be11843fc80ef10ed06ae0ea8069035608641868607193a21fc1288ead0ade159421b42198356075443c888910fe187403e85f3047222020d5c88301e606ac308887e8357220c07985eb03aa01a41ce8017003a0e5c444859d0356204410c847910ee0c0c43e82d1110215442c6874f1a5a060c19388250ff206c4517809100e2028a181c219110603cc298888910f221dc23088830b3a03cc2f588810c4e0a7c7c58ad7104a1d3c1818ca28a63188431e4219910603cc10c82d18c4221fa10cc883111203cc2f588790046005c00e8021110215442c6874f1a5a09c43fc80ef08be3b6c229884d05a227520d5c8831112167407985eb03aa21e410182ab10fe094431081ab11020864298874f1a5a060c138882509f61fe2298cdfd05be20ea10cc8810aa203cc2f5887708c2263c2ce80f30bd601a40c18327043220943fc850b0e3507560ea887e864f0c142338ee883ab0754408832711020a7c29685eb0c4a186c307885f1106222417d85510b1e136e3a78d2d1ca6142c29443278c3e14b20eac1d51102187c66a80f3110507561a3869d00d207540798883018621ec193885f039224bc29543278aa603cc441807d040606ac14d85f50b2222243a78cc70e4220940f98d1f0a1614aa0eac203035601a42f586250c36183c42f888311120a6c2a8859d05f6163c3a7875b1a5a33c478785cd0306142c412871b0ff2119c43b84110d421ee2061c56d0c0901be0dc889480d3136c03781d501861e4c3d0825100d215bc756877d09b6331403e41d5883614c20dcc881069622e2061c3db09b6069c061806f03aa10a419381b883ab030c03781d5081e) (ReplayFast.packedGroup 6 0x86439b8a171426009c0d98858843309443f441df85ce048c0c381df00fa14b468641ef913222542fa886083bf048c30d84cd030e01a410c8289166a15b40ef849d03dd077e30d8123019601a403280670c7a077a10cc21906860dfc0654219868e137c0c380cb00d2019403380c303bf008400b80d101960dc42db841900ea1f4439b81df172107562f5852c83770e7401082db0269061e2c185651669048e01085850b4e048c065806906860dfc032801706e2371c0c381bb0d1e035c0ea85b700ea005410c8aa91956077c44787c110821b2426880c10daa2dec7458b1c843300546278c6316a628e458941df80ea00e45548cb9111e22e440b87c1116a13a4253825903e23ae20ddca6f14ee38f403a41878aca180413940cb81ca003c2b280cb1f123ab2065c0e514b2032c0078017003a061c03882b3001e15942c18b350b82343a0c3c119064d032e19380e500d2032c04e811904a209f413d839f002e00741cb8071030e147c47b4193801e0c9c0dd8193036f055469d419380d206ec19381df00be064c072800f0b0616541a383451f1215342cd8017003a06dc03882b3030e06fc0d480550bd6063c4438f35042a07dc10c826305f20bdc3f9426384c60a6466b88071002156455486c484c71f043e587b3155212fc14786c484331edc41c882310d221943fb824505263c7a0ddc00f037634ec0ef805f03260c9c00781bb1d3a342c2c1856b068e0d14126854d073e0e7410c85b50622005c00e811900e201a404e802101a610240f585830ad60d1c1a2824d0a9a0aa41cf8391072e085438f8287031908660ef805f0326005c00e8327023201c400781bb1d3a342c2c1856b068e0d14126854d00d202741cf8023199e0c642ea8c0d043d07ae1ce83970bae11e20ddc327032604640ef805f064e003c0728017004203447e7849d110e0cac0ec81ba83bf0c9c19b832700d206f40e481c3001e03cc67588b10fda003c00b802101a23f3c228889683bb11543f5400f8172003a0dcc81310c208ec41341af868e0d1413f828b1ab106ae11380cf80663752066c6f7119501be3d8850f0f85003e03780cd0ade0394007834706860d1400e8a591f120154755854d0b3616b40678855117a22e417f83f1016e333408a82030f823aec0d585f50be6219c4548953116d06ae15080690b261d3c3ac8d2d0c7617340c181010a1620b406f871b1001033e06780e4826312744a140cd81ca003c03780cd019f2aa476440cd94b2015407f85eb117222ec2a8813110823b2c06680b7019e1f043f18453143622a4202889c82631b743698f788147028c45983171011028e05187ff08c21ff2051c46508ce226a037c1310a52003c5fa806f014606ac0d785f505ce219a0d7c1ab00de0394051888f0aaa142c098800f17ea0d1403e861b0c3a2e3c14d82fb085a163c3b1874f08be31ba0d5c06f0146223c2aa800f01fe17ac4c78131001e03fc0728bf5037616742f580a30a1601a42e68e5b0b960bec182882d08be219c1318625145e10da051c50b0262003c5fa806f01ca0d2c05180ff037617ac2ce851b0e9e1c8469685cd1cb609ac4138d1f1f162242051c0e50262003c5fa806f01460b9c5c740a38aa6142c1a2829b0bea0bec2c7807d0e9e186c69683030ba1003e072800f0172028c5b040cb99a20dd2051c0a3001e032c65a807d0c620cdc19340a3819602e403480a300be0c3415e805f01e60aac15189c2832719e407240a38c2617ac00780b9019601a40c9841d080a127400a80a300aa06bc0d588cd10e21fb445287cb0a360a6c070819b19f106ae3f488c710da06ac3e341af9176219c45c87c10fc606ae14d819b04d9064e03481bf128504c65b080e482470d1c1a284a2819702e400780e501961a3c5b040cb9f12039205cc3430991025e30980f300d2072418682e5059e32744e887ed026221743e581231812201a031c551053607ac2c7400f9d7e0944072800f0c1e017c6638ead0d1e07542a7806f171e0a6c031888f104e14ac2858519112207cc7c98d1e80c7039414d854f069615c42c8875119be0c24178832a801f06ac072825105a207740c98097001e06bc14d80630fc220fc0ec80b91e16337c3858e5f04b616fc25e80b7115215cc4b140b98536168c429858f0dba1d6c0a48cf10652087417b882a80c706ac0c9800f00c6114c3ea406381ca094416881dd0356064c00781af0536164c3ad8cf10ea2337c04b80691cbe096c05b8453089e1f744b185730fc61f4425e85570b461f5c10e87d305ee388c10c818f00c61eaa007c1ab0326025c072825105a207742c281b9001e22bc42280b905b2216a05cc28f05ea168c05c88b90196077c2df84bd1cbe1a6c66f86b30d8234bc6fb832883bf0a3c03487650ece1a7c6788e5f065208640f0818f0f92018c40e40cb851e02dc0658f270f92337c3608218817309441a38343068a02e2007c1ab0326025c072825105a2077414d858f037209442c2834706860d1400780b98ae6132c2a6400f8ea21c2c16881b90356064c04b80e504a2077416e800f017216fc2d182d9106d02e63ad8cf10e9e1acc2dc82d9106e0bd46978e41043204840c78d370f65003e226874f0d66003c79c851c801f1d4466f829b04b6397c01c870b068e0cf451584bd03be16fc29a859f0b460b643ba880d0d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a342bb8e63166a12f42cd8062812f01a400781bb06860dfc02a806500da00dc013805f0c563c3406180ff06e202e4074809710de219c430880f10d201f4203874f0eae048c431409780d2003c0dd834306fe0154032806d006e009c02f862b1e1a030c07f80b9020a2d8c0d08097115e032c455855101f615a2082c03701d2030c1a1800f06fe015405c8027020a0ff420387fb111e225406f85531d19041601b80e9001e0d0c1bf805500d2019406180ff020a00dc0748343001e0dfc02a83710172207445c88a3118235f4330866702471c843468ed71cc60d341b38e8716110416013803700be17ac13640ff801e02e401b802710e2225c458881f119a1f2c45d840703420a5c2a988a501c23a32061c037004e017c315800f00d20d0c1bf806500aa02e41ed8097018621c4458881f119a1f2c45d880703320a7407f87588187003c034834306fe019401b802700be18ac1ed809700aa17ac0618b6301fe1d64791844f115d03fe31d80d187c203f2061c00f00d20d0c1bf8065089e1efa036c00f00d20d0c1bf8065004e00dc02f85eb0c1e01b43e487b70f961f3403e82fb09b501b60078343004e00dc02f840d08320dfc02a85eb00da225c46688a50aaa0342036c00f068601a401b840d08320dfc0328055037602e40618861111e2254409888b00da28ac0cd883d05d61f72061c03701d201a400781bb06860dfc02a8065004e017c3078419081a03fc2f580c310de233c45181dd020a0f8469541058b3a0bec03483470cc234b4729850b09ba23047a781831061030e007834300d210341bf806500aa00dc08283e101850416007834300d20dfc032841902461d3c69681bb00aa009c01b805f0c1e103407f85eb068e373c08288a70fbe0bec2ce8e530a16137444f8f4f030620a2082c00f06860dfc2ad8027006e017c02a85eb01a103fe05c8027006e03fc08287fb10021fdc40388050fe2373c51587cf05d61fd2082c03701d2009c02f85eb01be04140ca81030cd61d6c0918895119a233c6ba88a28247009c01b805f0bd63c8c03e8896820b009c01b805f0bd6218443188711aea21ca07fc027006e017c2f587bb0f921edc3e687bd020a1eb2079c29b0b1e1da478740d187c2286a03ec027006e017c2f58551038a163c14d87b6806f0d0c07f80f301a21884007837f00aa01f4203818d08420dc430885eb0366048c2a880371bfe122c44d8a1b0f7d00de07f80f303660cdc5ed80ff01e60344308818d0c42003c03e8343080e048c2a8837f00aa10841b885eb07b60ea424389c111361efc01b8a1a8367063407f80f301a21884308807d001e101c1ce8337072e11e45f1818d073a03fc07980d10c220e5c310800f00fa101c23c8c5b068603fc07980d10c42003c1bf805500fa101c21083710bd606340da8491115e226c3df85511435034617280ff01e60cdc3f4807d0366108400b802105be034450040ff80fa009c07f88cd083e06ce013819281ff009c0c688b100fa162c00781bb0842207c3e5829f131a22ec14e87590c7610843e5834306fe101c02a88a51afa067417287ec81b3333c10f409788623db4077407d802e008403e82df05ca036203ec0ff004e025c172807c835f070c0d7407d81fe06cc03e86110fd206cc50041c383b237c43ee407d804e01f42968247196906ce0138069039206f419b80f3035f225c3f684511161063603481c9128503fe0138327066e03fa0c3c5471155009e178802682470c5445140cd8b061d22065c7e10f7e066c4324027864e009c09180cb00d206bc03e80cd038610ac38240cd804e032c09181af0366061c0e7807d047203320c3c07d00d20e741a18397004206c45df870504a2343c0c3841306fe09e413a85ad08f2027409a818c836706bc013812300fa1594066c52d019906be2e181df0c3a009c0658069036601940e7801504a20e741a38345072e00840d78d59050a0e1c0c6813505ae1be474d41df819601a41af806500aa17ac0138371068e0d0c1a281df0ade107c1f88407197a231c05b88a1116e154c50d87c683bf0d1c1a18017068a008474d80d30b9e3562013c2ed004d06ee6e38068818721bc3db886301c20972013c34301960dfc065806900ce015401384270246109420c840d05d2030c41c8849107a21142fa855500fa186c23840c3848a06ec3a787510eb2337c31d80c303be03043e687c90f6e17d403e861b0f8d077e44c87bb10c2204c44581ef0afa0bec07480e100fa1a9c30d81f10c7a2242061c0c301d204040ef80e11115030e3e487af1cae078406187c083bf158c17141bb8432158c0dd80e90182077c31c866283771f343e481bb0f6d086644a81ef1bf9077e0ef886f0f6e218c14a8d2a83bf24a40ef8d2b0f9a06ec3e441df914e228c0ddc5f51bf9009e065842705ce009c20c87dd0faa1f643d58563051e0b8c06086a30c7606cc02a8d2b081a1f7a0d9c34306fd009e065841905ce048c0ef80cb0042005c06884190e6e009c2d6859b03760b9c09180690c36109403e81ef04b208640d9895e84b30964437883910961edc2aa82bf1e3a0b8a12cc92904b217d44248dd30f990966422885b0ac6096c78e82be843320143fb85f51011077e39b88cb108621b43e388930ac6066c4f184251a19009e0dd80cb00d2005c01082db03be094421380d10832) (q (ReplayFast.packedGroup 6 0x19600781a7092e0d0c52a8347068a06846ac862b0f96102403240a3801e069c24b80230c2218243018477086e2d8c13887bf03321eda046c08d001e0d0c08a8b7701ea069c24b8c2700d60e741cb847f02b2052461883a709221a0477d408d801e0d0c08a8b77034e309c03585db187a0ec4618844315f501f62878c3c80d7003c1a18017003a023403e811900e22bec60880a3044201a4046807d013a01ac007839f068e0d0c00b801d167204641138071187a1a740c440a3840632dc03a407d868624dc061800f0686309c5518afb00522eea035c0c3011a003c0d3849d00d6023403e83f30046003c0d383470686005c00e8c2701b224dc1b18119086a01c431081ad0d3a028c0c388c481b3121c43c406b811a003c1a180d900d630e206cc00f093a069a035c00f06860cf4243877b00d630ec2748c5517ad01ae00783431876023424383451136100c08587bf01de1ffc14380dd0ef621e41d4800f034e17ac19e83cb0dd21b9c21d838d0dc213ac2768469060a17343b687250cca003c1a18017003a00846138e6f06ee22ac081826709ad017e0078343174500de0078f86804721fc1a1802300aa24da011c023006e10443e3805f001e069c0118037068a125c20180dd00d617ac15085930eb218ec0808893001e069c011849d006e125c04680ef017a030440187e910860654170886c80d701ac463408d801e0d0c5e74037801e069c01180370b8e01ac02f8433093a125c242887f068624dc6188bcf184e30e408a83a716ee05745d189cb001e0d0c035805f086621fc49b811516ee069c011849d179e03d42428159011a32c201bc87f001e0d0c31e803680d703fc011887f001e069c034839f073a0d0c00b801d0042160c2ca85970852103c3058617166a24dc31e84cd0b6a01c4074806b03ee1c6c187866881a3052c51a402380be003c0d380fb01fe03440918595166a008c2ec813d0c59008e1a3805f01f603fc00781a70246165459a809709ba03a41cf8023068a039406c806a81cb017c07d80ff001e069c0918597068621fc49b8017003a03946f9821500e1039607f805f01f6003c0d381230b2a2cd41a3809709ba0d0c43f8937002e00740fb80e500e1048e00781a700be03ec07f80d10c62041617281ae81ff003c1a18a5281f716244d6406b80d620ba074c00f068630f2072c343001e105c01bc037184d03460078749034d017e02f887e80fb003c1a18c3880db003c1a18c2680bf003c1a18c27001e0d0c02f841d126e046408a86ab179e01f45bb405f868624dc036805f002e007403880c3001e069c068856f0b2a18c417288ad1192114c3f440d18686003c52981a7068e0d1459a8d59068e1a74101800f034e01a41a18097187a3464456803719e6102459c8627013a175c7ee8bce8187003c1a18c30812f003c04b81a680fb003c0d381491f9e18c417287e880db0f6c00781a70686121420d8497093a01b403e8b75185e10ec74c8af680fb0d0c0078bcf1d96003c0d385eb00fa0e9c1ed800f0686030c7728af881870e9c0a4843b0dd901b60078343034e12744fd805f07de2cd403680978baa1332036c343001e069c24b806d185e02dc202841b0bd6007433c8055199a11cc04b88a30f7a0a842c984a906f5025e00781a70bd60d8c1fb88c1012e1f0a036c00f0686069c05b8497080a106c2f5837700da2a8445088c70f8e0fdc04bc2a119fe164a03ec30b118d01b62028347003a333434e803680bf003c2a040378ac22282013c36306ca1c42007c027006e017c034813100fa00dc013800f00be01b40728d13012e2e44567875d00e9025e00783e1112501f601b8027001e017c318806d01ca10ac6898021002e38ca036c02706e2064a007c027001e01f4013803700be003c30f81af004e0e7c1ce8037001e06b4128858300be064c2ca8b350b6a187c1cb841308f217ac074806d01a222cc458889b1aea1ffa036c027006e017c1a3800f035a187c036839d03260e5c2098479073e09442c18595166a16d407480c301fe13840f684e5014603ec04b85eb1132204c430888b0372209c2be829701c2291c26740d1804e00dc02f8347001e06b430f806d073a0d0c0c9837f072e104c23c839f04a2160c2ca8b350b6a03a406180ff09ba142c05180fb0b3601542f580d10b96113c46840d18eda199406840ff9186224422788aa818703ec06140e980d206a407440fb804e0e7c1ce8037001e06b4128858300be064c2ca8b350b6a187c1cb841308f201b40c78b6301d304ac00a81848187030c013839f073a00dc00781ad04a2160c02f81930686165459a85b50c3e0e5c209847906fe015404b85eb00d222cc432888d1162226c40a8d750d161ffc17e882a818700dc01380c310c2032e2278870818709440078583004e00dc02f81930b2a2cd42cd841300da06b414c80c3089e0f8446888a50a8a03846c040c380da0a64128800f0b06009c01b805f0326165459a859b0c3e0e740d68397082611e41b88899112e222c07084610ede360462d83671cf5025e01381bb032501f620f819280df01bc3e6406d804e00dc02f800f0c3e064c215841f0f961efc032c44f0f75003e12880b9004e00dc02f85eb00d20d0c00781bb06fe0154032806d0c56161478680c301fe025c3dd87c90f6e1f043d787c3053601f451587570f66) (ReplayFast.packedGroup 6 0x694220813d1d3e360c6d4831f08b613fc00680031d0207a209ac491074e0f2c3748d3906822c542948f83026a2f147cc8b17096212d425d85b915ba0b1c24883cb0dd21c0c5028a091a4a0f6c1f68a011b621bb4588843d092e14e44d386bb058101a60348af0820f10040834185955206120d6c57f0b020da20d3c3bb1b160e1a0cec0131c1906161b98e7f007234fa0c1c3bb1a9e0b140c140699c3e191c034413d80f63852081c3bb030902d605a8bd281ff02a40ac8d2281e7123c7ab40b595ca02d409e80ff01e62a4c5f3837d041a040c018807482070e9c7df807f07a21214243864917d62f8c32a86d5164e176c7018049192603760ac822114c502e62ed8a62816b2f2c07f80f315ca04f45f38a9306fa012c01e83a7020601d40188e371f7e0f443248485090e323c5f18beb16d203742ed8a4108fa256405a8d41095602e2081cae501fe0df4106813d074e0fb46668d250406030c03a8031196e3efc11084870205003e0078d5e8333003c6c340f1801e03c20cac00f03e9064e0078a64831b003c6a64187801e16a20c2c00f09f9060e00783a2804b003c012415d89d201dc0188e371aae19243258913147904f65f38ae500ea0e9c1a080311c6e3efc32886490902017c5f441359f021cc4693406b88ea01aa07fcae501fe2f1c5e741318e8e3262091c4ad0a4903ee1d680fa820b00e47a8410383122f8a080c16517ed03fe1b98bce81f731f47108f6081e72f4c1d3837700ea00ac7b78ae481df00ac02283410dce032c37380ef0daa15fc7a240ef80f200ac02283a706ee0d0437486e70dd6195436a86451926380c7a28e7100ba07cc18080e3041618dc35886770e56135c253838d1ce611040b340e99ea227042af84c081cb16ec24786ef079503760ac817d1b522e5a06cc151058e3dd2066c14f1e55032e124824b0c65030e0fd8ce2817336646a040a382ca0edc0a28de2812f11043b5408d87b63b7203ec04907661962037c94b014101b600781fd04020092035c00f0b6216bc2f3406986ee2baa032c56707d63b72031c01b04a214a4296899b0b2e35e202fc0771c023a8201bce4b0c61008e3248e3680430b1c0a88f5b043d00765708c1c802f0b4c10f400f801e069c00b801d0042185420f8887006d0086010854f0c0a008c45b4037804200dc45d855f112d00de010855b0ab2223a011c021003a005c2af841f1125008600e800f034e008401186190c2a21b2011c01d002e003c0d380230c46107c0824023804221c400e8017083e1094430844f10c9008601182970532007400b802108561eba011c00f0686294c011800f034e033400e4023803a160c00b800f034e0e7c1ce8023049a15ac59a8037084a18242da841f05aa06ba01bc023049a00742c1856b166a166c18e8017001e069c1a38343068a107c21284130c5a07ac04b8ccf09ba00dc2c08c2714a230f461c83f507ee017c455885309aa134c354405f801e0d0c2438c30806f2294445844f1135008e01b805f003a221c00b80691b8e007400b80230826227201bc017068600dc02a837e806f00dc02fc01d001e069c1cf839d0c1209442c1859505922cd201bc01d002e107c215800f0f8e210c70388928047145403a40218376005a00ec0c3003a005c1b8800f068601b41d38afb1cea0e6c5dd401d81720074011800f034e17ac1ce8021118e0bb417882db10861fa409a86dd016e345a011c00f034e0d1c1a1834504a229546ac401d802e003c0d385eb0376008c00e803700ca017c037801703760a6c031874f0e421acc035881f0aba202a035c745117620b479c821d10a9017e03a801d006e008c00b81bb001e069c2f5839d004222e440e886f0e8a081c344872b05d60b4c67887eb026a216c02f82f51e7d01960358065103901ae00781a70bd601ac037c86712b6203a035c1f3001e069c2f5823b0536205c63c8f971a3d018e00781a70bd6118c1a7858e803b142c294801c8047134400e800f034e184418e801706e20e7c1a18397184e14a46188c110a4a0e9c11084150791007600781a7073a0d0c010801d004618c41728337026a2f3c5d1813f0fd1008e00781a7068630c424b849d187201bc5e7401d802e003c0d38347068a0b3c16986310c52333c20c8578802f030c00b8343126e01ac00e848d0046003c0d385eb0ef221e430d861f0c1e189444188811112217c2a8859d05f60a6c2c7874f1a5a173400781a70bd60cf4031843b0755007600b806b0cf200742488878803b008c007801d034d005e0358017001e0d0c61c8c3100df003c1a18edf0dd2192c7808afa803b186c30f860f0c4a0072032c23b10dd007600781a70bd62224441888110be15440794017801e0d0c035802304a2069c1ce8347002e00741cb8497011a01c4101869d194a028c23f80650c3a0aac27d89d3187a01bc03e819d01960b943f240cb801e0d0c61383b1063a304419e80cb048220cc3b988350d2a143429e40cb8a1e0b943f7407d916622ac287882a80cb0e741cb800f034e125c035808d0046005c00e8071194a028c23f8343068e1a7452a8251068a019445988ab1ab218ac2cb84fb1056274c03e4065873a0e5c00781a7092e01ac0468023002e00740388ca5014611fc1a1834714aa09441a28065019610246ac83fc8197003c0d38497004610dc43086150195))) (q (ReplayFast.packedGroup 6 0x2b8460b415d803a2d22099c28119c6340a092c3d70805046e1d080dc82170fb408a80d4820b165c317410182a20b2c099406d80da39ba07dcd251bc20f9a074c22d002d039618c823681c7049470140db89623492055c6491e0101a60ac814d1bc500966c28520803b00740128af0803b007403a4039815204c200ec0db003a0dcc71e802501d22a0400e8f5f0dce1b5432a86e90d960e9c1b9803913820f6c08284b701b638f401280690156370c6498e031d163adc568822309ae038c7a6872915be1bf4080874281b700741b98e3d004a03ec055c015158500961d3801d06e63dc200ec02515e2009400e8c2100ea00940ae8c1e804b009403a8e370c9219540728c7d0156192c37483a701b62ce467e8ee1016a377461c40db804a01d405580db154503be08d810b1ae1039600e8c3d0157009403a80ab074e00c47b783711c6e192432a8c7d01b603940ae8cfd016a00f479d8b5281cb057455b40ab804a01d400e83a71c6e192c3748f4918ee036c55c803d14f229ec324865500620d047b78fbf19fa3b841b88485016a31c41068f3b02322d54024808b1c0608840ac80ab1726365c156838f072625642cb8f051e52183414681b91a1502ae018807701721ccc5de40358922052c7ab402595f601d40348167003a0e9c1a08ac1162a01e463e86570caa1b9c5eb8b131a7213a429e8f98803b06d400e8c1100ea38dc32586e90c9e32b43248c8f006a2ce406d83a71e9230fc0e28aa3077e29545298ddb17de04646ee86f3013a12742cb8339174630e40ac813908823a242438da908b202ac46b825d122100760da8035004a2ccc60f807500620e9c71b86490c961b54374801d153e3f340e2401d874e0ddc0228e2f01ca0e0469e8e711c6a02d4611801d090a0fcc0bc8e1c804b0e9c01280ef0376071667e80b483773f345a940ef804a01d406d8ab6804b01d401883a71f7e070c1d3807500623dbc1b880ef041a00f47df84851c6e192c37486510d2e04647e68da314223b841e88b5116ae176c0128231044208f411f8203063a1d2c2cb82b705da18aa077c07500620e9c7df84851c6e192c37480db150627e44fb8ee11df62acc07780b4836b00d40348ac100ea2bc457d81679f9a3ccc54040ef82f2359c5bf801b00a6266c1678e2b05b2073a031c1551aa100de08c8732806b00dc01a83a700c601d471b81610c9203bc61f8c39092e059a077c3a700ea38dc324816100623efc7b7848506e208341d38cfd016a195470181590092022c1108079068203bc0c484ad0cda0b3c65040ef823208340ac8075006231cc0778733177202e45c68d9707da0ab41c78edd0c1235bc29240ef98e604641068075006203bc5dc80b9171a365c1f682ad071e3b742ca8d690a41059e2ed84f901b9058601880f3891e3972077c1590e6502e6220812901520ae46464063806e121c03a80311cb900de5788b1300d200d402483a701720dc45058a0715f6083401e8119011a2c5c24e80ef162235ec2ed8add088203743498701004a08841188439047e080c18e874b0b2e0ab421b862b159e0f6c2db8ce0804b127408c89ef031212b44cd821f05b20b6c19b8d0b006e018c2cb80711906009206ec0490caa1b5404580dd1c0503be1d3808d162e012477086e70caa380c64c81590e662b72046c48f07961ba466084570962023205cc04900f2142c1d383c91c761ba437382210446089434186550daa380c7458eb709a215fc0718075140a13e40c48b11036a0fd427584ed09ae1c8c395871d0d62095c25d8207000900d601a8ab7017200a41bb8bba817300d4579803500d2063c285807506ee012403c83a706822474015820901de190c3208da71c6a195436a816701160db47388161027a088c25381bb09ae14d47cf8728806b00d40798a81027201241d380810c92192c32a86d50dd2022c70183cb0442056424283a71dc2123c55d8ab309f202e20dcc2d91f5d03ce09c8761037100d60e2803500d202d41d38cfc806b021404f803515020e9c03a8e37006219247df8655090a380c0ac8d62806b021404f8049074e2a0401a8a9514fa00c46f180f302b2308c24e8ea8806b021404f804900f20e9c1a080751c6e00c43248fbf0caa1214701815903a2073407a81d91c6e194434b831d0486193432f864900620f44545814d006a02a419b8a8e83b30e9c042809f00ea38dc0188fbf090a192432a8e0302b207440e680f5009201e41a08e370ca21a5c18e82430c9a197c3248a8b029a00d416780a7025d07161bb83a7038a06e60dc8af0838b00a47b741678caa1b540b341c3892202d20ddc6550daa324c7458223094e135c39284f283733ccc03a41679c06324c7458eb7060207cc07181670a6e19da098c049026106d67a98e3481d300b436b8ef1041203a20d9c3bd0e1903a60168377074e3bc40f880e8830b0b1c4cc4105874e0dcc08240898be2246a034c0b500d206cc2488049074e02241e58b2d0dce06145884089816a022456e4185858e19542248184836701a405a8b1514862bc20d7c115015e054c6a841859c06324c0ac8221026b3b1409b4069874e0d0405a8b13092201d4560818515f601a4540804b15e20f2c37486e70de21b8427b8135077e13e41198d6702b206bc2a182c7162219b421d84ad1f2211b20d7c6830cde1c0c4b08add0346) (q (ReplayFast.packedGroup 6 0x1d2c0fd8520843b00ec15482b31391076e0138183874a01ae08c815500d60416130823080d705544f983bb0326040c27c81070932069c0c181db133601ac10e822d066a097c68582f308ea04142e2406b8776064c27c8499172a27bc29182cf00d6342a145c27318cd09d6707808083b3079460b402783b2009c0f2426f803a2bb20f6c15503d7043c24e837d07da3544009842e83cb007460a41d9804e305a0b9c6970e1e19540f84039970a310c01c8bb0804f05cc01381b682e7009c63140f1803a309a034c437086a0f4c078402780d2009c14d817303b2007457a41d9875200742438e4f17e105ce034829b02e6071a034c069161105761458c7c80d30794753864f195a194c3248077002a0cfc034829b087607b41c280ab03d6250c019801502ba2fe459d8b7904d61d740688371008234720aec01502ba3a9c3248655009207620f5c1e5053610ec753864f195a0cfc00a80770c92194c0f680ab09ce1934366806903d63a9c00a86490caa2d240678fb51c0608840ac8021176107ae5fc8b3b16f238147da81ea84db10ec51e8dd9186908a603b86551f6a3cc46498e031742139c15141ed88763cc413686e483cb009c6184173875200cc0b9413388763a9c3278cad0c920cfc5a48df9170a02ae0a686d307c23682034c027053604cc6188b09002a02aa013c069004e06de00e8c4e80d3009c0e3802700d20a6c1d481c480d30a6c0138069036e071e00e8afe836f00741d48fcd090e393c1e58fbf0dce0004017865516522db464c83ed1e9a2e62034c027053601a40db8b17003a02943ce80b514fe3b7c37386551e6e0adc55e829f160506de14d802700d206dc1d484871c9e33f45484069804e01a40e3801d1609071e034802705360ea40db8a9b156a393a0dbc3a9005205ce2438fbe80d3009c14d849d003a0ea4034837107921ba432581731c6e128454b406980d204441f6842f0026062e0aa8d5282e7085c4c48ae1150101a600e83a9090e3b84374864b00d229fc7728a8680d3128457f402798c601a401381338536085c0b38819031e319c5378a73155601d46218b09066e128402289790c92193465b82750c8a0bdc04281e505320ca436186bf0ea61a442c9899108763cc42cb8a3d09ce3194114875503da05cc13741259c66055400f80d5054a0492096c53f11cd049610a81f7002d01a6013811905363f3403483ed009901a6013829b00d23d341be803d02323f34089849d055a10bc0928013036e034a089cb0f18922d3c14e8bb680d3009c08c8fcd053601366338b09025a310c5a48b85093a1ccc0e683af009201a2013c29b004e2c2462180ab06820132055cbdb15562d24036cf3719223c02026c0a518ce0a7c026404f89d23f62026c07718ca2f6c27483b50155009e013829b07da0f6c584843b17b62e745c2402786fa00f414d8d2506b20e3c1c9839500da028401381331a9e03ac2908c9f01420064027804d0316071c7f0811502262dc406b41c79f6e071a075cce301862b52037c0491301009e258837d1de61af4484879f0f3a245421d86af17be311c0138b4c80db0a6c025837d007a0d641ca838f00de08cc4838521095a03ac036406f80960df401e8359071e349425882c1057e3f2466681150216034c1528215050207dc338806e857f319415f8b09029a2b4a160cd2500960df401e8359072612c409c82c1199a080c1628b0d17be30146448031001a39a41e68bb4858b375c39c8fd316110b0609c8c65057f375c39c86531612073404142b789d21e7c1da42a384420564010429f89f2351c1198755003601444838f7d0cd9071e0e3815712be236a14ec1450261004e00f80128537316c00e8c4a852f32fc74b41f189d2089c1dc872f0dc6329c5358c7d11c63bfc28981f11dae011c1828dba851f19443278481195a141a145c65d04a50976227835080cb17ac147828b0b8e019412e428f8bd60a3a145c5eb0516092214acc9b07f50a3e4ee83e91a020a2e1388e588513055447442859dca2db213fc01d17d909f622087a280cb01946dc4275813e085c0b388f8847723e4482823b11f909ce00e8c5284e317a42f182750a76343a131c49707fd05de1df817680d70e6403540138026098a137c9fd04dd07a61d381e880cb0df403242118afe0842137c58713410666027819884a701e4129426d83d231041db8b3a84cf099c0a2814d16b904962178eeb024a035a135c0b517a1099e565814315b1098e1eb80f181e2100a12cc259153212242498bd8838f071c7d88b2484bb2a144ec425b932a17bc2fc899684b32a642778be084af1224617424d939e05340a080331706028c5af424b922e246c2f68918849327744ed85f11369091e48c89170bf62412120c0331da508e64a489410476251211bc9951272262a118c3ef01a908967aa8f2108ee07fa10ccb0f17161b4c61b420b8bb6126c3174207863238e2100c043014507f6237849e83eb001c6f1412d9692316c5d88165025907860a681e083df034c52e8203033907ae73e8ba483d30ea41d68b3c83c3122421d86ce83bf3de457b410782ea041a0cac195042907761f08b1a83b32f6c6f38c5a839b00c40178b6e826304c463d80031b81071e0af81c682f705ec2f040ed81da38b45cb41bb99d610ca0dcc325092626d20b3c167155506d600c812e82cf) (ReplayFast.packedGroup 6 0x75c63482210e7e19b2051c06b161630cc62280390356060c634406b961201ac02f803917aa16ec03c811b1afe00bc324864f1aae1954656838909ce028c5d080b91849028e1c580aa80f716ec03d406b80720e940518afd00d6041c58640a38072017c0aa8e25093216ec0518ba1184a11040a2896505ce038a051caa9191501ee173893512ca02ec16f89a28073017c03d80c900f6021408c805f007204e4066403980be16ec03d8039023217ac46c8919017e028c17780db026223fc060890a8147054405f407b8072046402f85eb01ee2c2c6198c5d188a00cc2448049121e028c5d98155020a3d340578e6900f6106c0b785b1049503de05b80390232017c2f5818f00aa16ec1448139020a236448c80fd0b8a19842d385ad0d66246c2d2890080f703dc2e2403980f604cc0b8803918b504c65c18acd16be04c45bc4171810a099c4c18049049904ce0a8805f00f6021408c80cc82372b345ba8b6f097a322a05fc5eb017e2e0c5668b75138a10ec12040cd819216ec06680bf029a2c2205fc5eb123e259406d895507c202fc12b8c2f1c222bda06dcf950ade3da2066cb83159a04cc5ba40c9961630cc62e8ec903c22e1a03dc05f00f604640aa8105016e0e9404285eb031e015406485b70b8a166c0c385a70b5a0f0428580cd01b616dc17680d507b6046c0a28af703be1b44574411b975e2e845cd8117897a1cd2066c91f12ce251c07e82ff0cc21acc6968d2f0ba631ec7d340c982aa132406480db0b7603344ef40db9ef62c2a066caa91762051457b40c992ca16ec631407b82aa0464082803b0bd603dc0578fad0b8a05bc08b85e700f6343c280407b83620b34066405f8236036c0db80db038e036c02f807b004e00746ee8055023203245078b45163235fc0ba8649006e0cdc5a18c8f163e3e3c6d487c519ae21aa064c01d00aa0eb40648b81005e05346bf8ee50ca21924326864f17aa1204647865f195a2eb40bd80c681930eb400e805502e200bc0a68d7f1dca1944324864d0c9e120434b870f191e197c656817b1e96031c0648d7b143e05d2064c655003a00dc51081f11755031e22080a91b52357422e80c701920cbc14986b70cca16aa0bdc3db089e35dc69241759afe053424c811906fa368c6ee83bb0bb635ec19b8a670b6e170c14781a7072625640ff8f0502ea36aa0b8c01d16f5017e03d80db00be00745be8c2916023b1c6e4405f81b609cc01384990232036c03d8ddd003a0cdc0b8826715fe00740bd80810ca2192432584810d2e1c3c3748b3f0caa00741d68e910796017c5258a4d03e230aa02fc33f00be3f120b8c1710e6505ee00e8d7b14ce099c2db80810ca2193c2408cad0a1214141c2838b0a6611741a58c268237079406d407b823601ea0aec33506620a3209ec499055a33ac0854125828a348c00181f48237043c0aa803b06fa0fb46a8820d024a067203dc07b01b6007462b83a501b601ec013801d1c4a37745828bad168a30b41d683dd09d201ac62c407b804e036c00e807b1602043c24d8155066e073c0ac801d1c4a37746148ba916823b1c0a283ad1cee0f2203dc11b004e055406d801d1c4a2b6457a81db00f6110419f8f791bea2c0a08dc027021e126c0aa8337039e056406d801d1c4a37740ed8b3f075a39e4240801d023605145d3411b803a1f9c4ae80810a66192402f8191185500de24d8171006d038e1d98049021e05540e7815901c6000c6f141078682377455f8e2504162b6a06ec15103a1008e6bd85db09360ecc083814509f203740118b9a820f176c24d83b304ea02040ac864902361d3206dc107004e377406d8c2318d631b46248b4f068205742208bd5176d036e08380271bba036c09e8c1915de306c6098b31068205545ea8b73173e110479e8252827b036c09c8107004e12646ee815517aa0cdc0bd8b0b157e2bf4586813d15b5082e220815c82f705ec1058d7f0c92195410e86510e1e120432480771f3216dc31685c714d62cec5fd8b20841700bc03b8c47169a2ed40418341076611041058f5d0c9105ee5af8b8916f22c6c5c3813d88820d040ae40db820e009c24c8ddd17aa0cdc685815901b6306460d8c1316622e7c2748341076204f470140db804e126419b8d0b02b22f540838ddd01b62c2c55f8afd161a2b6c1d988e3068213a409ec13d0cad036e0138499066e342c0ac8bd50232377422f818f046208b411280db169631145d9814504e9036e02a817b028a2d7c59083ed01b61cba0bdc95d02f6247a112cbb5028a0892118cd7f0c9219546478da9176a238c590422d84620514112822d18662d2c0d58c4484632ed45d28b2103562e82116c0810ca219242408655044a375c4718eb0844b311c13a8b4c843b2d2c63e8c44841735fc3248655005e01dc6238b4d176a0d0405cc049017107ee1d980dc834f0e8413184f4820f041c0138ddd09f22f540fd8c49161e2d3c5db834100ee00bc6bf80490c92195405cce31017105d60ba8499034e0eec11283330b2e082a0fdc33703b60bc453341db89f212640d383bb0bb627bc19b851f03fe342c10584e102ea165c2a5822c820f009c24c8ddd020e2b345c58b791636176c6bd83b316be051427c808101ba19220bdc7190929041e0138107007612640d383bb023213e40ed837d1b2e0fb4156839313d205ec10e828d045a)))) (q (q (ReplayFast.packedGroup 6 0x19f4040404d829e076c08c81dd03be017c0db4007828e00bc11383b91afe39140e9864d000e013432f80c5048a017a114c07518fa00c46df41d38e761d04387864b0d3239e47098080827f04fc0a581d2838f089c6264175828e08620a0c031141902ee0d3813d028205d405d4101889604020b3c0b9016a081405d81c6803b00740b341cd803a0732112c01d1ec9087600e89ce84330074569420d803a2892105c01d1445081600e89f083ff007463441f5803a31920f8c01d14dd07be00e8a2683db007458641eb803a2c2a0f4c01d14b5079600e8bde83c3007452b41df803a28b20eec01d1461076e00e8ae283a7007456d41d1803a2e120e7c01d0929072e00e8c62838f007455641c5803a300a0e1c01d188906ee00e8c5c836f00745ee41a7803a2e1a0c8c01d06f5061e00e8b06830700745ec417b803a30c20bac01d143105ce00e8b8282e300745c4416f803a2a220b0c01d1599053e00e8b668283007450a413d803a2dca099c01d186904c600e8c5e823700745574119803a2f2208bc01d1761044e00e8bb2821f00745da410b803a2e6a083c01d175d040e00e8bb681fb007454640f7803a2e92079c01d155503c600e8bda81c7007453640db803a29ca069c01d188d033600e8b788193007455240c7803a310a060c01d189102fe00e8ab08173007454e40b5803a27d2055c01d17fd028e00e8bc2811b00745b74063803a2ba201ac01d161100b65a4801d803a00d400a8b3f038e0eb40168013038900d6078801d189e00b40e38013016a3c0432586e909220f2c1c183850069003e1aa8573001d00de2f58026806b00b401e8f01029628ea016c037005a007461381e5038e12843248655006a007459f80291cba193432286510d2e027c0e1806300e900d60db81e5003a2bfc250864b0dd2193432286510d2e00a41e88ee118a6312c24b83bd011a29042ed8ba70882051401a81791b6625641d08ae1047a08842928fab00220104029805d19c60d6a01ac1b70942192c374864f195a19442408029003a09ac05281c3006a3d1c472838507b6055c01f8ea4811b00b40f2801d036e2bfc250864b0dd23b8462583bd00520f4462984970ca2120452f8a610a5231440468f9917ae08842db81c3066e18b40bc86310bbe165c6f6408d93d60232031c2091dfa0c74031408d9aca128432884811f3215643878697003a385c11e820509861362031c02b075a010c69081d31cb900b600e8aa700c600b41bc83ad036e29147b7808c80c7005405c404d8afa15fc28b40398a52009a01bc01d154d008e284850509620e2c534835c8027004c0e380228027004c2948dd9002600e42968023006e0eec2ed8d7b0936007403182670046007462780230102192c3748651090200e401e804d07960e0c1c28296809b008c00e80810c9e32b4326865f0c92323c32884810072004c29683bb0936176c0318d7b00aa05ec0268b9916da00bc063404d803a00c40558b7a806f07a400e81ed1896121c00e8e4f0509008e6218b09002614a46ec80130a5a00dc62d8023169100de01b80130a5a117c2f58119009900de009852d066e043c0aa80bf006e316c24d81cf02b22d241d980a280c7043c1be83ed055a018c106819d1a4a165c6b78e610a4900de01b8c5a817f0554009852d0072117c0f540a3969204945d8405f80d635fa01cc05f01e200e405140bb80d601fa05cc01d167d00e601c805e8157031c5d340398992004c29685eb00aa046401c40a3838e017a01cc337093a00e40db405f8026075402f406b8ca205cc324405f802614a46ec806b00be30dc6128af700462cda02fcb0900d6126408c801300aa14b4264833700bd01ae08c80a3186e2c3c6358c61180e12f40898219029e01aa051cb090992127408c8055066e017c6128bf3166e30bc71b82290c91017e631803995520d441ed8c8b0b6e00e449889b3121a335c49f81a912e500e6554825d1915004e02f80a3002600e47e6801d16022d040b08bfc8147318c009c0a3002609fc051801304de00e47e6805f0146004c018801d01e62cba051c013182d023600e8ae68027017c051803906fa3f34009801d011a0eb455e40a380720df47e6801300be028c00e8b29075a0232051c03107a1004e02f8039031e04641be8013125a0df402a85bb139a0bc417382ed05b6253c4d5810b133e269419080bb01fa2b3433081450d660aea009c05f00720d242f580550026028c5c2401386fa046401e83ed02aa034c06a813d002606ea051cb0914da29c41bd807b03821b6c1f183df09d613b436f4039807206dc05180f10071028e05181c70071028e01c805f00660f4203dc14d0b7635fc0e0864f07163dfa01cc039182d01ae753864d0d9a1944343803b0eba38141b883db03dd00e601c806b094a2d2a035c03900d60e94051805f00f602ac00a8ddd04ae2dd45d085bb04f902ae59b8b1b164205040ee85bb0882271c6bf407b8232017c0a88b49002a02745ba807b0395028e02f80770232055408280a3015600546ee8ba1184a30bc2dd814504da3e9a055c5eb166e2c8401985bb028a36bc6a58965091213a42e28b4702062d32051ce25147e3d3459b8b4707b6045c595406b8df62afa01cc079007201ac5858c33188a0cfc019804901462e1c5ea8bb3029a02a473586490caa323c3198c7d1926) (q (ReplayFast.packedGroup 6 0x13601a80f300120f6c003801502f60fb40e6805f1c59000e01a813f01e600241ed804d044a000c03284588007063c3808709191e194c001406589160a6a026c02d01e601dc09f803b0012063c1a4837d07da055c0e680830ca21924326864f0902197c656804d041603dc087820d0216044c51e8dd71f3210f421f844d028212d425d863f02061b6424b819112990136079800907da01dc01d83db08823e140268171019a28f40d3403b807600d2026c097032e37a201dc03b01e6001c00a817b00120fb40e8403b81e600246bf864d0cbe193c656803b005e0f6c08b8de91c52065c04b403b809a03cc00483db0075017e3278cad1ece0a6a026c0f30a86001a01dcf41053500060008168806f00040b5403383ae078c7604009801200b60bd8015000d002e0a682188013002c01e80091a4a0df41ac838f0726302c01a8033005a01d2019c529002600e42f58259093e3424032402d800e3f2c025802d02fa06cc1e182211ad604746ad8203006332dc0ec402d822e004c01880ed0c9201dc220800d8396031c51e81f4801300d41be801301e201d4018803d06ba04b425880071f1a056402584f904660efc0a58e2d0c9e19fc004845f0916068c07a8d5b005a030c2924009800e3e340ac8009000e012c6918097001a32241018ccd03a100b61be800b005a100c217402d8026127c307803680170a1c13c80070096043410a8d5a80130a6c0be8116800f0004016400381da000c018810b1bde02aa002c01b1c11000601a806f0002017c0ec400181e6001400081d91d4e192432a81ab009a07840f4806a800b00041a4807f00aa01b403a8001069201fc00284bd18e900160038115007600041a4807f001600cc75383511912194432483db00121a1c002825501ae02bc5de403380020d2403f81e48017080c00381150076000475383510c9a0f6c366829106e20674719400780020d2403f8033000e02ec0b8400182f6021400980a10002001c005814f027a05d411480cc80030004003801302e204cc0f280d300fa06bc087400b822a00ec7e4837d07da0064005405f8772071a003c0070395013600081ff044e324c6274007800207d402f80b7009a01cc02a800703b101ce6bf86490caa00bc0b38d8f03b1001e6bf86490caa194434b822711c624cc0038cd7047d017e00081f500be089c0ec405f80be01bc1dc8eed1a2900861638fa90041017e017806f0a16017a037c00103e901b6009811a80bf004c0b3811a808705347e1402585b226640ab401f841200ac322868503ce280a000c1cb00fe00040368499004a00fc1f683d9022205540c58e9b02760354082801f015a097c27a80e8804b01b4000803500261264012805f022e05143268645039a063c042806f0086027c00e821700b2237417582f105b20b9447888fb11e623d414985bb098d01be22086490ca601e4064806f06820ecc2ed86e509ce07ea037c64f195a1924647865300f2081405a816f019202fc0a284411aba36a41a083b30b761b9422e816309d613b41f183df1aa901b614d806d02ca0edc092803480db01fc000806d0316004c058801f07da04440aa80d5020a00fc09d8035004a041c0f780fd076e13d46268221002d01b601a81cd00da01bc0398173040205ba039c0351bbe0a6a037c013000101b6012811680bf35fc250816e809323a41788918804b072c000805f09320eec74283f3089235ec01a807f046a142c02484a10c9214b427c8025018d012600980b9040a02d40b780c9017e35fc1d9804900f6070432483e307be13ac27686550daa1c74045836f0e46088c26b405f806a000402f813509f2128432486551a2a0a8c690405f8002011e00980f2800303c402f81c300be011c0368035000224cc78086490caa323c14584f90bb60eec06480f702b6049c04382b90442048c336406d806a0214050800100fe0df4023806d04d6070c07b80c102b6125c04b8d23019a029c08a82ad03323714039406d808e01fc1be8001007a00d404280a100f20d04024805f172e051422080810c9213e432a8c93044202a40a783ed1a4a03ac0c4405f808e00d4000807d022624cc0818f01092e176c0944047818e03c401a814b0002112478082750c92056432a8c9304420462005c0d700e6097c0ca400181e20a6c01a800b00fe0004023815f076e01b409280fc808f052c057815f0916054c6a880f500bd00060058035008e01bc09f800080df044c03e81c2800301fc02a815f016e0d24245836b00de192433d870101da068c0d283c700020a642de80ce80df19547da80c4808f01fc0d7800b81e200d40ba829b0016069c03781c2801703441b5848b0876057c1db80cd03d207840178d7f13020f8c1ef8ed30c92002c02385b90dc2386c23584eb052903461db8049039a0342067c3e50e21032e46f875f11d501fe0bd80c7006a142c0a38013126e07640e58049076600cc19f807900fe0d3431a80cf0c92157c25982230daa032c0d68eb71d160f3c68f82110e46355c35685a10e39051e0a383bb006a074c22483a50325051e01a83b3028d074e01980f11bca045a0a3c03300920a6c06880f0818309ac49980c0826b0edc14d402580920ecc32a86d51c06324c0ac8221004902e600980b8825313e40fd8648815300bc05481291b3e18ca08cc2c70269031670180f680bf) (ReplayFast.packedGroup 6 0x63401180c7056a02ea010c021002a02240468083015d023600a8007011a0294001408d8bd6149c006803f036e2e5c2dd814302ae2592044c449017e103c04640218bd60084042c52d012d008600385eb010a02240548021037e14b406b4021804207642f580b10a4e08e2058c5eb19d63e92010c00d0272007c0108d3b1f4902a60508084811302c4044839901520b9406d40b1800e17ac0e4849e815303040504089855e160c00385eb015202240de80dd003e02c416380bb016604ba06ec2af0bd6022400381bd057a036e2f5852712ba25942f789668153160c141827b05020574050c0a5000d027e1578d0681130abc19d407f84b608da03ec0b50562015202bc1870b9207b2012cb23008e1c1c38484810ca612847c081ec800f001c01281d511d1001e012801f000e01140a481db00e60b1c0da807c800f007c003814d094201d432885bb09023e6402c82c700090126041807e804b009416c8005800a0282012c5eb000e00b409c852705ca012406d40078006012c00685eb000e015c00a80250111001e0068007004a021602385eb010a000c0c180d1007e10ec3d180958b760072003c0030096001c00a8089812a02a4068803f01fe2e5a003c5eb010a012c2f580070142149a003c003009600344ae801f000e0b9c16789db01b23dac03ec09f00e60e6403e4085808e0962003c003001a007c0038f6b01a1015e023849e8093015c2db804880af00341238057004a23a202bc1d90bd6127c212841b0852021411d8057010617ac7898089009102161598f0306ba0d5c008838f019e021404d4025802a009206dc905009217f448740c18182007a06cc5bb03d5026600a8393071e030400f894901b2020c04b809919ba001206cc3930182007c4a48015004e0bc416c8905002a0e541c781a9037e035c7898cc30115035e06b82490bfa17dc4f240d7849226fc2f789bc816f0c6c05b40d5933a1d7c4dd40d3814a034600181da80ab015408f40a580aa0292067c0550425008e01180f280cf019c079406180c203ca066c37d01e5031e08680f2807b00f40794081810203ca025c04b01e500860398020803f003400f4093810e1482046c009090501ae043806a80f301cc0804077801a074203ac00d034d01c6006817280b300340b84045801a058201fc00d029d00de006808c8067005403c8b968047012c038401d800606da00bc0f300960282006c00d018d004e00180f0801f0884045400d806a00b403a800d01e2000c022802903b2082471b864d0c8a016407a86510d0e1cf41b8803f00aa029406d81f107da003c049835d00660e542588017010607d46b281ca801b00b401a81d9002603cc00e8217005201dc01f8045002a0fb40888235044a072c250829b00ea045c32886490c9e1cf40a284810d0e0034656837100462c8c01980cd0b6e0a2c16c849d1279001e01b8006800b0014003402b8056001a012c025000d033670480068193039400340c582ee001a060c0d9000d02fe1078006817735c400340b99ace001a05bcded000d024e0498006816b039c00340b18a06001a057c907000d02b66e8800681533b9c00340a782fe001a050cd47000d027e7ba8006813b0604003409b9dc6001a04ccdbd000d025e38b8006812b1b1c003409196fe001a047cc81000d022e04d800680a7014c003405180a2001a043c3bf000d02161158006810708cc003404b8096001a040c09d000d01fe04c800680fb0254003407982fa001a039c16d000d01be047800680db0244003405791aa240c02b88f480d73bd4003406584ee2b1a021c8e50086234a02fce5900be17f42fc89ba80bf26f42ff89e0809b234c46b819f11a9010e0d088e0806306140034017843e005c16182d9006100de0b680dc8063042406a402b85b6382200ac007002a3774079802b006a00a40e581f5141a0a2a015c1f1008600ac2048401081605e424d84f10bd600546ee818f08be007410b805f04423eac02984e3066600c40e7896f1316261c49283010af60a840f980df01c6389a018c7150e261d4c3398037006209a406f8593124d00de490896b12e20a642c94031860200da015c49b0bd637740bc818f08be00c4015801d042e0dfc49b897f12da25f44bd81cf0e2a1c4c3a986731d6a09941348036805700c40bc849b09e237741de801d009a0e4c78280f3005603bc21b402b86e200ac063404d9bba00c424d801d009a0dc406380f30057011403a802b006a01745278642809b10dc1ab80f5096203cc01a807514920762018c043080205e424d84f10bd637741de818f08be104c2cb8417003a085c026893700ca3c141c98359002227b40184065877a35c2026c96d124625f44bd80df039e1c5438986650ce634d401b897704ca33bc69d4043809a05e424d847d0bbe0ef423d8447002a350c2788ddd00ca3eac6f6801b00a6010c2cb843509c60dfc1a984af07cd0196110805f9bba0074018c075006200d2026c179093611f42ef83bd09e203ba021ce2b179900ee2968e1912c9007e021821c802b05e424c84f11ace2dfc4fe801b00a6266c16782d91c5639b2007cd9b1b6e0dc4258801e80130ef40034003807603cc001804d000e0ef4224817d0786012c0d9824f00120b1c117822b026e00546f983d502f6356c0078dfb043603ec2eb8035039607d403a81410515))) (q (q (ReplayFast.packedGroup 5 0x53400a80270a5a16dc30a86031e5a0f6c0358001008e35fc326864500520054013852d093a33640058011008201440298ce309c20d742a4837108063b3402d400b9afe19246478087011e02b40ac8da9022d001e00080f1002a00e2000c00b000e006404380010bd600ac041801b0116081c0424007800e012c04080a9004602e2005c0070016020400180d103ca028c0a0801c8017002c0078019015200940108131015606ec0a08186804b01d40228059028200da010c5eb0a4e076401289930412018c01081c4804b015c2e481ff004305340124019802a0282007c007000217ac68080150149002e003803f0406002a000c0070bd6000400782ab0032005404081b1039206f4067805303ee022c047839907d2030406d40198bd6003c032800105560c7468380cf0065002e0ec800d000e02a4052800b01a5003e0ec800d0002080c0038035003202a4052800b801600240258023001e32ca00cc03b0bd614b40008007002a020400c8021003e00ba01dc5eb0a5a00d40ec803b064a0004003850101ae3c0c212803d007f3a54040403d805a001c05281b7007e01847ed807a807717ac296803b137a26d42dd81d9037212240dd8015036d00ee242803b07b6106c202841d00be00044de89bb136224ac07085bb00ea070c1b189b9018626dc06c8ed91d321d3c21d843d1fa900ee016803b000e17ac4de80d900ce0d741ab803d01320292033c00d0002001c2f58f0319a61404033831305e635840df81fd0865019e2f58f03001a334c0ec820300ce088465b80d480cf021c003806706b20e54061809280cf004401e809b0149017e4d5803b800200ec0038067137a16ec03a8419084e26bc49580bd01f225240df81b68077017c20f89bd136a113c4d7402185661664067853b0502179a00cc073002a054403c8018800317ac296803b000e000404081d9002a00842f58139003e01cc03c80190a020724570807e803333742f185e7025e0064064403b800e00042f5852d004201b40df81c9007501b60008021000e017c0de8956805f00ec0df805e8003008405080950006034401f804b01520024011808b03b200cc19085eb005e0034005845f000217fc769838b03820072000c9e112d225d40ab82d9024226a400086750d6a34bc222859b0bca279a019c04b01a207640548003001200fc0458d7f0442194434b823e8043001c2f58021006606c404f4033800e008403681d90bd600cc0d48073003e14b411c40338152001c01080a500470564001803f00663bbc06840218bd600840118cdd012217ac01182710041008e0108015005a00242c18007014a012c01e80cd013a) (ReplayFast.packedGroup 3 0xc18f83230f021dfc4698c8711de23b407c874f00ea01140388d2d0942013c7294011800e000c0ec800d031e01f405a88dd00aa08242cb82a70195003e000800700060764006818f063a029c24b8031003e055c021805500fa0a9c2cb88dd11be3e6c475400b800e0c74026819b0085001e01a80f1000e01dc00a829b0002053400a80270a5a127418e8251010e003c2c185970c1203140358cd900160144029806f09c202dc2a4840305b207e2007c001063a0054013852d005a09440ec8047001e35fc3268645005212746a4862b001616142ee8011003601040298e2b00d20dc4570805c801f00046bf864f195a)) (q (ReplayFast.packedGroup 2 0xc00940018002000e00281d915c2090c34a8dcb006900060018001010203c2000c001002e00e2002c0070006063c0528001051600040028009010e00e2002c001001e00e4003818f001a002c0ab804902560012005c001001e009c00d80110016187c307861b0031006e00689ff000d0066000800703b2) (ReplayFast.packedGroup 0 0x1002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23580 : (runProg 6 (evenMask 217) (s23580,get4 s23580 0) p23580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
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
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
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
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h46 h52 h56 h85 h86 h94 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u22 := (R u86 Z1095 86)
  have u88 := (R u94 (R u86 (R u85 Z1123 85) 86) 94)
  have u82 := (R u94 (R u86 (R u85 Z1126 85) 86) 94)
  have u70 := (R u94 (R u86 (R u85 Z1129 85) 86) 94)
  have u118 := (R u94 (R u86 (R u85 Z1130 85) 86) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s23580 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4232,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),(R Z6042 u70 70),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z2203 108),(R (R (R (R Z7542 u52 52) u82 82) u104 104) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3291⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4580,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1387 91),(R (R (R Z6727 u52 52) u70 70) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2433,Z3475⟩,⟨⟨(R Z589 u44 44),(R (R Z4845 u8 8) u56 56),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1570 27),(R (R (R Z7006 u70 70) u99 99) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2774 u38 38) u56 56),Z3742⟩,⟨⟨Z770,Z5381,Z770,Z770⟩,⟨(R u37 Z1878 37),(R Z7264 u99 99),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u57 (R u27 Z3015 27) 57),(R Z3979 u8 8)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4312,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,(R Z6259 u99 99),Z1148,Z1148⟩,⟨(R u108 Z2264 108),(R (R (R Z7683 u52 52) u88 88) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3308⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R Z4636 u56 56),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨(R u27 Z1404 27),Z6843,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2488,Z3568⟩,⟨⟨Z618,Z4921,Z618,Z618⟩,⟨Z1615,(R Z7060 u104 104),Z1615,Z1615⟩,Z2855,Z3784⟩,⟨⟨Z796,Z5616,Z796,Z796⟩,⟨(R u101 Z1901 101),(R Z7354 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z3111 57),(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨Z88,Z4448,Z88,Z88⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R (R Z6387 u52 52) u82 82) u116 116),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z7771 u99 99) u104 104),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3351⟩,⟨⟨Z475,Z4700,Z475,Z475⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R (R Z6897 u52 52) u70 70) u116 116),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,(R Z2563 u52 52),Z3615⟩,⟨⟨Z676,(R Z5084 u56 56),Z676,Z676⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7142 u99 99) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2934 121),Z3825⟩,⟨⟨Z819,(R Z5757 u56 56),Z819,Z819⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z7401 u82 82),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,(R u94 Z3188 94),Z4100⟩⟩,⟨⟨⟨Z179,Z4520,Z179,Z179⟩,⟨(R u94 Z1352 94),(R (R (R Z6588 u52 52) u99 99) u116 116),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2388,(R Z7811 u104 104),Z2388,Z2388⟩,Z3432⟩,⟨⟨(R u27 Z522 27),(R Z4757 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1538 94),(R (R Z6937 u70 70) u99 99),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R (R Z2644 u99 99) u116 116),Z3663⟩,⟨⟨Z735,Z5181,Z735,Z735⟩,⟨Z1771,(R (R Z7184 u52 52) u116 116),Z1771,Z1771⟩,(R u57 Z2955 57),Z3874⟩,⟨⟨Z898,(R Z5869 u56 56),Z898,Z898⟩,⟨(R u46 Z2135 46),(R Z7467 u104 104),(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3257,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4252,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1001,(R (R (R Z6087 u52 52) u70 70) u116 116),Z1001,Z1001⟩,⟨(R u108 Z2252 108),(R (R (R Z7557 u52 52) u82 82) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3295⟩,⟨⟨(R Z322 u8 8),Z4588,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1391 91),(R Z6756 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u46 Z2438 46),Z3508⟩,⟨⟨(R u108 Z595 108),(R (R Z4864 u8 8) u56 56),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1584 91),(R (R (R (R Z7012 u52 52) u70 70) u104 104) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R (R Z2779 u22 22) u38 38) u56 56),Z3749⟩,⟨⟨Z774,(R Z5399 u56 56),Z774,Z774⟩,⟨(R u37 Z1883 37),(R Z7270 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 (R u91 Z3041 91) 121),(R Z3999 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4392,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1174 u21 21),Z6286,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2268 108),(R (R Z7738 u99 99) u118 118),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3312⟩,⟨⟨(R u1 Z411 1),Z4652,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1424 91),(R Z6854 u99 99),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2516 121),Z3574⟩,⟨⟨Z643,Z4988,Z643,Z643⟩,⟨(R Z1629 u30 30),(R (R Z7086 u82 82) u99 99),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R (R (R (R Z2908 u88 88) u104 104) u116 116) u118 118),Z3791⟩,⟨⟨Z805,Z5705,Z805,Z805⟩,⟨(R u37 Z1960 37),(R (R Z7367 u99 99) u118 118),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z3136 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4468,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z6478 u52 52) u88 88) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2317 101),(R (R Z7775 u99 99) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3372⟩,⟨⟨Z484,(R Z4716 u56 56),Z484,Z484⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z6907 u70 70),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,(R (R (R Z2590 u82 82) u116 116) u118 118),Z3632⟩,⟨⟨(R u46 Z684 46),(R Z5144 u56 56),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1712,(R (R (R Z7148 u52 52) u104 104) u116 116),Z1712,Z1712⟩,(R u121 Z2942 121),Z3839⟩,⟨⟨Z823,Z5778,Z823,Z823⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R Z7426 u88 88) u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,Z3219,Z4112⟩⟩,⟨⟨⟨Z187,Z4536,Z187,Z187⟩,⟨(R u27 Z1365 27),(R Z6596 u99 99),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2403,(R (R Z7815 u104 104) u118 118),Z2403,Z2403⟩,Z3437⟩,⟨⟨(R u91 Z548 91),(R (R Z4764 u8 8) u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1542 94),(R (R (R Z6951 u70 70) u82 82) u104 104),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u37 Z2703 37),Z3690⟩,⟨⟨Z748,Z5190,Z748,Z748⟩,⟨Z1786,(R (R Z7198 u52 52) u116 116),Z1786,Z1786⟩,(R u121 Z2975 121),Z3880⟩,⟨⟨(R Z908 u22 22),Z5962,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u108 Z2147 108),(R (R Z7484 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3262,(R Z4176 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4276,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1014 u52 52),(R (R Z6154 u52 52) u116 116),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z2256 108),(R (R (R Z7648 u52 52) u88 88) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3299⟩,⟨⟨Z334,Z4604,Z334,Z334⟩,⟨(R u27 Z1396 27),(R Z6779 u82 82),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u46 Z2450 46),Z3536⟩,⟨⟨(R u108 Z604 108),(R Z4886 u8 8),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1591 91),(R (R (R Z7027 u52 52) u70 70) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2825,Z3757⟩,⟨⟨Z778,(R Z5412 u56 56),Z778,Z778⟩,⟨(R u101 Z1890 101),(R (R (R Z7287 u52 52) u116 116) u118 118),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z3076 u44 44) u52 52),(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4412,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1189 85),(R Z6319 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2272 108),(R (R (R Z7744 u52 52) u104 104) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3316⟩,⟨⟨(R u65 Z441 65),Z4668,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1428 91),(R Z6862 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2541,Z3579⟩,⟨⟨(R Z666 u69 69),Z5036,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1635 94),(R (R Z7110 u88 88) u104 104),(R u94 Z1635 94),(R u94 Z1635 94)⟩,(R u57 Z2916 57),Z3811⟩,⟨⟨Z811,(R Z5728 u56 56),Z811,Z811⟩,⟨(R u37 Z1970 37),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3143 121),Z4068⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4484,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6553 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2342 46),(R (R (R Z7792 u52 52) u99 99) u116 116),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3378⟩,⟨⟨Z506,Z4732,Z506,Z506⟩,⟨(R u94 Z1529 94),(R (R Z6914 u70 70) u118 118),(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z2594,Z3639⟩,⟨⟨(R u94 Z700 94),Z5156,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R Z1737 u38 38),(R (R Z7163 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2947 57),Z3859⟩,⟨⟨Z827,Z5788,Z827,Z827⟩,⟨Z2086,(R (R Z7453 u99 99) u104 104),Z2086,Z2086⟩,Z3236,Z4128⟩⟩,⟨⟨⟨Z191,Z4548,Z191,Z191⟩,⟨(R u27 Z1377 27),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2415,(R (R Z7844 u52 52) u116 116),Z2415,Z2415⟩,Z3446⟩,⟨⟨(R u91 Z558 91),(R Z4786 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R (R (R Z6978 u52 52) u70 70) u88 88) u116 116),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,(R u37 Z2714 37),Z3696⟩,⟨⟨Z754,Z5205,Z754,Z754⟩,⟨Z1818,(R (R (R Z7211 u52 52) u82 82) u116 116),Z1818,Z1818⟩,(R u121 Z2979 121),Z3886⟩,⟨⟨(R u27 Z945 27),(R Z5997 u104 104),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z2168 u110 110),(R (R Z7522 u82 82) u99 99),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3268,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4297 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z6203 u104 104),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u108 Z2260 108),(R (R (R Z7664 u88 88) u104 104) u118 118),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3303⟩,⟨⟨(R Z350 u69 69),Z4620,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u27 Z1400 27),(R (R (R Z6802 u52 52) u82 82) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u108 Z2468 108),Z3551⟩,⟨⟨(R u108 Z609 108),(R (R Z4899 u8 8) u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1598 91),(R Z7044 u99 99),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2837,Z3764⟩,⟨⟨Z787,Z5417,Z787,Z787⟩,⟨(R u101 Z1895 101),(R (R Z7311 u82 82) u99 99),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z3100 u116 116),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4428,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1199 u88 88),(R Z6362 u82 82),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2276,(R (R Z7759 u52 52) u116 116),Z2276,Z2276⟩,Z3331⟩,⟨⟨Z462,Z4684,Z462,Z462⟩,⟨Z1447,(R (R Z6879 u52 52) u116 116),Z1447,Z1447⟩,Z2558,Z3595⟩,⟨⟨Z671,Z5066,Z671,Z671⟩,⟨Z1651,(R (R Z7133 u52 52) u116 116),Z1651,Z1651⟩,(R u57 Z2929 57),Z3817⟩,⟨⟨Z815,(R Z5743 u56 56),Z815,Z815⟩,⟨(R u37 Z1974 37),(R (R Z7388 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u46 Z3166 46),Z4084⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4500 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1329 u30 30),(R (R Z6570 u99 99) u104 104),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z7796 u99 99),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3386⟩,⟨⟨Z510,(R (R Z4747 u8 8) u56 56),Z510,Z510⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z6923 u70 70) u99 99),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,(R Z2618 u52 52),Z3652⟩,⟨⟨Z724,Z5171,Z724,Z724⟩,⟨Z1760,Z7173,Z1760,Z1760⟩,(R u57 Z2951 57),Z3863⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5847 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z2112,(R Z7463 u104 104),Z2112,Z2112⟩,Z3241,Z4148⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4564,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1381 91),(R (R Z6694 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2429,Z3465⟩,⟨⟨Z576,(R (R Z4795 u8 8) u56 56),Z576,Z576⟩,⟨(R u27 Z1559 27),(R Z6996 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u101 (R u85 Z2742 85) 101),Z3718⟩,⟨⟨Z759,(R Z5369 u56 56),Z759,Z759⟩,⟨Z1831,(R (R Z7257 u99 99) u104 104),Z1831,Z1831⟩,Z2998,Z3934⟩,⟨⟨(R u91 Z970 91),(R (R Z6016 u52 52) u116 116),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2193 u44 44),(R (R (R Z7531 u82 82) u99 99) u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3276,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4240 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R Z6082 u70 70),Z989,Z989⟩,⟨(R Z2222 u99 99),(R (R (R Z7543 u82 82) u104 104) u118 118),(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3292⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4584,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u91 Z1388 91),(R (R Z6744 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2434,Z3489⟩,⟨⟨(R Z590 u44 44),(R Z4849 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1571 27),(R (R Z7007 u70 70) u99 99),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R (R Z2776 u22 22) u38 38) u56 56),Z3743⟩,⟨⟨Z771,Z5383,Z771,Z771⟩,⟨(R u37 Z1879 37),(R Z7267 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 (R u91 Z3029 91) 121),(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1154,(R Z6261 u104 104),Z1154,Z1154⟩,⟨(R u108 Z2265 108),(R (R (R Z7684 u52 52) u88 88) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3309⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4640,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u91 Z1421 91),(R (R Z6844 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2490 57),Z3569⟩,⟨⟨Z621,Z4942,Z621,Z621⟩,⟨Z1623,(R Z7073 u99 99),Z1623,Z1623⟩,Z2856,Z3786⟩,⟨⟨(R Z799 u8 8),(R Z5648 u56 56),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7358 u52 52) u116 116),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z3112 57),(R Z4039 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4456 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z6388 u52 52) u82 82) u116 116),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u37 Z2291 37),(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3352⟩,⟨⟨Z478,Z4704,Z478,Z478⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R Z6898 u70 70) u118 118),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,(R Z2565 u52 52),Z3616⟩,⟨⟨(R u46 Z678 46),Z5086,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7143 u99 99),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z2939 121),Z3830⟩,⟨⟨Z820,Z5760,Z820,Z820⟩,⟨Z2016,(R (R Z7403 u82 82) u104 104),Z2016,Z2016⟩,(R u94 Z3197 94),Z4104⟩⟩,⟨⟨⟨Z184,Z4524,Z184,Z184⟩,⟨(R Z1357 u82 82),(R Z6593 u99 99),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2389,(R (R (R (R Z7812 u52 52) u104 104) u116 116) u118 118),Z2389,Z2389⟩,Z3433⟩,⟨⟨(R u27 Z531 27),(R Z4759 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1539 94),(R (R Z6938 u70 70) u104 104),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R (R Z2645 u99 99) u116 116),Z3668⟩,⟨⟨Z738,(R Z5187 u56 56),Z738,Z738⟩,⟨Z1773,Z7187,Z1773,Z1773⟩,(R u57 Z2956 57),Z3875⟩,⟨⟨(R Z904 u22 22),(R Z5870 u56 56),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u46 Z2136 46),(R (R Z7479 u52 52) u116 116),(R u46 Z2136 46),(R u46 Z2136 46)⟩,Z3258,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4260,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1003,(R (R (R Z6088 u52 52) u70 70) u116 116),Z1003,Z1003⟩,⟨(R u108 Z2253 108),(R (R (R (R Z7561 u52 52) u82 82) u116 116) u118 118),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3296⟩,⟨⟨(R Z323 u8 8),Z4592,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1392 91),(R (R Z6760 u52 52) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u46 Z2439 46),Z3510⟩,⟨⟨(R u108 Z598 108),(R (R Z4872 u8 8) u56 56),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1585 91),(R (R (R Z7013 u70 70) u104 104) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2806,Z3750⟩,⟨⟨Z775,Z5400,Z775,Z775⟩,⟨(R u37 Z1885 37),(R Z7271 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3052,(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4396,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1186 85),(R Z6314 u99 99),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2269 108),(R Z7739 u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3313⟩,⟨⟨(R u1 Z417 1),Z4656,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1425 91),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u121 Z2523 121),Z3575⟩,⟨⟨Z647,(R Z5008 u56 56),Z647,Z647⟩,⟨(R Z1630 u30 30),(R (R Z7087 u82 82) u104 104),(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R (R (R Z2909 u88 88) u104 104) u118 118),Z3792⟩,⟨⟨Z807,(R Z5713 u56 56),Z807,Z807⟩,⟨(R u37 Z1961 37),(R Z7368 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3137 121),Z4052⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4472,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6533 u99 99),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2322 101),(R (R (R Z7787 u52 52) u99 99) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3373⟩,⟨⟨Z498,(R Z4720 u56 56),Z498,Z498⟩,⟨(R u94 Z1483 94),(R (R Z6908 u70 70) u99 99),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R (R Z2591 u82 82) u116 116),Z3633⟩,⟨⟨(R u46 Z686 46),Z5148,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1726,(R (R Z7149 u104 104) u118 118),Z1726,Z1726⟩,(R u121 Z2943 121),Z3841⟩,⟨⟨Z824,Z5782,Z824,Z824⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z7430 u52 52) u88 88) u116 116),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z3232,Z4116⟩⟩,⟨⟨⟨Z188,(R Z4539 u56 56),Z188,Z188⟩,⟨(R u27 Z1371 27),(R Z6598 u99 99),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2404,(R (R Z7816 u104 104) u118 118),Z2404,Z2404⟩,Z3439⟩,⟨⟨(R u91 Z550 91),(R Z4765 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R (R (R Z6955 u52 52) u70 70) u82 82) u116 116),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,(R u37 Z2706 37),Z3691⟩,⟨⟨Z749,Z5197,Z749,Z749⟩,⟨Z1787,(R Z7205 u82 82),Z1787,Z1787⟩,(R u121 Z2976 121),Z3881⟩,⟨⟨(R Z909 u22 22),Z5970,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u108 Z2157 108),(R (R Z7485 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3264,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4280,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1036 u82 82) u88 88),Z6170,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u108 Z2257 108),(R (R (R Z7652 u88 88) u99 99) u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3300⟩,⟨⟨(R Z347 u69 69),(R Z4608 u56 56),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u27 Z1397 27),(R (R Z6789 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u46 Z2451 46),Z3545⟩,⟨⟨Z605,(R Z4888 u8 8),Z605,Z605⟩,⟨(R u91 Z1592 91),(R (R (R (R Z7031 u52 52) u70 70) u116 116) u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2829 u56 56),Z3758⟩,⟨⟨Z780,(R Z5414 u56 56),Z780,Z780⟩,⟨(R u101 Z1891 101),(R (R Z7288 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R (R Z3077 u44 44) u52 52),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4416,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1190 85),Z6332,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2273 108),(R (R Z7745 u104 104) u118 118),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3317⟩,⟨⟨(R u65 Z443 65),Z4672,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1429 91),(R (R Z6874 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2547,Z3589⟩,⟨⟨(R Z668 u69 69),(R Z5043 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1642,(R (R (R Z7114 u52 52) u88 88) u116 116),Z1642,Z1642⟩,(R u57 Z2917 57),Z3813⟩,⟨⟨Z812,Z5732,Z812,Z812⟩,⟨(R u37 Z1971 37),(R (R Z7374 u104 104) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3144 121),Z4072⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6554 u52 52) u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 Z2345 46),(R (R (R Z7793 u52 52) u99 99) u116 116),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3380⟩,⟨⟨Z507,(R Z4733 u8 8),Z507,Z507⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z6916 u70 70),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,Z2606,Z3641⟩,⟨⟨(R u94 Z703 94),Z5159,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1752,(R (R (R Z7167 u52 52) u116 116) u118 118),Z1752,Z1752⟩,(R u57 Z2948 57),Z3860⟩,⟨⟨Z828,Z5796,Z828,Z828⟩,⟨(R u121 Z2093 121),(R (R (R Z7457 u52 52) u99 99) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3237,Z4136⟩⟩,⟨⟨⟨Z192,Z4552,Z192,Z192⟩,⟨(R u91 Z1378 91),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,(R (R Z7845 u52 52) u116 116),Z2418,Z2418⟩,Z3460⟩,⟨⟨Z560,(R Z4787 u8 8),Z560,Z560⟩,⟨(R u94 Z1549 94),(R (R (R Z6979 u70 70) u88 88) u118 118),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R Z2722 u21 21),Z3706⟩,⟨⟨Z755,Z5292,Z755,Z755⟩,⟨Z1819,(R (R Z7230 u88 88) u104 104),Z1819,Z1819⟩,(R u121 Z2980 121),Z3918⟩,⟨⟨(R u27 Z954 27),(R Z5998 u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2170,(R (R Z7523 u82 82) u104 104),Z2170,Z2170⟩,Z3270,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4300 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1041 u82 82) u88 88) u116 116),(R (R Z6218 u52 52) u116 116),(R (R (R Z1041 u82 82) u88 88) u116 116),(R (R (R Z1041 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2261 108),(R (R Z7665 u88 88) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3304⟩,⟨⟨(R Z352 u69 69),Z4624,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1401 27),(R Z6805 u82 82),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2471,Z3563⟩,⟨⟨(R u108 Z610 108),(R (R Z4900 u8 8) u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1603,(R Z7045 u104 104),Z1603,Z1603⟩,Z2839,Z3775⟩,⟨⟨Z789,Z5550,Z789,Z789⟩,⟨(R u101 Z1896 101),(R (R Z7312 u82 82) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z3105,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4432,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1206,(R (R Z6366 u82 82) u99 99),Z1206,Z1206⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R (R Z7763 u52 52) u116 116) u118 118),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3337⟩,⟨⟨Z471,Z4688,Z471,Z471⟩,⟨(R (R Z1468 u21 21) u30 30),(R (R Z6880 u52 52) u116 116),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,Z2559,Z3596⟩,⟨⟨Z672,Z5072,Z672,Z672⟩,⟨(R Z1657 u88 88),(R (R Z7137 u99 99) u104 104),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u121 Z2931 121),Z3820⟩,⟨⟨Z816,(R Z5747 u56 56),Z816,Z816⟩,⟨(R u101 Z1998 101),(R (R (R Z7392 u52 52) u116 116) u118 118),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u46 Z3172 46),Z4088⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4504,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1330 u30 30),(R (R Z6571 u99 99) u104 104),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3388⟩,⟨⟨Z511,(R Z4751 u8 8),Z511,Z511⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z6924 u70 70) u104 104),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,(R Z2619 u52 52),Z3656⟩,⟨⟨Z726,Z5172,Z726,Z726⟩,⟨Z1761,Z7178,Z1761,Z1761⟩,(R u57 Z2952 57),Z3864⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5848 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z2117,(R (R (R Z7464 u52 52) u104 104) u116 116),Z2117,Z2117⟩,Z3245,Z4152⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4568,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1383 91),(R (R Z6696 u52 52) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2430,Z3469⟩,⟨⟨Z586,(R Z4797 u8 8),Z586,Z586⟩,⟨(R u27 Z1560 27),(R (R (R Z6997 u52 52) u70 70) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3719⟩,⟨⟨Z760,Z5373,Z760,Z760⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R (R Z7261 u52 52) u99 99) u116 116),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u57 (R u27 Z3003 27) 57),Z3946⟩,⟨⟨(R u91 Z971 91),Z6022,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2194 u44 44),(R (R (R (R Z7535 u52 52) u82 82) u99 99) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3277,Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4244,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z995,(R (R (R Z6085 u52 52) u70 70) u116 116),Z995,Z995⟩,⟨(R u108 Z2250 108),(R (R Z7544 u82 82) u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3293⟩,⟨⟨Z300,Z4585,Z300,Z300⟩,⟨(R u91 Z1389 91),(R Z6752 u88 88),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2435,Z3491⟩,⟨⟨(R Z591 u44 44),(R (R Z4855 u8 8) u56 56),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u27 Z1572 27),(R (R Z7008 u70 70) u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R (R Z2777 u22 22) u38 38) u56 56),Z3746⟩,⟨⟨Z772,Z5388,Z772,Z772⟩,⟨(R u37 Z1880 37),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 (R u91 Z3038 91) 121),(R Z3984 u8 8)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4384,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1156,(R Z6263 u104 104),Z1156,Z1156⟩,⟨(R u108 Z2266 108),(R (R Z7733 u99 99) u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3310⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z4644,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨(R u91 Z1422 91),(R (R Z6848 u99 99) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2493 57),Z3570⟩,⟨⟨Z640,Z4945,Z640,Z640⟩,⟨Z1626,(R Z7074 u104 104),Z1626,Z1626⟩,Z2858,Z3787⟩,⟨⟨(R Z801 u8 8),(R Z5668 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R (R (R (R Z1957 u70 70) u104 104) u110 110) u118 118),(R (R Z7362 u99 99) u104 104),(R (R (R (R Z1957 u70 70) u104 104) u110 110) u118 118),(R (R (R (R Z1957 u70 70) u104 104) u110 110) u118 118)⟩,(R u57 Z3118 57),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4460,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6394 u82 82),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),(R (R (R Z7773 u99 99) u104 104) u118 118),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3353⟩,⟨⟨Z480,Z4708,Z480,Z480⟩,⟨(R u94 Z1476 94),(R Z6901 u70 70),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R (R Z2588 u116 116) u118 118),Z3619⟩,⟨⟨(R u46 Z680 46),(R Z5111 u56 56),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z7144 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2940 121),Z3833⟩,⟨⟨Z821,Z5767,Z821,Z821⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R (R Z7407 u52 52) u82 82) u116 116),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R (R Z3205 u110 110) u118 118),(R Z4107 u56 56)⟩⟩,⟨⟨⟨Z185,Z4528,Z185,Z185⟩,⟨(R u27 Z1363 27),(R Z6594 u99 99),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2392,(R (R (R Z7813 u52 52) u104 104) u116 116),Z2392,Z2392⟩,Z3434⟩,⟨⟨(R u91 Z544 91),(R Z4761 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R (R Z6942 u52 52) u70 70) u116 116),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,(R Z2646 u99 99),Z3670⟩,⟨⟨Z739,(R Z5188 u56 56),Z739,Z739⟩,⟨Z1775,(R Z7193 u99 99),Z1775,Z1775⟩,(R u121 Z2973 121),Z3876⟩,⟨⟨(R Z905 u22 22),(R Z5871 u56 56),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z2141 u44 44),Z7482,(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3259,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4268,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1006,(R Z6094 u70 70),Z1006,Z1006⟩,⟨(R u108 Z2254 108),(R (R (R Z7562 u52 52) u82 82) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3297⟩,⟨⟨(R Z324 u8 8),Z4596,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1393 91),(R Z6771 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2444,Z3512⟩,⟨⟨(R u108 Z600 108),(R Z4883 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1586 91),(R (R Z7014 u70 70) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2817,Z3752⟩,⟨⟨Z776,Z5401,Z776,Z776⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7283 u52 52) u116 116),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R (R Z3073 u44 44) u52 52),(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4400,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1187 85),(R Z6317 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2270 108),(R Z7740 u99 99),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3314⟩,⟨⟨(R u65 Z434 65),(R Z4660 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1426 91),(R (R Z6860 u104 104) u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u121 Z2529 121),Z3577⟩,⟨⟨Z656,(R Z5017 u56 56),Z656,Z656⟩,⟨Z1631,(R (R (R Z7091 u52 52) u82 82) u116 116),Z1631,Z1631⟩,(R (R (R (R Z2911 u88 88) u104 104) u116 116) u118 118),Z3805⟩,⟨⟨Z808,Z5716,Z808,Z808⟩,⟨(R u37 Z1962 37),(R Z7369 u99 99),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3138 121),Z4056⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4476,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6535 u99 99),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 Z2332 46),(R Z7789 u99 99),(R u46 Z2332 46),(R u46 Z2332 46)⟩,Z3375⟩,⟨⟨Z501,Z4724,Z501,Z501⟩,⟨(R u94 Z1527 94),(R (R Z6909 u70 70) u104 104),(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R (R Z2592 u82 82) u118 118),Z3635⟩,⟨⟨(R u46 Z689 46),Z5150,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R Z1734 u38 38),(R Z7150 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2945 121),Z3854⟩,⟨⟨Z825,(R Z5784 u56 56),Z825,Z825⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z7444 u99 99),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,Z3233,Z4120⟩⟩,⟨⟨⟨Z189,(R Z4540 u56 56),Z189,Z189⟩,⟨(R u27 Z1372 27),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2406,(R Z7817 u104 104),Z2406,Z2406⟩,Z3441⟩,⟨⟨(R u91 Z554 91),(R Z4766 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R (R Z6973 u70 70) u88 88) u99 99),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,(R u37 Z2708 37),Z3692⟩,⟨⟨Z752,Z5198,Z752,Z752⟩,⟨Z1788,(R (R Z7206 u82 82) u99 99),Z1788,Z1788⟩,(R u121 Z2977 121),Z3883⟩,⟨⟨Z936,Z5990,Z936,Z936⟩,⟨(R u108 Z2158 108),(R (R (R Z7503 u82 82) u88 88) u99 99),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3265,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4288,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1037 u82 82) u88 88) u116 116),(R Z6201 u104 104),(R (R (R Z1037 u82 82) u88 88) u116 116),(R (R (R Z1037 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2258 108),(R (R (R (R Z7656 u52 52) u88 88) u99 99) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3301⟩,⟨⟨(R Z348 u69 69),Z4612,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u27 Z1398 27),(R (R Z6794 u82 82) u88 88),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2460 u44 44),Z3546⟩,⟨⟨(R u108 Z606 108),(R (R Z4894 u8 8) u56 56),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1596 91),(R (R (R Z7032 u52 52) u70 70) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2830 u56 56),Z3760⟩,⟨⟨Z783,Z5415,Z783,Z783⟩,⟨(R u101 Z1892 101),(R Z7298 u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u108 Z3090 108),(R Z4020 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4420,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,(R (R Z6334 u52 52) u116 116),Z1193,Z1193⟩,⟨(R u108 Z2274 108),(R Z7746 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3322⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨(R u91 Z1430 91),Z6877,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2548,Z3591⟩,⟨⟨(R Z669 u69 69),(R Z5052 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1644 94),(R Z7128 u99 99),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u57 Z2924 57),Z3814⟩,⟨⟨Z813,(R Z5734 u56 56),Z813,Z813⟩,⟨(R u37 Z1972 37),(R Z7375 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3155,Z4076⟩⟩,⟨⟨⟨Z141,Z4492,Z141,Z141⟩,⟨Z1307,(R (R Z6556 u52 52) u116 116),Z1307,Z1307⟩,⟨(R u46 Z2348 46),(R (R Z7794 u99 99) u118 118),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3382⟩,⟨⟨Z508,(R Z4740 u8 8),Z508,Z508⟩,⟨(R u94 Z1532 94),(R Z6917 u70 70),(R u94 Z1532 94),(R u94 Z1532 94)⟩,Z2613,Z3642⟩,⟨⟨(R u94 Z709 94),(R Z5161 u56 56),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1755,(R (R Z7168 u52 52) u116 116),Z1755,Z1755⟩,(R u57 Z2949 57),Z3861⟩,⟨⟨Z829,Z5805,Z829,Z829⟩,⟨(R u121 Z2100 121),(R (R Z7458 u99 99) u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3239,Z4140⟩⟩,⟨⟨⟨Z193,Z4556,Z193,Z193⟩,⟨(R u91 Z1379 91),(R (R Z6676 u52 52) u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2424,(R (R (R Z7849 u52 52) u116 116) u118 118),Z2424,Z2424⟩,Z3462⟩,⟨⟨Z565,(R Z4788 u8 8),Z565,Z565⟩,⟨(R u27 Z1554 27),(R (R Z6992 u70 70) u99 99),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 Z2738 101),Z3708⟩,⟨⟨Z757,Z5310,Z757,Z757⟩,⟨Z1822,(R Z7249 u104 104),Z1822,Z1822⟩,(R u121 Z2981 121),Z3926⟩,⟨⟨(R u91 Z964 91),(R Z5999 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2181,(R Z7526 u82 82),Z2181,Z2181⟩,Z3271,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4304,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 (R u85 Z1070 85) 86),Z6254,(R u86 (R u85 Z1070 85) 86),(R u86 (R u85 Z1070 85) 86)⟩,⟨(R u108 Z2262 108),(R (R (R Z7678 u52 52) u88 88) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3305⟩,⟨⟨Z384,Z4628,Z384,Z384⟩,⟨(R u27 Z1402 27),(R (R Z6821 u88 88) u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u108 Z2480 108),Z3564⟩,⟨⟨(R u108 Z611 108),(R Z4903 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1606,(R (R Z7049 u52 52) u116 116),Z1606,Z1606⟩,Z2841,Z3776⟩,⟨⟨Z790,(R Z5604 u56 56),Z790,Z790⟩,⟨(R u101 Z1898 101),(R (R (R Z7316 u52 52) u82 82) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z3106 57),(R (R Z4033 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4436,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z6385 u52 52) u82 82) u116 116),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z7764 u52 52) u116 116),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3339⟩,⟨⟨Z472,Z4692,Z472,Z472⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z6892 u70 70) u99 99),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,Z2560,Z3613⟩,⟨⟨Z673,Z5079,Z673,Z673⟩,⟨Z1659,(R Z7140 u99 99),Z1659,Z1659⟩,(R u121 Z2932 121),Z3823⟩,⟨⟨Z817,(R Z5748 u56 56),Z817,Z817⟩,⟨(R u101 Z1999 101),(R (R Z7393 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u46 Z3175 46),Z4092⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4508,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1331,(R Z6582 u99 99),Z1331,Z1331⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z7809 u104 104) u118 118),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3390⟩,⟨⟨Z512,(R Z4752 u8 8),Z512,Z512⟩,⟨(R u94 Z1536 94),(R (R (R Z6928 u52 52) u70 70) u116 116),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R (R Z2641 u99 99) u116 116),Z3658⟩,⟨⟨Z728,(R Z5174 u56 56),Z728,Z728⟩,⟨Z1762,(R Z7179 u99 99),Z1762,Z1762⟩,(R u57 Z2953 57),Z3866⟩,⟨⟨Z885,(R Z5849 u56 56),Z885,Z885⟩,⟨(R u46 Z2122 46),(R (R Z7465 u104 104) u118 118),(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3246,Z4156⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4572,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R (R Z6719 u70 70) u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2431,Z3470⟩,⟨⟨(R Z587 u44 44),(R (R Z4822 u8 8) u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u27 Z1565 27),(R (R (R Z7001 u70 70) u99 99) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3722⟩,⟨⟨Z765,Z5375,Z765,Z765⟩,⟨(R u108 Z1859 108),(R (R Z7262 u99 99) u118 118),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 (R u27 Z3012 27) 57),(R Z3976 u8 8)⟩,⟨⟨(R u91 Z977 91),(R Z6030 u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2195 u44 44),(R (R (R Z7536 u82 82) u99 99) u118 118),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3280,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4248,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1000,(R (R (R Z6086 u52 52) u70 70) u116 116),Z1000,Z1000⟩,⟨(R u108 Z2251 108),(R (R Z7545 u82 82) u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3294⟩,⟨⟨(R Z321 u8 8),Z4587,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1390 91),(R Z6755 u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u46 Z2437 46),Z3495⟩,⟨⟨Z593,(R Z4859 u8 8),Z593,Z593⟩,⟨(R u91 Z1580 91),(R (R Z7011 u70 70) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2778 u22 22) u38 38),Z3747⟩,⟨⟨Z773,Z5398,Z773,Z773⟩,⟨(R u37 Z1881 37),(R (R Z7269 u104 104) u118 118),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 (R u91 Z3040 91) 121),(R Z3996 u8 8)⟩⟩,⟨⟨⟨Z35,Z4388,Z35,Z35⟩,⟨Z1158,(R Z6264 u104 104),Z1158,Z1158⟩,⟨(R u108 Z2267 108),(R (R (R Z7737 u52 52) u99 99) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3311⟩,⟨⟨Z406,Z4648,Z406,Z406⟩,⟨(R u91 Z1423 91),(R (R (R Z6852 u52 52) u99 99) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u57 Z2499 57),Z3572⟩,⟨⟨Z642,Z4949,Z642,Z642⟩,⟨(R Z1628 u30 30),(R (R Z7078 u52 52) u116 116),(R Z1628 u30 30),(R Z1628 u30 30)⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),Z3789⟩,⟨⟨Z804,(R Z5689 u56 56),Z804,Z804⟩,⟨(R u37 Z1959 37),(R (R (R Z7366 u52 52) u99 99) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z3132 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4464,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6473 u88 88),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z7774 u99 99) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3359⟩,⟨⟨Z481,(R Z4712 u56 56),Z481,Z481⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z6902 u70 70),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,(R (R (R Z2589 u82 82) u116 116) u118 118),Z3620⟩,⟨⟨Z682,(R Z5134 u56 56),Z682,Z682⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7147 u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2941 121),Z3835⟩,⟨⟨Z822,Z5773,Z822,Z822⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7408 u82 82) u118 118),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3211,(R Z4108 u56 56)⟩⟩,⟨⟨⟨Z186,Z4532,Z186,Z186⟩,⟨(R u27 Z1364 27),(R Z6595 u99 99),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2401,(R (R (R Z7814 u52 52) u104 104) u116 116),Z2401,Z2401⟩,Z3436⟩,⟨⟨(R u91 Z546 91),(R Z4762 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R (R Z6950 u70 70) u82 82) u99 99),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,Z2700,Z3689⟩,⟨⟨Z747,(R Z5189 u56 56),Z747,Z747⟩,⟨Z1782,(R Z7194 u104 104),Z1782,Z1782⟩,(R u121 Z2974 121),Z3879⟩,⟨⟨(R Z906 u22 22),Z5872,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u108 Z2145 108),(R (R (R Z7483 u52 52) u116 116) u118 118),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3260,(R Z4175 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4272,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1013 u52 52),(R Z6134 u99 99),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u108 Z2255 108),(R (R (R Z7563 u52 52) u82 82) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3298⟩,⟨⟨Z331,Z4600,Z331,Z331⟩,⟨(R u27 Z1395 27),Z6778,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u46 Z2449 46),Z3515⟩,⟨⟨Z602,(R (R Z4885 u8 8) u56 56),Z602,Z602⟩,⟨(R u91 Z1590 91),(R (R Z7015 u70 70) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2824,Z3756⟩,⟨⟨Z777,Z5402,Z777,Z777⟩,⟨(R u101 Z1889 101),Z7286,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z3074 u52 52),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4408 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 Z1188 85),(R Z6318 u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2271 108),(R Z7743 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3315⟩,⟨⟨(R u65 Z437 65),Z4664,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1427 91),(R Z6861 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2537,Z3578⟩,⟨⟨(R Z665 u69 69),Z5020,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1632 u30 30),(R (R Z7109 u88 88) u99 99),(R Z1632 u30 30),(R Z1632 u30 30)⟩,(R u57 Z2915 57),Z3810⟩,⟨⟨Z809,(R Z5721 u56 56),Z809,Z809⟩,⟨(R u37 Z1969 37),(R Z7372 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z3142 121),Z4060⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4480,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6538 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2341 46),(R (R (R (R Z7791 u52 52) u99 99) u116 116) u118 118),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3376⟩,⟨⟨Z504,Z4728,Z504,Z504⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R (R Z6913 u52 52) u70 70) u116 116),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,(R (R (R Z2593 u82 82) u116 116) u118 118),Z3637⟩,⟨⟨Z698,(R Z5153 u56 56),Z698,Z698⟩,⟨(R Z1735 u38 38),(R Z7151 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2946,Z3858⟩,⟨⟨Z826,(R Z5785 u56 56),Z826,Z826⟩,⟨(R u57 Z2067 57),(R (R Z7449 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3234,Z4124⟩⟩,⟨⟨⟨Z190,Z4544,Z190,Z190⟩,⟨(R u27 Z1374 27),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2414,(R (R (R Z7843 u52 52) u116 116) u118 118),Z2414,Z2414⟩,Z3443⟩,⟨⟨(R u91 Z557 91),(R Z4767 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1545 94),(R (R (R Z6974 u70 70) u88 88) u104 104),(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u37 Z2712 37),Z3694⟩,⟨⟨Z753,Z5201,Z753,Z753⟩,⟨Z1791,(R (R Z7207 u82 82) u104 104),Z1791,Z1791⟩,(R u121 Z2978 121),Z3885⟩,⟨⟨(R u27 Z941 27),(R Z5994 u99 99),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z2159 108),(R (R (R (R Z7508 u52 52) u82 82) u88 88) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3267,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4292,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1038 u82 82) u88 88) u116 116),(R Z6202 u104 104),(R (R (R Z1038 u82 82) u88 88) u116 116),(R (R (R Z1038 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2259 108),(R (R (R (R Z7663 u52 52) u88 88) u104 104) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3302⟩,⟨⟨(R Z349 u69 69),Z4616,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u27 Z1399 27),(R (R Z6797 u82 82) u99 99),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u108 Z2467 108),Z3550⟩,⟨⟨(R u108 Z607 108),(R (R Z4898 u8 8) u56 56),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1597 91),(R (R (R Z7033 u52 52) u70 70) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2831 u56 56),Z3763⟩,⟨⟨Z784,Z5416,Z784,Z784⟩,⟨(R u101 Z1894 101),(R (R Z7303 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u108 Z3097 108),(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4424,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1194,Z6342,Z1194,Z1194⟩,⟨(R u108 Z2275 108),(R Z7747 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3327⟩,⟨⟨Z459,(R Z4680 u56 56),Z459,Z459⟩,⟨Z1446,(R (R (R Z6878 u52 52) u116 116) u118 118),Z1446,Z1446⟩,Z2551,Z3593⟩,⟨⟨(R Z670 u69 69),Z5065,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1648 94),(R Z7129 u104 104),(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R u57 Z2926 57),Z3816⟩,⟨⟨Z814,(R Z5739 u56 56),Z814,Z814⟩,⟨(R u37 Z1973 37),(R Z7376 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3158,Z4080⟩⟩,⟨⟨⟨Z161,Z4496,Z161,Z161⟩,⟨Z1322,(R (R Z6569 u99 99) u104 104),Z1322,Z1322⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R Z7795 u99 99) u118 118),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3384⟩,⟨⟨Z509,(R Z4744 u8 8),Z509,Z509⟩,⟨(R u94 Z1533 94),(R Z6922 u70 70),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R Z2616 u52 52),Z3645⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5165,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1759,(R (R Z7169 u52 52) u116 116),Z1759,Z1759⟩,(R u57 Z2950 57),Z3862⟩,⟨⟨Z830,Z5841,Z830,Z830⟩,⟨(R u121 Z2106 121),(R Z7459 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3240,Z4144⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4560,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1380 91),(R (R (R Z6690 u52 52) u116 116) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2427,(R (R Z7851 u52 52) u116 116),Z2427,Z2427⟩,Z3463⟩,⟨⟨Z567,(R Z4792 u8 8),Z567,Z567⟩,⟨(R u27 Z1558 27),(R (R Z6993 u70 70) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 Z2740 101),Z3716⟩,⟨⟨Z758,Z5342,Z758,Z758⟩,⟨Z1825,(R (R Z7253 u52 52) u116 116),Z1825,Z1825⟩,(R u121 Z2982 121),Z3930⟩,⟨⟨(R u91 Z967 91),(R (R Z6014 u52 52) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2188,(R (R (R Z7527 u52 52) u82 82) u116 116),Z2188,Z2188⟩,Z3274,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4308,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6258 u99 99),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2263 108),(R (R (R (R Z7682 u52 52) u88 88) u116 116) u118 118),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3307⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z4632,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨(R u27 Z1403 27),(R (R (R Z6825 u52 52) u88 88) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R (R Z2485 u104 104) u110 110),Z3566⟩,⟨⟨Z612,(R Z4917 u56 56),Z612,Z612⟩,⟨Z1614,(R Z7059 u99 99),Z1614,Z1614⟩,Z2853,Z3780⟩,⟨⟨Z793,(R Z5613 u56 56),Z793,Z793⟩,⟨(R u101 Z1899 101),(R (R Z7335 u88 88) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z3110 57),(R (R Z4035 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4444,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z6386 u52 52) u82 82) u116 116),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z7765 u52 52) u116 116),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3341⟩,⟨⟨Z474,(R Z4696 u56 56),Z474,Z474⟩,⟨(R Z1470 u30 30),(R (R Z6893 u70 70) u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2561,Z3614⟩,⟨⟨(R u46 Z675 46),Z5081,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z7141 u52 52) u99 99) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2933 121),Z3824⟩,⟨⟨Z818,(R Z5749 u56 56),Z818,Z818⟩,⟨(R u101 Z2000 101),(R (R Z7394 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z3180 u30 30),Z4096⟩⟩,⟨⟨⟨Z172,Z4516,Z172,Z172⟩,⟨(R u94 Z1345 94),(R (R (R Z6586 u52 52) u99 99) u116 116),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2382,(R Z7810 u104 104),Z2382,Z2382⟩,Z3415⟩,⟨⟨(R u27 Z518 27),(R Z4755 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z6929 u70 70) u118 118),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,(R Z2642 u116 116),Z3661⟩,⟨⟨Z733,Z5177,Z733,Z733⟩,⟨Z1763,(R Z7180 u104 104),Z1763,Z1763⟩,(R u57 Z2954 57),Z3868⟩,⟨⟨Z892,(R Z5858 u56 56),Z892,Z892⟩,⟨(R u46 Z2124 46),(R Z7466 u104 104),(R u46 Z2124 46),(R u46 Z2124 46)⟩,Z3247,Z4160⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z4576 u56 56),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1385 91),(R (R Z6722 u70 70) u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2432,Z3472⟩,⟨⟨(R Z588 u44 44),(R (R Z4834 u8 8) u56 56),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1566 27),(R (R (R (R Z7005 u52 52) u70 70) u99 99) u116 116),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2758,Z3724⟩,⟨⟨Z768,Z5379,Z768,Z768⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z7263 u99 99),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,(R u57 (R u27 Z3014 27) 57),(R Z3977 u8 8)⟩,⟨⟨(R u91 Z980 91),(R Z6038 u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z2197 108),(R (R Z7541 u82 82) u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3283,Z4228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23580 ok23580)
