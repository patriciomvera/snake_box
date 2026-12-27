import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s32155 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9482770506747171569856) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 810742500255236140) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681115941660810297348) (lf 8265105225299742343240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008067021611234) (lf 738668409583337486) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 663567) (lf 3522869) (lf 663567) (lf 663567)) (node (lf 15906250925) (lf 1026930679290298440) (lf 15906250925) (lf 15906250925)) (node (lf 5436448781) (lf 1112485874513608718) (lf 5436448781) (lf 5436448781)) (node (lf 1126030764565946594) (lf 738675005847797786) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 5972893717) (lf 3514795) (lf 5972893717) (lf 5972893717)) (node (lf 516153) (lf 8264852999531353325596) (lf 516153) (lf 516153)) (node (lf 53332287348761) (lf 990869989521211404) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056419) (lf 1071946878650351652) (lf 2056419) (lf 2056419))) (node (node (lf 88521357615247) (lf 1008913529116033048) (lf 88521357615247) (lf 88521357615247)) (node (lf 12148121757) (lf 9298113868637915480104) (lf 12148121757) (lf 12148121757)) (node (lf 105784551419033653416149022) (lf 1071953475719790604) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727732019293) (lf 130849266401360) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1335443) (lf 3260685) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 878300895061114926) (lf 6912598055) (lf 6912598055)) (node (lf 57729259987013) (lf 9150548947436481200212) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526599) (lf 1062927584633421838) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403094675) (lf 3506497) (lf 10403094675) (lf 10403094675)) (node (lf 1071953480082833550) (lf 1135023667417153620) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449731087) (lf 1112518861070893088) (lf 7449731087) (lf 7449731087)) (node (lf 15906676909) (lf 1153006175592775706) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738740763) (lf 3244397) (lf 50031738740763) (lf 50031738740763)) (node (lf 1368215) (lf 8264925057125391384604) (lf 1368215) (lf 1368215)) (node (lf 103972048137830297449857048) (lf 1044916484389896204) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852564533) (lf 1044931877553176624) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140627843072142) (lf 900827138327379996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 7822320301741961707564) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329693) (lf 1062958370958917644) (lf 70925010329693) (lf 70925010329693)) (node (lf 17249050861) (lf 1153052355081388112) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1105927) (lf 3195163) (lf 1105927) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 963877534721294388) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7047159881) (lf 135800021008396) (lf 7047159881) (lf 7047159881)) (node (lf 57731139051561) (lf 720657308803399700) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516339658901) (lf 3195211) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783085) (lf 1035953267949748324) (lf 106114751783085) (lf 106114751783085)) (node (lf 51133264076869) (lf 12013142084) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040911023) (lf 891800692518862880) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944730714125) (lf 3375481) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622745) (lf 8265105201110486532124) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057755) (lf 1153006175592333324) (lf 68725987057755) (lf 68725987057755)) (node (lf 974935) (lf 120952453726276) (lf 974935) (lf 974935))) (node (node (lf 106113677910173) (lf 878296495940796446) (lf 106113677910173) (lf 106113677910173)) (node (lf 70922862469153) (lf 9298167914032467279916) (lf 70922862469153) (lf 70922862469153)) (node (lf 106390194929469984315408416) (lf 999920069864292364) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (lf 9445881521099733975230))) (node (node (node (lf 3020136461) (lf 3457321) (lf 3020136461) (lf 3020136461)) (node (lf 1342130966965354530) (lf 1135014320964337722) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1679555) (lf 16576544780) (lf 1679555) (lf 1679555)) (node (lf 136904835899593) (lf 1062930883168206868) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5838675991) (lf 3490135) (lf 5838675991) (lf 5838675991)) (node (lf 1466531) (lf 7379472332187444281368) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 135805256138832) (lf 52232641470535) (lf 52232641470535)) (node (lf 140753462198504) (lf 90165322743844) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 14832345243) (lf 3359103) (lf 14832345243) (lf 14832345243)) (node (lf 12953542837) (lf 9371720695450234617886) (lf 12953542837) (lf 12953542837)) (node (lf 139103053717661) (lf 90165322481676) (lf 139103053717661) (lf 139103053717661)) (node (lf 1121531563521933496) (lf 999907975236288582) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 319523) (lf 878296496611885096) (lf 319523) (lf 319523)) (node (lf 106115288670369) (lf 9371846808334429126708) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 5903624714399380570126) (lf 1876069) (lf 1876069)) (lf 17249067261)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 900827139401121836) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687899719) (lf 9150593976835685220424) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260004) (lf 792711605111881742) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 401421) (lf 3473719) (lf 401421) (lf 401421)) (node (lf 3288719375) (lf 1135017070347386952) (lf 3288719375) (lf 3288719375)) (node (lf 7315628109) (lf 1112479277846396948) (lf 7315628109) (lf 7315628109)) (node (lf 68726792429613) (lf 792718202181648410) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 101715631349909) (lf 3457381) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 8264898035527627112476) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332287332425) (lf 1071934784021839884) (lf 53332287332425) (lf 53332287332425)) (node (lf 1859763) (lf 96762929381424) (lf 1859763) (lf 1859763))) (node (node (lf 105014166282383) (lf 1116999920173121560) (lf 105014166282383) (lf 105014166282383)) (node (lf 864793395117523100) (lf 9150620980841263448104) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 123710025162911) (lf 5906137100) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727329366109) (lf 1062970465587003472) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 106501) (lf 3211535) (lf 106501) (lf 106501)) (node (lf 15503532199) (lf 900827139535339566) (lf 15503532199) (lf 15503532199)) (node (lf 5436416071) (lf 9150593984532266614870) (lf 5436416071) (lf 5436416071)) (node (lf 9076843046387410583718) (lf 1152999578523074574) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 1026938375871692886) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 98417297195044) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590573) (lf 738678305187987488) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10404369013426501148690) (lf 3162479) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515577) (lf 9371810766343270563868) (lf 1515577) (lf 1515577)) (node (lf 6241869851) (lf 720660604922314764) (lf 6241869851) (lf 6241869851)) (node (lf 16712114389) (lf 990888681219489840) (lf 16712114389) (lf 16712114389))) (node (node (lf 2214846493) (lf 1008892087766876188) (lf 2214846493) (lf 2214846493)) (node (lf 8523341855) (lf 8486403088396713525292) (lf 8523341855) (lf 8523341855)) (node (lf 53332690018337) (lf 120952453726220) (lf 53332690018337) (lf 53332690018337)) (node (lf 16980549853) (lf 1071984262045827160) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 10134610055) (lf 3490077) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289445) (lf 1035935128759353396) (lf 128104984289445) (lf 128104984289445)) (node (lf 15570903238) (lf 135800423710732) (lf 15570903238) (lf 15570903238)) (node (lf 13282196222757367775272) (lf 738671707312914452) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 117110136316053) (lf 3342667) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460911) (lf 1135032459752079460) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726248130400632900) (lf 135804584968260) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773452463) (lf 1044923081460154400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 51129505521685) (lf 3473785) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711688377) (lf 9371954881531346681884) (lf 16711688377) (lf 16711688377)) (node (lf 68725718556701) (lf 891800691847462924) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023639) (lf 130849266335812) (lf 2023639) (lf 2023639))) (node (node (lf 123708011454623) (lf 878304192522305566) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806492703664705503264) (lf 9150620983040286703660) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 141302345474209) (lf 1153042459476590604) (lf 141302345474209) (lf 141302345474209)) (lf 70927023841401))) (node (node (node (lf 9961593105864873598982) (lf 3260715) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3288702989) (lf 963877535526600768) (lf 3288702989) (lf 3288702989)) (node (lf 1794255) (lf 135804450734092) (lf 1794255) (lf 1794255)) (node (lf 15638012073) (lf 990873288056635412) (lf 15638012073) (lf 15638012073))) (node (node (lf 10671562903) (lf 3178845) (lf 10671562903) (lf 10671562903)) (node (lf 11363446580124630417428) (lf 8265042148516679974936) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976631495) (lf 135805658841168) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753462165680) (lf 1071946878650187812) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 14832345237) (lf 125353654517827) (lf 14832345237) (lf 14832345237)) (node (lf 12550840493) (lf 9371846796239801221150) (lf 12550840493) (lf 12550840493)) (node (lf 9298167940976811344028) (lf 1044925280483049484) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389615675) (lf 1153030364848586822) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 878307491728326696) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 7822320312737077985344) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 5903651735997144842254) (lf 57731139018789) (lf 57731139018789)) (lf 17249067233)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855906) (lf 1008913530458210348) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217785703672605851654) (lf 9150611991234194735176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 1044913185855406094) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5436219405) (lf 3391803) (lf 5436219405) (lf 5436219405)) (node (lf 91277957943850287122137102) (lf 963886881576763476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436465223) (lf 98416626008090) (lf 5436465223) (lf 5436465223)) (node (lf 13429788191944845393964) (lf 1044919782925172762) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 101165338640532) (lf 3457383) (lf 101165338640532) (lf 101165338640532)) (node (lf 1515671) (lf 7379472334386467536924) (lf 1515671) (lf 1515671)) (node (lf 48933972287513) (lf 738671705165299724) (lf 48933972287513) (lf 48933972287513)) (node (lf 8389599349) (lf 1062946276330995760) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014032031887) (lf 878294296783290396) (lf 105014032031887) (lf 105014032031887)) (node (lf 1135009372759752860) (lf 8264979109117012951084) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 8265145767599913156766) (lf 129749620391948) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 14020088513050675347548) (lf 1062971565098647632) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 1026927929101942830) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 9372063005305799114848) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 693635711039127572) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801187861) (lf 3342661) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 1144031966183538774) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396644407632502292552) (lf 98418102501424) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826438324271) (lf 792721500716531744) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 8043492070650799079562) (lf 3309935) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639541) (lf 8412616103305648078876) (lf 8120639541) (lf 8120639541)) (node (lf 16846135515) (lf 891797393312530444) (lf 16846135515) (lf 16846135515)) (node (lf 16980549813) (lf 8781695110963702595632) (lf 16980549813) (lf 16980549813))) (node (node (lf 35736342732825) (lf 1026927927893983260) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 8265096202707324796972) (lf 17114341567) (lf 17114341567)) (node (lf 70925010313305) (lf 130849266335756) (lf 70925010313305) (lf 70925010313305)) (lf 70927023726687))) (node (node (node (lf 13356032135) (lf 3178789) (lf 13356032135) (lf 13356032135)) (node (lf 1044931881915957412) (lf 878307492936286266) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 876621) (lf 135801497583628) (lf 876621) (lf 876621)) (node (lf 16712016103) (lf 792714903646765076) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822122132367603810436) (lf 3260753) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460905) (lf 1117019164512288870) (lf 12953460905) (lf 12953460905)) (node (lf 134155184283858) (lf 108863664291910) (lf 134155184283858) (lf 134155184283858)) (node (lf 16040960177) (lf 999887084515426336) (lf 16040960177) (lf 16040960177))) (node (node (lf 10478164982626875818004) (lf 3219847) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 9150449853405299277976) (lf 9372062967922403770396) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105181121531399715726917660) (lf 999887084514967564) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 113643749955258445950943288) (lf 129749620555844) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 123708011454617) (lf 963877533244899358) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575585) (lf 9150422825756193669166) (lf 12953575585) (lf 12953575585)) (node (lf 140752589668512) (lf 1153043558988234764) (lf 140752589668512) (lf 140752589668512)) (lf 70927023808577))) (node (node (node (lf 927837191354310794) (lf 3457325) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7315234829) (lf 1035935129564659776) (lf 7315234829) (lf 7315234829)) (node (lf 1925315) (lf 135805256138764) (lf 1925315) (lf 1925315)) (node (lf 7449976939) (lf 1071938082557263892) (lf 7449976939) (lf 7449976939))) (node (node (lf 14429642899) (lf 3293533) (lf 14429642899) (lf 14429642899)) (node (lf 12416622757) (lf 9371846792941266337816) (lf 12416622757) (lf 12416622757)) (node (lf 1108007568553853078) (lf 693632409685573644) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 111830139851395718072385586) (lf 90165859713060) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022454287) (lf 878296495538143256) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980074669) (lf 7379562412976084877352) (lf 16980074669) (lf 16980074669)) (node (lf 1826911) (lf 96761587040268) (lf 1826911) (lf 1826911)) (node (lf 17114816747) (lf 1153030364848652358) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528357437477) (lf 1008913530189774888) (lf 55528357437477) (lf 55528357437477)) (node (lf 811075) (lf 9371846814931498893376) (lf 811075) (lf 811075)) (node (lf 107598678076773038304280612) (lf 693632413846421518) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304224751809)))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 1116987274916986924) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 9371981927318366765128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 78071231807502) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219425) (lf 3375425) (lf 5436219425) (lf 5436219425)) (node (lf 131403384938639) (lf 1026937276360065108) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375989319) (lf 1112485875721568288) (lf 6375989319) (lf 6375989319)) (node (lf 16980484331) (lf 999883785980477466) (lf 16980484331) (lf 16980484331))) (node (node (lf 32437673631771) (lf 3309929) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 9150359765465805717532) (lf 1466519) (lf 1466519)) (node (lf 66526963769369) (lf 81369229328396) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389566565) (lf 8560181059691454447664) (lf 8389566565) (lf 8389566565))) (node (node (lf 7010483411371519295630) (lf 878300893853155356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592303) (lf 7379562415175108132908) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 108857557303308) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980599021) (lf 1071984262045827152) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128485) (lf 878304193998700596) (lf 57727649128485) (lf 57727649128485)) (node (lf 5973286981) (lf 135799215603724) (lf 5973286981) (lf 5973286981)) (node (lf 66527500754985) (lf 8117261028144852451348) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 99516071190675) (lf 3260743) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703017) (lf 1117015865977405536) (lf 3288703017) (lf 3288703017)) (node (lf 14698602707) (lf 1112519961656279088) (lf 14698602707) (lf 14698602707)) (node (lf 13503516619794991923246) (lf 87966299488288) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1286173) (lf 3391859) (lf 1286173) (lf 1286173)) (node (lf 8120639529) (lf 8265096193911231774748) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 999883785980035084) (lf 14967070875) (lf 14967070875)) (node (lf 9298276040562678857908) (lf 1044943972181000260) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 4362346521) (lf 1134992877333479452) (lf 4362346521) (lf 4362346521)) (node (lf 12819226783) (lf 8265105209906579554348) (lf 12819226783) (lf 12819226783)) (node (lf 70925010280529) (lf 127550328864780) (lf 70925010280529) (lf 70925010280529)) (lf 141304358887647))) (node (node (node (lf 4899282969) (lf 3326245) (lf 4899282969) (lf 4899282969)) (node (lf 3959808045) (lf 1008913531397734458) (lf 3959808045) (lf 3959808045)) (node (lf 745539) (lf 135802974158860) (lf 745539) (lf 745539)) (node (lf 136904835915945) (lf 81369229721620) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7822230220957885309060) (lf 3539285) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417827) (lf 1144050657881211000) (lf 417827) (lf 417827)) (node (lf 1098999269653364884) (lf 120958292295760) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17248919785) (lf 792723700276658212) (lf 17248919785) (lf 17248919785))) (node (node (lf 10805813403) (lf 3441021) (lf 10805813403) (lf 10805813403)) (node (lf 11585104751532957909018) (lf 7895981169550786134046) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890928845) (lf 1153009474127265804) (lf 123709890928845) (lf 123709890928845)) (node (lf 136905641238713) (lf 1044957166320730180) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1008911880453079192) (lf 1116999920575774750) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953526433) (lf 8265096203806836424750) (lf 12953526433) (lf 12953526433)) (node (lf 15504023779) (lf 1071986461069115404) (lf 15504023779) (lf 15504023779)) (lf 70926889394241))) (node (node (node (lf 3288457229) (lf 3391797) (lf 3288457229) (lf 3288457229)) (node (lf 59926403915789) (lf 954873085252239432) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058124478226382986) (lf 135805658841100) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 15906726115) (lf 8707854076080038838292) (lf 15906726115) (lf 15906726115))) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16443154597) (lf 8265105198911463276568) (lf 16443154597) (lf 16443154597)) (node (lf 66526426882133) (lf 78069889089548) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007251) (lf 1062939679261327396) (lf 2007251) (lf 2007251))) (node (node (lf 86440483642843358226989070) (lf 878307490654584856) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16980123829) (lf 9150485872852442087464) (lf 16980123829) (lf 16980123829)) (node (lf 53332690001951) (lf 990888681219162124) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846119099) (lf 120952453791824) (lf 16846119099) (lf 16846119099))) (node (node (lf 88253503491431971867082756) (lf 1116999921246863400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55531042054213) (lf 8265096218100487585864) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497681061) (lf 720654011610693646) (lf 130307497681061) (lf 130307497681061)) (lf 17249018081))))) (node (node (node (node (node (lf 286739) (lf 3162371) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 878300894926897196) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 8486466154184659615816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041039229092) (lf 8707601871202370748430) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5436088335) (lf 3359031) (lf 5436088335) (lf 5436088335)) (node (lf 15906218149) (lf 1035937878545055816) (lf 15906218149) (lf 15906218149)) (node (lf 6241755205) (lf 98415820800014) (lf 6241755205) (lf 6241755205)) (node (lf 1941613) (lf 7305649328194964455450) (lf 1941613) (lf 1941613))) (node (node (lf 5972959257) (lf 3375461) (lf 5972959257) (lf 5972959257)) (node (lf 466983) (lf 9371657643955939688476) (lf 466983) (lf 466983)) (node (lf 66526426882121) (lf 999877188910170124) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056403) (lf 8707854084876131860516) (lf 2056403) (lf 2056403))) (node (node (lf 105014166282395) (lf 1026904287253135384) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980025517) (lf 9298167911833444024360) (lf 16980025517) (lf 16980025517)) (node (lf 105785658228184424664121374) (lf 1153018270220419084) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889558125) (lf 140746079010896) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1597587) (lf 3293453) (lf 1597587) (lf 1597587)) (node (lf 11342766243) (lf 878304193596047406) (lf 11342766243) (lf 11342766243)) (node (lf 4899528773) (lf 8412724220483030745172) (lf 4899528773) (lf 4899528773)) (node (lf 131407143526567) (lf 1071934784022380558) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161191059) (lf 3522881) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176731410574) (lf 1144030866671910996) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14966972615) (lf 1153057305031344160) (lf 14966972615) (lf 14966972615)) (node (lf 16980484301) (lf 999883785980543002) (lf 16980484301) (lf 16980484301))) (node (node (lf 10404368998033204142098) (lf 3260781) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023591) (lf 9297942725255005323292) (lf 2023591) (lf 2023591)) (node (lf 1794139) (lf 1062930883167813644) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 1062946276331094064) (lf 7852433461) (lf 7852433461))) (node (node (lf 8191210140077751713934) (lf 954848892238331932) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 7896107278036934131756) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051105) (lf 1071965570347876364) (lf 53332690051105) (lf 53332690051105)) (node (lf 17249050845) (lf 999920069864292440) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 122887) (lf 3244315) (lf 122887) (lf 122887)) (node (lf 97318121824421) (lf 1008913530995081268) (lf 97318121824421) (lf 97318121824421)) (node (lf 15570903238) (lf 87964353036300) (lf 15570903238) (lf 15570903238)) (node (lf 66527500509225) (lf 720657309608706068) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 117108525703317) (lf 3244363) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 1035953271707844708) (lf 11879702701) (lf 11879702701)) (node (lf 51133264076821) (lf 16576544836) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114718383) (lf 87966836457504) (lf 17114718383) (lf 17114718383))) (node (node (lf 51129237069845) (lf 3408249) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622837) (lf 9371909845535072895004) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057749) (lf 738678302235164684) (lf 68725987057749) (lf 68725987057749)) (node (lf 2040055) (lf 122052099571780) (lf 2040055) (lf 2040055))) (node (node (lf 123705863954589) (lf 878297595452440606) (lf 123705863954589) (lf 123705863954589)) (node (lf 11806208975238511067168) (lf 9371954890327439704108) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 141302345490653) (lf 1044956066809085964) (lf 141302345490653) (lf 141302345490653)) (lf 9445881518900173848766))) (node (node (node (lf 9887797121271134789636) (lf 3162411) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1342130966965370914) (lf 1144021520219095098) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1794253) (lf 12013207564) (lf 1794253) (lf 1794253)) (node (lf 136904835899561) (lf 891794095449096212) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5838659603) (lf 3539287) (lf 5838659603) (lf 5838659603)) (node (lf 1466515) (lf 9150359763266782461976) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 129754385449040) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153052362330144944) (lf 90165859614756) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 10805813397) (lf 3383707) (lf 10805813397) (lf 10805813397)) (node (lf 12953542829) (lf 7822320294045380313118) (lf 12953542829) (lf 12953542829)) (node (lf 139103053652125) (lf 90165859352588) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153058410315186360) (lf 1044943972181082182) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 811043) (lf 878297596123529256) (lf 811043) (lf 811043)) (node (lf 141300197695649) (lf 9150593965840568942644) (lf 141300197695649) (lf 141300197695649)) (node (lf 59930162520101) (lf 666610814739972110) (lf 59930162520101) (lf 59930162520101)) (lf 141304359002337)))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 954857688331354156) (lf 125906229502117) (lf 125906229502117)) (node (lf 56629748359175) (lf 9298167929425630068808) (lf 56629748359175) (lf 56629748359175)) (node (lf 1099008067021611172) (lf 891790796243107854) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 663565) (lf 3506487) (lf 663565) (lf 663565)) (node (lf 7449485359) (lf 1144024265844047944) (lf 7449485359) (lf 7449485359)) (node (lf 6241755149) (lf 1112485874916261908) (lf 6241755149) (lf 6241755149)) (node (lf 13429788191944845590604) (lf 8781442897289941483546) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 828750302635278484) (lf 3539301) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515699) (lf 8412471988117571960860) (lf 1515699) (lf 1515699)) (node (lf 66526963769429) (lf 1152999578522468364) (lf 66526963769429) (lf 66526963769429)) (node (lf 1728691) (lf 990888681219326000) (lf 1728691) (lf 1728691))) (node (node (lf 122606352326799) (lf 1135014318682636312) (lf 122606352326799) (lf 122606352326799)) (node (lf 1135012671697354924) (lf 7379481350381815316524) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 140202833862815) (lf 120952453627916) (lf 140202833862815) (lf 140202833862815)) (node (lf 14020102025499227619436) (lf 1071977664975962192) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 11745419427) (lf 954870335063883822) (lf 11745419427) (lf 11745419427)) (node (lf 57730333745223) (lf 9150621006130030886998) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 9445723835731228196878) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004497941) (lf 3227973) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941189365801) (lf 1035945575126450262) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972559) (lf 98418102403120) (lf 14966972559) (lf 14966972559)) (node (lf 9298226494919463764140) (lf 8117306070738196004896) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87421711769747) (lf 3211631) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543157) (lf 7822320292945868685340) (lf 4362543157) (lf 4362543157)) (node (lf 6376087579) (lf 738675003700232204) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 1062946276331159600) (lf 16712114357) (lf 16712114357))) (node (node (lf 35736342749213) (lf 1008892084880957468) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575611) (lf 9150485875051465343020) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329681) (lf 122052099571724) (lf 70925010329681) (lf 70925010329681)) (node (lf 16980484317) (lf 9445732885811436437596) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160357) (lf 1116999922052169780) (lf 128105521160357) (lf 128105521160357)) (node (lf 1900745) (lf 98417296834572) (lf 1900745) (lf 1900745)) (node (lf 13282196222757233557544) (lf 738671708118220820) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 117110136348821) (lf 3178833) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766697) (lf 1135032463510175844) (lf 106114751766697) (lf 106114751766697)) (node (lf 102762974726248130400632852) (lf 127555362160708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372022478413690945710) (lf 1062937480238071840) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129505521677) (lf 3506553) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416524441) (lf 9150611967044938924060) (lf 12416524441) (lf 12416524441)) (node (lf 105181121531399715726983244) (lf 87966299193356) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2039929) (lf 140746078945348) (lf 2039929) (lf 2039929))) (node (node (lf 106113677893785) (lf 878307491057238046) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268019740704) (lf 9298276000423524368428) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 140752589668572) (lf 1044957166320730124) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841377))) (node (node (node (lf 783713206178758790) (lf 3309867) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7315267629) (lf 1008913531800387648) (lf 7315267629) (lf 7315267629)) (node (lf 1925327) (lf 122057803939852) (lf 1925327) (lf 1925327)) (node (lf 136904835670185) (lf 999880487445594132) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10268893319) (lf 3195229) (lf 10268893319) (lf 10268893319)) (node (lf 11363716797751741530148) (lf 8412616101106624823320) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108007568553951430) (lf 140749501890640) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753327947952) (lf 891802891542118436) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 990879889489084564) (lf 878287699444989976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12550840477) (lf 7379472340983537303592) (lf 12550840477) (lf 12550840477)) (node (lf 9298167940976811278492) (lf 1062939679260966924) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523833403) (lf 990900775847395398) (lf 8523833403) (lf 8523833403))) (node (node (lf 29139809902627) (lf 900827139132686376) (lf 29139809902627) (lf 29139809902627)) (node (lf 565315) (lf 8265042170506912530496) (lf 565315) (lf 565315)) (node (lf 64328745918533) (lf 6493947546356924235790) (lf 64328745918533) (lf 64328745918533)) (lf 17249067201)))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 1026915282369413164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 9371972920119112007752) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 1071934784022282254) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 401441) (lf 3440955) (lf 401441) (lf 401441)) (node (lf 97318524477583) (lf 1008922874092453972) (lf 97318524477583) (lf 97318524477583)) (node (lf 6376005711) (lf 135800021352474) (lf 6376005711) (lf 6376005711)) (node (lf 110016824868412175078228012) (lf 891797393983979546) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101165808427158) (lf 3539303) (lf 101165808427158) (lf 101165808427158)) (node (lf 2023609) (lf 7822194192156302082076) (lf 2023609) (lf 2023609)) (node (lf 66526426865689) (lf 792714901499052044) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131109) (lf 1071953475719954480) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076303) (lf 774704907143184412) (lf 122606218076303) (lf 122606218076303)) (node (lf 1135012671294636188) (lf 8412553061706957799468) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 9371954918371161194654) (lf 130849266237452) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14020102025498824900700) (lf 1071978764487606352) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 1116999921649516590) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874309) (lf 9372081019704308629600) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 7305604288900155785236) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83417800140907063963435012) (lf 3162439) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719401) (lf 1026943869671735392) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 135801497845808) (lf 5839167571) (lf 5839167571)) (node (lf 69826438291503) (lf 792721501253402656) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043618172539944263818) (lf 3342703) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543145) (lf 9150485866255372320796) (lf 4362543145) (lf 4362543145)) (node (lf 14832853147) (lf 84667764260876) (lf 14832853147) (lf 14832853147)) (node (lf 16443547861) (lf 108857020432452) (lf 16443547861) (lf 16443547861))) (node (node (lf 4362346525) (lf 1035935127148740636) (lf 4362346525) (lf 4362346525)) (node (lf 12819325103) (lf 8412670155297269645356) (lf 12819325103) (lf 12819325103)) (node (lf 53332555800609) (lf 140746078945292) (lf 53332555800609) (lf 53332555800609)) (lf 115457138711704186634747966))) (node (node (node (lf 335897) (lf 3195173) (lf 335897) (lf 335897)) (node (lf 1044936279962468516) (lf 900827140340645946) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 647235) (lf 12013043724) (lf 647235) (lf 647235)) (node (lf 15638257865) (lf 792714904183635988) (lf 15638257865) (lf 15638257865))) (node (node (lf 7822230220957885309074) (lf 3293521) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864788446912544936) (lf 1135033563021803622) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 120960574963860) (lf 135802974240838) (lf 120960574963860) (lf 120960574963860)) (node (lf 17248936169) (lf 8781641058972081029152) (lf 17248936169) (lf 17248936169))) (node (node (lf 10478164982626875817996) (lf 3375485) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 105181121517887267174711324) (lf 1044923081459761164) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 113643749955258445950812216) (lf 140746079010884) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 864779649745649816) (lf 1008913529518686238) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691323553) (lf 7822320302841473335342) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589652128) (lf 1062977062656868364) (lf 140752589652128) (lf 140752589652128)) (lf 70927023611969))) (node (node (node (lf 7600842271574514024582) (lf 3440943) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941055082509) (lf 1116999922857476160) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925339) (lf 129754385448972) (lf 1925339) (lf 1925339)) (node (lf 893035) (lf 1153002877057892372) (lf 893035) (lf 893035))) (node (node (lf 10671546503) (lf 3342685) (lf 10671546503) (lf 10671546503)) (node (lf 12416622741) (lf 7896161310237346398232) (lf 12416622741) (lf 12416622741)) (node (lf 9076798001593970114710) (lf 720654007852449804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 990882084149657636) (lf 2023669) (lf 2023669))) (node (node (lf 52229017165851) (lf 878297595049787416) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980074653) (lf 7822320299542938452008) (lf 16980074653) (lf 16980074653)) (node (lf 69825498701915) (lf 891809487940616204) (lf 69825498701915) (lf 69825498701915)) (node (lf 17114816731) (lf 8781650087062056714310) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528894308389) (lf 1026913083346157608) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 9150593972437638709312) (lf 1630403) (lf 1630403)) (node (lf 107598678058756990325784612) (lf 8781343811501069385742) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 17249050849)))) (node (node (node (node (lf 1204363) (lf 3326217) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1116999921515298860) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 9372062992111659581512) (lf 1646665) (lf 1646665)) (node (lf 108203214755541699262988326) (lf 990869989521752078) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1204243) (lf 3408193) (lf 1204243) (lf 1204243)) (node (lf 131404458745999) (lf 1035944475614822484) (lf 131404458745999) (lf 131404458745999)) (node (lf 7449731143) (lf 135800424005664) (lf 7449731143) (lf 7449731143)) (node (lf 15906726061) (lf 1044919782925271066) (lf 15906726061) (lf 15906726061))) (node (node (lf 50029859676187) (lf 3342697) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564839) (lf 9297933718055750565916) (lf 1564839) (lf 1564839)) (node (lf 66526426767385) (lf 81369766199308) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389566549) (lf 96762929479728) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191075032088930599054) (lf 878304192388087836) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592287) (lf 9150449846254446313516) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 990900775847247884) (lf 1843297) (lf 1843297)) (node (lf 16980599005) (lf 1153049056546455632) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 4630814725) (lf 4630814725)) (node (lf 3825541157) (lf 878307492533633076) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 98416222961676) (lf 7047028805) (lf 7047028805)) (node (lf 57731273269289) (lf 8559982885914686996500) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 117108257235091) (lf 3293511) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362477613) (lf 1135030260728823904) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 108863664209988) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538449985582) (lf 990879885126303776) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 18143888236565) (lf 3424627) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639513) (lf 8412670146501176623132) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 1044919782924828684) (lf 14698569883) (lf 14698569883)) (node (lf 991351) (lf 1062958370958917700) (lf 991351) (lf 991351))) (node (node (lf 6509830169) (lf 1135014318951071772) (lf 6509830169) (lf 6509830169)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 70925010280481) (lf 129749620555788) (lf 70925010280481) (lf 70925010280481)) (lf 141304358756543))) (node (node (node (lf 9740205152083657146372) (lf 3375401) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 7181033517) (lf 1026922978950807610) (lf 7181033517) (lf 7181033517)) (node (lf 876635) (lf 5369126924) (lf 876635) (lf 876635)) (node (lf 16712016101) (lf 81369766592532) (lf 16712016101) (lf 16712016101))) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 417811) (lf 1144052856904466556) (lf 417811) (lf 417811)) (node (lf 134155184283796) (lf 135804450734160) (lf 134155184283796) (lf 134155184283796)) (node (lf 15906709681) (lf 8117360116132747804708) (lf 15906709681) (lf 15906709681))) (node (node (lf 121506840682651) (lf 3473789) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325083) (lf 8264916051025648255006) (lf 12819325083) (lf 12819325083)) (node (lf 139103322218709) (lf 792723697592205324) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284712) (lf 1062977062656868420) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1008911880453062808) (lf 1135014319085289502) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953460897) (lf 9298113871936450363438) (lf 12953460897) (lf 12953460897)) (node (lf 15772475619) (lf 1153051255569743884) (lf 15772475619) (lf 15772475619)) (lf 70926620958785))) (node (node (node (lf 5435940877) (lf 3424565) (lf 5435940877) (lf 5435940877)) (node (lf 11068532859376786243596) (lf 963880284506996808) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436448837) (lf 140749501890572) (lf 5436448837) (lf 5436448837)) (node (lf 16846266603) (lf 720660608143589402) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3293535) (lf 1253401) (lf 1253401)) (node (lf 16443154581) (lf 9150548914451132366872) (lf 16443154581) (lf 16443154581)) (node (lf 48934106603545) (lf 891790796242665484) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007219) (lf 1071946878650286116) (lf 2007219) (lf 2007219))) (node (node (lf 86441664369572614550798358) (lf 900827138058944536) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953428125) (lf 9298059825442386935848) (lf 12953428125) (lf 12953428125)) (node (lf 69825498701855) (lf 999895880608120844) (lf 69825498701855) (lf 69825498701855)) (node (lf 9372081034554964132026) (lf 122052099637328) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88255274378863047984037892) (lf 1135014319756378152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904130) (lf 9150539933640156676168) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 130307766132901) (lf 8117288046444081840142) (lf 130307766132901) (lf 130307766132901)) (lf 17249018049))))) (node (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 878304193461829676) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (node (lf 1062977070778040484) (lf 792711604306575374) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5436219407) (lf 3408183) (lf 5436219407) (lf 5436219407)) (node (lf 129754184655012) (lf 1117002668079775816) (lf 129754184655012) (lf 129754184655012)) (node (lf 7315497029) (lf 135799216144398) (lf 7315497029) (lf 7315497029)) (node (lf 68726792478821) (lf 738675006653104154) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 84628054252200188107210772) (lf 3391845) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516135) (lf 7379454319987958022172) (lf 516135) (lf 516135)) (node (lf 48934106505241) (lf 1044913185854963724) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056371) (lf 891809487940780080) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326811) (lf 1026927927625547800) (lf 122606352326811) (lf 122606352326811)) (node (lf 16980025501) (lf 8486529186987256873000) (lf 16980025501) (lf 16980025501)) (node (lf 105785658228184424395685918) (lf 108856349327372) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889558109) (lf 999920069864292432) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1597603) (lf 3326221) (lf 1597603) (lf 1597603)) (node (lf 11745435815) (lf 864786790463569966) (lf 11745435815) (lf 11745435815)) (node (lf 48933703852103) (lf 9150593983432754987092) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266394310) (lf 1152999578523009038) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 1008923977362178134) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714439) (lf 135800692441124) (lf 16040714439) (lf 16040714439)) (node (lf 16980484269) (lf 6493992592248802672672) (lf 16980484269) (lf 16980484269))) (node (node (lf 10404369013426501156891) (lf 3309933) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 2023575) (lf 7822257242551085383708) (lf 2023575) (lf 2023575)) (node (lf 6376104027) (lf 1071938082556772364) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 1071953475720052784) (lf 16980582645) (lf 16980582645))) (node (node (lf 1318945) (lf 954870333855924252) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 8265042159511796252716) (lf 4228243487) (lf 4228243487)) (node (lf 53332690018385) (lf 1153030364848504844) (lf 53332690018385) (lf 53332690018385)) (node (lf 139104664527069) (lf 1153042459476590680) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 581639) (lf 3326235) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 1026919680415924276) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646790) (lf 98417028366348) (lf 1646790) (lf 1646790)) (node (lf 13282196222757368004680) (lf 8117288049742616723476) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516071190661) (lf 3260747) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751783081) (lf 1117018061242564708) (lf 106114751783081) (lf 106114751783081)) (node (lf 48933972254741) (lf 12013207620) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040714415) (lf 990879885126402080) (lf 16040714415) (lf 16040714415))) (node (node (lf 51129237069837) (lf 3424633) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526441) (lf 8412724189696705167388) (lf 12953526441) (lf 12953526441)) (node (lf 53332555767837) (lf 792721498568917004) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089207) (lf 127550328799300) (lf 2089207) (lf 2089207))) (node (node (lf 106113677910169) (lf 878300893987373086) (lf 106113677910169) (lf 106113677910169)) (node (lf 11806492703664705568816) (lf 9150611975841031946284) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 123710025212065) (lf 1062970465587003404) (lf 123710025212065) (lf 123710025212065)) (lf 9408965512754617893054))) (node (node (node (lf 1171471) (lf 3195179) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 900827140743299136) (lf 1417261) (lf 1417261)) (node (lf 1679499) (lf 16576610316) (lf 1679499) (lf 1679499)) (node (lf 16712016073) (lf 8117459186528457113620) (lf 16712016073) (lf 16712016073))) (node (node (lf 5838725143) (lf 3211609) (lf 5838725143) (lf 5838725143)) (node (lf 1482805) (lf 7822320290746845429784) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 135805524607056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 130857723297968) (lf 990882084149559332) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 121506840682645) (lf 3408255) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953542813) (lf 8486403080700132130846) (lf 12953542813) (lf 12953542813)) (node (lf 9298167940976811344076) (lf 990882084149297164) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2056315) (lf 1062958370958999622) (lf 2056315) (lf 2056315))) (node (node (lf 11208532131) (lf 878300894658461736) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 8486403096093294919738) (lf 141300197630113) (lf 141300197630113)) (node (lf 59930430971973) (lf 666610815545278478) (lf 59930430971973) (lf 59930430971973)) (lf 141304359002305)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 954870334929666092) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848834) (lf 9371954905720602493000) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 78070694838286) (lf 1892455) (lf 1892455))) (node (node (lf 3288604685) (lf 3522871) (lf 3288604685) (lf 3288604685)) (node (lf 26941189316623) (lf 1144024264971190339) (lf 26941189316623) (lf 26941189316623)) (node (lf 7315496973) (lf 98416223354900) (lf 7315496973) (lf 7315496973)) (node (lf 13429788191944845590572) (lf 84667764604954) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 87971199107220) (lf 3359079) (lf 87971199107220) (lf 87971199107220)) (node (lf 1564857) (lf 9150341751067296202780) (lf 1564857) (lf 1564857)) (node (lf 53332287332377) (lf 693635708220506124) (lf 53332287332377) (lf 53332287332377)) (node (lf 9224480056518695862450) (lf 999895880608284720) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122608365609119) (lf 1144021517937393688) (lf 122608365609119) (lf 122608365609119)) (node (lf 1135012671697354908) (lf 7379535393577343860780) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 122610245099679) (lf 122052099473420) (lf 122610245099679) (lf 122610245099679)) (node (lf 14020102025499227619420) (lf 1153042459476590672) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 303109) (lf 3293455) (lf 303109) (lf 303109)) (node (lf 15503515811) (lf 1008913530592428078) (lf 15503515811) (lf 15503515811)) (node (lf 5973286983) (lf 9298185957018279116896) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 5903651739295679725588) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46731190542357) (lf 3260741) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416622125) (lf 1117010368419266646) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714383) (lf 135801497747504) (lf 16040714383) (lf 16040714383)) (node (lf 1957999) (lf 8707601881097975398432) (lf 1957999) (lf 1957999))) (node (node (lf 102814874558611) (lf 3260783) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825639465) (lf 7896107269240841109532) (lf 3825639465) (lf 3825639465)) (node (lf 14967087323) (lf 792718200033984524) (lf 14967087323) (lf 14967087323)) (node (lf 16980549861) (lf 8191345257408394657840) (lf 16980549861) (lf 16980549861))) (node (node (lf 35736342749209) (lf 1008913529384468508) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 9298059827641410191404) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329633) (lf 127550328799244) (lf 70925010329633) (lf 70925010329633)) (lf 9445872513900345131228))) (node (node (node (lf 13355835527) (lf 3440927) (lf 13355835527) (lf 13355835527)) (node (lf 828759099802173604) (lf 1135014320561684532) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 647245) (lf 135800692178956) (lf 647245) (lf 647245)) (node (lf 15638257893) (lf 8117306064141126238228) (lf 15638257893) (lf 15638257893))) (node (node (lf 117110136283269) (lf 3211601) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879686313) (lf 1144039659006836836) (lf 11879686313) (lf 11879686313)) (node (lf 121510330785941) (lf 135805256138820) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040960233) (lf 1071944679627030560) (lf 16040960233) (lf 16040960233))) (node (node (lf 51129237020685) (lf 3539321) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622825) (lf 9298185919634883772444) (lf 16711622825) (lf 16711622825)) (node (lf 105180088500219139439820828) (lf 87966836064268) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70926621024345) (lf 120952453791812) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 123705863938201) (lf 900827138461597726) (lf 123705863938201) (lf 123705863938201)) (node (lf 11806492703664302850080) (lf 9372062976718496792620) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 123709958095008) (lf 1062971565098647564) (lf 123709958095008) (lf 123709958095008)) (lf 70927023841345))) (node (node (node (lf 927828394254614662) (lf 3326251) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3020201997) (lf 1026926277485690944) (lf 3020201997) (lf 3020201997)) (node (lf 1695883) (lf 135804584968204) (lf 1695883) (lf 1695883)) (node (lf 9150634525732254580904) (lf 1044916484390387732) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14429659287) (lf 3244381) (lf 14429659287) (lf 14429659287)) (node (lf 11363716797751741530132) (lf 8486403077401597247512) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1108007568553951382) (lf 1153057310131617900) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1007733) (lf 8707755005684329529380) (lf 1007733) (lf 1007733))) (node (node (lf 1302559) (lf 878288798956634136) (lf 1302559) (lf 1302559)) (node (lf 16980074677) (lf 9150359772062875484200) (lf 16980074677) (lf 16980074677)) (node (lf 9298154428528259072156) (lf 1071946878649925644) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114833147) (lf 1044943972181147718) (lf 17114833147) (lf 17114833147))) (node (node (lf 55528894275619) (lf 954870334661230632) (lf 55528894275619) (lf 55528894275619)) (node (lf 581699) (lf 8486403099391829803072) (lf 581699) (lf 581699)) (node (lf 59930162274341) (lf 693632412504244238) (lf 59930162274341) (lf 59930162274341)) (lf 17249050873)))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1026927928967725100) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 9150620998433449492552) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029808365639) (lf 891790796914212878) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 663585) (lf 3506491) (lf 663585) (lf 663585)) (node (lf 105015240155279) (lf 1008922877850550356) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449747535) (lf 98416626106394) (lf 7449747535) (lf 7449747535)) (node (lf 13429788191944442740780) (lf 84668301574170) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 101165808427156) (lf 3178857) (lf 101165808427156) (lf 101165808427156)) (node (lf 1564851) (lf 8264916049926136627228) (lf 1564851) (lf 1564851)) (node (lf 66526963769417) (lf 81368424022028) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131093) (lf 891809488611885104) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218043535) (lf 878296495806578716) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 9150422824656682041388) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 140746078846988) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17249050875) (lf 1153043558988234832) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 4630618117) (lf 3326229) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 1135014320159031342) (lf 1384489) (lf 1384489)) (node (lf 5436416069) (lf 9150621013826612281444) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498665) (lf 693635711844433940) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980732527781374738436) (lf 3211591) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362477615) (lf 1026943873429831776) (lf 4362477615) (lf 4362477615)) (node (lf 14430150867) (lf 1112510066051481648) (lf 14430150867) (lf 14430150867)) (node (lf 69826438094895) (lf 8117360113933724549152) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 8043618171440365453450) (lf 3482023) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362543129) (lf 9298059818845317169180) (lf 4362543129) (lf 4362543129)) (node (lf 14967070931) (lf 84668301131788) (lf 14967070931) (lf 14967070931)) (node (lf 16443547829) (lf 108857557303364) (lf 16443547829) (lf 16443547829))) (node (node (lf 6509830173) (lf 1116978478823964700) (lf 6509830173) (lf 6509830173)) (node (lf 12819325087) (lf 9150539918246993887276) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313297) (lf 120952453791756) (lf 70925010313297) (lf 70925010313297)) (lf 115457138711704186634616894))) (node (node (node (lf 598041) (lf 3227941) (lf 598041) (lf 598041)) (node (lf 1044936280432255142) (lf 954870335869190202) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 745551) (lf 16576446476) (lf 745551) (lf 745551)) (node (lf 15638257833) (lf 8117360107336654782484) (lf 15638257833) (lf 15638257833))) (node (node (lf 7822230218758660702340) (lf 3375445) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434227) (lf 1144040762276560998) (lf 434227) (lf 434227)) (node (lf 1098999269653364884) (lf 1112516664597741638) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16040927409) (lf 792723698934480932) (lf 16040927409) (lf 16040927409))) (node (node (lf 10478164982626875768844) (lf 3391869) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 4228341787) (lf 7379472335485979164702) (lf 4228341787) (lf 4228341787)) (node (lf 105181121531399715324264476) (lf 1062937480237678604) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 113643491687329514818043960) (lf 1044956066809086020) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1008894837821505688) (lf 1026907585788018718) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744801) (lf 9150485876150976970798) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 1071984262045827084) (lf 6913040483) (lf 6913040483)) (lf 70926889590881))) (node (node (node (lf 122893) (lf 3178801) (lf 122893) (lf 122893)) (node (lf 59926672416805) (lf 1135014321366990912) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794187) (lf 135805524606988) (lf 1794187) (lf 1794187)) (node (lf 909419) (lf 990873288056700948) (lf 909419) (lf 909419))) (node (node (lf 14429708439) (lf 3162463) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 8265096191712208519192) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 738668406630367244) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056437) (lf 999889283538616356) (lf 2056437) (lf 2056437))) (node (node (lf 52229017165839) (lf 878300893584719896) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953493677) (lf 8412616109902717845544) (lf 12953493677) (lf 12953493677)) (node (lf 53332690034719) (lf 96762392346636) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114816699) (lf 8707908146763358076998) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528894341157) (lf 1026927928699289640) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 9298167925027583557696) (lf 1728707) (lf 1728707)) (node (lf 107598678076771388835266596) (lf 6493974567954688507918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 17249050817)))) (node (node (node (node (lf 1335435) (lf 3178765) (lf 1335435) (lf 1335435)) (node (lf 3154452519) (lf 1135014320024813612) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453701) (lf 9372081006510169096264) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 999877188910710798) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812111379) (lf 3440961) (lf 1812111379) (lf 1812111379)) (node (lf 855780697969049742) (lf 1117009268907638868) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302181903) (lf 98417028759584) (lf 5302181903) (lf 5302181903)) (node (lf 16980484325) (lf 1062934181703188506) (lf 16980484325) (lf 16980484325))) (node (node (lf 50031738724379) (lf 3178861) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564823) (lf 9371720694350722990108) (lf 1564823) (lf 1564823)) (node (lf 103971162662587912732344344) (lf 990873288056143884) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566517) (lf 990888681219424304) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104918) (lf 878307490923020316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523358271) (lf 9298023798844391161900) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051161) (lf 999907975236206604) (lf 53332690051161) (lf 53332690051161)) (node (lf 17249050869) (lf 1071986461069115472) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 11074183301) (lf 3490073) (lf 11074183301) (lf 11074183301)) (node (lf 7046766629) (lf 900827139937992756) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 135799618306060) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 6051252713483388846100) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117108525670547) (lf 3342663) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477609) (lf 1135030264486920288) (lf 4362477609) (lf 4362477609)) (node (lf 8043744303020015894674) (lf 135802974158916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584176538181550126) (lf 1044923081460056096) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 18143888236557) (lf 3539315) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 9150539909450900865052) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 1062934181702746124) (lf 16846119067) (lf 16846119067)) (node (lf 1040503) (lf 1153030364848504900) (lf 1040503) (lf 1040503))) (node (node (lf 53330676293657) (lf 1144021518205829148) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325151) (lf 8412724198492798189612) (lf 17114325151) (lf 17114325151)) (node (lf 70925010214945) (lf 130849266401292) (lf 70925010214945) (lf 70925010214945)) (lf 9445881521099734106334))) (node (node (node (lf 1171595) (lf 3408169) (lf 1171595) (lf 1171595)) (node (lf 1342130966160048162) (lf 1026927929907249210) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12175328519692063703106) (lf 12013142028) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 15638241481) (lf 990873288056537108) (lf 15638241481) (lf 15638241481))) (node (node (lf 1677910035) (lf 3408215) (lf 1677910035) (lf 1677910035)) (node (lf 1482931) (lf 7822122132363240767512) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 122057803939920) (lf 1761367) (lf 1761367)) (node (lf 17248919729) (lf 8707655926492527198244) (lf 17248919729) (lf 17248919729))) (node (node (lf 10537361557) (lf 3506557) (lf 10537361557) (lf 10537361557)) (node (lf 16845856923) (lf 9150359766565317345310) (lf 16845856923) (lf 16845856923)) (node (lf 123709890928797) (lf 90164517175308) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445854497302812360888) (lf 108857557385286) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1335331) (lf 1144001176099864606) (lf 1335331) (lf 1335331)) (node (lf 17248559281) (lf 9298167915131978907694) (lf 17248559281) (lf 17248559281)) (node (lf 15504007331) (lf 1153052355081388044) (lf 15504007331) (lf 15504007331)) (lf 14167680482238421467232))) (node (node (node (lf 270351) (lf 3473717) (lf 270351) (lf 270351)) (node (lf 11879686309) (lf 1008916280780783688) (lf 11879686309) (lf 11879686309)) (node (lf 6241787981) (lf 140754065293324) (lf 6241787981) (lf 6241787981)) (node (lf 16040943843) (lf 720660608680460314) (lf 16040943843) (lf 16040943843))) (node (node (lf 2214797333) (lf 3318163) (lf 2214797333) (lf 2214797333)) (node (lf 134702322458773) (lf 9150593950447406153752) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348809) (lf 78070694395916) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056439) (lf 1153011673150914596) (lf 2056439) (lf 2056439))) (node (node (lf 86441664369572614550765582) (lf 954870333587488792) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980123821) (lf 9371846801737359360040) (lf 16980123821) (lf 16980123821)) (node (lf 69825364418591) (lf 1044931877552914444) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072701) (lf 127550328864848) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044026257412) (lf 1144021519011135528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 9298113886230101524552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134705812644005) (lf 8560009904213916385294) (lf 134705812644005) (lf 134705812644005)) (lf 141303956119745))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063557) (lf 878307491996762156) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630151028807) (lf 9371909869724328706120) (lf 56630151028807) (lf 56630151028807)) (node (lf 1099005867797004452) (lf 7305703364793423233038) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 270349) (lf 3424567) (lf 270349) (lf 270349)) (node (lf 1433647) (lf 1117002671837872200) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 806234503185203220) (lf 5167947789) (lf 5167947789)) (node (lf 68726792429645) (lf 792718201376342042) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 88520954929301) (lf 3424613) (lf 88520954929301) (lf 88520954929301)) (node (lf 516119) (lf 7822176177757792567324) (lf 516119) (lf 516119)) (node (lf 66526426882073) (lf 1062927584632881164) (lf 66526426882073) (lf 66526426882073)) (node (lf 1859795) (lf 96762392510512) (lf 1859795) (lf 1859795))) (node (node (lf 88521357582479) (lf 1035935126880305176) (lf 88521357582479) (lf 88521357582479)) (node (lf 16979959965) (lf 9150611973642008690728) (lf 16979959965) (lf 16979959965)) (node (lf 140202833862871) (lf 5369266188) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492573) (lf 1044956066809086032) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 878307492130979886) (lf 11342766215) (lf 11342766215)) (node (lf 57729796874311) (lf 9298185950421209350228) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 999877188910776334) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7748434236364146507923) (lf 3178821) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176664227982) (lf 1026938372113596502) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13893165199) (lf 891811143516471332) (lf 13893165199) (lf 13893165199)) (node (lf 15906480301) (lf 738678304382681120) (lf 15906480301) (lf 15906480301))) (node (node (lf 10404369013426366930962) (lf 3342701) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9076653869361316282518) (lf 8264979100320919928860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255152219) (lf 1153002877057400844) (lf 8255152219) (lf 8255152219)) (node (lf 16712114405) (lf 1153018270220681264) (lf 16712114405) (lf 16712114405))) (node (node (lf 18144022470681) (lf 963877533110681628) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341871) (lf 8412616112101741101100) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329689) (lf 5906235404) (lf 70925010329689) (lf 70925010329689)) (node (lf 16980549869) (lf 1153043558988234840) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 4764852231) (lf 4764852231)) (node (lf 101716705222821) (lf 1026927929504596020) (lf 101716705222821) (lf 101716705222821)) (node (lf 15570903238) (lf 87968916439052) (lf 15570903238) (lf 15570903238)) (node (lf 13282128667113555558440) (lf 6493992585651732906004) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108257235077) (lf 3293515) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702697) (lf 1117018065000661092) (lf 11879702697) (lf 11879702697)) (node (lf 51132995510293) (lf 16576610372) (lf 51132995510293) (lf 51132995510293)) (node (lf 131407411994799) (lf 999887084515360800) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143888187405) (lf 3449251) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 9298167905236374257692) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057693) (lf 87965493886988) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023655) (lf 129749620490308) (lf 2023655) (lf 2023655))) (node (node (lf 123705863954585) (lf 837756401438113822) (lf 123705863954585) (lf 123705863954585)) (node (lf 11806492703664705568800) (lf 9298185928430976794668) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 141302345490593) (lf 1071977664975962124) (lf 141302345490593) (lf 141302345490593)) (lf 2105473))) (node (node (node (lf 3154370575) (lf 3244331) (lf 3154370575) (lf 3154370575)) (node (lf 3288703013) (lf 954870336271843392) (lf 3288703013) (lf 3288703013)) (node (lf 1695939) (lf 120958292295692) (lf 1695939) (lf 1695939)) (node (lf 16712016041) (lf 81369766690836) (lf 16712016041) (lf 16712016041))) (node (node (lf 10268893331) (lf 3227993) (lf 10268893331) (lf 10268893331)) (node (lf 31339638464533) (lf 7896107267041817853976) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215052822) (lf 130853897093200) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140753462198448) (lf 1062939679261229092) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 14832378013) (lf 3309953) (lf 14832378013) (lf 14832378013)) (node (lf 16980123835) (lf 9150485867354883948574) (lf 16980123835) (lf 16980123835)) (node (lf 8265136760400524181660) (lf 999889283538255884) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8523849851) (lf 1071965570347958342) (lf 8523849851) (lf 8523849851))) (node (node (lf 15235063971) (lf 878304193193394216) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 9371846811632964010042) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930430971941) (lf 8117234003248553295886) (lf 59930430971941) (lf 59930430971941)) (lf 17249067257)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 1008900883859898412) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 8486529204579442917448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273482279) (lf 990869989521653774) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 5436088333) (lf 3359035) (lf 5436088333) (lf 5436088333)) (node (lf 7449468943) (lf 1144024269602144328) (lf 7449468943) (lf 7449468943)) (node (lf 15906611405) (lf 135799618699284) (lf 15906611405) (lf 15906611405)) (node (lf 13429720636300764741676) (lf 990876586591420442) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 828750302635278484) (lf 3408231) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515687) (lf 9297915703657241051164) (lf 1515687) (lf 1515687)) (node (lf 66526426865737) (lf 720657306387382284) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007157) (lf 1044931877553078320) (lf 2007157) (lf 2007157))) (node (node (lf 87421577519247) (lf 878288799225069596) (lf 87421577519247) (lf 87421577519247)) (node (lf 1135012671697289372) (lf 7822257251347178405932) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 140202699579551) (lf 127550328700940) (lf 140202699579551) (lf 140202699579551)) (node (lf 14020102025499227553884) (lf 1044957166320730192) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 565253) (lf 3178773) (lf 565253) (lf 565253)) (node (lf 11745419399) (lf 1026916381881040942) (lf 11745419399) (lf 11745419399)) (node (lf 7047028807) (lf 9298276029010826690656) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 6493947549655459119124) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 3293509) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719405) (lf 1135024766928781398) (lf 3288719405) (lf 3288719405)) (node (lf 6510223433) (lf 1112497971423395888) (lf 6510223433) (lf 6510223433)) (node (lf 69826438324327) (lf 792721499911225376) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6862900449933387776138) (lf 3285391) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825639449) (lf 8265042150715703230492) (lf 3825639449) (lf 3825639449)) (node (lf 14832853203) (lf 84666958954508) (lf 14832853203) (lf 14832853203)) (node (lf 16980549845) (lf 8707854091473201627184) (lf 16980549845) (lf 16980549845))) (node (node (lf 4362346527) (lf 1026906486276390940) (lf 4362346527) (lf 4362346527)) (node (lf 12953575583) (lf 9371846803936382615596) (lf 12953575583) (lf 12953575583)) (node (lf 53332555800657) (lf 129749620490252) (lf 53332555800657) (lf 53332555800657)) (lf 2089087))) (node (node (node (lf 13355901063) (lf 3490079) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034123428) (lf 1144021519816441908) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 745549) (lf 98418102239244) (lf 745549) (lf 745549)) (node (lf 128108608659657) (lf 792714902841458708) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 6641530511650192507012) (lf 3244369) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953460909) (lf 1144039662764933220) (lf 12953460909) (lf 12953460909)) (node (lf 134705007206549) (lf 135805658841156) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248936173) (lf 1153009474127659040) (lf 17248936173) (lf 17248936173))) (node (node (lf 10477894764999764770828) (lf 3187075) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 105181121531399715726983196) (lf 990879885126008844) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 113643749955258445950943320) (lf 127550328864836) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 123708011454621) (lf 954870333990141982) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575601) (lf 9372080991117006307372) (lf 12953575601) (lf 12953575601)) (node (lf 1153045214564941984) (lf 1071978764487606284) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023808609))) (node (node (node (lf 927837190347636870) (lf 3440941) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 7315234853) (lf 1026927930309902400) (lf 7315234853) (lf 7315234853)) (node (lf 1794243) (lf 127555362160652) (lf 1794243) (lf 1794243)) (node (lf 1925227) (lf 1062930883168305172) (lf 1925227) (lf 1925227))) (node (node (lf 10671546515) (lf 3277149) (lf 10671546515) (lf 10671546515)) (node (lf 93091568007182266614972436) (lf 9150485864056349065240) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108003719927611542) (lf 666610811518697484) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 958515) (lf 8781541981979301953572) (lf 958515) (lf 958515))) (node (node (lf 18144022454295) (lf 878294296514854936) (lf 18144022454295) (lf 18144022454295)) (node (lf 12550774941) (lf 7379481348182792060968) (lf 12550774941) (lf 12550774941)) (node (lf 9298167940976408625308) (lf 1153011673150554124) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980598971) (lf 1071965570348023878) (lf 16980598971) (lf 16980598971))) (node (node (lf 29140078370853) (lf 963877533915988008) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 9150485886046581620800) (lf 680003) (lf 680003)) (node (lf 107598678076773038304280644) (lf 693632413309550606) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304224751841)))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1035935128222482476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 9298194951023394340936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 891790797451083790) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 663601) (lf 3350935) (lf 663601) (lf 663601)) (node (lf 131403519221903) (lf 1026937272601968724) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465167) (lf 135800021450778) (lf 5436465167) (lf 5436465167)) (node (lf 15906726117) (lf 990876586591518746) (lf 15906726117) (lf 15906726117))) (node (node (lf 1269787) (lf 3211625) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 8412490002516081475612) (lf 1466535) (lf 1466535)) (node (lf 53332287234073) (lf 891794094777597964) (lf 53332287234073) (lf 53332287234073)) (node (lf 8121131061) (lf 891809489148756016) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365592719) (lf 878297595318222876) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362592315) (lf 9297996777246626889772) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 108857020432396) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139105067180253) (lf 1062977062656868432) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 2483200005) (lf 2483200005)) (node (lf 3288670245) (lf 1144021519413788718) (lf 3288670245) (lf 3288670245)) (node (lf 57730333745221) (lf 98415820259340) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 693635712381304852) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980840614172431630340) (lf 3227975) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416605737) (lf 1035951072684589152) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 1112511165563125808) (lf 14295916691) (lf 14295916691)) (node (lf 13503584176538450182222) (lf 8707655924293503942688) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 8043618172539877081226) (lf 3359091) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120705081) (lf 9371846795140289593372) (lf 8120705081) (lf 8120705081)) (node (lf 16846151899) (lf 990876586591076364) (lf 16846151899) (lf 16846151899)) (node (lf 16443416757) (lf 990900775847247940) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293661) (lf 1116999920441557020) (lf 53330676293661) (lf 53330676293661)) (node (lf 17114325179) (lf 9298113870836938735660) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313249) (lf 122052099637260) (lf 70925010313249) (lf 70925010313249)) (lf 115457101795695841518534718))) (node (node (node (lf 598057) (lf 3309861) (lf 598057) (lf 598057)) (node (lf 1044936280432255140) (lf 963877535123947578) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 876623) (lf 108863664209932) (lf 876623) (lf 876623)) (node (lf 136904835915977) (lf 891794094777991188) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7822230220957683957892) (lf 3391829) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 483379) (lf 1135043458626453624) (lf 483379) (lf 483379)) (node (lf 134154714497172) (lf 12013207632) (lf 134154714497172) (lf 134154714497172)) (node (lf 17248936113) (lf 792723699739787300) (lf 17248936113) (lf 17248936113))) (node (node (lf 88521223397525) (lf 3416479) (lf 88521223397525) (lf 88521223397525)) (node (lf 8254873627) (lf 7822194193255813709854) (lf 8254873627) (lf 8254873627)) (node (lf 139103053766813) (lf 1071944679626637324) (lf 139103053766813) (lf 139103053766813)) (node (lf 113643749955258445145505848) (lf 1062970465587003460) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1008911880453079196) (lf 1026927928028200990) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953526449) (lf 9371846805035894243374) (lf 12953526449) (lf 12953526449)) (node (lf 6778806307) (lf 1153049056546455564) (lf 6778806307) (lf 6778806307)) (lf 70926889590849))) (node (node (node (lf 2214715405) (lf 3375413) (lf 2214715405) (lf 2214715405)) (node (lf 59926672416781) (lf 1144021520621748288) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925259) (lf 130853897093132) (lf 1925259) (lf 1925259)) (node (lf 16040960235) (lf 8560280123490093989908) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429642887) (lf 3211615) (lf 14429642887) (lf 14429642887)) (node (lf 12148056213) (lf 9150539907251877609496) (lf 12148056213) (lf 12148056213)) (node (lf 48934106603593) (lf 792711602964119564) (lf 48934106603593) (lf 48934106603593)) (node (lf 2007267) (lf 1044925280483409956) (lf 2007267) (lf 2007267))) (node (node (lf 52228882915343) (lf 878304192119652376) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953493661) (lf 8486403086197690269736) (lf 12953493661) (lf 12953493661)) (node (lf 69825498701911) (lf 96762929217548) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846250171) (lf 9445777909713082318918) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528894275589) (lf 1035935127954047016) (lf 55528894275589) (lf 55528894275589)) (node (lf 1859779) (lf 9371954901322555981888) (lf 1859779) (lf 1859779)) (node (lf 128108474425509) (lf 720654011073822734) (lf 128108474425509) (lf 128108474425509)) (lf 141304224555201)))) (node (node (node (node (lf 1597579) (lf 3244301) (lf 1597579) (lf 1597579)) (node (lf 6912548903) (lf 1144021519279570988) (lf 6912548903) (lf 6912548903)) (node (lf 48933166964805) (lf 8265105231896812109908) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777063) (lf 1044913185855504398) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10134659219) (lf 3473729) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176731410598) (lf 1135023663659057236) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449862223) (lf 135800424103968) (lf 7449862223) (lf 7449862223)) (node (lf 15906676941) (lf 1071941381092147226) (lf 15906676941) (lf 15906676941))) (node (node (lf 32437673615379) (lf 3195245) (lf 32437673615379) (lf 32437673615379)) (node (lf 2023615) (lf 7822203199355556839452) (lf 2023615) (lf 2023615)) (node (lf 103972048106303450790821912) (lf 999880487445102604) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852564565) (lf 999895880608383024) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843104910) (lf 900805696709787676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 9371810775139363586092) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051153) (lf 1044943972181000204) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224653533) (lf 1153051255569743952) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11007066245) (lf 3162395) (lf 11007066245) (lf 11007066245)) (node (lf 7046832169) (lf 954870335466537012) (lf 7046832169) (lf 7046832169)) (node (lf 7047094345) (lf 98416625664012) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 6493974571253223391252) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 117110136283283) (lf 3162443) (lf 117110136283283) (lf 117110136283283)) (node (lf 11215908654132681343016) (lf 1144037463741677664) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1744981) (lf 5369266227) (lf 1744981) (lf 1744981)) (node (lf 17114718439) (lf 1062937480237973536) (lf 17114718439) (lf 17114718439))) (node (node (lf 51129505521691) (lf 3252619) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 9298113862040845713436) (lf 12416622761) (lf 12416622761)) (node (lf 1810525) (lf 1071941381091704844) (lf 1810525) (lf 1810525)) (node (lf 974951) (lf 5906235460) (lf 974951) (lf 974951))) (node (node (lf 6510092321) (lf 878294296917508126) (lf 6510092321) (lf 6510092321)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 106390194929471083827036192) (lf 140746079010828) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 9445881521099734106302))) (node (node (node (lf 1269899) (lf 3424553) (lf 1269899) (lf 1269899)) (node (lf 1342130966965370924) (lf 1116999922454822970) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695949) (lf 7986610188) (lf 1695949) (lf 1695949)) (node (lf 15638241449) (lf 1044916484390289428) (lf 15638241449) (lf 15638241449))) (node (node (lf 2080579607) (lf 3424599) (lf 2080579607) (lf 2080579607)) (node (lf 1532083) (lf 7084324427007554584600) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 127555362160720) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248886961) (lf 891802890871013412) (lf 17248886961) (lf 17248886961))) (node (node (lf 121506572230805) (lf 3539325) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004372998078618) (lf 9297933719155262193694) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218653) (lf 891802890870751244) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284664) (lf 990900775847329862) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 303139) (lf 1144021518340046878) (lf 303139) (lf 303139)) (node (lf 17248559265) (lf 7896107282434980642868) (lf 17248559265) (lf 17248559265)) (node (lf 8634112179769926238370) (lf 5682263785514463297550) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002361))) (node (node (node (lf 401423) (lf 3506485) (lf 401423) (lf 401423)) (node (lf 130304007577765) (lf 1026930675532202056) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315529805) (lf 806241099852414990) (lf 7315529805) (lf 7315529805)) (node (lf 16846282987) (lf 8117288053041151606810) (lf 16846282987) (lf 16846282987))) (node (node (lf 48930482233365) (lf 3490145) (lf 48930482233365) (lf 48930482233365)) (node (lf 9002839869819446395028) (lf 7895918118056491204636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769431) (lf 78071231266828) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023603) (lf 1062939679261392932) (lf 2023603) (lf 2023603))) (node (node (lf 88521357615255) (lf 963877532842246168) (lf 88521357615255) (lf 88521357615255)) (node (lf 16980123805) (lf 8265096200508301541416) (lf 16980123805) (lf 16980123805)) (node (lf 105785658228184424664186958) (lf 1062946276330831884) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889607277) (lf 129749620555856) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 99517145063587) (lf 878297596391964716) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681079912863791333380) (lf 9371900862525073948744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134706081079461) (lf 738668408778031118) (lf 134706081079461) (lf 134706081079461)) (lf 17248821441))))))
set_option maxRecDepth 524288 in
private def p32155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2407a84ee906324fc418483f907e43364a788a6a1970c3c14f48df928e237a847c52d211d19f633e8478a0f31d2483c467d8cfe19f4386407180ba01c2864c21505ea0c9a863cf731ece127c7b04f73892a124c7b950c581fa00ac04e80b2a187365c03c8e14a183008c23c50a78b8e429a2abc55708f142fe1fb870ca17b16842a850bb87760a7a85ccfe91239209644b8824a16f218c4a7887491d7254447550b58a5a16523dcc52d0f72170c2ca50b38142402a858c0a10a7204c2857c7490e8a1662856c3170e12189a48cc02f0bd208f448c83fea1571a9c3518392a153059c0ed50a78f7216523cac7950f3a1c321f1c27d05a50f561ea83e3064d429617182e1004d3f067e08690924b23f44928690a14737042d78db6a143062c2c84faba142428c2d285af1f55428e8508f8d0b3a3e52850c5a70b7216c47c2509f830e0624193509d843e186284dc48d0062018c7e0868ea13323f449245978696044a2c9c59708d2164a84bc0f109d940be3a283b7205d1f063a287c0a12b0d3412a509382ce058c26a50919a8a051475a508f8b8a15aa464c8c908b9423645488cc8ebf1d0c3af508b80ba418226dc74309b5205e49f88169c131d0c3328ffa8ec71d0c3b14df59c1201746fa8d4500f63ac248fc951123d3f4e3a18fd2a1130d3c7e950838cce420a843c3b10fd60f9a1acc2d702320d62842c2d706b1277602f805d06220c340cc49c7872e0e744e3888113b925864b189609c1301748428cf7011e3822842c077010635d2841c743069a1d72840c52b02ee048a83fc31d07cd41f604e812291532544454507b82463f1c40e44db8cd6136a83cc4b509dd41de41288971161228e45188a512bd21ee4a3887aa0eb02bc176488f92c6223a839c1451c6140f632f903ca0e3363c837ce1100f63d12836c65520d141ae19f8254a0d308a4314506791360f0a830c3ad20c141967208d15027a38c2831d04105d940a63a1834d205141763a285870f820c74279501d815624de49b82ec9da73b4c80e905d084609bc7755061844a0b1414e505f8e86198c3ae505d9b5e09b477c505b8e8640a282cc72d0d3a1eb2821c73b0662410a82bc743069a1c94333875ca0a3199c81948db8e761c547df875520a2236a827c399078522061db904e901f203c44042ed85aa0bb282ac7450eda1ef246bc95711ad34060408d00a06f02a402f903700be051c09d81491a6d414e033817ca0a3258c4a04861926a2182827c05f209b0b7c3ba835ea09722744a2c9471289412636182a0a08f218449a8948a08b0ce439d82d50e2e07bc821c75505d6410643c8942833f03a41d781988337066c18e819ea06f40dc0a6903f828634a281ec72d0d3a180481dc7010f5940e640788a2a06f017c6a78e45028239fa81ac5d90c0120ee4a3883a922324d448850338e861cac1a1875c926f20e40824811902224dc378483990f220e27e6c3091f9a0f0a818c89b10f3255c43c502f8eea1f02441c81111060c22816c89d10bf251c42f490d92c62432815c2310d8218aa814c7250eb937de02e8d4b00ea37da716c14b1c59409e3828326a04b3174811c0751905408602e8ffc907b051409e8e44901b203441e501f85be1d143ba870ca03b361c1388f469da710d42148d8504e23cea500ca0103e207bc5224a01942607cc50042ff85ba0bfa6fdc05d1bf60a3c769501b9e221e1c7854edd9dba4066136826f1afd3b7676e82711ab5405e142901586ea08527fecffd00ea020403f8d749fe33fc403a80811ac1404e4b188da85471db43df42a185420c6c1515011a01e02d2119c1e50465403e4568833925e20ca806c4b509ad402e2998130a0131d2407684b509d92bde3a1872715ed401e6798087012a33f2679ccf3011637da802c39907960c247e6cfcd11313fc667a808b1c01182e3a18ff08bbb1d1c11685dd0c4d181637a870309a9045630286f70c15043608a83110219400e186831b04a5400639986009fff3f9c2f28919915e191c404c80912313ff67fe8097011633da7fece09011233f2490c921115724fc45544e78e82139a7fdc3490ec52396290887391522544472429185220c244398947110d105e1f984169ff31d0c26dc34d0ec5134e26986f909b53fde37a870309a1095e114862a84a30944187825695ef0d343b04af595ea2bdc57d84f515f93fd606484d69fe70d3c3b14ff1869e1d8257acaf315f213e457a4af389fe142c5794fef80ba01ba7f6c2310bb2189a7f5c7270eb53fa64a788629fcf0fac24285e5005e0ffa7f2c4850bca1a3a7f1c5511fc320847efc92f11dd3f761f584850bda00ec1ff486b901221aa7edc67708f107f601d83eb07fe07f47ecc8af10af23f442b4fd78f4a1c32432c95110c93f0e7e188649fab19d4145825c9fa71c943af48b392ae24e2429c94f11652056429895110293f46339868e9f9f0c2443b8fcd92c6220a7e5c863129e20727e4c61117513ef61de876d1f79209e4a788269f8f253c41f4fc590823f0e4a888289f83249447e882290ab24fc42a48ff920223fa7dfc4b309c93ef63a2858b0fc61f027ddc74704520c9a7dcc34b1f6f03b408846c98e8a1b247dac2310c593ece11486269f630cac16a81f505d53ebe07684ec98571cfc3a08c2a97a30e5c1cc8bd09f5b0cac1e246198baa18623a7c73b0e9d) (ReplayFast.packedGroup 6 0x447601c911ca2c324143c5515f851e3f0a8aecfdf08b9434e26090d2a2b703d427845278a4e4212439c4df0a3b0ff4439851c8c071cb430151598ce63f928abc52b22ab127c44450e780da439c7f75149898a452480783fca2a720d44795151899a44d2889c195032e0c9a873c3b921cd168e2d19112a29f057c0508134a1c319d412e509d895a01b246bc04900960c9a272c49b213906460c890e0899712cc27284cb11ae23728a6c09b016945262629148a2970144193514981fe02d28a3c6710d1d451624787a5099e15b28a1c4bd0e1945061a0811292cf12944b3513f8b42152a89ec86b100d0d5e1aa8357043144ee4198820908720c442151298e5644a2601c611180544e6067873701a144de2e4856a9feb12b47fa51358cf619e43865133916e23b2898c4df081d44be13690f58cea077c87a4fd7891e11e42b5867b1fad431e863870d0cf611e2586c63d161923de45f88f6a25b19d445f512b8c4e1c1c276510b8936442a894c3430ebd12f605184bc81b3008410940d381b20034069453b8a761c32893c675111144960a0907ca23b120c88e5123894e3fba890c4c70169447e26283fca23b131c1fe47c5876e1dd43e2511ba13e01b40388049052a0c9a88cc06d00920c9a88bc4b509d9445636d8606a22714942a651038a4a440a888c40f221e0ff2885c5e90842442a887c853114d44362f4843b07fd442e1ff8611114e214c20848138b0223e445c44b790a6204a053c4b7014d202e40588b0a21302740a1812281e70c9c07780f3004d3f0e0348fc304b9441e0ef825ca20b229c2948888a20716742a64fc59f8a01a2880c4890f0e1a4287fc80b119143ee87d825ca1fb2224474854ca1f721b446450f982ae3ffa87bc70309dd43d6147825ca1e7149446450f189820ff20f2c1e5004d04962948124a1df05340188062929f14e44a750d5807a43ba859c9310d71429e7e38529024600144444127813a049a84ec611082141ee20890438d72406649888ba9fff02840984ff5852e3fba4abc52b12ad3efe14b80709f5b041c08483269ee70a5c256807095e7129c026807292cf187420b4963894e01340364919887624624abc03120f5255638b904291b713e446d495188763ffa4a7c4a9214d251e39f909c927f099c80c483d828220f249ec7371fe924ee28c8af28c331cfc30c461b8e7e186a1fec3eb07f910061f5840088070fac20143fb87d60fea1ffc3eb07fd13963a084e492731d047df47538e761d4a3abc73b0ead1d4639d87508eab1cec3aa47b58e7a1ed23dbc73d0f6d1ece39e87b2881b0fb4206441187da1042174c2d505d10bae16a82ea85df0b54177440f87da103a49ac3971f5924060ab90b2914b2404452490789564352480c4911ee51ee625487b89187251c4614885928e221244bc947120d202e44b880a90db225c4364859912e2162422c897108920d644b8834917f254445f400792a2001a470c90111c121264808848921324d44844871926a21c2494c957127124164ab895491fb255c482489192ae2242423c957108d212e4b1884a91eb23f44b348e7927e239a45bc93f116d22264a788889007253c40148c7929e24a2462c94f11e91bc649e86f0918724ec378445d918a1172460c8c308b922fe460845c9117231c22e4889917e1172184c88b0611221e4448308910b221c1844805910a0c22003c805000d202e4058006900f201c00348039006001a856c3eb08761794017881b890a206a844c743211138263fd8e08a0d31d1c834506d8e8e41b284bc4bb212d0a8e3a282a2a0bf0d3482f502b8e8e40aa805c05f20153fae3a18fea9ff71d0c7fd4fed8e8e3fb212bc74704ad04ce02f8132825f017c097413580be04d209bc05f026d3f9e21d8fe688330fcc20c406b80ba01aa039c05d00e51ef63a287bc86bf0b7c1af47c58e8a1f123dfc7450f7d04c602f8130897b0fd425e47618e861d823aec7430eb91d6e3a1875a8f871d143e140a785c6029a314c7470c513ed63a38fb48c5b1d1c31646258e8e18927d8c7211f613ece3a38fb28c4f1d1c313462b8e8e18aa20ac3f30829177e1fb85de80db01740364faf8e923eba275c74909d513ce3a484f289db1d2427644f18e9213c2037c4ad00dd1bfe37f90aca0af1fb482b49c78736271a57bc66315ed30ae39d8c2a925f1aec2c1892d11f324bc47c507b8282027483d8062a1df0c9c08482f5019d431e29890c6a167017485950ed89be117420788c112a222d2875c45f08d2159a874c29304650f4e02e81812016075c00a80a507a60f8403590e785260c9a498c8fd1261426e3398271213543963d886baa14312ac29685c5214122ce33886ba90370ffc14cc9210d1d092e44b881a84330c2437888b3110908461258326801f0864007821080df0174025829900dd438e19e8347019d43860c78326a18f14bc38648a5a18e126424d8f92911b0c24452888c9083254442050d580ba14e40c990d4a163017c858445394d629dc3e78a72889b00e422a8453089a131c2a983fd11df23bc49788aca1ab435409850b3830242ca866c7730f81218e86688629fe71d0c7f950df8b6e1542277c74909dd435e00490d6a1bb12d4386493992721bc286dc0e90772066286cc0170425435e00b820ea1ab0054036484f9202213a869c5b30a994346112829ea19f)) (q (ReplayFast.packedGroup 6 0x38a254fc1431a6926e64dc85450a8e2a7a4dcc9a30a8626e2941c6731f814a0645588c0a4ff017493ed27d1b4e020467f527d811601d470c527b87e60fd491647df8fbe3f4a305c7290c151eee3dd818d0b2949e6190829ea4ef077c7ea47a98f521c3293ac04d004d49ce3d19254a4e311c436551c98cea4722937c67520851606253804d12c610540b684dd0b011af602688d30d7a24c422d86b6a3fb11f48fe526d808e1392935c471004d49a614b9122a4cf3d1c0458d90a327464c2585265893e1ec4292892e97df1f4c5f750d980124362931c0170bba105a930c49b0821410e24d90430821497e35c893390da24ca92ec5d90c49496e435912e896f12dc02d41d981f6166c0ec50a987b642a20bfc0a502fe04c292cc2f7041d259e0268966a4af0574858525582c60f7c1c952358cea48d2929c5ff0bf21c32324c74b2066192432282350bc2003a497c06d1fde05b4143892e8d7b129c46988cb126223142c1857f02da13740398419050e183435e52518386258a927c33105dd493616b83a11119492e1a080c9022143c610f85d50c35430602f853d06ba4302409c43921e11d6639487591fa61592207c42d008a137c409840ea49300bc21a91e6a48f121c01a83fca48b123c23986990ad91046022841091df0ff4477854aa48701b40ec804900960f52920c14b073d48fe07a84eca47b1bdc26c523b8c9a3fb291cc18112c5463e0c589628b8714b42e1918e85230a441304b79865e2de28a5c3310ea5013e027914aa46f064c09b52358f621ada919c94d0ea948c63a6843717f5411e12090470ea93d469188f7f086a3d42918c439087a3d1a10cc5d5043148be02684a7082948b607684eea4570c741868112a183430409a5229807a03540108214a44f19a41284f9f9f3e376a8fbc49d23ed489602288029f3f022c7cf52238f561ea430052218a261c543a9521f8ab61cbc3d6521d8b160ef43e1518189de4604276521b8e760cec06f8884a43319a4224493b89da24ea90bc0751bdd48560458e20a427121423d8daea423121c2408cc0a41f10f421c842d1e6548369068f5d086a3cd2906c42308523cfa265c5790995482e07288daa41303a40d14aef81922bba6b4c439085a3ce234ac4091ed9039e07580e7004d1a3634684510d2932166428c39010a3182642c0790122321257ec09715f931fe21f8435199530a60b387a30ad1300683b806295fb31fc03d8c4e95f7361c0428cf895f333c404e8cee81e303c401346218c42106248cc3eb12312bbe39b82fe95d335a42f68dd295cf020404b8e048a2f145c6d6847b1b1d145e24384811e8913f627e851715ce2ba427f8aee95cf141c2808c088a2f13f46008ae70a32301227ec4fd0a2e2be428a8afa8a2f146c28b8c2889fb13f4281850515f94016158821d2009481e03c8e0ca40b124c2d284b0a2db00e48f34c258e2e45b2610c03d019d307e04f80ce95eb10bc21f84411eb924ee57a893b183e140427d8c24983f30842868c289277144c49d8507183d480e3388495111148060b684dd0b09453607d914ca3ff14a42a851fd8a4a124c45f456f808e10422b4c56908c615ba8fdcfdf0aa9097e435825ea3bf477c77b4fc1891a3f0403151f982b6402a8fbc047081d44262949108a3eb130c88151f391de154a479c84511e547c640e8062a3df04241f081da91ef160c33a88f6a3db0ff4477854ca3d71ec45a451e9861e04428f3c47b07f947963398260a3c7011420751e1805e10e488f51df811635a28eec20f0426476e32d9032a3b31f0c3de830d0dea1d7a8ebc7130e9d475636082310c4d474e29c8132a14b009c852822b064d40b681683caa3a30e9c3d951cf8c6218628e6c009002e085a8e5c29b031201c28e4c28b04bd1f8e3b687e30f59471e38b8754a38b1dac8424e2b9f1a02047155123809a448a8e1c7670f65470675d87871d7d46fe3f083bb0d860a8a8dec7cd073a0f1a8ddc6f50df2161c276831d0f8146e635f87c2a36f0e6c1e3493989f224e28d0c7150a261f448d08752a36b142c3a94c0f81be144c5bcc0af02092dde6078b7916ee18c45ba4c0fa36a18fc31c8c0ea36b305431a8c10a3670e6c8d8c7d7066e1d4c82583c6a35f1db43e050bd8a4a42f28d6c52d095211e28c8c3ed232146ae2cf84b08c8f191c40488baa35316d425845418962150434551a783c2088412e51a590c221f28b1d1631ffd468e12091a30be10f4e0ad83d2a34723f442e51a1a0960f128cfc1450a52153222ec45d1fbe152a8cec157030a3ffa8cdc4ab031601b28aed1030a4a45728ccc18b03ad001e0ef8006a32f040405a5195a14e232a8c9c8891195249e137847f0ce6179c347918d10b32164493519189ca19c48bb518f8f3e15928c6c1df03f5462e45b88cea3133fd40259182a30f14a445f518583163dca8c1cf73052e427c1f0824705a519f61f9867ca303128c20b517f8a720682858c193216142ce859888a9fb33f640fd50d384d645621cfc02f0906130421c90d311de0ff2148c39f052144b624d912ca2fb439c0cac19500d945ee255806ca2f319cc4445177916e23028bac673117d19f6252867ca2e719cc135825ca2e319cc12e516f8906131c88e88ef0b4545b619887509037179440d516b90c60ffa8b4c48507f9459e3ba9165876e1efa8b1c3b50269) (ReplayFast.packedGroup 6 0x4a7423a42cb82e2004c23b8465033e1aac36886dd058e4a1451787ab1bf6174c55985af1bed067e140801282e3004c14081a5002611dc23286ab0dba0b4453681bf03662acc4d7855f0ba5004e0098171059629b40cf81af037227544c180e90b2d067e280846d002605c40cf82cd003a002c10b8d43003a002c5098217076914060098171059629b46fa82b5145e067c951801d0016284c10b908b1db911b60098171059629b40f4846d050a4a6c15d8a1288db05c423682cd142511b600985008597067c00e800b0596284c10b846d0a0309b4137805d0eb201f468342cb859640820cfc19f14da0d8452d805d20c228bc1ba82591425067e0cf8a130406104e1668284833f104c4d7833f033e49fc03087591a860bdc0868d0f0202260a209c33f033e49fc1c0836b1426296c845841305f603040658983152e144c2888ac514fe19ac54944138272096451782c71a8a3adc84d8e3e833f06bc0dc81b313aa260c4d780e90182043a0b8c01313e605c40cf8a6d057a0ccc20989d5138e06bc280838315920da41c083c314b626bc44c87690232223c8424501802605c40cf8a6d082627540d789c713e60ccc15e8a4525420f0c44e8899113621ec44789050a022b3428482ed0e2e1c745628ac9069e1f7a284c0a9021914062808a5b00be1dac8e28119135e0e1c564871d0f9a0bb43c680a90a7e05aa280c88106e20dbc5668ac9135e1c743b387cd05da1e3429f90368827004c4ee92a101d2044a0cfc9f3003a002c80a805f00ba0a141608363079e0dec5178a5b135e067c4ea8067035204646f4419f80be01740cc80e90d6105c64f9805f003a002c02e8213254214040b8819f13a905c6509805f00ba14242098d4319ea05c4695450994262804136875903520ddc4d745019426422c005801d04263b749508a6d05a6140428489d5035e09b43acc26f1aa9142602f805d21b51406509800b003a084c236c05d0826350c67a808320a5104e02e83b500ee09c470143b584e23ab2009c501158a004c1a7834d2541004e2808ac50826284c810927f076a2acc009846d0a121d64124866b0cb229fc20b8ed28eb327cc332805714fd14061da8ab32042104c93f8519130613fc553850b152e03b49258475948a1c5c19882a9034a0f6c53687db079a227443d82eb05da28040548fb913e5104e81082a924fe0ed455981a507b629b423a8ac50a2a146427f850b066e1f6c53f8983154e2a5c1e680ed096a13bc44e924b082625145228ac1184a18e416689f288eb2acc93f902107b614041a784750a131d843948a970896142453f45019566260c0ed85010a1a2a9c54b84b50e52424a23ad02107b629b4559847508ca01741a786df1fa61d7c3ac8ac90e521f6454b85431c55485e28c914b8e2e452a829cd6104de36ba1dac3b507b640821dac3b5034a29b49518a2f07320ad495389f320420ccc93f90530f8e1b7c3fc87f30fd20f2c5628ac9159a227444c87110ece25144b087510f6a190c31c8a7f158211242098aa70afa141c4ea81c71305414e4f99053242e019c955521780ba342c0458e24a0a729b44f98333056a0e640d2921715921f5c3e68ac5159a44a444083c3071a059c44c81cd0386172c425898313aa15c406f9052a42f0dc452d9217070e26ba90bd217255727540e386b0a5531c943ad521780ce046490b52a7859a4082951c2c32041485e02f805d23a333c404592168d63014c4c143b5a042284c84581a5003a002c9518a6d076a27cc10992a105a60ccc0e381cd13aa271c4d780610786226444789610d6215c42e391d1159a22845649089158a1f44952cddb04de35ba8e8c881237e296c564811921fb1da484246b18d622b343f486c312d30eec3e146b18d62296c3b583588d63017c1d9835f0e061dbc7d78ac9154e15f445043b5a546284c23a801d001611b402e82c7145e0ed40e381cd069627544d7806700c2341c137825919ea296c10b82f711023edc5668aa70b3215f468143b594da0e6484581a513060cd435889d5078622644b0896921fa2b241da8acd1102468612c8a5a876b0e6402f87cd2386096435686b314b62b041da835f045219543808626a1fb0cd43f990571f7a172c5628acd0ab6468454b49698ae2162c2e38589159a2a9c4508ac920ae2b143e885071c5122863e686b58ece1ed2358ca6d13060cd41cc908b034a05b406f806703a604e435881670b9615c40be884f11420f0a358c0df066a0e642cd89690f8e1fe43f987e907962b145648acd1132226c388876712c2212c48291a123a21ed40bc878d0f161ad4358852b091243f2951c2d11426422c00e800b04260f6c76e52a19306014c4f9529f87660d7a94ec4ff0a1614645538a97130603247dc5031878640c4175529b9dba0a1450946058c0a487a94cc01d001644a47fc8214a1170abc15d82b9145e29b484589f2a52f412c8a552958f560a041c947b392c21eca949c26f1ac54a4648289429dff09b41388efea3631c448d8528f8f4615aa946c321054d3a8e3b587b482eb05d4751528b8e6e4032944c33f0e6a082417f502d8ed615ec3da4ed18e562a4a55dc333205a0902549c3430ec126e64dc8abb0a922a4a713c7030f7d37e67688df902e6389a768c17702e23b42943c271091a018a942c05d1bf2353403d8ec29c5301747c18dbf00f6))) (q (q (ReplayFast.packedGroup 6 0x448c4b18189213e4294118905f08314cf6112824e8d2712141ff89210d254cee02289aea67319c424d8888a66f19c424d88bea243120c409500fa23a403c890532389be13ac53d52e5a6464b9299ac3b10f854cce2f6826f05314cc626f80fea3f747ec456417382e614ac2c1461d882a106430e844aa65f112c20b532d814206722efc1e70bbd4cae25f9228a65319c434848eb88b622a447583fb0d0a152a993c5e107f54c9606b8021042d4c8e04b80951a8925264888948a64316242e8531f9252243c4a3531d87e6110a988c1df26214c6e97a8d60a63318343d786caa62f064c4b140ff81fe4c1a8a4c09d0276452298ac381042946a68d484b0a4f30c7493c5313915e426434653118bda2802987c5ed22d94c3601d85ed04ea0a62985c2dd05c20852820d04122614c2642989aea60f00e4262851ca60b0c6c0ce5303850e42e2980c4cf0e194bc60ae81349fab09ac9788fd50bc2077417b8214a5ff03a419352fda56e232a000c28700014bee7ee88af10d642e6339826f220d00062f2867304d642e40008298a5eb3f742f692f5115d45b63388298a1a74814846916ca173434c85c9172a5f30ecc14f52f78042083a966c4a725994bd684c92f0a24304fc01780fd013a448294cc4ab03264a6409b52f3a0be009a978c26b1fa141f609d907c8d770a2c35d52ef93ba23a28d4d1a911954bb6178820e84230914108461f8a6615b2119c61f04654bae21c8f80a5d310e47bd45a38292168a973c0a102ba30822d1c4c70b454b966a580931ae937a64b18de922454b8e1439122a5c310d496fc43b08463d8a8a7cdad0842365a73fc4352565231e463891c9c5b14cc8a7483d907a38b40a3814d1cfd38b641e8e2d1c71036600680d8a5bb121c01a814525b23f8403141958092065296dc08719394b6629481450aa14b5e3a287490316166296ac2f702c64b4e1ed8392a237446c19092d18096439a967c04d12c6061c87352cd8e8e1d240268418a597060409952c9891e491435552c7892a4b162dc84b0a5870a540c4806a907f447441f9108a0ef447483b9092a58317a495fc1df140143860ef90e0a18f123c86352bd892a12c295dc49b23c54ae633a9156a56f124c95ac52b11114ace21c843b1ef94ac600791cd058e3fba8aac5250cea455281bc045206d4abe123920ea55b14a42928e98a5570b7416f8390a54f0b8c16f8134a54703bc0748c20a54312ac0c9806ca53b056c0c0929ba0164a6600a806ca52f208403152858142057401e82f701ad14ee29e853a9017118c239c4730d55060e022880a80a3060c02890d4a4b312ac0c58070a49f1844821523580220094107522189de1662909c7ab071d483e178800e88d7117c23586aaa233427c88c520d8e9203d4193520382c63eb40e951cb86f2003a8e3c48f0f56059c84751c5918e232a872c49f21c945b6262916ca37b03a487351b585ee003a500c03b140100763e6801ca00b0ccc802514980724522451d055114505c63eb8170881f126420751b3893e48d28d4c47f2405303e1978c0ea3431c448d9519d892a46a2885c03b22152a5e2418a96938f0cc44e349b9827226e28c8cfeb25311eee2e387ba902700bc409516fa41e48326b4c4411ad1443638a91b492ab00b488648a185aa2552236c33108d915be1ce88a0893b12742b74ea387463a8a878c63521e144c638b924e8c43129431050ef890e484a614c5c91851436e19891c6a17f0e8c8e25097895a472a849c48b21dd253e0c2894e928f18d44a34299890a0a641ff47ef8fde4222577c34115dd422e0769078a0bf1d2484b50538e4e417a130c67504c140de21084e4a05b14cc0ad856aa0431eac715501584da43ea75bc03d1d6d400e39a86009fb317142b34ed3807a496275bc2f700a23eb46104e3f892210a42084e2b8a6605842b64e29a11a12c2701c14922dd37ee0c285391bef05640984df5850e01a26f4c3b9053d2b362fd821295930d3c3af4ac589861532560c41d1fb92ace42a8866954f127c8594a978982440a549c47914ff0fd485f4927805a249a536c7290eb5296e1f6852509322222522c58b0f8128be2179190924f08f44934a138a724672500cfd907fd21ce080887293e712d427549dd8a4a455240dc3eb1035275621784e4938f11b48208c2483cb0284097405187e601440f249af893244c24c1c0ed021d228e3e1902f07620e3a00ec767003a46f2403c7690f191fc639082ec8ec31c643b047df8e2618fc19c87508ec31a243b4878a8d630cec9104597874640b2284c7110ea51406070810488eb1c5c94b42e9913a21ec13682e888cb215c40343b5843a09020cfc71d05d905c619b87110ed20f1c00ec8a30f15004e3338ff880174084009847708ca007400582a902e227cc0cf86ab04261b7436d87ab0f4e1d6c5628339076a29b416991bf159a0e743e88e29078a227444c887b12c211d41b68a5b1d4615c42e58fab156511d619c8a45140211b638b82ea876b284c1ed837906fe174c50089af156601840da8d4285971fc41a48fd282e3004c140846508ee004c1688a6d0d56415c5628337058e28bc1cc86db0dba284c36882cb02e20aa400e800b0f561e641e1889912c20ed455985cb0ae211b410b900300be0a8c1af8acd14b61f44751446d86da46821dac7db1c5213fc28c8aa71306) (ReplayFast.packedGroup 6 0x1a3c22b84b09c03028486a4ae18bda4c4c7ee4adf84e201d456f8035011638042f6916d0daa388a56fc075236a00d42438adf011638643398de5053241dc88f85e121f12b7e8da8adf011638646f2810104fa2b828dac249006a19cc14c85e115c52b7e03a8ade80a314cc0bf805095bf022c1248035090e386456f865d15c6379483b911f21f3386c458882500c604e40a08def04fa4abc299817f02212b8e13e91b480a3059401e805f0a6643e4050805095bf3f947128e190492121c36a86651c4619c495a8de50202447c45790990d220f6c13e8adf0fae2b8a95ac487256a22bc84c86910efa4b5295ac2f725693bde77b92fca657179497e4fe580ea1b7c045932b04e21b5c996808b1fca19c47114fe5806a121c2f283ff115e42647f2533f8ce242b2996c08b0dbe387a995c43b1c3d4b5613e92d4a4b7496c457531184f24c4270bce171c32107c70a4e178862107470b53038ce61a4a965c43525954b9e2fe8731001d4b2e21c8e18a45303ec02d50df809a1052791c78721bd300629981610ad5187e17b92e682bf057c30f4001a65a00049148f22800300049968c0101163c6a95ac487006a0ffc92385e126553006600922981160002600d32d0002121c01a83eb0872300476b82791fba021c45788a711623ac44358853104a48a49658e51256a013478a933b1e3e4bd69819258a56b4ad48cd8f251e3e19c497a4c0188724cb40008487006a300472891e1010e229c4588eb110a620949148271259548a625384ab1e2a4cec78f4c01800209c49968cb3196200042438035010e3ac491480150092012c0268f15268a3c7c0c58a1324b23a2499f8f1d22420514600533f82ca171486a83ad03ad48a601e8439196632c4243803523363c7c9a28f1512c605b40c4818703024cfc744830f05ea04242959229114e22c47e3882500c604e40a290d501a63c7404d83d90252076c1a9855b071948a66598cb1090e00d47f383ff248e3c842f084bf042248a29a2c439090e0fac99d8499116a22a48908f1d12024d1474451f18282455c8f8532d8112000298dcecb0bda3aa2986c5c521694bd64ee91571e3a240474452cb80c6424c96552e580de12b484b83d922314b2e0a08f1d253a3a2295ac4ad26063fba04fc09f265947ce0ad85332595472624c92b4a2e7021c764510187ee079c0134ef78bda179477b4fd58e5a1822553c1670ad1204e19e83268c3b10e474a45b98a562a9a12fd123046237a2000c0010b7210e46d340018c3a00042dc92e521de36bc6ba8d331b6219c40c08da707d609ac145825f1b52204c13588af114e21ac8aa91c91b560d4c0ac91d284bf24040ad85331a324b2c88f835304be22ba30ec0010b724b946d78d751a6606046d3861d1b5244844538853115e4264339826b220236cc4a78dab2676365c026909c8c3b060427180152139078e26091f3224100062dc92e521de36bc6ba8da70002002497a8d61007a078c68c91e1114e214c8cd89631b564cec6cb41e3831636ac0c3816d0012369c1f5803d1a32478441f88a71b52214c99d8d97094e078c30e8db10ce2455a0f1cdab1b4e13742769307096a169c6148db2800316e46d38daf21de4b941f580011b623f544b18d9722e636ac0f18da922eb44842949174a2e7369c1f5852b09be4cdc45a92ba83c7258c6cb84ab0b8a496414381e29fab16e46d78d75000236c4338930d1ac2369c6308c5d21de4b941f581890316061c6d5852b093e4ad4464891d114e21b488f8d191fce36b41088fd4a23f00e488f41e18202050c05a40018b7235d46d790ef263612b42dc8da71aea36bc877917300e200046d6867304d607846d48813115e426488086d31b6507862dc84ad22e601b402492e5212e35d46d790ef269236ac29581e0a69312b403884ad0b8a14b43618594a2e712b42dc8da718c231746ba8daf21de4b940b681890316061c6d5852b00de07846d4883f0b3a3464409840f115a365c7ef804d0c3a2a5c82f813921a907866d58da707d619cc0f08041009a365c24c90ec83c3318462e84ad00de369c02e8fef050e07846cb83f30c3a417c01381dd22e6219c45591e11a32059486a5175a672229a422d127114d0d5e255818b00e5078e24d90a10a5a13742ca92bb0f5e22ec49888b283c3425c63084ad18ba01bc88c8329005e316c62f83eb233601b47f78dab02da060414384990ce609ac699852b256a45d487d88c9114e22d400181e303c221141ff91e3025217ac2708356a60f0404983534782da258a97ec6730531150646785408a9b14a426381430a99479e84691e6a57f4bf490245938e921d142c948eb8bd2099c95f45b9886a4b9404b85b90922124c6b9918f1af516e604b8d771afe4b942dc8d7b268e23ac6bc5347812e35dc9728d7f0b7235ec23d92051afe16e46bd847b07d6233445491e11a26240469693458a5645d22dcc47b0b7235e42d78e29102516e60c584ab2142171429684dd0b2a1ebc2dc8d81268a478c8c78d72a68b22ec49888b30f730a1c92c45b9831612ac2e2852d0b2a428426e847b0f72360c2dc84b11196214c8f18d730d862bca3dcc18b0f714d0e339852b25023f728fcc9090be123ae26085af08f60fac90288cd11d647f28d5c49323551f963f282a289c706048fc435789c60d5a9a0c8cf24094cfe02e83f3094e)) (q (ReplayFast.packedGroup 6 0x390a96ed0a5045e0c9a957c101098a2b928f8c30f23e1485603d80771d914236140908ca3e30c34153514580ea47c28a1c48f228a15b43cb9142a3e347c49964fd98a5a05947ec51fb82c60f6c0ed51f18db6451a8ecc287220d46f61368f029ddb09b4776518384da3ab28b5c5fb15c5451e03a9146a2b31eac24786aaa28f077490a50c98f6215fa846c7ab259141de894875f0e4e08527ffc15d1ffd411e37d875e9fa346f40364fc187fe0ff42f084bf007a09f417b816926493e6e1eb81909f1b08f48c64efd84fa0e3a77dc24725d93bde7e9875f0e5215b2750c03d2616005c02490c890270b7440941dd83ba3f9c457909904e245620eec08b03ba11748b94b8b807a0bdc5718ed30042079c80080d681b309f40b080d920150776043808b08ba121c0ee823504924c4475441dd8daa3bf45c5808b08ba09c401a84871d9a3a840ee85e107fe22bc84c914683bb117413881dd1c8641dc7628671006a121c1f5827d21b2036403684ab1d8e47c473d8161201507760ee806b002e09f476941dd806a121c143827d1da62b8c0ee85e122d645c2750c08b08ba2e2c1388efd1d9a19c401a8f8d1c863a847cd82710ce2117401a848707d609f416990d901b2003c1bb8fef06c211a425581351d8e47c473d4ea1806a3bec22e82930ce2327464f8035090e0fac7508ef71d8d3e36045845d04e23b3433880351f1a3e6e2f082989f1b2b8c77ec08b08ba3bf436a8ecc9dfb121c045845d04e23aa47ee88af21321a0c98d91469df717848b64ef7a3e239ec48f81909d43327464f891f222533861248ae2971711742f5c075200d117622e8e7f0bd5117636f85eb08ba10d47e84ae185a60f943704adf82b2074a2f5c5eb0dae2b7c22e82710ce63bda56fc6d50bd717ac56f867304e200d414c85e501163e6256fc5eb08ba1b7c0458fa08bd72b8456f8ce1224600d41388e010ce211740d282a91df6111c1f28ea104fa0f8c5cc8b8b04ae0e641e48ba90532227435985eb128a2ebc3f38bab066e1d42570cce115c209241f14ae184e2117433880350dbe0a642f68ae09c0319c440d4ce188ba09c46708efb07ca2b7c75081e9052619c40d282a9006a0b0c16382990bc2179486c919b1c0218ac2238ba916d62e6410f8abb072e0e745c687c5175d380656f8ea10ce2380277dc6711def00d414c85e501163e6a750c671006a46d414c4ce199c209c436f82490ce2117456f8035090e0fac16182990bc2436406c919b15c6022c7ca8e7320ee47c47c684e31d41380601a92cd094e09f414c85e125624abc16e92ce99c30a1c1388ce108ba022c36f8efc99c33f7443190e095c3022c77e49dd873a2aea4b3c1571c0111764b3808b08ba4aca4b3c45d011609c44b38adf13ba00d4995806f19c2337c13e918293bb00d477b496788ba1f1c34186e0925b14ac87d491f84fa4aba2dcc339208d117648f85b915be24b422e916f0836259c975492da2de463c974491f8daa16e4138892d13ba111448f853f0f8e2b842e591d90b4209f45d24ae18b7209c448f878715be00d484685e1260527763c38adf231e258c8918181052e47642d092dd01163a7a496c5b904e241dc48f82490f0e2b7c01a848707d619c48b693290bc2022c48e908d13ba2b8c735491f8b722b7c48f892d0daa2b82349c5ed0d252b863c38ae11df524b63c38035090e0fac338916d265217b47e0891d213204e40a289dd11a64d248ce89071d09247e2dc8279123e022c778491f8f0e00d424385b1098245a403091fa8c3b10e42118f6a8b73247c20d8adf0b72259c8b745b9923e106c56f848707d64bd4974916f25d61ec425389632246013486f84170ce2127c0b68181050e137430690e50b7224b430e88f90b561612975c43525d54ba621a92e8a5eb463c8b7491f8daa09c401a92fd15be247c2f0908d049209c497a8445260e0f8e1ed83e2a60f1f1c16182950592003c3e18b9922522ebc3e88baaa5eb2b7c25392cd12c6448c0c482c30526003c16e92af223143e68e290e4a11b09248cd92590586436248fc6d5123d389e963908d223d247e1388adf090e247c71392f521f1389e3e38adf006a121c8b685ed25ea389c9a4808b1de63bc477585a7266e137c48093071c954bd656f82c32245247e138891f268943e677d85ed1fba22bc45388ab213221ac42988cf25ea47649a685ab21f14d367b3933b1f014d163398035053217b477d51d981163e4a48fc2710f8e2b7c01a916d0bc217b448f91d91c4f389c9a251d9888a1f1c9a4934d0f622ebc8ec87bd0f8619b4380934f863618b248fc03522da17b433887c715be121c8c789632246062414387c326921ec48728baf12560b24332891f173e2f343eb9328a69b1f1c168801317322eac3e887d7175e41545d6534b8b5612c2713c5c51c4d4d160458ef29df7022c77d5337a692121c1f5934501164cec74288b50a564cda9a4c08b1de94d160458eea9c4f466c850818b0a5a12ac92c804909de165414a8e26a0cf21e4833445d893e1172965c78726513f4621c8f829c2b01d470a4adf80ea2b7a22ec7870ce2121c1f585a10a4a277422e891d07f24ad256fd2cb15be09c401a84870bca0ffc45790991fa12b7e03a8adf265b022c70f5105a20a4472989c5130ea94ad6338868aa36b17b42f291de9bdf37bc0a08de4a1f3) (ReplayFast.packedGroup 6 0x994306891912a2358411a803d041e084c17e903481b3021c6c38da70872040c0178591009a129c06c8da90b66130428e84dd0c3f437c329841881b3021c6c380ff1b4e10e40178c5d01b2187c6b085ed2689187e0b4804d259a0924571827d05ee191c2fb84cd0f522bb206ccd8707d6164407f86711b5603646999157114e3f747e08d6081b3361c62e80ff0ce203649998d6081b34b3430f928520120362313c43903b9176e2ed862681ff025407f454d8292362a07fc19101fe191479992df0a99191607f80871a32361c6d680fd0bca361c6d6843b1a32129c086844b1b4e2bac95790df0b471ccc806416b810e365a07fc0ff010e35846c38da708724d2207fc5910ce206440438d191b0e365c07e804d01fe36a40a484c70b4636ac08684d315ba4a840b540ff98ba31846d38439229234cc06c84dd01fe16ec36f8db281b30134253827d21be106432780d88b470fac97785a28b23121492f454d9b2e077479945418b5e12c20c8c645032210142a68541088e022c214849b080a1ab46a98d470c2227549ad847b123222ec45b8d551a8624c440488cf007a09fc70192bd0cea1b7435b8d590c921f3c60a45418a821534322808b0db635522a0c54d0c8a064467084290b2209c4214859108fe19c424d83ed1a8e353c017826f1a86092457185e107fe22bc45388ab2132150499c4ce18a9a10a432281910b2209c42c8826502d211fc6228c491a8e00bc1378d4304920bdc3238fc115c6133445585f71a9a1ea446792c707260f746ac45918ce2022c6a3802f261e0a646a185e119c11536322819107da352c75c80290846121c0ee8ecb0b2209fc7698ec913aa22d4454912d0a9a3f040ae8ec50a5239ea769c5910c8a3ae42118d4b03ba3b2c5f681908b2319142c84e0384ae49742ee82128c8b02543224647807a09f412482f70c8d22fe99288ba8def11a42b6464781ae00847694645a6b202540c886470cea191437b88bf1243121c99b48bf97da09f44908087005e108c24d83ed1b5a275445a88a9117e1534294815d1a652fb6124916a9243021c6d446f7884643bc37b9363005e108c0ee935b1b5a092436f8ae31b6617841ff892124c11bde6d481dd1f11191617b827d0846101435681690dee1eac36d8393088e0f7470184870a2e36cc30889d517da22ec2f088090c8a1d346d34e03805e108c7e088a710a640dc0438dac8def00bc211804521de3f044538853206e4d8c7e088af213205a417b827d007a07746308c5d1b5a09247698ae30042005c2f080d7256a1bdc3be8dab15db0e4c1eb8c168c8f191c9b946f7897e0ff46d39309114d16a623e91fd119a46aa2c8c6471d5106460c891730b2236b42178d191a9603f430884050d5a04342248da715da189438386f71b0e135c9574591832245cc70186db1b0e43bc6c384231a32352c202810d0b5211146d3852d2292447c95788a710a6164206cc24921b2036432990e89c074dc4124819122e634646a58da91b0e108c701900f1a6614e448392a12532002400b836b06de083a8b9d32d032245f48b99037116a22a404384871c864784761532da2fa064421181dd0db64d928bec0871d7206469b4808b22fa025420e847b1aa640dc45a88a92661036648f819101b145f604a936901161074356847b2659305e255917c97db09fc3d5915908d619e495886252066305460b8b770fae0b445f65369812a4da29b8d3710c8e02540459361083a11ec35680452216354c996c6df265930062478c00a6e34dc47549373810e35829b8c08b012a350a8cec47d23394d0621493412675275602289d4a6df24c48d9536d812a351a9b0d36126d73ae49b4c08b1a8d4d86043935f812a361a45cc49b09be4cec3d888b911f215fa323d35f26c24d9436d864722e636b2323c4230bd2184411e8647206d4d9e29c819302614d967659363810e36ba9b0d35f26c2108c0ee8d60a6c34d7c202916f269128be022849b145d4d7e9ac8eb8a6bb0fb4292917726754b2e24492caa6b73f9c8879036a4c31e1c95a44e58c2210bc11e85e70c8e498225bc42f008a08f425b84e4a6b3021c6c352bb867209022c8c4050b5234cc95d84ab120e064c26e855d0b213f860a690931fc247d29abc469026d484e1ed82812425497e246847f1b0d405633a81df2029438633a925f21c14d0645b9340a6ab09bc1388d5ca3b33fa48ec5353940607cc50a44f181da13c28ecd1d9224509860ef8260a6a300cc68a80371ab900ce01980311c913e5e137918c9eeb3dd47cb84211ec93dd620e84331ee906562558194a69b09bc70053498bda00ec9a2c26f22d94c3e01d930e9883310461f8326a29f453c20e84331b3d380e6a58d191b56380c6d4533788f6120c6d453319a1e447c6a645a98b52352a996cd571a1e4cb46a645a99a32365c6d58da70b524cc2996ce271ab14cae24a84931b9d23963a688e495bf060456f532987ca17240ed532592621ada98dc1f30c7e2282600c7ab18011ea63cd87a89ddb09c4776531186ce04d2813c6fd204d4c2e0b182f707114c1e26680a301a1153617b803d0a9901460b28050a607400438384d6a2ff45fc09a52fd8702035297ac24704860c9a2a6c3ff07fa178425f932483b344744568fdf1066131c41f809d0a9a05b40ec80b4a5930ffc1fe85e1097e4b22975c07b00ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc6389871f16792c36155917e96170ce48864b05960a2c2c3208b0c96172d2c3218b0a960b2c1459846f788be1bda611cc230a8a151c6134c23984615246164fa5812e36a25bfcb7f0a922e0a65bc50b0faa3e92231c45f08c616522c9c5930e9215e4590cc6d011232da117c29d213a0a7a095c3ad045e204a077c12b01dd26d60e2812e8ffb26d43fe927e93532d3c58d8b2303e245fa4d1c25916411ff64d1850b135113d64d2927b134e13e427a89b70ffa26b257fcdfd242a2bfa6fecdfd242a354a9acc46108de159a8bfc21d0b7139fe6ab81911a9130d68038b89810201f46a54b8583ca04d40e28b85025d2e1e3638d8e966b0d7473f8f44965f2cac59a8543165d2e1623492d0825f0ebc0974b778ada174a5a4c69d0c012d0e0e8914083331d141d88812825f04bc0cc4b4183a2044a582cb050c7e2cca581cb77160618cc320863d17112c0e58186370c762e1a581cb850c8630d2097d17f025d2c062a4854715292bfe0418dac8af32bfc2bc8b410afa2d222bcc57b0af22d0a57fcb0115fe15dc581429380960a4c0355261a4c2379a903d35915f72bec0489206a6b335c4783807b1c0946a6244848d1b15463658a8b1b0a862c4a113c3410215088e113822296cb11fc8d441e18056130c0f045758aea2d92232c46523194d26361829e8cff19fc23c50bd8f0e42f2500c5e9047a28029a2c48707fd222e2418df887f7222c8c988892132229c345854307f5140628385008447088c01347718ee21ef299ec4c10b6247b296fc3eb090645527edc43b03b939f602e84ad1fb537e60a192de9be317243cf856882eb37e473e81751be14cee1a48ef6a2c345844a1531f8bda179c7aa515f8cea457a978c42b25e13ab67568ebca5e716248ad52f1847a4bc27c6c02d1f191a4e01d8692a5b7126498f47018dea1c027a7c0e91d7f162c0ce4ead9e9e3ab42f48ebe9e9f17942f38ea68e031c043044d69a5c235a47a751fd8c8243d60f991de83c7120c0f14a938cea4bca34cc7970d321e945495063a66244cc8fa4ac5813a14a40158ac4a02314ac2074f2784de43d25efcbdf1e4d360e04e8039028240449234bdf8116360a3c7c63f03e64522376c22523f90f363c786ed0f250f2616e833f064d0c061e6830107912f0e3f39262977310b426f8bde96c31c5c8318c24825715c47d5812a96b32d645dc8b5b0afa2f0a5acd2db16b215dc5b052db8af215ec5dd51c9846e08fc8ef4bf58fa22fd289bc48f226d3f862458fe09f4f10c47d3424587da4722119c245046546ae23e91aaa4ef246496d50e9a59a43a20b8c39702e144b61f6912ca2d7099c93b5163869245aa050c0a122c50bbe39182ee8d6f0f7435b4033806a00ca2d9c4810b654b5e25592d6a5df03d49774c9d92323272671c2e119c524be24f892e9d6f058c75b46bd893e1af299cc67522ee275245dc9d50c224dbc45d53378ee211e2998c42d26754cb645a88a9224112de01684b69807137c2158c02958b130c562915303c12b1623e85af15894c96256806f212e446298fc42d26b94c561f69338a61310d498752f38c220a2c82152f1805a0114081881580b620547c6523d8e0e48f291dc6c12475180e34e860283ab07540eb834702214bbe2c49116a5bf00e40ec52d980c22caa967cba1175613e45d152c787261dbc1af4fe3829a3f8c84952b580f2378a953d129019d4a661129119053949d698a8212a4c71b0c1dd87bea0771cb481d8608a4c301e472a4f039c1e01e46c5427384e609dc781525fa27a0a7a92ed2331b16130c68a5233898a130468e520d858e43428fec3b924192fd63e487cf17e9394e7848f29098e394a574cd85008e33e2363cae90bca17a46b545db858e4cf229ec6c70462176a07fc53d01fd44de3cf9136a3d34a840c9853900964be403851ad89164b622e1c48f0b8545f606f851b249a48ca8b9c2ed02a2212443f516b8ff6196c3ae422d845a009a3fec7fd0ebd45263eb89c685df0cbc05782eea1a71cfc2ea931e9f4f11ec8694fa3807a0bdc10b40eb81d203ac036412b82563e942cf8f82825716842d58f7881df3eac7d38f7b0b6a3e8a05ec32123d1029e077812b017a029a89ecfef077201b2874c4a7259d31ce394875e98c70b8434189190e0a1bec16f82dd07b6338413e81670f5a0e2a170c08b05c12f962338fee882f013425384168e172f9412c904285c340dc6398081186e437c21a90e901521bec185870b06320b7463184d702224abc2258445201e00fc17050e998e6437c48c8c3b02c640d286fc097189d40de0458c52a06b0b7c16e83db05020e22576c28115d9403e13f82490bf6003a7e0c7ab154d23ae11c88ea85c3017417082e307e649d2322c15b0c893b4e33b848f2359338616f82dd07b609f41c446b785be0b7414086b6988b0a9c1694aed85be0b743d5816707212bae488887c95bb18a43654951891e05a43d5852d0ad91aa63548608923302540458c44916f44f48f246b78f420e2a32bc435085232ea29cc5392531193e0b086448c93195c20c46458a664a9a2d9c48b090e3d0228ec43f087a36e21aec435087e10f47a742fd809a129c1f9805d21be498c97940d9812a03620b5c43503b903660c880d902d503fe050835d25e10366043804d094e03fc33886830d5a16446c380d91b5a112c856841724c6) (ReplayFast.packedGroup 6 0x1b5436682e385c632c457e800119550b8e04b807f19060004660427585be0b8c2918529246e32520ccc19904e7313c0458cb08333066404890de8333022462e412b8b1e0ef407a87c10e0613ca089c3a501be220a062c5b50b6e3ae205cc34102260f6c0cc834102220bdc05c865f04a102e692581c507b6118c5a1837506ee0de41398b5f1612018405c87450b2502e61bb837516860de4925846307b609cc5af8b0904ea0ae41a0811105ee02e41368ed881730dd41a08111017203141b083db07be0ddc5a183792496118c1398b5f161209d415c8bdf136a018417b87fd03321cd427a85b10256268a139c27306f20ddc1ba8b4307b6492c231834102220bdc0cc83cf161209d415c865d24e109ce92583db08c62d0c1bb8379137209cc1e749b986f20ddc5a1846307b6492c5af827384ea015c13943cf9f4a35e204cc3cf013120f613582711ae11ff63fe927f137220f45058a0f0a162862585c3f508c215ac26c49a3962a268c59340838106343c9758de081072c2c67780831a312c2e975808f1bc92c1e3bd8a7e95cf445430449a9875a0b241f3495d8672143c3218754907b20f46b282671af120f6134826d1db51d3e2f58c3482570eb409590a48a9b1d3c6a3854d1a29052641e81491a6e347409d8d4e902712ac23946b59a5e362c0a18d148333492c0cc45c1a3360a821e7d26b1932024464f427392ba2cba113caf51ad106662e0819904e6089c9af8c35079e0002113c273044e0bdc2e08199160e26a2139c22706ea0ddc13982f70b8206641bc81d107b62c2435a8b131ffa2b9c40980010d123642583cd551a8e2c162f68d4295cf31d462685ed18a926a61bc837704e62d0c35a4273844e1704231819913520dd41bb82f706c20de40e883db038a0f7c6bc81e5225209cc58349a99b5202546a749599b8a362c2f68d64844f0d04113810e8293052481f8d0e8293052409f8d0c90270ae4157827512b20eb4112881292b32e0c5914227844e06641ba837706f20d040e883db07be256458482dd04d62c6c573495987b6089c2e0846312b209ac6bc495987be07442e08b0f08c60dd41bb836106f2362c6e491291b6a48cc9188ba1164a2eca113c5c108c606641ba837706f2089c0e88959161237124acc3d107b60ddc1bc895892bb25742a48545181525765fe854717f1256663a8dc51b22348c6bf8813098e0ae41578275044a2e0c58f474f8e9e39740a38eba8e9f052c0a68e408b832d0c2e0471f92861d522e0c37706ea0de44d48b09136a2c3c1b0871f174e2f1c5d98b93178a2ef458b87d50e36143c0da84af100e170447f895c8e3f0ddc1ba837913522c244da8b0f06c20d0416e8b05174a2c445c68ba1175a2eac3b4871f0faa142c3c6895912a62514447874f16160d643188b6b16aa2ea41d78fba960b0ddc1ba837913522c244da846306c20d0416e8b05164a0fe458c83db1d76023c7a04b1988c62c62592cb0917622edc5c78bb50a2a1f5438c91d7128a25644034b19968a3c2a582c6330c7a190458c8bb5177e2f245b683f9036a3eec1e88eba935326d4587819906ea0ddc1b0837916b61ad40308b2f164a0fe459889a905a22c124d4c2a900c22cbc35a92670d122d1c5a7851513512cc60308b2507f22d724d4cb3105a20b244d48274964b2ce459f8b25167a14545a5863d0ec24a448eb4b5d84e23c440488f4696b7118c0cc8b5b03d22d725adc46303322e440448b5a96ff021c6134b5f81122d7a4dac72b068226d2587c341161e1cac4dacb7f0ebd0f3e1ed8341021602e41e7837706c20b7461a89b51026312404a8c60936b0c8c5c28293136a067425592d097230f6c1a0810b05ee118c75580871ac92e0e5c18bdd0a8a2f6a5c1c5490a8e2f625c0ccc30122315258dc0011ff92b9e6568f0715ce4c943734b0f88c60dd41bb837906822c3c58d8b4102262c241ed8d7916bf022c78e4b1b961e2c6a5aec27923792d6e1388f2e96370d0458d811296af01dc6ff46b598461ad258dc19916270f6c1a0811105ee3b72587d35d08c606641ba837706c20de41a082a9228207440e2811105ee079458382730572489c13a4b0796122c3c5838b5b16ae2d7c65b8b5c961f2e5c5c88b8f196e2e52584d18d16124a4c5e04b098a92151c5d84b07960e04645898b19162a32dc58d4b07811234da13ac2751612151c2a18b0684eb2e045c18545161d09ce1398274a6bb0d045bfc3df022509d66e282751ac92c265bf8b08a52715145db526b811a023c659447788ee49aa77fceff252636ea3acc7591a852d661358edc969b453c6c74b219d7a051c72f457984d23b72231cb4306ee0de4925856881333124628809918c106665a6819906f20dd41bb914103a20f6c0e283d108c6204c3a48b210af22d640308c51012e31825a6c341169a0f6c08952d186464b425a6c37906ea4274235837706c20d0408880c501724d744da804b16994d7623584731ff949c66be823d1ab5485668e8e69012239525a6c31b06462d3254fcd1b153e36d284ec46108e21aaa5a6c05d214a3fba239c04b00d9118e235846308e616525a2c0911e812cee0e887ff07cd1ad65a68b3b0a862d121acc3a106b115ee2bd83a90d69002e4d8800b004d267e4cf89a1004d30b62339270984f309c044808b1d61309e6a280971a952d2e59c87d51679)) (q (ReplayFast.packedGroup 6 0xc147528bb115e12ece0f9805315e20d1c0e88fad181a3b647db84ff180d0b065f081f3183618fc160805315e20744606837d138e1f5460e42c1983618fc16083ad17c207cc182805315e12ec60f9863f0e260ce4591c10301fa41043aa4305868e2c8c1f3430386060c141e14bad86563b445f0494786e22f9a1dac2ab0769231e39391628c370ccc2ea821f03e61c84175887710fa24344848861128e186c2f985f104822cbc338849b090a0adc45988c70d21054687e8151109222525d4c741061223842734b619c72051c69b415382a2051c0a94a9f953e051c5b0417b823205ea46bc8d700e52e9e197819e9747152471c4b9f816202b44ba4b9d932226640f989b0973741940a38d47027634ba5cbc73f0442044a5cac71720392e4e06f924c972319742214b8f8fb21f6c15e8c1d1836415c5be4b8d9eae4c7c7724b85890a0fac8ba4b59808a040402d481b807619cc137881a8af32d642bc893f1ad52d6e3598f3096ab2d6c5aa4b83810e2c22464c439228922fe3d082f70506495242ac225119107ee2e4928e83f3184445f89d4828f051c04581411d29051e03a808b028e050458480891d1207e474d86db1d3a117474641f9828e0504584808b015237bc0448e8907b61bec5c1803102722e14749804d21d2448c9618ff5050e3a7c33a8b8f1d0a09b411e81df220e219c42a81fb03f2179c1728e9d05022e325c7c3db04fa0bc45c64b85811605045c78e9f13aa22d44548b851d192e3e31784050892011422080890116050474480a91bde04040a38b0900623dcc8c2915b1d324cc426f8061117a2e8c125827d00b608f47424b8d87124b4c3cd835e970b121c8f04b83829a022c0a08e9696db30c461987d717ed2d8673a81451c6d2d7605882ec96b72d6c5ce87c917352d6e3e887cd17952d565e78b9f0fae2f325a7d2fd01a11a3e339826f0d1d2d2e3cc828321392d1e1418fa2968b0cc45b04b438e5e134259fc47108de1dec53b8a7f0f921cac53947998f321e9c53f4b3d8a4a1e1c89f4b3986360c3412a458d8b1a48fa598c2210d6618620bdc3a1210a05ec4278894965f08741588240964f138c0c0801500d52c96219881a96471f1c4e343fb87d611f41fd41e1813a078258fc2c31fdd2c663b4835894330d14112824c8eb3309c5bf80951ae9133650c87588147028c01e816905ee133406b4b17868a26a2589c61118292c3e998913322052c26694808b1cf52bf6022910a95eb00d40a2852923d92bb6225922e943309c48c14a0f9c523f9a4dcc337136b06ac8db49a38a0e06c48d848f9866e1c540d68c0f107320e483a475d86921d72468c3b121990ee638a84b3125103ce1dc80f291930ee497f48b98e3a0baa3fec72915911abe177883916f1115e395834305fd03de389851b0ea903c607b80f0881b137c22d845108ae10942d287fd11f215fc3579205231610323fec42508a2234490246578b4e195a385c497092a342237dc27514311ade1708cc0862b156c2684275862a0b84812831505c2317418a82e119ae10e40178ce304e6484435b8ceb0df649dc5768cd904ea4cf237dc281027240d49558c9d0f56052c66c444d8cea126c46443198a564ce218ac3150df649dc62e4315890a09cc48c845d086a19cc3858c4b07d60c5c18a830b06320b7c16e827d19c20f6c09c816702c605641c58c67187631043be844c8e1719cc21a802f2665113622691048e1309bc9844705851e4bea37fc48704da4b0237dc2731982117462e4657885a22e2231c1811ee509d613a852519b90b8e0e4806c8533066414c82e308c61a0c1708ca904da3172231c2e319c60a6423182711895118e14c826f19c50b8e14c82e30dbe1b6c6718c630cad0b8e23186d10dfe0b8a231c6fb0e0a118c36b8c628df7338c66f8ccb02d631ba231c7050ffa338c14c82650e121bec16e87050c021c2c9ad816b08c6315c25392b08e1709c4629470599c60a6432bc27118b90b8e14c82df0d061b441708cc119ce337c21d8c5d05c63344225841720450b8e33a84050c22111c385429985c606644d1829905c2338c36d82810dfe337c3828af5088e3f2432b47058532338c0cc89b905c61b6c37f8681809a129c99746578532158e1708cd08aaf12ac2e2818b21690a6614c81991372268c2ab856314320644211845d261e312a2b1ccd11976329c32b930e8aaf06644dc89b50dbe1a0c02e82e30e121c1437d82df05ba0fcc253912305920b0c340838b07121eb42b185568c3f129c026861e853306644d189b9136a0b741248a0f05322bf489182c3001e48ec32e841695fb286422e8c56853306644da89a31372283c124867105ba101450c845d18ba195c01782990bc2003c16183e2943340dc66049b58d0606644d182e30dc226d463f8671206e07748568c6e936b26d46604a0f81b23272505c63521e926e62319024936b268c0cc86dd19be4cfc67149a385c6339c3fec08b18ed1e3635287c914e9164e44d83008b1f42dc15f44f58a8e1e321e7c637158d0b8e1e786d70d9e0b8a1e7c3cf055206621e7c4f5196213d41e786d119be338c33990ad198113d61e787090e0a0c5c18a891905c21a0c3758463230a12b47fa8f73052e1f0402681810c521b2c33782e108fe022c63d8c6f18d6315c61f843f09264d2c12288ca88c702040458c36879f) (ReplayFast.packedGroup 6 0xdb405d8bd684530a7460d825b18261c4c1168baf01d62fc40d2876117c208a439b873117fe30743eb86890602227444d8945120a1ac43c98af10a92186a114c76117c20cfc14e8c1b045a2ebc0758bf1034a0bfc0548163166e01841148be706da30743eb8301113a226c41d8847130605542a48bfe845308b45d7876117c20cfc17f8163166e0184054829d1836096c609871317e20cdc07581a5072e0f0c44e889b128a20ec4238983029e2ffc08c8b69038e2bc4989862f0c62306411482528ec3096c6098bf1053a306c19b822d175e03ac0d28fb103ea21e444d83c307320e6c5eb8b69058e070c59b80611ab5096e5f8829d18360cdc07581a50f1e227443d894704b62f8438b82ed0152197c3b081cd03862bc45b4907517fe1ccc2ae923d018e46843018c1c8ec32fc412d8be1053a306c38b833701d608b45d7878f113a21ec1768b3701622ffc054889b108e06941c9876109a5268e1a580e781ce044212dc29d18362fc41168baf01d61e3c44e887b128e226c423883b128a0cdc0d292890152058c59b806102aa053c4c18bff0e2a152460e836d17ce04645b481c715e24c4c317869d04b5260e5f88337034a2bbc57881d30a024bbc603425b975e06943c7889b108e4a24054833f02c62cdc0308155029e14a45d7859b0f1e227443d894713062a342ed8bd71dfe09bc6e9874d04b6376c2e38dcd0b5236ba4c1ca8d1ac635ac6ad91df0e9a4a9436b8d6d1ac212545b2494783d208242368be08ec314fc2af855b166e2ffc030871502aa2d743b0478f866e069418083c30f8e1f5c1cc8c1d17ae197c34e82c70dd51d865f086c581524a2214ec29d0ff2004a302c76f17cd0a7611680eb034a415c6068baf17e230743ec8301113a226c43d8905053a2bdc609429d8fb23ec43b0868917c22f9c1e6854706d62cda116c0eb17e20694166822d181a0a7460d83370fb62f7c400838317c20c1444e887b128a1e3c8a5910d09fe2ffc603872f096a0b3412881e9226202a426b43058c0a251a14ec22d181a0b340758bf1034a415c3338c1d0fb22eb41828be10602227443d88b903d20942116cbf1045a0cac19b8be1053a306a116c2cd01d62fc40d2822d17c2080c1c18c1d053a306c3eb8bdf0b921b145ff898315e207340e38b3716d226e444c8369111e2c645f349838fae1ac4289894d1e5240e42a48605166e0dbc5f346c597e22bbc578836907022f9c59b81d3072e4bbc4d18c06853b1fe4828422d845a1c7438b8c1d20ae306a116c2cd01d62fc40d2822d183a0a743e387f90b920c0460d889d10f6251417680a90d8a134c5ff46c58d622d74578861b839a2cda14ecbdf0fae004c60d422d8fe61a941c38371166e2f9c1cb822c81d72fc415d8baf057a2df415a8bd7053a03ac3e38b8f181a186c19f8be106962bc41a68c1b0e2e1f5c60e86a50d8a21e44a1887f101a0aa40d28387166e074c0558501180e4bbc5ff93130c5e1baa362c2ed01560e1c59b461b97e20af45be82b517ae0aec5d7829d01d60894154861b128621e4362824f03d208141018c1317c2217639082ea8d8b199c32f8c1b18261f5c3898c1d07062f8417581e90499186e5f882bd16fa0ad45eb82bb175e0a740758b8f181a1f1c154861b0cce197c32a8c1b18321f5c60e837117ce1b141c18be08d8b18bc60986a50baa1b145ff855b1fee487a362c7130eaa06949898af1039a071c59b8b6902322d74058917310fa130448485f303d20a1230dcbf1057a2df415a8bd705762ebc14e80eb0f8e0aa40098c1b0fae307435286ea853b0ca436240eb81d622744a2887b17e20ad45eb82bd16fa089415d8baf0552186c578885d06220c3419f834d17c2306c90b86b1229630345ff8507180e4bbc25a84ef03a6494414e485d8f1e0894127820310b91e3e31786670cbe306c60987130ea1186e15a8bd7057a2df411282bb175e0aa41a5861b0f1d21765f0861b8c36306c82b8667183a093c0f488b88f1f2f84101824c8c373094236862f03d2093a075cbf1056a2f5c15e8b7d05762ebc0d2861b06961b1430280eb17cd1b16195833717c2306c10186670bb503ae15e8b7d06960ad45eb822505762ebc15483b306d20dbc14f829d17c22cdc362832b136a03ac5b4902703020d7a30dcbf1056a2f5c15e8b7d044a0aec5d782a9034a2bc419a860517ce0ecc1b8829f053a3074360841706d20dbc56f8be1166e074c1af80ab0316061c3818ba709e6409c43f8c07069a20342808c1a8c0b0e5c1e344d5856a0e641e543058cce3b42116c3c3113a21ec1768b5d01522ffc2ad8604818f141c26a84b5180d02ee12c8be6809f0cc45478a8b2296443428c84ff17fe2bc4603898321161d2407684b5018e02ec0278327045a4602181c39907890b0660d8be10f1e30740f9871306720bac43c889b05822ebc1b8838717ce2cdc1cb82bd03660f0a160cc1b0c7e2f840f9878f0c36306419c871305d621f44308b2f17ae1b04118887911360adc16092bb060606945918af124560a7a160c2c117e22f840f98c1b0c7e1c4c2f08339046a0bac43e887910c2226c95d8b2f06062f5c161800f010e02546b042c197c207cc60d863f06720b045eb821d0482217443c846c85832f842f08235060a0b040074305875a07cc60d863f0bc208d48ef866d05320b243a382311766))) (q (q (ReplayFast.packedGroup 6 0x21be140847108c20a643cc86ab07ee181c393873507e61b44312844310dd251e50d8a170c72278249bcae90cea0a3c308823690df28244f58a87147a2a0c31c81ef23bd094e140847108c21b6c14c87990d560fcc1fb86d10c4a0aa43418025002207a442391dd04a623cc2238a0913d62a1c541827b043e18e4437885f257523ce1f9822684a70fcc1fb862504a523be4f487d713f1215656887d714e1094e1f98447044e27ac5438a830c72094a423c31907e6414c168883b888e089c2deca65150e1f5c54440c5818a3d042de8eba90030fcc7a084291e6d1e4e02c898a8eaf11841fb83f50f5238aa2acc46f0ab11666237846724f6166218cc3190ec21d5a3c7c73104291e2e00c8467163d1d8604580951ab11d5e18c8db3010e3b3a362c55d0d63030c269467d8bf62d2a18cc319076b0ed47a543198cfa1ac423d867f17be0fa400c846707e61b146eb8da509220204685806d23363fd40c08dd11bba0c646a046c581161ac233ec62f0cfe2f7c358867d0d8a451437ec0811a151bbe39b84d68d8b1ac433e867f0df62f7c01280110032119c0368fef030e0a1c36282c3058e1bbc87386fd246a084c1a0865d12f6014c4f546fd9f3e117497d8d6e8ddf33b40b58c7c8d8b19fc36d8bde8d633e0c6d983f31ed20fd400c841f0d8a18bc22180750d623892362c3f31ed2107c6d9867f17be0fd400c9145088a1ac68cd93231f2919fe04480971b6519f61f9867d1e7a10947a9467d883a10c47b8461b952a2a7428cc3f507e6146427f897d245a2a42302c4ab00ba14dc33f4603862241fa2eccd331a32050c6d4459382b2241a2acc02302620dbc09b450982b206148e944f58aca032c2b544d5812e35f225ad05323b90f364ea8d9c878b23cc89243b5811636521cac49326950dae0a390731cb90c1e24188ee860b022478e430381123c1a16fc5af17f10b1629a925285831314734429d88823cfa12dcf130512384a129c08b1e8908e66af8d61084a358a11bc49b20f508b61a5885484531c443b384f4844702bc5d34211868a0b44843420d8fda476a103c7270c0108061388e6e83ff1ccc98141bd946a1f5c51941b78fc20a8a0b8c2990e662e4426885590cf903b607680e90b3103ce1d783ad00e103ae38a9312819b0eb416283e6818f1c740f782eb234a0ed205fc32f01561c7449b40bb89f603845bc404f817e2ebc0278be1070602fc5d78c1b009e2f8405d8943120a2fc460687db183a1c441b4838117ce2cdc2a38806817f306c0278be10176253481c8943120a211c5f88c0d0fb60cdc05f8c1d0e22031c59b836b17ce0e5c3b483c504d61e2a063c1b70a8e0c041e682b704ee1a245be81550d8a304a05fc385166e06dc15d830081772fc460687db066e2a3c545910d17fe02ec5788519037a1d4c3ab87130c5e304c0638b7d25120cfc10480bf019a088c12940c7866e1d4c3898c130e2230743ab862f0dde1cdc16e873b0c7230643a3923b0bb22f5c3019005041603845d78c07096a0964302870c81772fc419b8c0d0fb644345ff8a8f15160d0457780c901762df43ef80c7182502ee5f883370fb644345ff80c92512304c389875309fe02ec603404f98362fc460687db066e05c4027910d17fd013e60d8c0d17e21f6c0b8914b09fe301c0798af10e2e0cdc02780eb16fa02ec05480c305da2cdc43c81b70b2502ee1a580ed0176043a075cc1b184a18bc38b82e5066e0b0431c8c1318321ccc2ec923b17ae0c0c44e887b05d607a4303404f98362fc460680f315e21f6c0b8914b09fe301c6128717066e03ac43c889b037e013a075c2eb05da08e40548fb916f9013e5f887db066e0f1c5f8839717ce0b7c1ca80f315e21f6c07582bd009e0d2c5be417198362fc460680f315e21f6c19b894d207205c459b81b7136a0c041e38b69072a0e641cb80e917ae2f9c16f80eb057a0aec5be8baf060a08941a5880119460c9a0b8c94d2072306c3ed8171037e0c020b8cc1b066e253481c87db037e0f1c1cb8be706de0aec5d740f38e2e1f6c19b9217037a250c4a6887920720bac1768301078e07a405582a9072e2cdc5f3823706de2df45d782511f62197c60940e7a0721352063c201041a039a05dc0eb17e206945478a8b045a2ebc14e8c1b066e02ec60687db01e62f8406381db060222744a2910d17fe2bbc06481ff040e268a079c7db066e1c5c180889d10f625147d882ed221a1d4c60980a917fe13fc399900d180d031e14e8c1b17e208b45d781a5018e0e140608c1d2512304c344836b02e22f9a063c29d18362fc405d8c0d0fb60cdc07581a515e21464180889d070a25142848c1c81770a7460d822d175e03ac5f881a504b6304c05d81cd03862bc45b480df07360cdc1e1889d10f620ec7d88be101e6031c8d083851839031e2898bff0e6e157406340f38152032c082851317fd02ee114825b17e20a7460d8337045a2ebc07586fb034a2cdc03080bb06020f0c3eb8395060e0e641cd8397183a2f5c5b48be7058e071c6288af106da2f845ca80ab0e9a344c6be92a3042102ee0f48c13066e2a3c545889d1132227c44d887b128a223c43888471f6209ec5f086830d120cfc0ff8207183a1fcc05d921f0dfa1d943b78be704b20d645eb8b69044a03ca05dcc130d1230743898bff017617943aa84c1098a055205dcd71058e) (ReplayFast.packedGroup 6 0x140c27342ab86321d744df8667177e0aac50c8a2395b21f3456b42ab825e21d44df875d0d9a0aaa4dfc875023a1d74127868306320fdc1f989e913f62a344c387d90d9227c44fb86cd0cca498c32d921d12d227ac37a89f5137e15c42c38ac90e3217544f7896f0bde102407285051206404c2734875823a1d7409783190032119c43a89e913c6288c4fd89870fb227c4366921d04b5288e18c812f0eba047443a8bbd0e86288a5dec9e313d200642338a8d13f21f6c3e889f113fa3ef4366825b80e6096a3c6ca730f1a29da50cc7d70fa21a9456d4875823a1d7418c8875144e28643338ae894330c6450c8a370e8a288e14c879894331f443338a3290eb04743ae812f063221d4511866707ee0fcc50c8a7705321b34836879914e21acc6674a238d061d1435b4a1994461f4414c86a50f32286450d4a2385321a943cc8a1f14330ab4656495b877a0a8a43ac11d0eba04bc18c801908ce1b34333825b00e60a2c2c78ad70fb61f4455e921d15b5163e18c8b230fae1f3490e8ad885170c6453a8a730f921f5453b921d14d5096e12d828f0516381215fc0671c0904763ae895b177a2efc13283bf025e11bc1f4802307e60a0c1bd8363026a163c76a8edf1d02357450c86cd1dd20a2c33a849b057e288c4cb8875023a3b8424088888b1f008c3ae895b177a2efc1b1846f06f604d41418265025e0fcc2c78f051d0e077c50c86cd1e262f043148e049783126c33a8047051e3f0c5118119132d163e3ae895b177a2efc1328345077e04bc00c846717820f9c06683af00e61b342c74bc18d9a2f025e1c1c9044a08ba5e0c3d1177e09941df90d10c52163e2c78d9300f2384a2c7d16b0516163a5dfc65f21392ef609782990f322e065c08cac8d6f1adc3cc495b804a00444ad82990d4a1a744f089f504260de44f281f5176f32943cc499186161e624adc75d049e04bc18c83f707e627ec366895b13f21f243ea89fd13e20ec43df87c3243a1d943ba85710b0e26fc4f389ef05ae03944c8830f06520d1c19e862d12de27944fb850721b625045cb829f13c5264684381a5039e05ec4c8495b8eba27ec127868308e21184328865b13ee1aac4fa85d50e3217bc484895b06920dec1b1899113ce1da43c8854918e627b25dac7d514d52c8e3eb87d915712bbe4c487d712f11d76127812f1e1e025c7a2462980322f92213c22714c90aae1dd90d0849f04bc3178aef0c52093c352869d084e0fdc012801107e62b445638a1b0c4a41a436089f9042628cc0f882ab1da9109e127829915de18bc097875d0c7e109c3a28798963f1afc31244278d3a1a9414c8319163e1f444d9842713ee176c61686e88bb70d14012801106f2085c2ed4b1f87ee0fcc56a906913f926ce1fb83f314e241a44f4475d8d3a0a6456184278e8e1e62127c62915de18bc18c83f707e6093c3ae86250d7e109c59186410c862b1a213c3f30c5e0fdc0978aef0c52093c3ae86250d821a844d98a3314360aac7828f07084e4c7454349b387e618bc1fb8aef0c52093c3ae86250d7e0c643218b228ebb0fcc568863f0c862b0c5c88a82849f18a4577862f025e0c643ae8ad110aa2b4c4fb874d0f921f541a28ad5156e421c0e789b3049e1a8450b80611b11093e18c862f0c521d745778ad115a61f2456a874513ee215414c812f1696093c374475d87ee0fcc3ae862495570fdc1f98ac320d227d23aec3f707e641a435f89f913f61f244fe46298c5e0fdc1f9875d0c520c3c3b149b18022008c06b8a99148e26c41b580b11a29261e4fd87cd13f91d763a182990f3218bc577831915a61d7456a87cd1ff629c23aecaef15a618bc097801908ce261c538875d0dea2f0c58f4987a066292438e831900220fd401183f306561f6455b8ff314da261c06a8a9b20ea02bc43f8e4f101a0f0405d8aab1767161c2754bb18e8a2ebe3b68a7e96d329cc3188a6e95df2bbc31783f316d2110c1e74bad947a22e619588b88c672b2c3198a88971f286c3188a14849f04bc1a2824f00de481a5bcc47108ce24de108834513521b2a1e7c937079e2a0249bc633126d2da60098aef0c5e0fcc5b4863513452da631789f50c664c744f54aef8c5e04bc18c801908ce1a8434e8aef15162da44fd89f90f9227f437492070d863fba5b4c62f07e62d96221863a962f02bc724463b8c7218ec5434aef95de414c34e86a1025e00642338b1f0d862c5c5a6cf07166f022c6b84b17863200642338b3715ae286c56c8afb05761f2c0368a731572072458b4b378c5e0c641f986371647111c5784b1f9fde481a578ca8715121f245474aef8c5e04bc3744ae9837a289a546c8ef13f52a2e1fb80250022477439386069373111c54149a38c76110c5404983888627aa49bc631150d21be829820e84a70964519412f8db60c641298ccd025e1b44667412f87e632f43a28743064a1d1c2378467004618445688ad50f921f443d88ad314e233241ed836706fe42bc0c8812e84a70a0436d831908e211841fb801908ce0fcc14c86d10f32189435582530c0e1c9c43782c705a23fbc4c1885520e20fcc49b89a30c223ccc03d8e0a93473d2403d8e1290ab2154569493787e636146c9893719f1260e1f983f70c4a26e44c189a3143618dc50b49b987e641bc5a6486f87e6089c43749a384da36142138d8693070fcc77084271dbd)) (q (ReplayFast.packedGroup 6 0x1e1c3948e5d015e269258fcafb136e26c40628319004a00447f987ef159226ec39392670cce1e1c10a8b9d1dc92bee4d8811d133a031418c846f004a004400c846700460cdc3eb87db0fa226ec4d689bd0fc646fc7de876d24ce4164397873100e6265c098898f0016035c4cc8afb1617019c8034afb873206948d482b500ce0f0c67c8ded1c1e378c44e852910f63ec47f149b1823a267418c83f707ea1e3c4d889b70fa226f4566c745118d26c608e899d0f1e240e1fb83f50e86231e14c87a88f1f0c64237846100220fd401189bb0ada1f5c4db87fd22521ca43c6c0cf09ad1d76237872916151cae64687a88d6f0094008872d0f1d10969aa84248c53092491a411d8c520474062831908de004401186b70e5626a41a3833d0eba0dec1b1837d026a033c5cd89bb136e1f2437389bc8ebb047439589a9067a0d1c18980c50c521adc14c83190eae286c3ae8a1d0f92287c373c6c30dcd1d761fb801107ea008c3ae472b8032119c7f7872a8ebb0dfc3d48995019e1532395c11d240e1ade00c8467059208ca314c11d0032119c1a489a904673fbc3a7411d8c52031411982cf004a047432d80110cce405a314c11d0466199c33280c507b61d5c4f08057141108ce062926705320c6411986b707b61d5c314872a8eaf20f4933472b87a2031418c83f700220fd40118a1b142226543e787d5143e28743a291af0eda0de43d48dfb0f5a04bc39780d684670b3c062811d06321b9c314802306f611bc1b1813506fa0dd41e882cf0532118400880190bde15ac39587450d8604bc14280cf04663eb208ec0c5023a0f6c375472b937626dc3ea89ac8d6f0f6c1bd837f039e20f450d8a1d0faa284208ec0c51ff60474375837b06ee499c00c846705920b447f7824f246a4d5450d89e1142a18fc838411d818a499c7fd802500221adc16782d1049e047410993551436278431f8a148d6f0314375411d9eb6363c08e827113291ad62c5902e823b04746c7462985c6481a212cd9104da3b9a1b5c3f707e62c7a1b4c9fb15122b2c8fe8a4c849f0fdc0128011022a180417c820e825f0dac35a411d9d7a332c6668b21027a052c7488f5501fe1d5c2678a7e818b1d740628afb0849031608e80c50d9a093c09783690c520eb486589a886d30c641b482e30bdf17bc35b8abf0f922af235bc7cf0faa2b6a2f7cad715b21f2c55c42e38032119c17143698032466c99a411d8532093c08e82350d4a1a74566837916962eda077c3ad045d031614c87430f32093c463874305320c64238846f08c2004401186ab06d229fc394872b01de0dec1b181352676035c2e980c5029226b2077c023049e231c23884610d560d8c237837b026a0a643a1836914fe1cac394933b13620d2408e82350022009483b8665084a00642338afb00da466c0e480ef14862f6c53e4369849e231c23884610d560d243668425025e11bc00c83630ef6421c99a919b15f5096e39784d8849f047435b836914e60ce439d831917ae1e345ec824f025e1a0c35286a10d9a29d4537828b0faa1c444e58a6b04b624b4931896914e21dd42c3821f0baa294453485ef05ae2f2a12dc01908ce096c513436997b22f5c14186b7023a093c341831907e61d0c14c86a50d4219943288a7514de299453885d517b61c642f78a3b12060da41c08b3f121a223c528899d21e22c6420489cb025629a25edc3f303e63b7c2148ee097b32f5c141811d239210925ebc4250d6e04745e7c2b9140d2b36012801115992f2e1d0890901ca221a4c8c4450cd924b61fb83f30d823ed2212c6b7023a093c0978f0f084a264484e86cd1e263c1c5e58bd714de07cc51d826508de008c4968369070235c47578bcf13392f5e5e5812f049e3c3c21289911e0e1b34789909d04ca047411a846f004624b41ba837b06c635c47578b9d179f04d409e8e86979704bc2128991213a0a0c76a4b4ba6a607bc0f88a46932304bc6558cad0f3110964c8812f08492646097824f1e1e17ec76a89910d4228241368d70932304bc127865d1e1d1ade127812f06320efc35b89911e1e2d2c5e484259e0e0fcc2128f049793197432d85bc969726440978bc90d6e4274132824f1e1e1b347898f07125b0fcc782849b195a32ac5a58d711daa19d424081df07d20064233807b1c0a01b47f7919b03020a1c786892d1d0d2f2609789911d5e35c40478f06884b10947844bc78f262a225e2cbc515b61f4c55e4bc58fb21f3455f4bc1876e413250cc7d90fb62b5a4dfcb2315ae1f6c55e4991857a047235bc11d025e1a0c35b82bd195921d627c8aa4855727c43e991bf13f90476155811d0e8626447e9411d855621d48df83190d06093c3ae811d14320aac35283f710ea0fcc3668fb5137e27e43348a8715a20a643cc83f30e9232f42048aac977b01940be49bf87ea0cdc3e889fd159e287c56a86690e26175454785ef121623f440789431f6226fc3aa8a4f131a143c49e8aa294331a74155411d855604743ae824f13d2199c539868307ee0fd41f9869d0cd241b45378a6514e21c4c2ea85ef11fa250c4df8979245a29a420485031e6926fe19d80f6862b1cbc18a42ab90ea04743ae824f0d060c641fb83f3137e2efc33386cd0cbe19a483685bd10aa0aac539878d14de29d414589690e3217543ea89cb0ae217bc53589030b0e404c534840901ca) (q (ReplayFast.packedGroup 6 0x7b417c82090c0227a45e48757055218bc0f49267054a19343c18a7314e21f5410f8a6b0b7215742878a6683db29d418c802500220e2c107905314e61f245e08a7682430fdc91183850c521d5a08fc389023a0094008824f023e29d41c2838702421f8c1074121823a047c53a80c5070e1094503411f823a031418c8207023e04545378b8d0f0e499a08fc319018a081c423811d023e2494537866713d207cc0f885fc823f0c640628207108e200408e83f707d20fcc53987c924ce29dc3c3834d20da19a432f8a7114ca29bc204840708161a24342868714d2281c095838106de15644e58a3b14a23a3c0fb81ed023e048487f434d823a0c6453987d514d61f2453b80c50efa499c477869114de2f24326834d14e11a4634481f30bfb281c1c08a3a869b106c08e80c507ea0fcc30684090cda29a4380905c840f0c6406288010efa04741fb802500220fd41f9820714e61cec3e487110faa499c53b8a6b0f0e0d34317869124ea23bc5e485fd0c9a0ce480f8a7114a2087c2048a690b0e04ac7d789cb22fa25e2348c66914ca10b47a6434d863203143be811d24ce1e1c53987c914ee3d541b58a710c722a3434886ea840f03141fb82a5040e0094008801324e90a9601280110cb6199c93a424f87120c6406282a5049e0e0447c834d04fa406c1e091c102c6009400892670f0e362c72e909b0bc2085433386ea91f3093c18c80c50fae1df459192670f0e23e480d878b0586383c0de8d8b00ce01dc4ec81c3238123e618c80c50efa499c3c387d714462c8c3318f02908f3b9c3c38ee490030fcc79d87871e6d15461fa83f317650d36062892506321f343ec877d07ea0fcc93387871e6e3b94009834d171a1944332852703e6261c4f889f713d610245d989ee8a4f0fd41f98a43149e292451e8409176629021a6c3f31e6e0fd455a8acf13ea0d34328866515862a042048bb315510d3611e8f54849f0c64062824f069a249429392670cce1e1c772931f04de2852293c0c50632499c3c384251dca031449289e122522d2a1a6c3190fae031450d92670f0e09bc772424f863203143be811d004a00441a69275049e2f24933878710010d360128011069a414c8288216869b0c643eb877d018a286c51192670cd61a240de8ac7055a197c423901a854b0e240128011069a0a941c283870a4e15443f1d03d042d15460628387070a0c6400c8467084a286c50187db0fa2284450f8fbd0fc646fc4e080730e5e27fc50688f912e207345854527854a0e240628387004a0e141a683190022083c81d8527004a004410784248a4f286c50189e1142a0cdc3e88717169618fc50f82eb237e21f44ff8861165d0a961a68389023a031418c8a1915ae499c152875f164209f44fd826503d20094008838106de49d45268a612352178423683970d1a21dc491888f1fbe0af47858d710aa246b42934b2183d22b5c19b83f707e6080c102906d149a2b2c42a87170c622c7e2ea85f3162f242c41dc80f05d51d7e18c80c5023a28742e787570d230fcc124883a8cd70eec361920c8b9f28740f4831915ae1f4456d8745066e1cec08e829914322af406283f7004a00441fa89fb0426083c15b87350c0229fc80f862f0c9a1d94530885505ae0e5c10f824110b6217c4478883113a421412c83c315d205bc361921d13b50a9606282a5057f109450e42a586322b5c3e88adb14322af400c8467096a0b3415f83bb0d86089490e806d05490afe18c84b5059a2b5c3e88adb14322af400c8467037a173c0e18fef13b60ad415f45cf8cc62c2c4ed858b0b9d12d618c8ad70fa22b6c50c8abd018a12d44c581cd0cc619ac0de8b0b13b60ef4074858b034119ae16186e68cc70064233806d1fde1b0c90e44b580a627ea1a6c3890cc612d41c08691149a2c5c1a6866b0ebd26c605784091cad19ae0628925159600440118729154219644c589b1169e02bc73085e71cbe19ac72d8511151119663948aa1069a0fd41f98763245a136c32c8aaf15122b4c27b84091e692c5e52680c5124a2b2c1fa83f313f607cc58b834f0ffa2a843b1922d1dc62abc27b866515112c5e1fa89b115f71ca426849b1931600440118aa1169e2c5a492c3f712491a4606283f70d22414c39389fb0c0219845648bc68d23009400880232252293410a834d18e6136c5508a890d22262c06a80af0a22396a348c6671fe512d601280110d2212d410b9051042512d601280110969249639386088d23198c50e80c50849198e1c480c5004a004439287ad0ede0e141c389b10cc6085c4928691084a2852348c385070e009400887250cc6085c348842514051a461c28387004a00443928663042e0cac3909267084a281482b89e116963b9417584890ce621dc348888f124642fc7ef91fe8cc70fdc30086090cc648d2492c725018a1eb43b68389070e287c0128011124926c639280c50f5a00941c3876d063200443e98a1f124b499c82b91dd26a90e2608e80c5063226744d88afb136e0e243ec87d3137626f4392876d0f590e2657d89b7071244a44cc4389935a2bec4db89b1023a0314238846100220fd4233802305ca2c7c4b580cf164226ec39284d90f5a2694860876f015e0e247308e5d1c62099424485290aa223c4339892496430b9457d89b7136204744ce80c506320fdc1fa877d0f9a26f41c69267203e) (ReplayFast.packedGroup 6 0x1d143b6829914fd18a65348a6b09fe1f3c6628cc7175e29da2fec0770272004401180d70be71cbc1fa84d084b701dc08e83f5071228ec19887170abe17cc4a1887916ba096c53345f38662436c2698a6701d613e44bc927b14d1157e18c811d00ee0a642af8a770f9e29ac2ad8a670162082a2afc745040d0e2618c83f50fa20e2439784d6871301dc1c4855f05f2178e2a68077027211bc011812f026a173e6fd902e8abf01dc09780c51cc201dc09c846f004604d41ad83710a9a34546fd8271235e287a1c4c38900ed104e4e280b1139d0e261fb83f504162b3417ccaa30162293a105c3f707ea082a0f6c0770272047418c83f700220fd40118a7300fa07b42ad8a9d040a292c06b80b10417323c395420580ee04e4062846f00460db409a812102830b741fb83f50f52324c647814118a907b61fa8b4303d904861c182f7024107b60628077027211c4230846724ce06f43b790c1023e0e0c50d812f107a191c212411f8272004401180d7023d06f654e80c500ee04e4012801100461eb482c8731158e292c06b80b1023e0dc410b8a1b02df07d4724411f827211bc0118135025d01f609c846f08c2004401184c915721d143b6829914fe1cbc398856701ae2a7452585450162397203bc319023a0e2408f807700fa104c0b781bd0abe07a40128011137e15740f68a8d042a015c5e441ed8c5e0fdc1f9865f0cd241b42de885503da242c47e880f1286081452588b915ad08163eb8aa1149a143c86d41ed83da1f5c5508acb0baa1c542f941ed958e2b5c38c81ec837b05bc209807d03d201dc08f8389023a031418c83f70416180437a872d05f2292c56b8a23065622e41b5926310fa21540de88610b9e2a341028a1b04b2297c1db816106bd173e1f98b65165d0be606283190826047410583f70c021cb49338077137e1bd438790010bc201f40f483f30fae1f443af8aa115b60994102836b24c61a34546866310aa06f448e82bd0c7245fc4298f391c22143c27c91f6841701f4008816f004a085410b80c5059a1baa0b7c07d071203140128011041605bc93a824187ee400a0b7c20b00fa0be40b7420b818a0c64209838900ee0e14933807d0412080c3af87d7158e1a2450d416f8c5e031418c8413023a0e2403b838524ce01f40f483f707ea2a3419984b5041619342e788550fae1dfc39f821f1446286c80f82b714be090416b839710b6217c4478883113a096484283c315d205bc361858f13b112d6012801124e9115e1fb87270cb61802209c013071201f406283f7004a004493a8727054a180215fc025002221bc10b407d823e0e2403e82bf02d2115a15fc07d00ee0e24062831908261f5c1c28381057d104e03e8389018a0e04090c425143501f603b811f071204740628319024201f42f189bf24ce12d456b8a4b14461a2450d866302ce104c47781f31d4e2d5c6ae44b580fa04842f085e30712047c18c8077137e157439c811d018a0fdc1fa87d70fa22b6c80f838b082612d22f1c31900ee01f41c4811f0abf157c26485d78e8a0fdc1fa88c68993132455f87d1157113263ed87d315b10fa64f887db13f101f61f4807c880f27c43e989fc87d31d0c08f83f707ea1ea41858fd2840f0fdc1fa87a880fb04842f0807700fa29341958721049e2a2400989fb06d207cc3208651163e2b4a03ec12100ee047c1c480c5063211bc23087d9080e499c344868700fa159452183e90c5e29b203ec319018a499c09086870d1201dc3e6811f0712093c1038a3d151e07cc1f486631bfe18bc0b3807d1d59081e18c80c524ce0484343868900ee1f3408f83890c820fa41038a4e87d31c641f483f303e63b7c45c816902c221f47248e8126a23574484809d00c617cc40e85d72449101e090871900ee0c643ec811f0a7e0e2406292670efe004c4f289f1130e0b542ae824f0aa227b44f589ef09ee1d0425984c911aa2364408880f0bc622e2090c077023e0e2408e80c506320fdc008802307e6101c0908559124a2b2c52389f50fb21f3455a8acf20da199c2ae824f0aa22b0c7f98a9915022aa44c280d513611566546840b15961f5c563440b8cbe0452203c3f70abe240c7ea834d956a1f6c563412180ee0c640908acb0fae2b1c12780571501093e1f986650885048603b811f0712031418c846f08c20fdc30489250e6615940908a23040f198c0b3874e82430c640628115023a01dc4928bc90c5e0fdc3048733046a0e243eb8a4d096a2a8450e850f208901de08e80c506320fdc09080770c1204543968bc90cbe015c4f44077823e0e2408e831907ee0fd4537829900ee29d42af8a6b040e27a482b8a730f9e29dc3a287a8840f0474537807714ea031493382990242047c1c483f707ea0e1c10387a91696329203bc0c524ce048408f8389023a1a24503824f00ee27a2127c121018a104a03bd2670d12281c0b386911d4e357403b8dff0f16023476a412187120094090801124ea047453780c524ce081c51d872103ee29cc1528ff8840f0e141c08a750d12281a0fbca6f03d20fdc012801107e628ec10a846d20da21f453889090c6207b62ea85f2824307a408f8389023a031418c8121070e0e0413e820514ea28ec4f4871d065a0bac43c89430dd629d45e482a514e61f544ae8a6b0aba299a090c389023e058408e80c506320fdc503812114ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc643eb814f1cf21b6c90a414f83d20c6434683bf00ee1a0c22e85ed1caa2b1c2ac82b10e02498c5744141818a053c0d1862f225204e40a084d306321944333865b1a3a1e1c3c28549147e2a6c4f68a990656067c2ea81f323f221f20dec077152a196c1fc8ab48347053c062912902720504269807707e64c740de8d21084210cc731414f818a44a409c814109a601dc1f9814f0346399473b8421263a06f618c87d914fa28f453c8a8f1fe60cac0cf855112f621fc53d81b1101a02ea0d1c13900ee0fcc5808549028a2a8c127869114f238cc2108e3a829f031489481390282134c1f9814f160215240a28aa30ca219943488551153629e471984091521053e09c8141077e0e4c03b83f31cca108c0448e550502077473c40c5818a44a409c83190fae0efc03b83f3137e1a343488147023e053c54e84c7015a2bbc0d18735158e0fe422285bc83470d043468139077e0fdc1fa901f05fe0e3c101827d151a0af46bc414f87ea048639b84d8823f04e4237846107ea1a12062c13906321f5c1df807708de11841fb83f507e6031429f856b0ada05043468a4b0d220b54195871d01562bbc8458aad09ae1d0437a873324c62b1c5748399023a2a34836834b10aa08840878883111a21dc4a98913117217b42f487910c321da4356916514bd043e06d80e5021e071c4ec411d87321d0419582d503e6087415888b910ee21e4441889b01b603941e189d9034a0ef475f40c582720c643ec802500220fcc0a780c509a601f41a7811f0d2215441278ac91fe60474393801320ee19442a4814315222a6451f8a7913da2a6c0f984091d05047e52180b11529047603e807707e6093c7f98651023a131405885271ed504761f9861d14f103163eb8a4b0162134c54e407d973e28fc055897c80ef0c640628077027201f4090811f034606f40a09267023a2b6c3c38e5d029f134c17c411d818a01f418c81bd023a115c03b81390346050408f846f00461f341ce8a4d15960cac0fb898b036202ac72087f110fe21e4424889b025e0f0c08b813103024ad40a741f7818a01f418c8121037a047422b8acb023e29340d18077004a00441a787fd15922a8432c90770162261c0f98e48823b01dc09c807d037a068c0a0811f023a031418c8a751476499c3c38e5d015602c44bc87fd14cd07b65e28a7714ea1f2c53541bd837a01f43a18077027211bc23083f707ea3bdc18587a8837b01f439281a300ee04e4062847108c2119c3d690c1025d068e08f807d00ee04e4008802302df035c3fe80ce8243048403e80770272031423784610e4a1db45d887ad06163bda090c07d00ee04e423784610022008c08f816f0ffa15b406b812082df01dc09c807d023e004401180cf02420506237846107ea15b439484d68243178c03b411fa25201f603b8139023a031418c846f004607b40b78135024207dc0a08a5f05ae0e5c03e89bf15ae499c1b5878710aa1cfc08f86870152198c0d98151023227641de921d0b1648240d186c315de036c574833504420ad47e6411f82720e3203ec1f700ee05bc0a08a5f0242008c09c846f026a0c6403e8fbd13b204646488bb1037a1cc408f414183ee0484102814107120b743988bb0840b07dc18c87d7024207b408e83f306d6215410286310c6e2b2c5c885bc840b07dc0f68319137e04846c7866320dd07de090802300ee04e4237816f026a07b408e80c506320fdc1f98a7314a21cec16b81f714ea499c1b587110efe1e1c3ea885514d61cac4e5828b077a04ac2c586ad0d8629a43e08ae90dea08843008a6f16d2175430c8f391eb2243c270892883ef0474539812103da0a645d8872d0e6229bc12d863f0c6226ca0a0c12100ee04e418c8011004618a412d80d70e9a1cbc6628bb08243008c03b813908de05bc09a811d063204845398a770f9229d40a081f70bfa04ba0fbc11d0242050451d8a73063229dc3e48a7508a601dc09c80110046156c06b855e82830c6408e812114e629dc3e4814114e9048618c81ed0d1a04843e8829903ee0fdc1fa87a924461d1c6668acf0c622b520fbc1f70bfa0e220fbc02300ee04e4237816f026a18a4097412186321a3408e8453004601dc09c846f02de04d40628299037a047c090812e823f0fd45a1811e837b01dc09c83f700220fd401182050ab61ea452580d7153a02c4647416f80ee04e408e80c506320044011854d08a605bc346876f06da487c06b8389153a292c058820b037905be18c811d0a9a114c03b8139018a00440118a7314ee1f2453a876f06da487c51d80d714ce1c5c2af80b120b20dc40fb8a6f02de281a229c4c908a5153608e831907ee0fd480f902f0e7215344df8a73176a29d22a6c077027211bc230801100460db439780d70ace04bc6fd854c8e7301dc09c869117811cae528813908de11841fa811906b23a3c44a838d0ada21240a981a7127a25e20f6c31903da0474377c3f3088a45bc2de46eb9fde3ff217dc3f707ea0bec80f469188de008c09a86b502611a3651187d70fa22b6a343c13908de11841fa812f0d0b1bbc2b641ed8c5e07b412d81418c52008c03b813908de0db409a8141025d18a6062811d06320e0c17b8629084a1f44503462985ba1cc45d8838305ee109450f425b80ee04e408e83190022008c1f9825b01ae033c397908b0bfa156c31484c90c8f) (ReplayFast.packedGroup 6 0x41b442a86370cbe1cec4c5851b037a2a84075894d03ee080e34a8aae83ef0fcc2c3812b205e276c5c98a60837b197c1fb87330c0e07a410488a1149906be1f98b90823f031408f90530e4e27ec5648bc70cc24c720d5c01107ea008c3fe872918e606ac1a1878c823f03145658077035e199c33289fb15120fe408f8aa0835f031456d81af15a640cc0de8a8909b607765268acb004a00444fd8215141506f68198acb00ee0094008841b07f22a843949083042a0da20d7c65106d506b63328a6c823f1ff43c940e98e5206f481940c586321f6406280e9023e06bc5e292630dea420c0d641bd8686032c15282fe835f047c06280e900ee07dc0aa824f125a06c42a883bb0d86498c90e87c30dea1d943ba85711592420c0d7817d073607744f68a9b12fa2a4452a8333043e038428281bc83bb0fe44fa8ac3130a2aa452e8333043e038427d81bd88120b5c5d441af93d629e4540897b14f6294c5418333043e1c6c070874109660b5c1cb8218823f03140748077023e06bc0fb81bd03ba093c0aa81b083bb01dc2a886b5243a043c37a87651592093c0aa86ad03ba27ac53c8a8114f6294c35f871b09660b5c8698a8283bb07741fc89f500b226120eec9ed00b225f20dec07720a6136c0d8810f0dea420a0d8ca8f159e0fe455141af86321f640d7411f818a03a418c87d9023e06be5e28013035b27c40d881ad156a05560d781548363199453e81bd0ffa01644c041ad8bc227c4012801120660dac10a8a4314162ada08fc0c501d2004c06280e903ee047c1328155049e01dc0d6862f0ca206c451889f50666031c8948a4683631c6434481b107f207720fbc3f50e5206ac3c784d0836327ac51481b11505077651589ed153606c61568333043a07c42ea91a2835b031408f826501d20554127807707e63fcc8198a6d035a4b8454789eb145228f41b58333018e18d454141ad9532275c540898513ea291c0d680df0a2207bc3574155a0a6196c545411f818a03a403b802500220fd400c8023049e047c3c78995134206bc00583f915f6269208fc0c501d2093c08f8154835f1a8422b41ab87ea157457d415587e645bc0aa41a394620fe4515417d93ae0fe44e741558032119c0398a291616273208fc0c501d2093c0e68155023e25c402a8a0882ab093c514805512e5047e06280e9049e073408f89cd00aa25b208fc0c501d2093c0e6811f131a0154547411f849e073403b855106de047c16b815512fe015453d4155834a093c1f9815512f64b84333805712dd05560728741056a0e6419a83c3113a22644428b97043a01540a0c3f707e62a0c83689ea823f294c02a897681d30c643eb801908ce26dc34680e913b2047c52f877524c601cc1df8ae90d1a0edc3ba835f02b22c2a08fc0e906321a341df87d7023e2bbc0a0833306562a345258381143619ac12c8ae882830c640be82d713b205540a08a1b0586006423381a180da0a820a0c3190d1a26fc4b48587155a03941df83f307ee1b2442a8141073619ac546821f056e221444e81af078505564df81cd13b20efc00c846702a905f64df81cd13b21a341df801908ce1b0c0aacae900e62c2a08fc2d7077e0c643eb89bf0d1a050407489d907360cd406f811f110a053e0a786bf0d8621541108ae8829f086c18c83f707e618b442a8221043e2ba454683bb2419050618c83f707e61cfc3a08855155a1afc316858706361f0a08fc3190fae03a44ec80df035a0cd41cd868d109a22741e182a9023e1b0c4b482a10ae22ef208fc3bf056a2ba2074c3190d1a26fc1df87d707e60ef40e1858f0d6a162c09591b90d86297c556885518562ba45e882d7044203a44c4833501c2221444990fd022e0476331819a81d30c644df868d0b160ef407486630341031618c87d7077e00440118139018a02a40a789bf0d1a047c06789892272034417d81b114be0e5c0a089d9077a162c8dc811c82830fd408c81510a7e134208fc1390632053c4df868d0d220efc05487d707e6047c4ec81ab02aa0e6c064908b1496050455682d50656067c52f874101ca21dc43c8775205e220c425889b24c615c40be83c3051a2ba20aac1ab015204e4008802301ae2a7417d854914be0e5c08c8150829f04e40088023029e1ff489480d6829f04e40088023254d047642a811d0e7e04e418c89bf0d1a1a441df80a90fae0fdc1fa853f099e407c52f82d7072e05040648989066a06c40a8811913b2163c97786c3155a2ba4070822106122214424889d034605520a0c0a9027200440118a4b019e0cac0cf8877111e2c644ec811f877a071c7a7411d8e7e0c6434689bf077e1f5c1fa84d11fee1cdc8dd926314962ab457482d50656067c1cc822110ee220c07289d9021f0ef452240c582720c643eb83bf00ee11bc23083f3018a0504087856d153a053c2a48e651cee108422185bc821f0c643eb84d3021e047c525410f82720c644df868d0d220efc3eb83f707ea0fcc16a832b033e21dc0ee8aef21162ab426b87410dea1ccc9318ac715d20e6408e8a8d20da0d2c42a810f0442220a0eec32b033e21e444d887f10920c64269853f0d1a0efc1fa81b102aa135c37a926315d20e640d1c0890785053e09c8319137e1a34348874505321f5c03b846f08c215b454e85491a3a05240a78e4d0cfa39e422e8e5500f2198c6f3414f9a3a)) (q (ReplayFast.packedGroup 6 0x27044b883a102322c6419d80df11262254442884f043605e4117806713fd03b6011813908de04d418c801301da09642f78a3703a20b8c830898d00a627f2076c06104b20c6402a87d5020a0ae40a882e301da046467880851a650546516866b13e104162308139063201543ea846f1a5a0464076856b145a35e49318ff7160103b60e482e32092270a02ac013018a29cc56c805501da0dd450d836114be03de00c825914661b0c2e0896881db03141ed8a7280ab031453983db018a29cc52581130e3a01540768989065e2e9c83a82eb015202ac54e81e9136e11c423083f506f6059c50d84d90af21ccc35540ed95720314539801315b206942378461004607140e589d9026226dc2b5854701b6297c1d0811916c202a40a840db8762413202ac0c514e6004c56c83b108de008c43b888f00aa26240e281cb13b204c44db8b19209a297a02ac05300aa27e454386692639004e06283190f5e004c2f780ed0f9229cc07b8a4b01b60414089c2e31ff9041618c87c91496036c3b381130209036e38e82d50e7a0b3c16482d1143628cc4fc83a7043a0cb40f7805305d6262443b83471106036c5a041138756292c38e80250022008c1f3836306ca0d141a38a1b136e27e41078989019e05ec0f780ab101e391c71e8d1112be052c13b8790820b0c643e48a4b0ece1cf423783f70032119c01183f314be0e8c082821906f626dc09a811313f20d148368b7913520f9c5688a33075e1acc4ec807302323a2c1448df28227180c38e82d507e60cb41298a33043a044c1f383af13b20d6408c8893161221ec44281a716ba03944c48a9d21162ab2089c2d5061a0d1c4c480ab033e21dc089819d1105094e19682d5075a24b44d48ad1068e087c4c480ab033e21dc447888306b2067607089d9155a16240ce421986321f2452f81050c06292c1d1871d05aa1d9c39e83f507e6286c10c8a33075a24b44d48ad1061e0ca41a2834702f60a7c4fc898910ee1ab410f89610f6e220c2b880e109e62ab210cc3190f92077650d825914bd05ee194834505d607bc4fc4105859e0b241298a1a81ef004c062831901da1f2453987af0bde0cf407b89a906c20c643e48a5f14660dd412c8a1a81ef0c643e481a5039207440e789d9131226dc06f80f706c2297a07bc76707ea0fcc0bd85710afa13ac55640ed8632004c3d785ef018a29d456b81dd01ee2a84076898b0676144c10c81a50392073c4ed89bb01be02b40828361106e2984447876b06b108660628a7503ba0ddc18c80130f5e17bc07b846f08c22dda076c46f08ce074405c80ed0ba103de3d783190026077407b931d15e207b402a898a840711c4237831f07562c1a07bc3f3088a1ebc0ee81ed0e6e031453a829908e211bc07b8ad30e8e29fc1b0877a83db0fd449e40f786321ebc0098af115ae262c19d80f7178e27ea07bc62f018a29d40ee833d00262b5c18c87af0bde0064168865f159603dc4a0890d166228d41d68bc3019907760098ad7018a29d418c87af0bde0fdc1f98a4d06621c5c0ee8aa103da0d14168906d15a6080c317865f0cd22b2c57880f71282250c4868879166228d41d680cd1676073c4c582ed015626ea101c31900261ebc1f98077263a080a105c3f325c107b600983190f5e0fcc22281ed13f507760098ad706321ebc03b83f303ba082c5c8864d0405082e1fb83f320da27ec526802500222b2c10a83f90c7e07cc544865323bd077603b83f303ba082c56583f924322a22105c01306321ebc03b83f31722197c101d2e115e1077618c80130f5e0fcc4fd81dd172207b602b8af083bb2b4c1f9899103b9004e0f68e0902aa004c56581ed069201dc54483f918e62a82009c15503da0d243d7831908e2119c1f987cb00262ad40d5824f15322a0410181d11fe626a493d865114621b2c5548ac30d6613dc2048f6e840705541278a81130a3fec333805913e9004e0f68e0906321f2c0f683490406082c0098c731529004e0f683490f5e009400883f3035644a451f821903a23fcc4d4801324f641dc3288c2d145627b45488a9b0d6607cc2048eee843306ac4be801300b227b2105ca7d035629e2101c3190f9607b439e807707ea0fcc1fc8a7d1ff619443338a8313d6087c8948a3d05aa0cb40f9820314f613bc93d92f301b625ec4e682ef07523f3a101c1f3065a01dc1fc87190ece12cc41d85d50e7a1bc416a82d7147a0d8452941ed8f5e031403b831903da06ac533811f82aa093c53780eb87f22992062c07706320efc06287af0f9a07b4346824f035605545448aa107f22b2a062c0c515b60c6408f89bf077e2b5c19b80eb1596080c2de820987e61112102c31907ee0fcc10d81bd0c5a2a3442a866904421ba41638ae884072b5c03b831907ea0fcc31e83f9154203dc4a0894d121a404c0d7921d13b6459c530820317662aba101c73b0a06039492681f786320fdc1f9821b0c5a2154110840915d2139c2b88968835f1ab436186bf15d22154110861881ef18f438983f301ee1d544c5850321162aba075c319077e047c0628adb137e2b5c19b81af01d62a3402b85bc837b087c10e8855125a2ba2075c31907ee0fcc836885501d608843358ae881d72b5c18c85bd07ee0fcc83688550c6e197c07581f71542422c0de8503155d07de31b850f07e649ec10140eb95ae0c642de83f707e6) (ReplayFast.packedGroup 6 0x2ea03cc0c5003e02fc53580db00f211bc2308a65035a159406a40bf803e03140d58a67023e01da00fc319018a015453987d514d61744062831914e61f54535807914760cc438e82d5002629dc02a85710b0e162c53489cb01ca032c5288769017e03044bc850701be16f400f893914ce15742e9401f818a29cc198873b002629dc3a2807708de0fd400f88dd11c6238443c924d129611b483a820521b617a4533817114dd037e0628a730a0e0b5419880cb14a2039439d831901be238c470924d129606f486d862f0c6e26ca06fc0c514e6141c072873b002629dc03b84e708121084538917d0d7e07da065c0e5018a29cc39d8319002629dc1fb83f50eea407c8b392630d5a1afc5748855074a08844438309122223848e7893914de1ccc53340c1818a004c53b831914e61f54535858714d2162c4e580e50ae201e451d83310e760b5405f86c514ce24e446d88dd11c618bc1dc924d06d6183c42a40bf86a603144e58a730196267203cc013018a29dc3a2805506320fdc1fa82dd225229cc38887d514d601e44ce80bf14fe407c3b28a51018229a406f85710b16272c070835901ca069c449897911be07b449c8a6681bf03140098a7700aa44a4539871106321f5453580790d22037c08e89ca81bf0fd41fb8013018a29dc05f901f00aa44a4539871106321f545358079133a05b4065c1a901c103061fa83f70026031453b80bf203e01548948a730e220c643ea8a6b00f226741f9858702563ebc4e580e1034e25e205fc0c500aa44a4539871106321f54535807908de118439b8b7680f3031418c801314ee0fcc05f8a6700f216f42a88a6901821bd439a810f14de272c0728443018a29cc27c8319002629dc3178669151a0ce43aa88db128215c448681af0f79030653985bd0aa229a427c873b05ba1d141fb83f514fe407c3b28a5105ae4c743178bc90cd2194c5378a8d10aa175419c83b90e3d01e606280bf14ce01dc03c820a817f0fd4065855d024101e631780c514e60c640098a7700ee0fe42878a6f0e6a197c54681bd00f225e4060834107020bfc50381e9161a16e451382a90d8649e408540798632197c02c8a8c80ab0314237846100aa02fc03c8a6b01b6037c2b5912901a9037e06280bf00aa0554537807701be40cc074866501d6299a06fc0c500aa02fc03c8a6b01b6037c06a40db82aa29bc03b834f0ffa299c1fc8a650cca1d8a06aca3b0022008c4bc80db14ce03542a1850d015e39d206dc729035a036a06fc0c5017e015403c846f08c215943fe8729035a25e406dd08314ca02ee02c89e880f3004c06280bf14ee01542a88a6900f206ac53381cd12f21c6c0d2912914760cbc41c80ba80f302fc06280550356299c0098a770aa229a403b846f08c2004400c8467004626742b6854901b644a45648ff3038e28ec06b87270c5e01b40588a6f1bce34741fc8079228a395206dc99d14ce0044011897901a202b427d8e74817f015423784610022008c1a480db0356073c0e882e30ada03441ed80df208e02fa06fc461035611bc2b6801322522a8c4de8a4f0a9202c408240bf87b60f440e780230356074423781c902620b8c1a487430032154407c83270436413405f912901d902fe0d581a5225227244bb8a3914aa266c52b80df09f602fa076c02300220344237813101da27144ba8999147e04640568ba281db0b5c011801101a203bc03e81050a9225f44e78a91065e037c5d383a101d904169308d1c81df0b5c4d2898f12d6269c1d0832f01be088c076c7411f9d036e02a80ed0022008c06d837b06ea05bc1bd80550eba008c1b1846f026a055407683db00ee0094008801901de041400589a507f238244cf410587e6151c5b08e09242a051c03e8da91b36071420e84130232294a077c75d02aa01dc55a8a9507f2382453e40ed88de11840b3856a81b701541ed8155213a01dc00c846701b604e40e581c106ee058c03682bf0af228445018a1512e2270438e80df01da2834057850d0a860fe41f98959090e00d4031881d10a6132c6f391f71cc903b61fa872909b1036e009805507b6055484e80db22520e4206dc02306c20afc2bc8a1f0b9e036a02ac05507b61bbc18c40558632015437740e1804611bc09b80c5139629443b4899d06b20464449889510f621240a9853f0a92299c070897903da28ec26983310152067a070c3a105ae004c0628a770632053c90d4055863201543ea801908ce038407681130bde26b40e0806d20922964516825906f62842076c01308de008c07681c9039e04c406d89bc81db0d944d640e1863201543ea846f004604e40768361022617bc52180e10262036a076c31900aa1f54076811314b103b6011813908de04d407682d700aa1cec0d280130632006408285ef039207444ef898d0742046458c833b01be22544488805109e086c0bc806701de28da082c31900aa1f5400c846706ea041452180e100da05ec8248a2c81c30cc40d283f3038a04ac4c08aa501c2141c5ca417b93a604640338deb011233c2082c011027206941fa802307e607240e882e3019e41240828151138a25b419880ab174e21fc4068501176627420a8c11900ce33c40a38dde820b04e40088023019e270c4b98a21023202ac6868ddf00f238ba076c2d7063201543ea873b034a004c00c80ed1422287c0e481d10762))) (q (q (ReplayFast.packedGroup 6 0x35f46b983f307ee189454186111b0107061f9822700ae1b6400f89fa833f04545a68001033d03ae1ef80ea837b2ae48bf8a2c8377280c4e38a1a8373006423381bc836b024c75c414384122992098c46700323fbc0cf400b828604c400583f707e641b408a8a89036a06e455785050a0613dc4c58ad70c162a820dcc3f5003206e20dac13115120fdc1f9906d15a6002c08a83f5003206d42048aaf037306848c041b595120fcc7b686330c6e2bdc56b41a186220c8412a41218c360484289850d157104864c08121131103d623783f508ce0fcc27584ef01ea16520cdc3f507e603d4279413180160fcc221800b022a04c4189819a8263002c09881b5022a06840dc83f31ad106e61fb83f320da08d40a08a6503720894128819b212a07a419f8a87229228f20dcc7af08e2119c3658a29056a2d6a0d0c299001604c40da8235022a006423381bb028229940e086ad0d661b945148683044a06e411681a0837325ec84a81b9066a2a1c388801c838304c40da8115001606ec532839d003e1f1c8e1896510f209440cd81e9067e2eb20ddc42f07e64b841f9843f1e6506d608a800b068a066a0d7c3cf15562a0c31e8ad0833700642338255044a1baa098c19f0016045400c84671fde08940a1813107e6089c547414380164c72009c013037206ec535401392f206fc4c0400b822a3ff4005801f0db204540e0400b835e002c334865f0cce18bc1fb83f320da04545698a8915ae2b2c00987c70da61ffc3f58abd15b614548eb8941121a2cc451a822525f1004e08a807700261b3458d400b822a002c36986cd01d72c6c03b400b838e19a40d783450cbe199c31783f707e641b414c80130f8e1ffc3f581c900162b4c5448ad71596298455e851523ae2504486896116623a8c2cb8a350aee276c3768aae801706bc00983df0c5e19a4333865f035e071c3ff87eb03921b643e3811508de1184011837506f615ac09a81cb0286002c0758a5f147206d44cd400b804a004400c8023158e291c0da800a8287008c2378135004a004400c81430336267a0e5cab9148626b40dacb45033702a40a440eb8cce12bc07589b7036a151c76240eb87461d9c317851523ae25044a18961120a1ed407582290ae2263c0e0819a83931f1c56d8ad9151e298c5678abf0e2214548eb8943120a0dec40385471379004e0d78345022a006400f801315b6421c1d887c321a20d5c7fe41c7822a2efc7fe81c18032119c7f7913d21a21b4c0008076837b497c15041af818a1b4c08a801908ce067c7f7913d21a106b678a84311e2d06ae82583ca83530fd41f990ce834f0fcc04b8f32833f3ff408ac11505a2031436f811505a2031436e87c7059a119c00c82c71fde08d415483f3033e07a422382270e9e05045048a6515120694180889d113e225c43d8871117228f41208a810e321a242ea85f5228e09ea0cfc11505a2031436e82cd058e119c00c8fef081606761f98447044e28245408425228e1b1a062c0c5003e29d20bdc01f00262b6a0bcc3db0e9d023e57f8dfd1c3e023c6824143803e1f1c5438b45147904560a1801f0dbe04520bac3f3088a45bc4f54115822a053e1f98227130504560a1801f0dba05d40a781e9022a050c00f83f30f16089c2238a8102a605c61f98447022a089c5408171170e46d48374175829e07a408a816f87e6089c2238a8103e228220a7c16f0286007c36e814f048209f491a417187e6499c7ba91471a0e02046d7414f82de00940a7416f8286007c1fb83f323be054c36b86dd0c4a04544d18ac282a718d432083f707e61b5c31289b8829f004413e8212828727ec1f98057026f1114544413187764d22095c7e90cc504862858518823f059c0fd411d89122cf2089c4331035043e3918b5c82170fb42264105885e2a4a07cc489217903be0a18ac4817310c405c40ed806a4d12075c7cb0af503a624291a881cb12e42c640e187621f9200fc77d003d037e0a181d881b3120c88240d5890647b2066c04b1d4103060d280d880a3191402840b988f6389a03cc439255d01662448f2280ab19141e9401f8632015400f807900b217bc3a2829901820d1c84380b90e9d031e52c80bb81762842060c01f00aa0c6403c80590bde084406087d51312014c4fc40c193e2014c4c040598412016205cc01908ce0d1c7e8405980f2007c02a8013063211bc1fa801908ce008c1f98059068a0b4410880cd0c060f9c56c8af1075e0eac4ef8073026e48842798ab10a0605d202cc05501820162055c3f322dd016602c8079003e0154009831915b22bc44fe87110672190c05c8a4f018e28dc4d48347131a146c3aa90451286287c43c837b174e02ac4de40c78026016418c807915e227f405c8a4f15b2190c19c87110532007c02a821d01aa0d1c06f83e7059e031c50f40df86721cec1fa83af0756080c4ef859914c61ccc7d78aa315622574072924d1299035606f89fc8173004c14c801f08e211bc1b087350ef629fc19280b901bd016603c801300ee0c6406a8ad903622b3c57889fd00b2293c0f680de80b318f41f981f300b226348458ab10a06228206fc0591319035602a80c08197014c02b897a8183198c3a740bf969627d44f281f513c102ee12c8a2c80f3007c1a48055135200642338232803f031403b801f02aa036c537897900f20fe453387292106) (ReplayFast.packedGroup 6 0x1f4041801303b63274005809907ee0fd43ca40ad80fa020c00981db193a002c23783f707ea008c18c80eb015a29ac4d680b101ee1c343b79057026a27c458482bd212102c6005872f0e4a1cc408740ad863201f404181db0026002c0088023015a038406880c70e4a1cc40588452818f1f4c03e80eb193a002c5d88119137a2a8c17c80c6823311c423083f707ea119c16e8bb10e1a43040a489bc815b01f404181db0026002c2f98979133a004401180d114ce15140568e44818f1514722408380fa002c0088023018e1cbc3ce87250e620c6422980d7021e02c44ce8a6714e628ec2a2850b010502c6008802301ae1f6c8df8a9d136e292c519854501620ad472a410f80fa114c0058a6b135a2a5455c8a4303660cdc0878879237e226c51682b5209d045638986310ea1031e00580c70632422407bc07d0016191c22940eb8e861d1422940c780160fdc1fa87a103321e5408a80011701020e0588e7480fb01f400c8467227a031c7fe407d818e0724005846f07ee0fd4011836706fa04d403e808307ce0c4c185813101ee1ea40a48994810701f4063800b07ee0fd404c813680fb002c1be836706f2031c0e4808307ea0064233807d038a01b40758b43004611bc09a8011134a273c06b8a55141a054408c8061145634b483082b913d903ae1ef80770016031c3d58b1a80fb002c04181c90022031c1bc837d00fa1cbc01180cf07ea13643d580ea80fb008c00880cf134a283403e8061187a344c61d826b0f32348a098c0110046438a07bc37d06f20c4c1a28799246a15e2063c3dd0552002c03b827502621cbc5d882cf05920d9c0638a1f146e096453140c7818e002c18c87cf0596002c16782c906ce03da063c00b059e0b241b3819b018d06a600581a787ea0c520cdc00b07ea0c54098c00b059e0b241b3808314aa283412c8a2a81c317cc00540c3818602be39783f50ac21362041c00b06f206d425f800b08de004401181c926b2035c0708083015e4c440a440af8fea2664057896b068e26a44cb836706fa04c2041c0e1002212fc01181c901ae002c3fa819b010503860e480e10016006423381a700da07141be81a8834f08d401280111ffa0b3c10781a71fe107261bf800a836b002c1bf800b06f206d20d4c1a7035106d600884bf0046035c00587f701c208d423783f7004a0fd41b3837d026a083c0d381a903a206d40a481c9028e0a6462687a883930fdc1fa8c8719121ea20dac0e10016069c0d48347133626544d48259132d06a600884bf0046035c0d4805312d506a611a80250022083c03e8d1100a601844b841a7846a0094008820f07ee067e05f872d0d3a18220bac1e907ee292c0f981ef158e286c39686a88263266c12c899481ef077451940e182ea04c43e3807700160fdc1f9829920da0b4482b819f15a203dc07081a915b22b1c1fc8a870cd21b8c3528a1b0bb628cc35982af19721e6207bc00b20ae0b441fb83f320da0a641a284bf0022119c0118b7906f20dfc1b3837d07a2292c4db80d714be286c05880f700c230b461e8225223241820cfc00b02ea415c16883f707e641b414c834502621f1c25f846f00220fd400c84670046067c5d881a716f230b41bc837f06ce0df41e8822501ae04d4830822f23360b8c0c39119038a24ec9ac8a9f18ca394c1348994834f002c098817505a20d143e38025002206a40d3837906fa0c8c10b824c8353197c34e86e2834f04c40ba87c700160de40d4419f80161f1c379872d0e62067c0d381a985a20a6403b800b004a00441be8799042e1b8c2bc8669142a0fe450441a785a20fdc1f9906d05320d142338b79185a0f4494c419f80161cc439686f320ae0b441fb83f320da0a64012801101c246fc356837f06fa1e6410b8579142e280c4ff8995142a2e3c1988221021e2bac30c419b853201dc005801908ce3fbc16480990f3200020bdc07702aa093c4fa83f913d504de0cc87948263002c3fa8318822b32146408c5100f632ca07ac2bd037e3ad2062cac70c722b0a00fcf091e5617b476c400b8016045409b80c501ea007c0bd89fb05661b9c51a40f5826e002c1f980f50c5e053c2238227057a0acc5328a290ff624b431d8a8281eb002c0cf80f513ee24b409840f5822a3ff4233801900da04540058137018a067c4fd81c90b36053c00086d301ea069c4f487eb13fa066c0d4919b012e06d20d4c0971e85066e2b88577033627ba0d3c9fb0f8e06fc0e581a881eb002c3f3866501ea27ac0d3840913dd06a60df89fb13f206a4388833713de1d4427f894b11fe025c2df41cb8ae2066c4f7857713fa1f9c3e289f913ce13fc1cb91b083931f1c1fa83f313e21fe43ff87e913f227a44fe8711056a0cdc3b3839d0ea2278c4a089610ade470c2b886ad054249e427989ef0002025c39f83f31e6632fc30a84e11021067e1f98445033e04dc15e81c780ae29920e0c3f3088e109a0cfc137022a024c1ef8c26818b04dc00583f30d0603143e386d9029e111c11382bd05722a245328a090fd61fec3508a8f150e2a043b3871122c21f7a062c6830016007c06289fb05720acc50e8a3506ea1a844968a4d15962b4c19681f30e4218d42ea8b170be104de0cf800b07e607040e3801f026d071e005819f022a07041fb83f30db21b3c22386251506071c7908f150c223c920e3c3f30116)) (q (ReplayFast.packedGroup 6 0x2fc1c386a50d22035c5ce8285153e02ac8a2925c8107007c0558a7880af014c00c80570631009614c800b0e5a2ec4012407d950e0fe45634025804a2a3a02bca870fa22a3a012c00b0e5a009432f82991762015c4fe405380fa002c029872f14ce006403b872d14de0fe40a1405387e61114041807d0032004c03b800b14ca02344f4865f00a5023603e81c680a7014c5374083a63a01f40128a6f003201dc009800b14ca014e1fc81a714cd009600583f71691007e0d480128033002c3f980138532002c009807d003203ac10340198026002c3d183188027007c00583f707e6004c00c80530e1e1cbc39687250e62020c18c86d70dbe1f840124083846a0aa403e800b08a646fc1698371010606fc19987db17a2292c0ba9030810729cc5378a3b01c24c6a029c01900260a6400f807d00162ec4029831908a6020c332808f0fa60232047c057151d0236005829900fa007c00c805306322ec422980830cca036c065408380fa0c643ad845280a70a640058bb107ee0fcc36b86dd0dbe1fb430080258c4a00940a980c4804b0fcc1fb86d70dbe18940128053043e111c1138a82804b08d401280110f16084c0b791de80a71b7c36e87c7055201f41f9808f034a0704223822702e22a3c0f489dc80330a6400f807d0016014c5d8801913d2101c04140198532002c5d8807d07ee006423383f3058e415c8368fef08a60c6436e86df0c0230b41f98447044e06bc5478141145241c48a286b31ba9014e009801f00fa002c1fb83f30e5e1cb4392873100a629cc5338a6f13d228ec28582cd20da281c53881f516d22282029c00b0e621c94397870f0026007c0df8053147e292c4f287db066e142c3a982c7129a039c510405380161c9400f805307d2020e18c86df029d014e1958013037e002c392872d003e0aa416682c700a60c643ed834d143628cc7d8839920cd014e012801f059a0b1c23380191fde002c39687310022085c36e86df0339004e00f807d001629ac0298013036626b41b9838501862964521808313e20b3416380ba81070aa40058083011a1fb4844408d80fa29ac55c80f701c211d449a4083952a1c8c3968725156a2ae40f980e10131014e03e8a6b003e002c0468a4301061c3c397872d0e4a2ad455c80e100a627c40f9809880a70b341638a11145a0e64029409995720aa431f9045037a0b0c508408380fa29ac19582990552002c5d88abf073a0f0c44e887b0132020c18c845320ae05544f88ab503e6217204cc6a50d3a28447d88ab4811b0a6400f807d00161cc45d8808d0dba1b6c18c903308a5023614c800b0e622ec403e8a6b003e009400883f301060c6422983850706083482b9033135a284455a89f10426199403081f1047229f2041c29917622afc1ce82a907ee0fcc3e386d70dbe1fb4300862515722ad40688ab680a70cac15483f70786227443d8fb105d62ad40f4872d15cd007e0298319003e020c00583f707ea0a643f687e1011a02b405880f5021e045406380991436058c3d08795015e1d5c65a8c8b098e2a7204cc1a5066e0f2c44e8945013217cc09081188133030c04c8119a2961d4c38a8a3e822b0dcc005410f834a002c1b980c705760ad450d8a1f140a27fc3b58225066e0f1c0dc88990d5a1eca07ac3850015034619b81ab0229031e1ce839714c502c60058083070a02b400583f7004a0044107819f00a602b418c800b0fda0a640128011041e0c641fb83f50f421e542bc8747128e06ea056c00b070e020a046c00b01060e1c03e80530632002c1fb80ad011a1a74300865f0cba071c4f4408d80fa281c02983190106002c0128011070a1e8410b857880a7020c03e800b004a00443e3805308a61db41c28299070e41645d882170162023450340b1801601f42298299176202c43ed808d143502c60058a11011b1e9c2bc40538016415c005808300a6031c1c3808c80a71f1c0aa8052811b01f45e789e880a7002c03e80eb003e020c3e38077021e09cc0b18387070a1e6405780bf0af23b6c72384c71419007e041807d0016007c04687c705322ec422980532112004a029c00b0f8e01f414c8bb108a6043c82b8053080e055406880c7016203d2068c00b156a031c068410f82aa415c25a40d19d4a07cc1c28a42818f0ad415e82ab13c5014e005905700fa036c4f4805312f1023606380830632002c14c87ed011a043a063c01f0106002c0688319018e3274087c1390efa0fdc1fa87a10f2a326464d8c49194209a401a928281a31d2c07b40c78016020c03e801301861d2c04c83850f8e031c0df8a3b2296250c43c807d00160e1c3d0846d127e281a063c00b00fa004c061874b01320e145358a43229625341b9903914b224d415d83871421007e0058725018e02343ce801e811b01f453981bf1571007e18c80c700161cbc392807d00260264041801f0b6e3ca40468db4803f002c398872d00fa00940088a6b156a0f041c387a7042e007a063c00b0e4a1cbc05680c701a2038609080998c3649ec04c40d180161c9405680c700fa0c6422980d114d646fc51682b51d65034618c800b0e621cb403e801908ce1f6c5378a3b237e3fbc513900700ce272c4ad86ad0d7e29c4318822121b625248e740c780fa0c64229800b14e62ae48df8a33056a3ad4058c5b11d6502b63ce800a8133142c43a4083815a) (ReplayFast.packedGroup 6 0x67e00692f6821f3ff4252804d021e3fba0cdcb6d17ea30bc3e68bf282eb01bc88c415f9b5205d46d5412b890204aa09bc08b0df9043e36086808187030c0878d61026e022476b4137821e3fc4061810f003a49a4775410f818600740878d970da2022478a410f8d9a030c09b810f1b0d04de09b80c3021e0c0a09bc10f018649a40cd410f8186043c6d6843b0da235d47fe88eb04ce11442f48f8d23b22142087c0c30da2057c087843b0112067a087c0891e41030e00e80c3021e022c6af410f8d9a04dc0d940c38d9a06dc00e808b0346367c6c2843f08f6043c4558081119e33ec02e80c31b3a0e543678da4836f1b34045851d026e06e40c3c08b035504de0db857103461294247804d018a49a429780970eb2448c4b18187026d06e60d9847b036e022c93484d5021e22ac4678395012e1b3c5ef41b78366022c0d1805d24d2030c04b8d7a835f022478c41a383463fc40d1801d0116357c93480971ab5068e04581af1a0206bc0d19269012e35e20d8c4dd0afd06be0d181b3009a3fd40d786cd09a906be04b8095184e463c6bd859f0926258c0c08d2d0a5218bc59b810f114e231422585808357020467c41a38116007436880971ae50666045808119f504de276862123aa1062056cdad1b4e1d346d94085803a004201cc6d71a15004600890c31e2900460088cfb010a35ca008c0910021007600e86d1034d007633b801d03661b440cc81b5026e06cc256801d0da206640379097036a446418880ad0d9a10140d1828307b20bc43678227036e16cc04481ab1ca23c1c5ef814d1bf200e474485931e3d068e0d984ad003a1b440cc806f212e06d488c8311015a1b340d88d751b5a08fc14183d905e2068c0db8d188347361c01780451b5244740d788b115be092c914419b83363832083c03d05ee058c0838c1e815b022c0d9868305c2007436881b50cee02b409bc48f018a14c42979253026d02b6366801d03661b44256868305c201bc84b81b522320c442488405044e04ac0c1828307b20bc436780ad034606de0b1930b12ce4b1a056c097015a35e20c1c0971ae100e62d08525007102b65ef80ad223900e6263803901a900760d286cd080a1a0c0d984ad212e01bc3688251044e111c0cc81b522320ca41ec818302be2dc40cf82bb056a2dac5b786a10d4a1b0c5ba8b7b16fa1c6400e419f9e0e35d476b86ff1e41060e04b86d10d9a06cc256909700de09440cc81b5223206dc0d1819f166e060c0458d5a836f0f640b18fad05e6034c1a886cf14d9060e045803707da34b46be809d03be060c087419f87b2067c0c0815903ae241c36785ca836b06dc04b81b4836f31840448cb2836b022c62841b38da23ff20d8c42f1b5906be6998d871b5210844908df8835b1d3426f8c0483570c146d441a98506483a0d3cc2701261d620d1c0970116344a06fc47d083a037a0cfc48f0a6603120cec0650e9d066e03a8d8682fb4484887933082f7464454241758b4236ca0b8c26916a905be26080d4819b4bd4066415fa3923c8411e8ed682ab031400582c482a70a5c593415184ca46220a7c27d1715050e24790208283133c8a840ff81464a1407f9300826f0a0c8ac4135929e342a098c2f702c630840698021097e4c9c5a3412b88f611f46c540e18cf60382090c6790bbd04666db80b91a3d045633a86ba80b304fc2948058821f11ec4aa40f799fe46146de40d181a2233207ac47f08fa3712078c6d51b9d03ae36a8ddc81cf19bc05840e3897e02da003c037000d038629b80b081b71b6489440ab8a5a12ac05840999266439202bc0570131011e02380aa81a3219485c400b80161812065c00b25b9031e00580f0818b002c73e40c380163b4a05fc00b218d02ee0058fd68163002c23c40278016009a057c145161102b62da8e2881570a3c33a8236811f13048f3807d88fa150203dcc270e9e022c73f807b1886311c05586830102025c03e8045092210a41f68d47011e02b46a18ac10bda22bc453885710d6214c71f91e3099a19cc0ef8f97234e200c11d80e3013102b60458d47184e1d3c7fa801700120a5c256807100de312423f891904fa1b546a986d7141e1d842d58d511df6444a055c08b184e1d3c6aa86d11cfd02660ef826f0ce60a4485c408f805200bc6a3408d82da064c8848b0881074bd4976407d8116352203dc6ad011639fa03bc15703c9015e16c82db1005014e39990dc8063108c0d64025891e1eac0af40238016459c769902e803f002c86693370f810066018814700c5004e1f6852521d9004603d8e068017002c00980190022093c3f790570106032c0bd4011803e014c00c807706320824011801103621f4403e8a9c8023002c2eb80108047082414c800b0e5a2ec405580568023082400880ab150d004600f820900a6006403b83190fa2004401281b08023014c19b801f04120a6400c801300161db47de91bf02562ec48dd9059002218bc2e58571011a007c00c807707e605f401180671c2d008e00f8019034601da008c011046a008c104801900161db482c82991762004c8dd8fbd035e172c00f8053066e15c4479808d94f229ec90589cc8023008c00c800b0eda416414c8bb104121adc3368b030022477a011c00b07ee0fcc35f934f036d004600c8077003e002c3b6905901060a645d886b700221cc4009812b0046)))) (q (q (q (ReplayFast.packedGroup 6 0xa1c6c4842907da16bc33a81df01a22334432912d230e098c2918d2f06a604ca068c49508fa12c2009c0d11b0a10a423e8045092a19d40098d88830727548c592bc81a3167c04a8d471aba11f4891828704321b6c6c880d1092a357421290e1030612c210cc6750b3e363c49382191b22088e36e8d94844348e48c78d2f1b1a087e33a92b68437022c6c981ab012a086c6a3421d86b63eb210dc47d001649a48c286d51b2236146c682270ce60fb4248859f0a4a464a097c53f0df609f4097808b0356315404a8d4725aa0f6c8c4930b1b261dbc10e86751b0a086c6c7824917da1b7c97387ac843b48e494f9122825f025413e847d0df6022c0d58c551a8e46246c984950cea04bc6c786df1b2a16d410c8d8507da10a42d491931b1a14a42c98d2e8433463c02684a724ca3632097c4950a7e10fc10d8d85247204bc10c421b887e0fb402286110b5208dc3dc8d8c843311f48c7923912c63634697816d232a46aa10bc779016108461388fe0841b45e4105c81d250d082680c90e4840f43948e28394840b34946de8fa71b9d080e6e88d271f4e36fa0dec5b5037907ee21884c105bd07e67e5909283ef125c2498d0283eb11fc248841d1c522b020f7c1ef05823de20f8c3d907a20c9a0f7c1ef0986131c79f41ef9cce130472c41ed830a05640eb41e5a5be229a0eec83103c107662608306839f0f148fa4091839e02440e8cb1b166d073e0488b1b1e0d07364219124823f117c234811e8307106c306841681af12648bb93308123035c0488b1b0305035e58d80891b0d033e82f80cf01ad072e0f0915323e9033e80480ce83930d4c1c640c78042031a0bcc09702f107160b6840e8383022c0e041c3803e44620d8c08b036107060408d08837f35440458ec68373174460041b38ee21ef43b980b0836302546ab41af894e01343d884930b56232c0d086bd118a0a1c3068af3240210620d0c4a7009a16ac24f87b111a6232c35e8931118a1834872841908b606c20ccc8cb072905e60458d8082eb023c67f4171851e33f2099c159026504ae2d989210256361a09bc1371c4a01d46d9400b8d9a002a07fc64f01fd057e24d81f8811b062c046408f8862023a06cc47b01b1031624d80c4818f003406341559fd606fa029c74900a501ce2168072803f0c5c00f40f5890203d2011c881004504862fc8120821f0a6434c40d98876283a062c3ed2671030e1f580d8810b11fc962407380562d62036c48b15e9013e21d8a00803f0c84968401d8942457a005c683003a043c2b1801f0f42002a008c19902bd002e0618683003a043c2b1801f002201cc34e804f0da212b433b86a50d4601b4062800b02e2068459c81c50f4e14d40aa4073821e1a0c00e8563003e004434e80c3009e1b4425686770d46031446881c100db1a948e54011803a043c0088179009f1b4402784a900da1a0c00e810f0ac6007c06186770022017403981af0d4a1a8c07080b10a6a02140d08b3902e21e9c38685df0c4640ac1e491cd1fdd05c6189832304a9055638685df0c4640ac1e491cd06ad02162238b0321b2069c815835680e7416c81481a8809f013c00e810f0d06158c3d5801e809f030c1418683003a043c2b1801f0da205d40429029167246bc2e58447044e05540398c0917d61f44027415f9c2a365a042c1b300da02120aac227088e2e945d587db1731021606184ad0d0600740878563003e1a94007903321b2111c0dd8b0320563fba039c15f037101b6341801d021e158c34e801f8d9e030c33b806d003e0a0c355401f80da1b4400f8155010901b6061810f089205c47fd801f003a1a7c0d986d10d4e069c368818b00da01ca0aac10f018600740aa41718d9e043c22486d102e2069a0d1c07b1d8105c60b881c30366068c00f818b0da22ce4254867710164b5c0e481cf067e1b0c46b41c9818647348cd4171803e06cc0e181a30da2030c254810f003a003c86c90331fde40ac3618b031b3e3ddc0b88f188387030c00f81b3021e0074368869f02ab0554657809719a5007e367801e810b043c04240c78976031a0ddcf630116367a0bacf691b4a02445ef401f821e112400f40f39b3a16ac6cb401f81860724368801f0506030c087801d0386004200fc01f039a030c0e4810f0da20074008828300e719dc2358073068a0cf4007407381e606ec1f381750e8e2c0c66a406d87621d1425686c300e6235c1a290d8803f030c0e486d100da3ff402e84ad0386069c84b86a7003d070e03784ad0d863fbc8e6906b21b101b603681a38506030a036c6d10392073423586770d56030c0878227003a01b40e782f121b200440da81a7227a05d2036c46b239a42ac00881a700da070c0e581a2839f0cfc0dd41cd8186072414181be8397013c0e58bf517dd072636881c9021e007400881b525ca069a0e4c6a10d3e007408786d1018617fc2fc8677002206d40d384ad018a425c29d817503920bc41c541cb981a302c3e48c08839312b4817877906be0c6c14d8adc835f06bc6cf40c7818e13ca087c6cd021d071e2b284f5251507163018b39068a3eec49b41bfa0663fe4007415f837e09a40af41c1868a06ea0dfc5b50b5609a46e041bd8b3e37420ddcb39034209547dd82250d95043e368810e837306e42d085b51e3d06e679685ab1e3906de1ae92b3053a2cd20d1c67f17bd) (ReplayFast.packedGroup 6 0x33bc46688cb1152455c7ee8cf100a23fc203ec08b00fa00e4040874f238e341a03ec74f00fa004c0b58039005e11ec2e28081010a34142f28fe7115e22b484c8833017619cc856868b04ca1df496a816707b642a40f68aa719de4b4c07d8af9017102ee0b580811a0a044c7f840858daa070203ec74f002600e42e2816b010202146778671005e10d423d807d1a0a17947f38e01115e22b413290991066059c1ed90a90d1607b407d877d15f20e4c55380b985ca038a03ec16b19fe02e403e408f87b609f496a930b07c61e6c94f4085942605942e287091fe20f6c13e92d52616075c3cd818d06bd01f636f8d0a8073022c009807d001600bc21a847b0df600e414b84ad012a3fd4934807100f605b40c48181031602ec36a808518ea36846e68d3d0922167c292883f1a46023c1ff88a710a623141228e3f0b0619bc98c408f8092178406686c6810b12b414b8071031606049348435010a3f9c2f288ab119e46ac6ce8d39092219cc29483fa810b1b54256829700e2062c0c0816d24d2034201cc74f00fa004c0408d01007207dc681800b1a0e149423d83eb22f2229c8908cfe8073002c0408d071a021ab401c80f70016341c01784350b5e130489083071156115429488cf19e2021409a407d80261bec03e808f0116025406f80e70362371c0778dcf0266371c36d80ef044104ce6d1817d1b7903be63c81c281cf0254045843508f60fac24a80e70db603bc03d804d22460a1c33a85a91aa21a04950860d161214a485940ef886a0fac0778133247219d411685a91b3904ce23d8221026634e46988d3b0a4a0312099c675092a11ec1f585291112229c890822d019503be8c781bd01de032a07ac529224d039e21a847b07d6353c36d8dc301ce370407a8d37247206046cd84470526060c30880c50c5615d207ac6751b82125429582372325039e8c792591b360a1c308926e81bf37146aa8dd901be34f491c82251b41037e6ec8675092a11ec1f585291112229c8908dba8197112c6cc918f02bd023e009808b01e901f600986fb02d601f40c38175012a01ec0478dc71b4604cc10c408f80f6004c37d84950ce2039c017808f00ba05ac21a83eb1b3231942d48db70316466c0ca9259052600540048295019637ec1f08d3501be480c68d40e7802605ac6cd935b1b86092437d807b18d219c402e81e9086a11ec2228db5268237040c5919b032a4964149801500120a1c14a80cb20860f8430b81ab1a3a134c92e80b916e62fa40738b62835731a49014187802605ac21a83eb030e02540d58dc7036219cc8c785a91b9d06ae0b5802f086a0fac24a86710356023c6a6918f0b5236da0d5c671092a05ac21a847b07d6353c0d5918f119608dc25842239a6a48e46a641ab9a9e463c91c8dc122ae34da0c3c01302eb05ac07ac02f0e1602040ba8d0080fb004c0b584350df601f407a809500f6061c6e38d6d1b460864097cfdd025e229a0c3c16b005e12543848d65011e358a03ec01302d610d40c3809522460a1c03e92fb1ad901f6891828702d610d41f5867100fa4bec6b285a91acd01f6338849522460a1c026918f2542353c03e8d42830f004c07acff10e120702009c013166d014e340844b0bba014c91740e787362aea05fc675045d004e045801303564db40058d9108fe49a48c28d851b1a4d046c440bb801603d493491851b3609446e0401380261bec0c3808b01cd014e24784a7009a017429684e901c202c433c853d226a3ecc57987a50b1202fc0e380bb014e05040298477007e0a0400742218896057a073cd8b26da364c1308d8f04d2364424780e71b1a36242258221089e057c6c286570445057e8748417245e0c44187912a81cf0174255852d01ce057a134cd8f08fe19c40af8d8d0443363c21f84951b12112c2d292052682232c6c288c5044211642c0415fa31e155c6c287af02bd098636d8d9104ce36346c4847f087a4d041308d8484cf059c1ed85c5233109866c9847f231e363490281af0dbe3652051c0a325aa2b8c2fb87a884b736e412690111a7509666de93411b9d0956636934118c9094e6db92b71a6909469a08db4849f0c84982424d9b7216946e540bf8a5a13a42c480bf04831e942b2423fa172359a11dc7c511461e841c742399b7616946e64237a14616946da409180160242009c013166d08ce6c081af1af508c693c84a7009a4b3402e829f061e08c420c905f019508be14790e4842f1ddc10b407d88fa09bc0ef90b921f621ac29488d300fa34d2077c3db18b212ac0c5917b24b211cc00a82951bf6480c69880ef1a2d08b633a842907da11f429f822d030616a485141bd83220f6c2148675037a12ac0c5917b24b211cc00a8287052a37ec9278c711b7234ec90180ef1a4106f633a847d037a08b66e592db1b7106f6214847d03061b740de422583220fb423e8dbb044a37342928229881a035a112cc7507b612ac0c5917b24b211cc00a82951bf6480c69e80ef1a4501ae33a910704c20a1c1a9806b00e200549ab421b9f52249c780421998f2373c0e1c4ab031649648cd8293052a36f400a81c307c231e46fd92031a7e03bc69241338a4a11f41f6867301ae36f2097c853266236f2068cd9f1a76372c294859f081e36e201cc7870071004e097808b043606ac24a8d5d08fa02546a380131b1a463c92c818b1b0a)) (q (ReplayFast.packedGroup 6 0x5dc7e2809d02520d4c90940698022352c6ba86ad00d217243704069802236b46d384411a3200ac0808cfd008636bc2508d4b019636ac06680cf01a234cc299817f03aa05b403480d9098a361a06cc4410ce220b44158931102e239c45986b900b618e428f85770a4103460088d4b19fa128402180cf005619c404e852b02ee01a4414882d105621044548931102e04a47f390e500b60d4c1da823d07ca1e8c77e8d60819f004409c815b1a6602740bb8fc5210103360088170819700446d684410056040467e80431b5e19c46a586ad0946023c7f390ad116222a4132824b0176016c143823515c102ee2508829125601a4459816d0f5e4c3205cc2a91ff9011e04780111b2e00446d680110c22453c0238cfc813f00446d4409780223d0204ac0111e65023e0088d868117036c3364085926202fa040c15d029d01f60b4814e80f70c74946406f90b21a3a02ac6dd0b95014e29e80b0809304046c14011812e004200ac21d00ed004e91c815907b614246fd8a13030a0d6c05281d3017a04441a58c4480230124040808b0022004c21a847b19ee2c6c6bd800b002a2f7c1ca88cb0466214c6b993311aed0056008808b00262c6c0058d81009235ec2498015091e02546a2847b07d61e7c2e4902d1a5a14ac0298569097e211492440538116004400a809502ce3512024c081012a022c00a80110026351467b8b1b0956062c2ab9259001611cc85d40398832194c20a40158022069c008801517be004c21a808b1af235dc89088ab119e02048ce8cf71b02002c000401580220054005808b02f235e401c8d7b1aee004c020c1e5224100e60458011036a3ff437d84ab0316171c0ca918f2486204c1ea81d71af2004c6bb84450d6207ea00ac1d10023004401c80130df6005404a808b0082002c024847b00a609646d1405380160104024807b0db61b74029843508f6080c08c85ab00fa060c0658fa71a2d014e00583eb08f6229436d84350dba00bc48080cf00a60ff425f80550b3612c4465885300de01f44ea821f1a6101f66cf93411b7101be1e68dca80ab05948f790eb2235014e45388ab10a6233c258824d13aa03cc6d240498116010421a86db001611ec36e80bb1aa2355c6ac81af0729010604a852d091e002c020807b2142155c2e29259032a41e42b282950b860a8a020c00b259a1b6c0294015802200e400986fb010a025403e80150082022c6d08d231b9a00bc21a847b1b7608e402a4041802a01f403d8041009205ac23d83eb01be054c7b9816d00de096c7f380d1114e19cc129406f8926367c6cc85a501b101260b5802f1b963674636935b1b9e19cc0898b2502a2359a020c16b0daa081402480410ce205ac21a824908f61b7c1f18203050e081a024c16b01e2046436f820280831b54020816b114a01241024055898a21ca024c16b086a11ec33880cd019e0154593859b0b920a1c25890f90405010636a809e802b01f403d847b07d6005404589011b9a368469e80411b7608e429581c51ee501064808dcd1b4234f46ec852b045236ea00ac07d00f6059423d816b011e010405c80df1fea01bc84b80150092033c86a40df88f6037c6d193411b79037e0688d9926b636e2068c49308f616949a080de819f095462c40b99b963674636935b1b9e3fd40379097002a012486a404182d62404017843508f61b1c1ff88a710a6033c24980cd01a23fd402080b90b4a26bc06fc0d91b3d03466d193310435033e23d8435005e0ffc4538853115e20246b38dcb1b3a36dc11e849123c6192c27f81f4811f240436a80cf0492023a067c8a502d6240421a809f019a368c0978d6c819b10d423d80cd1a6a4d0469840cd8ce211ec1f5852b256e464c45385a51fba358a04fc16b1ace1c246e7407d813e01f405d808b1aa9027e03e843508f6022c6e692690dbe448c6dd8dd91bb60a1c0d0920480fb11ec1f5816b00fa027c05d8d511aa6124c7f380d924d2448c45788a703620a1c49891790ae622ca05dd2690441027e0b5809f0176045c91c8d511a1e3e9c11140bba2460a1c934809f02d610d423d83eb017610d4068409f82d6129c02692cd00ba10d423d83eb007a258c89e80cd013e440407f8d5124d202ec3388b09257e3532066c03d0492129c02690e902ca04241f082f5019e0d44324922e817719cc69f8dcf0dbe4adc0cc80ea80fb05ac2538435019a01f4934929d01760884891828701a31b7c23d8203023206841ca40cd82d6129c21a847b07d601f49349123253a43a40b28109265602ec14383e10ce2076c2cd84b1119a232c43288a9047e3f748ab8d2a817711ec1f5932b1ada34fc9a18dce810b025404240b99b72044c6b14085802200e437d8085011602e403d8c49009a305c891891f2476105c32e868081730654255852d230a42840c5918f0aae171496b9259233613bc14982950012005c37c87030e0e446497a87bf24860d0410a86df0c01021600880390026022c133807d805e10d403d8d5524d201f46ab84cd22d901f60b58b048023022c03e8039002602043a78d030022341c36d8d0519fe002c684802f086a11ec2d292051f4e23344698cef115223d40b2895519ea09fc36e92c91a161df43a687b10fb9004668181f70022341406c85a519fd004600886d51a1100466818cff0ce230e421a847b07d64d047d392050022) (ReplayFast.packedGroup 6 0x35c0568261011e43bc0ce8fe70bca22bc84c867325aa1df434540ad811e09840e881ef115e02b406c85ed018d02b61308673015a035e36a80ce815b023c21c81d104c2131431785e5089642b413286d702aa02b460881ff17f5031e84c84850d1d017e3c3868a804b14cc02f80b102820092061c4eb09e24c1a05ec5e704de3e32015c02d0056344205bc13f02960932045c53f091603a4130401380ea2e2403a8012808307940f0816a8027022c00982070082023a05ac74d17560184599408b834a019403a82aa80ff05645954013834a019403a801280f30fb406b40678056465a02bcff30569007e187801e8037006c06340439fd2015a00ec6a3021d004e03f801d00860344157853f09421ab4047812b07d644844538675111214a4126827d0025010e15780b501a2092415282af0d5a023c22281172242229c429849d0c1a010c509824d170a098480785fb0115010e0479121115a20cc260853f03a2134c03c81e1049a06145b1806700862f4a05ac08f022e033c99682b080f719d496d4043a3e201ec0884005a3ea23a447691551062001405a403b90c64482019c67125b5007600e807504a1007603a82af003a00ec047812b2242229c01992df040d00ce0479121114e0fac2508a1301ea093200ec01d04a200ec0c181c303f2038a00ec07500663ff436d801c806f1554227854e803b07440808043055e130c06c803704ee09a425086ad04c2122433883db051e077c793826f003a219c4348fe902da20c47ef891d03c24b2c126824502b2074c0eb80bd0b36171c10391030a4a43ec2a583f1000a0fbc3be87810f1202dc46182e505ce22741c689b506b60a9c51240339ffa00ec06180330432098c0fc823e84c7086413181ed086e130492d924684c708640fcc26d03f244ba10cc21903aa025c2d9843724b6447a019c03323be037c06d84c3091605340758437223a22b44198fdf23ea039c1ed888b02e205640c28dfb229a074a061c03b055e074406c80cf0942023c09583eb086e447445788a710d60a3c33a915503be098c061820706a6142412642b5a06629b4069403b8a7e01d401d42b1885649b2157c2ab055b06943a742ab813e00ee01d82508547088421c8b4c80770a8c01d42a5885a10e46c242a384b610e4047407380e64cc20f7c48523c101ce45e824b00e5004600881ee8543004495640ad802202b2100c01104010a7600885d8853700446f7429180223e72146c0111f310a2e0088c968513004467242858022336a13dc01118b909de0088c5a84d700446d842698022317a130c0111b5d096e0088da684b3004474a425580223b32129c01119ad09460088d4a849b00446994245802236ca11fc0111cd908e60088ce8846f004477c423380223d92117c0111f2108b60088eca84530044737422580223dfa111c0111e4908860088f1a843f0044659421d80223e2210dc0111ef108660088f86842b00447c24207802236aa102c0111f29080e0088f7a83f700447a141f780223d120fac0111c1907b60088e5883d7004479f41e98022330a0f2c0111cd5076e0088e7083ab004473441d1802234620e2c0111ce5070e0088e428383004472841bd80223d220d8c0111f0106be0088f92835700447c541a180223e820ccc0111e3d06360088eb08313004474d418780223b3a0c1c0111d8905fe0088ec282fb00447c1417b80223a320bcc0111c6905de0088e9c82eb004474f417180223a120b5c0111d31057e0088e9682a70044749415180223a220a7c0111ef904d60088f8e82670044764412f80223d9a094c0111ec1046e0088e628233004477541178022365a089c0111ebd03fe0088f5c81ef004478a40f38022334a078c0111ed103be0088ef081d7004477040e780223bd2071c0111d51037e0088ef281b7004472540d980223582068c0111ae9033e0088dac819b004463040cb8022379205fc0111c4502ee0088e1c8173004470c40a38022386a028c01119f9011e0088e20807700ec0238ffd0022317463080510492028a034c4df180d0146008805119f9011e008803b1b4e34640158ffd19fa011c6d586db1b0e36bc2629169115e24c436f80bf1b6501466b08d870db61c146d74047802200ec6d38d19020200ac7fe8cfd0086128402382490db6361c6d790ef07d61314338911f114e22b4413888910660144699809d016a046c6fa83e280a31714296815b02fe06140ea40478022369c68c8cfd1b0e00446b085c50056040402183eb098a0f6c36d81ed1b5e34cc7ee809d114e22b445888031066092c05b81eb00b500ee0088069008e36a40088ffd1a96318467e8da71b5a05946c38437007635840288d33089602e4247827f0dba36cc056815502f602ec6d584a30a5a043c84740bb8d5a1ec42d381771836302490e8b668173004402183eb1b5e43bc3388fe7114e22a48ab8dab09460a3c05d403b8022369c6d68d87086e128401d85e90172123c36e8db3015a010c11e864b122e245448d88a9118a092c4aa840100b6113c25f84fb0a1a3f648648daa8173004401d934d1b5d021606491fa80d302e4023809f00221ab468c8d751a9633f46d38dad094201a40218101005611048e38dab051e033c0658d330a6644dc6d980ad0f62021411e8d6104fe05542258bd512d2306a042c04300b6021440c40cb8a56))) (q (q (ReplayFast.packedGroup 6 0x122c98b85cd037e167424f828102ba26ac58a867522ba09b425f928501c5000e00480030067005c043801984d6064408b40038012000c0a4801904a20744126852903c220bc7e3934720f9006604380290916095458481c303c2130c080882f000a3f1c0df808d12c5000e004800304a2093405b85290065000e00480030031005e12a81910345000e00480171706021c966804d05521bec12a867512c605b48918c1706520f5c17986db00061624576400382660a1c14080af01520aa436e81870b621d340cf85291f8e3fa4092812306a60d54001838b04ba4aa45f98be305d20f0a00bc0090542005c12880b700670e7c0474017802e006600c8087034500660c8808704a9005e057848b12c605b40438255161219d400b90a7093e06fa00bc8a7010e012a004c0370012022c1ed8017247206040ac8adf120e03ec00c826104d6081c01981168033229402a8019052208440d74019829a130c014806d000a01dc9438523103e06146fb401787b6022c15486fb002e12ac92c818b231e204c143829500320744135824d022e14a40be81e0803303bc014804100320a440ba80f5250d00662618029003205dc13892871046207c435883122e2000c03340198052078400c883304ca4a5a020c0ef03b605e4100811b0a52018c412810a802f022c00b81d1049a0a740e58206802f03bc150801700aa01ec1178129008220bc98a81ae80f7130c8fa8b0f11da07740a9405583b608a40f280330235005e01480ef12c605b40838017098604047f0800504e20a4200bc0ef03b608a40bc8671093e031a004c3db001206040ac859300a9002601b800903a209ac126829d0a5202740f0882f1f8e214c091816d12c6045c99886db03b1002603d919b002e002492c82950316204c0ca918f09560f6c04181db02ea04bc216888b0379020e077848b05020f6c15486fb033a040400c828b02a6446436d8189096e020c0b840198986122c29481e1105e20cc41888351f8e2084476810b024e00642a980f306a609b43be911907160bc408c419d82f2046c36d8529018a08fa03dc07b01df05340a2817880f703bc0b68963091601ec0ed81af20c604ba03dc2a1091601ec020812902fb20d4085407b8cea00a424592db00f6046a077c2a10916041c07781db039e05d2083c2a103ca01040e6816a81df19d4014848b093e01ec2458179214e229c89081ec80f7130c080800480ef04a41f6820c80db08bc03d8232806f0aa437d812b07b600dc036818100ee0d6c1499203051207a431380cc80db01b493381bd011e05ec3388029028a14a4943881d262a02548c7896303f605b40be406d82c60f6c89088a7020e14a4036826104d64c5496f80ef022d01b689088ad1fbe10e42608627028a01b454b859b233208ba01bc16307b600dc0c08a1300ab01540eb403782c60f6c09582a90df600dc0f4808f02f6051407f81bd05021b7411d85cb03f63eac8f583b4806f0fac89088a7115600dc0838529028a09ac33a92df1182081c24d81c8820f0f6c15486fb02ea0a2c96f80ff02d500de1ed8439224222c441288ad1fbe00bc26082a90df62a5c01b80cd040e03fe25592590316007c14a9202806f0a040b183db05521bec031826d0db6112c59580ff117e041c96a819d02aa41e43be8b33165a13fc01b40ff82e2039c07f859b23310766067820713aa07268c78116807700ec0d341b1836e112c572419f914e012e890936a807700ec5af809e807700ec0258001011d012e01d804a830b20c404d806682fb127c85340ff8916467a025c001017100ee035804b04d600ec0e8808f2242229c456883303c209340ac92df120e081a01dc03b0506033413d826b00ba22fc0b182f7048a023c09585b107d600bc8908439114e19d496f82071426093429481d911121df424d8393022e0f4475b912321a2067a01dc0d9007609aa025c0ff091601ac04480290096070408084c3029a00140cc818b02fa164c0a8417d8382122c29481e1106a042c4b180f68097058c5a682a32242012c453815124ae4b7c0cc404ba24222b47ef84c1043e09cc0a2806d152e166c0cc919b032a062c02581f103ad053e2d991e1012d03fe044822280770344047803b22d503be8c78206817302245a6406b817206c40c28061044a01ac060817e80d703bc12d406180c2069412d406180d6061412d81b104ce1b6c1ed82810f56059c10183930dba08ec768817d16aa1ec40308b5316521f5c5a8406b84b6069412d818500d60894077c45d03d501ae10d848b030a01ac077825303621b6c0a781c9018a03fc225819c8393149429482030b2609620ced0e92246105c123923b035101ae0c2802d043606c412d848b033a089433880c104f205fc0ef81c904b248e40c0815901fe01ac48383ed093621b487982028393122c0a28529250e208c40e886b262a45c497180fe834b021c0bf419d8436061413681df091607ac02786db029d061612d80890441052e0058224815f052c057407584c23f9c067401380ea004a032c1331fb60632009c25b0026019403a826a821f11747fe40658016019207ad13b03c1035e0ef826f116d031e853820a815b179c11e826f1029019603a80651ffa023c21c90ef04c2067433980ad018e03642f6826f03be3f7434981fd115e1df4172886b07b6058c0e491e4818f) (ReplayFast.packedGroup 6 0x27c0b0853300de036415486fb052e12b4066806d01424bd4040409b813e03a452d4097804649a4025407792c6008a00cc019004501960118051004201ec04681812472081c12280cf022e3dcc45d826a80a3008c02584630096021c005802100ca4d82025c02100f61b84011805103020014025807b03710146011800502c2402c02884a7014a01ec2998fff004201dc1ed8adf02220d0494a86e080ef012c03d85d1180201da028c023000a058494d402b84da039a010c6d5000a008c0289239011a138c00d80a50042003403d91f3205e056c59389010daa060436d82c705860b240e9811100260d3c1a0820f005604bc0788129022e3bb43d88097179a140c5dd402b8046014459382c3058e138c010800d0302056c16481d3014a24040888341041e1b5400986db013647cc1a983ed008a10b404b82610056035c06c40978046014459382c3058e138c010800d0302056c16481d3014a075c48081110682083c1a786d500261b6c91c808d0036025c2ad8445259e09b41388236812f008c59382c309c606040ad82c903a60294480811106824b4a03bc02300ee005a042d1230045018e031802280a31b54042807b0096004c2e8936118020142033c0670045021636a800480f71b7403d93610dae0144009407fa4d2008a03dc02303020f947b9800302b617240eb4077810e00da032c2a904a20194116406d80460c4418e818f11ad019e04181910471018e164912280bb10bc92740558296004a025c023032612ac0258fbf0005012e0118539120e04b40254051804600dc31380348097008c0b09366802b131400a404780ba008e011808d0e9d008e7fe80850026011c09b802300da01fc25f804b00aa04042d3807b090e10e446488e523c1011e011806d00fe12fc0318051008e123c3a7804b0f3e1724816807724fa005403d402380fe12fc023874f010a019c025802900aa127c031805102ca01ec93e83eb090e10e41fe88a7004644dc2919126804701fc93e807b0872011c04280670096015409b87b100463ff446486db0e9a29b42258c1a8047018c028807f00f612fc04280670096121c014927d08720ff445383eb008e01540118e2d257201da03fc06300a2011c247874f010a019c02580551ffa49f403f806d02ca01ec6f88439119204dc317874d0f62015c2258a85012e306a03fc06300a2011c3a78fc11ffa011c140808500ce015403180510e9e172409b87b100fe011c24780bb02ce030203fc0a9008e012c0318051028601fa060cb1d1326025a05dc0bb1fe209b402540bba4fa3ff40318051008e1d3c025827f00f610e426288c9002a18bc03b844b02b64b645d040478e9e011c02540978366415437b4085810a012a037c5e700de02f2042c74f0016011e04b804680c73ff4025807b00c604dc042800b1fca011a031c07b055a018c0468055010a002c02380bb115a3f7c08e84c124f902ae29280aa817f085c1af40b9847a1bfa046c08d1ffa023402580b90a7e01ec22e8011008d02ee890927c81730234028808d0096023405c91c7008d02e60468096816f00bc2119110814724c408a408da31e028c00280b9214202dc05184ab032a43dc04640b98146155c00240b7817212ac05180050a5a1eec051818b095611cc05b40b98146099c00240b7853e4962051c00b230a028a047c089011d028e00080a2815f0a740a380ef03a902ae2ce816e811b1efc0cb808c814702e40474097821e01ea046c3bb00e1022e026825f0831021629f800481074b34079406b80ba02aa009c01300d5000e00980028087004c021407f80260a6a03dc01303e901de00991d080db004c0654067802602fa031c01319e5015600980ba80a3004c051404b80260142023c013008d01260248251028e070a024c049049a04ec0e84049828e04f40bc404188061004243841f022d00ee04381c2806b021c116400580260012008c013001600160018051002200d42f580030146032c269806b000a05340fa84c1119210e4317844b00fd00d6008800300a217ac0358003014602fc50980bb093e14940fa8675009500460358003014607d4260805123a20044065801588720122008c00323a207d400280a300d60054679845d0022011a00ac5292481004600180a323a2051429481f5006a01ac260800507b6058c14088c90872078c31780d50efa112c2cd8393010a2caa002cffd000701ac01d80030356027c002801105521bec1428113032200540ea8593042a4cc445a88a9029d00560c0829302ae0f6c00a81d28023027c0af80110226057c0c8828505521bec095867507b6002407f8214801314ac03c4005800a002404f4005813e00140af801183aa040404b80110872360a002c09f000a002691c8008800b06ac0af809f012e04ac3138439043a0014004c087030500161f582a90df643a48c7912302120854143852b093e19d480a915701be229c0984003807601ac0048003000a00de1288261018209aa002c03b00d6021c0018009045a189c9b54003801200cc0048037021a000c12881d10206130c26986db0361000e043848b006e0134001800904aa070c01484c3029a040400292a1037d00de001803704d6495c1038525093e19d40958041011d00de04380030012095401b8139216206fc292849f0cea4dac025c48b00830fac9409120806f)) (q (ReplayFast.packedGroup 6 0xc07b4025808e009a00fc00301a100662538022800f01340114003800e0234001801f1706008c00c800b00c2001c046936100ce001415486fb0006005401d8023091e01ac0a08950800f006436d80070032002c0028017891e00262258036800f00a400480eb00460094015852b00520064005800500c2001c9b081bd03ee02540b284b70cae03ec99483b4800f008c012802b0032002c0308017047e06ec04e83ed008a4cc400388b4802f008c01280190016018411e8017025e01cc0ed401780460094015852b0032002c03080170236195c36e81c4802f112411380230006007c0a3801900160014136802d002e059c1408b10805700a400f817a8053112c00c800b000a123c01b8023005600640058061087200240028003114a00cc0b28029023202e40dd40298046006400580610872000c2438025000a00a4022933109be444445a84bf115203b42f0908c8057008c2258003090e002400c800b00c200fc17e802b002a076c06d823f15fa046a015c003090e0064005801f02ea06240b88afd02a5002601180250032002c002848f00c2000c00f802b089606dc004803502f605e4243911f114e214c998803702a500d60018043090e00d2021c0230032002c002848f089600dc2958061037a025432b86dd076900de0118047094e48bc20b912312c603940294035804600d4295844b0032002c03082a90df6000c00a81db047e031408d90e9082e448c1238fed035100d60118019001601840019361002a00b40e1402b8db60062004c023005600f400c80250016018400f8189051a145c22582fd0cea00240dd402b804600f400c827f001618bc22582fd1c0600cc0118019001618bc17e80610882009400281650056030c36e812f0342015c0d640338046006400580328057008c00c800b0c5e0bf40308441004a0014001816501861b7402b8c03016a03c2012c0230032002c0308003003e05ac0d781fb25d200540f28025007a09fc36d86dd02aa04d4225820505fa1d340948e031625009600c81fb0006121c073802b03be013c36d81348033000c00c8025006a023422e81fa806b0064001802d006e05fa012c003009206940128035000600642468042804b0124012802d0345012600c800308ba009401a848d012a07ac021c6730011009601180350a560aa437d800300321234024926908ba43a44b18013000a05b40de802504e20ed44ab85c9008607b2024c003003201fc00980378c4e4d8201ac01f0032000c12c862702f500669338003006a008c0018055003e05dc1448019090e0aa413a808d21d24c941178233052214ac33a80788033008c02a80370006121c154827507d6007c189830f061a05dc10e8015045200b4116808d07c205947d6822f23de4ca40e9852b0b363e7c0b6840f046649a4148849f0031010e0b291ee806f00dc021801f02ed010e0468003005205147a88055015608ba01bc035000500b6043800280331ec447b40038046006400f824d005a09ac01b808d040e14ac02180cf0dbe0914001804b022d000e0118043019e1b7c1228019005a00dc046820704c209ac338800301b2448c14380992171010e0118019005a09ac00180d904c2139408b9123050e42e455980bc805b008c00180d9005a006413080cd04d20aa437d86ad0daa033c2f3823d00fe045c1f68045085e01240469325040e0ca424c81df04de02f4056846510a2037442980430c261042024c2510daa033c03f81170032098400180d90bce09bc978825a8007008c00c80cd05521bec13e8049000601640288117094e013489190e9123e48ec20c84170b4619743708c29000901668c4802280a3000c00c8261009219cc00f824d011a081c295826b00a2027c074809b015e28bc47480cf01f21b7c1224051803209ac13080cd009219cc00f824d011a081c295805907c60a1c02e80cf0dbe014202cc02305521bec16382470492090c84f86e1023e01c2001c023003201241ed827d003e0bdc96a930b0ede4a7c1af83e3212e092400192730dc101260118019006e0164934804880b3008c00c8261006e19cc36b8245095a094413e801f049a027c074813f00b223c447690991062017c2f092b105ca0bdc86281d08093045c9b080230032098401b86730daa033c13e90ef00ea179445790990d161df402482f702d201f416883928093008c00c8037003e093436a80751162092c4568833005e033c217804504a209f40e8804901fa0274059805b05ca08d486b8ff4804b008c338804d094e1ec42d3892e8033007c1268019011a081c295800b04d6009408b86dd00a30914025c65704b50096011801f049a006404682070a56002c13584a7009a19d436e82450f6224bc2d3825a8033006436e82448033008c005801904a2007c126826b004a081c2d6849f0f621b6c0b988fb126246cc3068680804b1b6c0238023004a065c00587c70032129c002848f01c21efc035801f017e094403085bb0a5a0334031801d0d360e2c819819b26422bb2012c0230016258c00c4021891e009200fc023012e012c14b800b095a0194028802105521bec06680cf022e09441308045085e19cc9b0802f00ea42b44588265049601b40e880fd00b608d400f80711f360b4a036c02300a2012c00582610b220084067806526c21794339807b048a01d4457909900be) (q (ReplayFast.packedGroup 5 0x81c002865726620acc22d820880070034001859b00ba137436c8245001609ac000807702da162410387b1093e161405188fa8007003402e80cd00060064003805700ee0214005848f01ca00d400e81c70d2e1a6c027920d0ad61594007822b014e00fc012400d802e033c08b800b001a09aa002c005040e01cc08b400d820a0002004c0890001001600181d080030124000800b000a012400f80030066002401480150075002602480010016002400c808500da0124000801f00161bec043802b00a601441d9800d00c5002629980490002007c0058043010e00ac046805300a2056c01687c5003644dc02c87b10092007c0188027010e00ac046802d0076111403440038006008c08b8089004d000e14c800900ee4d840008011091e002c00c802300d600840278003049e0394033858909d205041209134802300249b0801100010026032800500820594004808d000e0064011806b053200e40178311063a0c84026402f891e445c2769245097200d2004c041002200bc0248001091e008c0048026805f00bc0118089022d00be2258041091e00da011c03d003e00bc0498022807b011c017c06f00ea00bc0388000805f012c017808d007a12fc020800b117e01d40228207049a14ac03d4045811a101400588a5008a121c05b84df011200b2020c00100e900f60b28075000237c4000800b00fe000424781650ada1e5c202802f007a023406184bd0016018414c914324a6079c09080410caa095a020c6a5042500be022808d080a01bc025816500ea000401784230d06002c222805501064cc426f88b5117a22a4125807d008212fc6f880d301f613c402d8bb900f2113c29583ff03e605c2020c08d080a000400588a5084600bc02280b7248e010422780d900f617a436c80ce80fb01d40008683080a01bc02a808309be1114046800b114a011404084bf13e6032405b844f00fa172436c8ed109f9020e046802d0112081a040c07500021a0c0378055091e002c0b28df10f5615b403fc52300f101f6000800b00f301e4044807b811a081c1358657048901e6046802d0086195c02c4075811e0122038c68300a901be03280048047011c12840038006022c011406d800647a4011406b8106008a033c06b00450196001809080c7000c118802280c3000c0da405f8006069a018c0030061017630f8022808f000c5bf401d808e007202cc00317bd015e89e802280a747cc01140018046000c000405189c6008a027c0031bd2008a026d1190045012e48080228093000c5a640438006088a01dc003044100d602380b08067000c0e0402d80060662015c003031900a60018150804f) (ReplayFast.packedGroup 1 0xde0104004800b0026003400186d9048a002c1358001011a017a000c1170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32155 : (runProg 6 (evenMask 217) (s32155,get4 s32155 0) p32155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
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
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h68 h70 h85 h94 h98 h104 h108 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32155 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3313,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z918,Z4318,Z918,Z918⟩,⟨Z1736,Z5761,Z1736,Z1736⟩,⟨(R Z2588 u98 98),(R Z7087 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z3570,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R u94 Z1136 94),Z4568,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1909 37),Z6124,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R Z2748 u85 85),(R Z7310 u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u4 Z580 4),Z3763,(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R u27 Z1363 27),Z5066,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2230,(R Z6895 u70 70),Z2230,Z2230⟩,⟨(R u121 Z2939 121),(R Z7550 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z752,Z4096,Z752,Z752⟩,⟨(R u94 Z1543 94),Z5388,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2404,(R Z6980 u70 70),Z2404,Z2404⟩,⟨Z3166,(R (R Z7801 u104 104) u108 108),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),Z4372,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1821,Z5793,Z1821,Z1821⟩,⟨Z2632,(R Z7149 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z437 65),Z3618,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1197 u85 85),Z4616,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1974 37),Z6340,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2792 120),(R Z7376 u104 104),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z634,Z3813,Z634,Z634⟩,⟨(R u91 Z1390 91),Z5108,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2249,(R Z6913 u70 70),Z2249,Z2249⟩,⟨(R u57 Z2955 57),(R Z7663 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z775,Z4152,Z775,Z775⟩,⟨(R u27 Z1565 27),Z5464,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2438,(R Z7006 u70 70),Z2438,Z2438⟩,⟨(R u94 Z3199 94),(R Z7817 u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨Z88,Z3443,Z88,Z88⟩,⟨Z1011,Z4440,Z1011,Z1011⟩,⟨(R u4 Z1838 4),(R Z6040 u70 70),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2663,(R Z7192 u98 98),Z2663,Z2663⟩⟩,⟨⟨Z497,Z3663,Z497,Z497⟩,⟨Z1229,Z4674,Z1229,Z1229⟩,⟨Z2128,(R (R Z6538 u98 98) u104 104),Z2128,Z2128⟩,⟨(R u120 Z2839 120),(R Z7453 u104 104),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z676,Z3858,Z676,Z676⟩,⟨(R u91 Z1423 91),Z5165,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2332,(R Z6931 u70 70),Z2332,Z2332⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7742 u98 98) u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z806,Z4196,Z806,Z806⟩,⟨Z1626,Z5492,Z1626,Z1626⟩,⟨Z2461,(R Z7022 u70 70),Z2461,Z2461⟩,Z3260⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3512,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4508,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1890 101),(R (R Z6072 u70 70) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2687,(R Z7254 u98 98),Z2687,Z2687⟩⟩,⟨⟨(R u27 Z522 27),Z3722,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4956,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2181,(R Z6616 u104 104),Z2181,Z2181⟩,⟨(R u120 (R Z2906 u104 104) 120),(R (R Z7523 u98 98) u104 104),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨(R u94 Z707 94),Z3880,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1527 94),Z5221,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2374,(R (R Z6951 u70 70) u104 104),Z2374,Z2374⟩,⟨(R Z3102 u108 108),(R Z7771 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4256,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1649,Z5616,Z1649,Z1649⟩,⟨Z2541,Z7038,Z2541,Z2541⟩,(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,Z4332,Z924,Z924⟩,⟨Z1773,Z5771,Z1773,Z1773⟩,⟨(R Z2592 u98 98),(R Z7110 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u8 (R u4 Z365 4) 8),Z3577,(R u8 (R u4 Z365 4) 8),(R u8 (R u4 Z365 4) 8)⟩,⟨(R u21 Z1151 21),Z4584,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1913 37),Z6180,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2771,(R Z7335 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z603,Z3780,Z603,Z603⟩,⟨(R u27 Z1377 27),Z5081,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2234,(R Z6899 u70 70),Z2234,Z2234⟩,⟨(R u121 Z2943 121),(R (R Z7645 u98 98) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z758,Z4112,Z758,Z758⟩,⟨(R u94 Z1547 94),Z5409,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2415,(R (R (R Z6994 u70 70) u98 98) u108 108),Z2415,Z2415⟩,⟨Z3175,(R Z7805 u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3384,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u91 Z971 91),Z4384,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u4 Z1825 4),Z5820,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2644,(R Z7157 u108 108),Z2644,Z2644⟩⟩,⟨⟨Z459,Z3633,Z459,Z459⟩,⟨Z1201,Z4628,Z1201,Z1201⟩,⟨(R u101 Z1998 101),(R Z6370 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2797,(R Z7403 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R Z644 u5 5),Z3818,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨(R u37 Z2285 37),(R Z6917 u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2975 121),(R Z7667 u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4162,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u27 Z1572 27),Z5468,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2442,(R (R Z7010 u70 70) u104 104),Z2442,Z2442⟩,⟨(R u94 Z3203 94),(R Z7828 u108 108),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3456,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1028,Z4452,Z1028,Z1028⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z6044 u70 70),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R Z2672 u56 56),(R Z7205 u98 98),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z501,Z3670,Z501,Z501⟩,⟨(R u120 Z1236 120),Z4686,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2138,(R Z6552 u98 98),Z2138,Z2138⟩,⟨Z2850,(R Z7464 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z684,Z3862,Z684,Z684⟩,⟨(R u91 Z1427 91),Z5177,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2348,(R Z6937 u70 70),Z2348,Z2348⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7746 u98 98) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z813,Z4208,Z813,Z813⟩,⟨(R Z1630 u30 30),Z5500,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2477,(R Z7026 u70 70),Z2477,Z2477⟩,Z3265⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3522,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u21 Z1098 21),Z4524,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1895 101),(R Z6080 u70 70),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2692 120),(R Z7266 u104 104),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3742,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1328 u30 30),Z5014,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2207,(R Z6624 u104 104),Z2207,Z2207⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z7529 u98 98),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨(R u94 Z716 94),Z3951,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1531 94),Z5276,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2378,(R Z6955 u70 70),Z2378,Z2378⟩,⟨(R u57 Z3112 57),(R Z7775 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z883,Z4272,Z883,Z883⟩,⟨Z1659,Z5708,Z1659,Z1659⟩,⟨Z2557,Z7053,Z2557,Z2557⟩,(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z4344,Z931,Z931⟩,⟨Z1788,Z5776,Z1788,Z1788⟩,⟨Z2600,(R Z7133 u98 98),Z2600,Z2600⟩⟩,⟨⟨(R u8 Z369 8),Z3591,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1173,Z4592,Z1173,Z1173⟩,⟨(R u37 Z1959 37),(R Z6254 u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2777 u56 56),(R Z7358 u98 98),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3789,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1381 91),Z5092,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2238,(R Z6903 u70 70),Z2238,Z2238⟩,⟨(R u57 Z2947 57),(R Z7649 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z764,Z4128,Z764,Z764⟩,⟨(R u94 Z1551 94),Z5447,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2430,(R (R Z6998 u70 70) u98 98),Z2430,Z2430⟩,⟨(R Z3183 u30 30),(R Z7809 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z980 91),Z4400,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1829,Z5851,Z1829,Z1829⟩,⟨Z2649,(R Z7178 u98 98),Z2649,Z2649⟩⟩,⟨⟨Z478,Z3641,Z478,Z478⟩,⟨Z1206,Z4648,Z1206,Z1206⟩,⟨(R Z2032 u56 56),(R Z6462 u104 104),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨Z2821,(R Z7426 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z666,Z3824,Z666,Z666⟩,⟨(R u27 Z1398 27),Z5151,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2310 101),(R Z6923 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2979 121),Z7683,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z789,Z4168,Z789,Z789⟩,⟨(R u91 Z1586 91),Z5474,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2447,(R (R Z7014 u70 70) u104 104),Z2447,Z2447⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1038 u68 68),Z4472,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1876 37),(R Z6056 u70 70),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u120 Z2678 120),(R Z7230 u104 104),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z507,Z3692,Z507,Z507⟩,⟨(R u120 Z1245 120),Z4700,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6570 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 Z2889 120),(R Z7469 u108 108),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z694 u30 30),Z3868,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1446,Z5191,Z1446,Z1446⟩,⟨Z2353,(R Z6941 u70 70),Z2353,Z2353⟩,⟨Z3074,(R (R Z7751 u98 98) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z822,Z4224,Z822,Z822⟩,⟨(R u94 Z1635 94),Z5529,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7030 u70 70),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3271⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3531,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u21 Z1105 21),Z4536,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1899 101),(R Z6088 u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2703 37),(R Z7270 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z554 91),Z3747,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1344 94),Z5020,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2221 u108 108),(R Z6885 u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z7539 u104 104) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z726,Z4064,Z726,Z726⟩,⟨(R u94 Z1535 94),Z5363,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2382,(R (R Z6972 u70 70) u98 98),Z2382,Z2382⟩,⟨(R u121 Z3142 121),(R Z7781 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z896,Z4288,Z896,Z896⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5716,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2563,(R Z7061 u108 108),Z2563,Z2563⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z4358,Z935,Z935⟩,⟨Z1817,Z5782,Z1817,Z1817⟩,⟨Z2616,(R (R Z7145 u104 104) u108 108),Z2616,Z2616⟩⟩,⟨⟨(R u8 Z373 8),Z3614,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1193,Z4600,Z1193,Z1193⟩,⟨(R u37 Z1969 37),Z6304,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2781 120),(R Z7372 u104 104),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z621,Z3799,Z621,Z621⟩,⟨(R u91 Z1385 91),Z5099,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2242,(R (R Z6909 u70 70) u104 104),Z2242,Z2242⟩,⟨(R u57 Z2951 57),Z7656,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z771,Z4140,Z771,Z771⟩,⟨(R u27 Z1558 27),Z5454,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,(R (R Z7002 u70 70) u108 108),Z2434,Z2434⟩,⟨(R u94 Z3193 94),(R Z7813 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1002,Z4424,Z1002,Z1002⟩,⟨(R u4 Z1833 4),(R Z6032 u70 70),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2656,Z7182,Z2656,Z2656⟩⟩,⟨⟨Z488,Z3647,Z488,Z488⟩,⟨(R u8 Z1213 8),Z4664,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u121 Z2102 121),Z6488,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2829 u56 56),(R (R Z7445 u98 98) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z671,Z3835,Z671,Z671⟩,⟨(R u27 Z1403 27),Z5158,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),(R Z6927 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2998,(R Z7737 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u8 Z794 8),Z4182,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u91 Z1596 91),Z5481,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2452,(R (R Z7018 u70 70) u108 108),Z2452,Z2452⟩,Z3245⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3496,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u21 Z1044 21),Z4488,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1882 37),(R Z6068 u70 70),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2682,(R (R Z7249 u98 98) u104 104),Z2682,Z2682⟩⟩,⟨⟨Z511,Z3715,Z511,Z511⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4728,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2168 u98 98),(R Z6606 u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 Z2896 120),(R Z7505 u108 108),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u94 Z700 94),Z3876,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R Z1470 u30 30),Z5214,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2366,(R Z6945 u70 70),Z2366,Z2366⟩,⟨Z3093,(R Z7759 u98 98),Z3093,Z3093⟩⟩,⟨⟨(R Z828 u72 72),Z4244,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u94 Z1644 94),Z5552,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u121 Z2516 121),(R Z7034 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3280⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3564,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1114,Z4556,Z1114,Z1114⟩,⟨(R u101 Z1904 101),(R Z6096 u70 70),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2732 101),Z7280,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z560,Z3754,Z560,Z560⟩,⟨(R u94 Z1351 94),Z5029,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2226,(R (R Z6891 u70 70) u98 98),Z2226,Z2226⟩,⟨(R u121 Z2933 121),(R Z7543 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z745,Z4080,Z745,Z745⟩,⟨(R u94 Z1539 94),Z5379,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2389,(R Z6976 u70 70),Z2389,Z2389⟩,⟨(R u121 Z3150 121),(R (R Z7797 u104 104) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z904,Z4304,Z904,Z904⟩,⟨Z1726,Z5754,Z1726,Z1726⟩,⟨Z2574,(R Z7075 u108 108),Z2574,Z2574⟩,(R u120 Z3307 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3317,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z920,Z4320,Z920,Z920⟩,⟨Z1737,Z5763,Z1737,Z1737⟩,⟨Z2589,Z7092,Z2589,Z2589⟩⟩,⟨⟨(R u8 Z362 8),Z3572,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u94 Z1139 94),Z4572,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1910 37),(R Z6138 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2753,Z7311,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z583 4),Z3775,(R u4 Z583 4),(R u4 Z583 4)⟩,⟨(R u27 Z1364 27),Z5072,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2231,(R Z6896 u70 70),Z2231,Z2231⟩,⟨(R u121 Z2940 121),Z7554,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z753,Z4098,Z753,Z753⟩,⟨(R u94 Z1544 94),Z5401,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2406,(R Z6981 u70 70),Z2406,Z2406⟩,⟨Z3169,(R (R Z7802 u104 104) u108 108),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z964 91),Z4376,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u4 Z1822 4),Z5796,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2633,(R Z7150 u104 104),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z441 65),Z3619,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1198 u85 85),Z4620,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1995 101),Z6348,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2793 120),(R Z7378 u108 108),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R Z640 u5 5),Z3814,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1391 91),Z5113,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2276,(R Z6914 u70 70),Z2276,Z2276⟩,⟨(R u57 Z2956 57),(R Z7664 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z776,Z4154,Z776,Z776⟩,⟨(R u27 Z1566 27),Z5465,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2439,(R Z7007 u70 70),Z2439,Z2439⟩,⟨(R u94 Z3200 94),(R Z7818 u108 108),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3445,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1016,Z4444,Z1016,Z1016⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6041 u70 70),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2667,(R Z7194 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z498,Z3665,Z498,Z498⟩,⟨(R u120 Z1231 120),Z4676,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2130,(R (R Z6540 u98 98) u104 104),Z2130,Z2130⟩,⟨(R u120 Z2841 120),(R (R Z7461 u104 104) u108 108),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z678,Z3859,Z678,Z678⟩,⟨(R u91 Z1424 91),Z5171,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2341,(R Z6932 u70 70),Z2341,Z2341⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7743 u98 98) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z807,Z4200,Z807,Z807⟩,⟨(R Z1627 u30 30),Z5493,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2464,(R Z7023 u70 70),Z2464,Z2464⟩,Z3262⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3517,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4512,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1891 101),(R (R Z6074 u70 70) u108 108),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2688,(R Z7257 u104 104),Z2688,Z2688⟩⟩,⟨⟨(R u27 Z528 27),Z3724,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4963,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2188,(R Z6618 u104 104),Z2188,Z2188⟩,⟨(R u120 Z2907 120),(R (R Z7524 u98 98) u108 108),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u94 Z709 94),Z3881,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1528 94),Z5268,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2375,(R (R Z6952 u70 70) u108 108),Z2375,Z2375⟩,⟨(R Z3103 u108 108),(R Z7772 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4260,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1651,Z5635,Z1651,Z1651⟩,⟨Z2548,(R Z7043 u98 98),Z2548,Z2548⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,Z4334,Z927,Z927⟩,⟨Z1775,Z5772,Z1775,Z1775⟩,⟨(R Z2593 u98 98),(R Z7128 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u8 (R u4 Z366 4) 8),Z3578,(R u8 (R u4 Z366 4) 8),(R u8 (R u4 Z366 4) 8)⟩,⟨(R u21 Z1152 21),Z4586,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1914 37),Z6188,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2774 u56 56),Z7341,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R Z612 u68 68),Z3783,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1378 91),Z5082,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2235,(R Z6900 u70 70),Z2235,Z2235⟩,⟨(R u121 Z2944 121),(R Z7646 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z759,Z4116,Z759,Z759⟩,⟨(R u94 Z1548 94),Z5421,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2418,(R (R Z6995 u70 70) u98 98),Z2418,Z2418⟩,⟨(R Z3180 u30 30),(R Z7806 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3385,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z973 91),Z4388,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1826,Z5829,Z1826,Z1826⟩,⟨Z2645,Z7162,Z2645,Z2645⟩⟩,⟨⟨Z471,Z3635,Z471,Z471⟩,⟨Z1202,Z4632,Z1202,Z1202⟩,⟨(R u101 Z1999 101),(R Z6454 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2804,Z7405,Z2804,Z2804⟩⟩,⟨⟨Z645,Z3820,Z645,Z645⟩,⟨(R u27 Z1395 27),Z5148,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2291 37),(R Z6918 u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2976 121),(R Z7670 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z780,Z4163,Z780,Z780⟩,⟨(R u91 Z1580 91),Z5470,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2443,(R (R Z7011 u70 70) u104 104),Z2443,Z2443⟩,⟨(R u94 Z3204 94),Z7836,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1030,Z4460,Z1030,Z1030⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R Z6046 u70 70),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R Z2673 u56 56),(R Z7207 u104 104),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z504,Z3689,Z504,Z504⟩,⟨Z1238,Z4688,Z1238,Z1238⟩,⟨Z2140,(R Z6554 u98 98),Z2140,Z2140⟩,⟨Z2858,(R Z7465 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z686,Z3863,Z686,Z686⟩,⟨(R u91 Z1428 91),Z5180,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2350,(R (R Z6938 u70 70) u104 104),Z2350,Z2350⟩,⟨Z3052,(R (R Z7747 u98 98) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z815,Z4212,Z815,Z815⟩,⟨Z1631,Z5506,Z1631,Z1631⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7027 u70 70),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3267⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3524,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u21 Z1099 21),Z4528,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1896 101),(R Z6082 u70 70),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2693,(R Z7267 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u91 Z546 91),Z3743,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1329 u30 30),Z5015,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2217 u108 108),(R Z6626 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z7531 u104 104),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R Z719 u70 70),Z4052,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u94 Z1532 94),Z5317,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2379,(R Z6956 u70 70),Z2379,Z2379⟩,⟨(R u57 Z3118 57),(R Z7776 u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z885,Z4276,Z885,Z885⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5710,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2558,Z7056,Z2558,Z2558⟩,(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,Z4346,Z932,Z932⟩,⟨Z1799,Z5778,Z1799,Z1799⟩,⟨Z2604,(R Z7135 u98 98),Z2604,Z2604⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z3593,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1180,Z4594,Z1180,Z1180⟩,⟨(R u37 Z1960 37),(R Z6256 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2778,(R Z7362 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3792,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1382 91),Z5093,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2239,(R Z6905 u70 70),Z2239,Z2239⟩,⟨(R u57 Z2948 57),(R Z7650 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z765,Z4130,Z765,Z765⟩,⟨(R u94 Z1552 94),Z5448,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2431,(R (R Z6999 u70 70) u98 98),Z2431,Z2431⟩,⟨(R Z3184 u30 30),(R Z7810 u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,Z4412,Z985,Z985⟩,⟨Z1830,Z5852,Z1830,Z1830⟩,⟨Z2650,Z7179,Z2650,Z2650⟩⟩,⟨⟨Z480,Z3642,Z480,Z480⟩,⟨(R u8 Z1207 8),Z4650,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u57 Z2067 57),(R Z6464 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2824,(R Z7427 u108 108),Z2824,Z2824⟩⟩,⟨⟨Z668,Z3825,Z668,Z668⟩,⟨(R u27 Z1399 27),Z5154,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2311 101),(R (R Z6924 u70 70) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2980 121),(R (R Z7733 u98 98) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4172,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u91 Z1590 91),Z5475,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2448,(R (R Z7015 u70 70) u104 104),Z2448,Z2448⟩,Z3233⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z3489,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R Z1039 u68 68),Z4476,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1878 37),(R (R Z6062 u70 70) u98 98),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u120 Z2679 120),(R Z7231 u108 108),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z508,Z3694,Z508,Z508⟩,⟨(R Z1248 u72 72),Z4704,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6572 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u120 Z2890 120),Z7477,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z695 u30 30),Z3873,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨Z2354,(R Z6942 u70 70),Z2354,Z2354⟩,⟨Z3075,(R (R Z7753 u98 98) u108 108),Z3075,Z3075⟩⟩,⟨⟨(R Z824 u72 72),Z4228,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1640,Z5542,Z1640,Z1640⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7031 u70 70),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3274⟩⟩,⟨⟨⟨Z352,Z3539,Z352,Z352⟩,⟨Z1107,Z4544,Z1107,Z1107⟩,⟨(R u101 Z1901 101),(R Z6090 u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7271 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u91 Z555 91),Z3749,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1345 94),Z5021,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2222,(R Z6886 u70 70),Z2222,Z2222⟩,⟨(R u121 Z2930 121),(R Z7540 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z728,Z4068,Z728,Z728⟩,⟨(R u94 Z1536 94),Z5373,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2385,(R Z6973 u70 70),Z2385,Z2385⟩,⟨(R u121 Z3143 121),Z7789,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z898,Z4290,Z898,Z898⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5735,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2565,Z7066,Z2565,Z2565⟩,(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3359,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,Z4360,Z936,Z936⟩,⟨Z1818,Z5787,Z1818,Z1818⟩,⟨Z2618,(R Z7146 u104 104),Z2618,Z2618⟩⟩,⟨⟨Z406,Z3615,Z406,Z406⟩,⟨Z1194,Z4604,Z1194,Z1194⟩,⟨(R u37 Z1970 37),(R Z6312 u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2783 120),(R Z7373 u104 104),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z622,Z3800,Z622,Z622⟩,⟨(R u91 Z1387 91),Z5100,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2243,(R (R Z6910 u70 70) u108 108),Z2243,Z2243⟩,⟨(R u57 Z2952 57),(R (R Z7660 u104 104) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z772,Z4144,Z772,Z772⟩,⟨(R u27 Z1559 27),Z5461,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,(R Z7003 u70 70),Z2435,Z2435⟩,⟨(R u94 Z3194 94),(R Z7814 u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u4 Z1003 4),Z4428,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u4 Z1834 4),(R Z6034 u70 70),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2657,Z7184,Z2657,Z2657⟩⟩,⟨⟨Z489,Z3649,Z489,Z489⟩,⟨(R u8 Z1215 8),Z4666,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u121 Z2106 121),(R Z6534 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2830 u56 56),(R Z7447 u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z672,Z3837,Z672,Z672⟩,⟨(R u27 Z1404 27),Z5159,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),(R Z6928 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7738 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u8 Z795 8),Z4184,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1597 91),Z5487,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2454,(R (R Z7019 u70 70) u108 108),Z2454,Z2454⟩,Z3247⟩⟩,⟨⟨⟨(R u4 Z165 4),Z3508,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨(R u21 Z1046 21),Z4490,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1885 37),(R (R Z6069 u70 70) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 Z2684 120),(R (R Z7250 u98 98) u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z512,Z3716,Z512,Z512⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4732,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6608 u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u120 Z2898 120),Z7506,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z701,Z3877,Z701,Z701⟩,⟨(R u94 Z1476 94),Z5215,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2367,(R Z6947 u70 70),Z2367,Z2367⟩,⟨(R Z3099 u108 108),(R Z7763 u98 98),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z829 u72 72),Z4248,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u94 Z1646 94),Z5557,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2525 121),(R Z7035 u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3283⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3566,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1121 u30 30),Z4560,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u37 Z1906 37),(R Z6098 u70 70),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u101 Z2734 101),(R Z7299 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z565,Z3755,Z565,Z565⟩,⟨(R u94 Z1352 94),Z5033,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2227,(R Z6892 u70 70),Z2227,Z2227⟩,⟨(R u121 Z2934 121),(R Z7544 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z747,Z4084,Z747,Z747⟩,⟨(R u94 Z1540 94),Z5380,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2392,(R Z6977 u70 70),Z2392,Z2392⟩,⟨Z3155,(R (R Z7798 u104 104) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z906,Z4308,Z906,Z906⟩,⟨Z1733,Z5758,Z1733,Z1733⟩,⟨Z2580,Z7076,Z2580,Z2580⟩,(R u120 Z3308 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z922,Z4324,Z922,Z922⟩,⟨Z1765,Z5765,Z1765,Z1765⟩,⟨(R Z2590 u98 98),(R Z7108 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨(R u8 Z363 8),Z3574,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4578,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1911 37),(R Z6140 u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2758,(R Z7312 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z588,Z3776,Z588,Z588⟩,⟨(R u27 Z1371 27),Z5078,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2232,(R Z6897 u70 70),Z2232,Z2232⟩,⟨(R u121 Z2941 121),(R Z7643 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z754,Z4100,Z754,Z754⟩,⟨(R u94 Z1545 94),Z5403,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2407,(R (R Z6992 u70 70) u98 98),Z2407,Z2407⟩,⟨Z3170,(R Z7803 u104 104),Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z967 91),Z4379,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1823,Z5799,Z1823,Z1823⟩,⟨Z2641,(R Z7151 u104 104),Z2641,Z2641⟩⟩,⟨⟨(R u65 Z443 65),Z3620,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1199,Z4624,Z1199,Z1199⟩,⟨(R u101 Z1996 101),(R Z6364 u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 Z2794 120),Z7399,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z642 u5 5),Z3816,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1392 91),Z5129,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2278 37),(R Z6915 u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),(R Z7665 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z777,Z4156,Z777,Z777⟩,⟨(R u27 Z1570 27),Z5466,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2440,(R Z7008 u70 70),Z2440,Z2440⟩,⟨Z3201,(R Z7822 u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3449,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1019,Z4446,Z1019,Z1019⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R Z6042 u70 70),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R Z2668 u56 56),Z7196,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z499,Z3666,Z499,Z499⟩,⟨Z1232,Z4682,Z1232,Z1232⟩,⟨Z2132,(R (R Z6542 u98 98) u108 108),Z2132,Z2132⟩,⟨(R u120 Z2842 120),(R Z7462 u104 104),(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨Z680,Z3860,Z680,Z680⟩,⟨(R u91 Z1425 91),Z5172,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2342,(R Z6934 u70 70),Z2342,Z2342⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7744 u98 98) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z809,Z4204,Z809,Z809⟩,⟨(R Z1628 u30 30),Z5496,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2465,(R Z7024 u70 70),Z2465,Z2465⟩,Z3263⟩⟩,⟨⟨⟨Z300,Z3519,Z300,Z300⟩,⟨Z1095,Z4516,Z1095,Z1095⟩,⟨(R u101 Z1893 101),(R (R Z6076 u70 70) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2690 120),Z7259,(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u27 Z531 27),Z3726,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1307,Z5012,Z1307,Z1307⟩,⟨Z2193,(R Z6620 u104 104),Z2193,Z2193⟩,⟨(R u120 (R Z2908 u104 104) 120),(R Z7525 u98 98),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z710,Z3882,Z710,Z710⟩,⟨(R u94 Z1529 94),Z5272,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2376,(R Z6953 u70 70),Z2376,Z2376⟩,⟨Z3105,(R Z7773 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z859 65),Z4264,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1652,Z5667,Z1652,Z1652⟩,⟨Z2553,(R Z7045 u104 104),Z2553,Z2553⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z4336,Z929,Z929⟩,⟨Z1786,Z5773,Z1786,Z1786⟩,⟨Z2594,(R (R Z7129 u98 98) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u8 Z367 8),Z3579,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1154,Z4587,Z1154,Z1154⟩,⟨(R u37 Z1915 37),(R Z6194 u98 98),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2775 u56 56),(R (R Z7354 u98 98) u104 104),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3784,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1379 91),Z5085,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2236,(R Z6901 u70 70),Z2236,Z2236⟩,⟨(R u121 Z2945 121),(R Z7647 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z760,Z4120,Z760,Z760⟩,⟨(R u94 Z1549 94),Z5444,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2421,(R (R Z6996 u70 70) u98 98),Z2421,Z2421⟩,⟨(R Z3181 u30 30),(R Z7807 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3388,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z977 91),Z4396,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u4 Z1827 4),Z5841,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2646,Z7173,Z2646,Z2646⟩⟩,⟨⟨Z472,Z3637,Z472,Z472⟩,⟨Z1203,Z4640,Z1203,Z1203⟩,⟨(R u101 Z2000 101),(R Z6456 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2806,Z7408,Z2806,Z2806⟩⟩,⟨⟨Z650,Z3822,Z650,Z650⟩,⟨(R u27 Z1396 27),Z5149,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2304 101),(R Z6920 u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2977 121),Z7673,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z783,Z4164,Z783,Z783⟩,⟨(R u91 Z1584 91),Z5471,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2445,(R (R Z7012 u70 70) u104 104),Z2445,Z2445⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1036 u68 68),Z4464,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1873 37),(R Z6048 u70 70),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u120 Z2674 120),Z7209,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨Z505,Z3690,Z505,Z505⟩,⟨(R u120 Z1240 120),Z4690,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2150,(R Z6556 u98 98),Z2150,Z2150⟩,⟨(R u120 Z2886 120),(R Z7466 u104 104),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z689,Z3864,Z689,Z689⟩,⟨(R u91 Z1429 91),Z5181,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2351,(R (R Z6939 u70 70) u108 108),Z2351,Z2351⟩,⟨Z3069,(R (R Z7748 u98 98) u108 108),Z3069,Z3069⟩⟩,⟨⟨Z816,Z4216,Z816,Z816⟩,⟨(R Z1632 u30 30),Z5507,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7028 u70 70),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3268⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3525,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u21 Z1101 21),Z4530,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1897 101),(R Z6084 u70 70),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2697,(R Z7268 u104 104),Z2697,Z2697⟩⟩,⟨⟨(R u91 Z548 91),Z3745,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1330 u30 30),Z5016,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2219 u108 108),Z6708,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2915 57),Z7536,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z724,Z4056,Z724,Z724⟩,⟨(R u94 Z1533 94),Z5324,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2380,(R Z6957 u70 70),Z2380,Z2380⟩,⟨(R u121 Z3132 121),(R Z7778 u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z892,Z4280,Z892,Z892⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5712,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2560,(R Z7058 u98 98),Z2560,Z2560⟩,(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z4348,Z933,Z933⟩,⟨Z1813,Z5780,Z1813,Z1813⟩,⟨Z2606,(R Z7137 u104 104),Z2606,Z2606⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z3595,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1182,Z4596,Z1182,Z1182⟩,⟨(R u37 Z1961 37),(R Z6262 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2779 u56 56),(R (R Z7370 u104 104) u108 108),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3793,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1383 91),Z5095,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2240,(R (R Z6907 u70 70) u98 98),Z2240,Z2240⟩,⟨(R u57 Z2949 57),(R Z7652 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z768,Z4132,Z768,Z768⟩,⟨Z1553,Z5451,Z1553,Z1553⟩,⟨Z2432,(R (R Z7000 u70 70) u98 98),Z2432,Z2432⟩,⟨(R u94 Z3188 94),(R Z7811 u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3420,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,Z4416,Z989,Z989⟩,⟨(R u4 Z1831 4),Z5854,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2651,(R Z7180 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z481,Z3644,Z481,Z481⟩,⟨(R u8 Z1209 8),Z4652,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2093 121),Z6472,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2826,Z7428,Z2826,Z2826⟩⟩,⟨⟨Z669,Z3830,Z669,Z669⟩,⟨(R u27 Z1400 27),Z5155,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2313 101),(R (R Z6925 u70 70) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2981 121),(R (R Z7734 u98 98) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4178,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u91 Z1591 91),Z5478,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2449,(R (R Z7016 u70 70) u108 108),Z2449,Z2449⟩,Z3234⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z3491,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R Z1040 u68 68),Z4480,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1879 37),(R (R Z6064 u70 70) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2680 120),Z7232,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z509,Z3707,Z509,Z509⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4708,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2166 u108 108),Z6588,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u120 Z2892 120),(R Z7502 u98 98),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R Z697 u30 30),Z3874,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u21 Z1461 21),Z5212,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2355,(R Z6943 u70 70),Z2355,Z2355⟩,⟨Z3076,(R Z7755 u98 98),Z3076,Z3076⟩⟩,⟨⟨(R Z825 u72 72),Z4230,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1642,Z5548,Z1642,Z1642⟩,⟨(R u57 Z2490 57),(R Z7032 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3276⟩⟩,⟨⟨⟨(R u8 (R u4 Z354 4) 8),Z3545,(R u8 (R u4 Z354 4) 8),(R u8 (R u4 Z354 4) 8)⟩,⟨Z1108,Z4548,Z1108,Z1108⟩,⟨(R u101 Z1902 101),(R Z6092 u70 70),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7272 u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3750,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1347,Z5022,Z1347,Z1347⟩,⟨Z2224,(R Z6887 u70 70),Z2224,Z2224⟩,⟨(R u121 Z2931 121),(R Z7541 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z733,Z4072,Z733,Z733⟩,⟨(R u94 Z1537 94),Z5376,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2386,(R (R Z6974 u70 70) u104 104),Z2386,Z2386⟩,⟨(R u121 Z3144 121),Z7791,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z901,Z4292,Z901,Z901⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5736,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2566,Z7070,Z2566,Z2566⟩,(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3372,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z941 27),Z4364,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1819,Z5788,Z1819,Z1819⟩,⟨Z2626,(R Z7147 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z411 1),Z3616,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1195 u85 85),Z4612,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1971 37),(R Z6318 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2790 120),(R Z7374 u104 104),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z628,Z3810,Z628,Z628⟩,⟨(R u91 Z1388 91),Z5101,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2245,(R Z6911 u70 70),Z2245,Z2245⟩,⟨(R u57 Z2953 57),(R Z7661 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z773,Z4148,Z773,Z773⟩,⟨(R u27 Z1560 27),Z5462,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2436,(R Z7004 u70 70),Z2436,Z2436⟩,⟨(R u94 Z3197 94),(R Z7815 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u4 Z1005 4),Z4432,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u4 Z1836 4),(R Z6036 u70 70),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z7188,Z2661,Z2661⟩⟩,⟨⟨Z492,Z3651,Z492,Z492⟩,⟨(R u8 Z1218 8),Z4668,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2112,(R Z6536 u98 98),Z2112,Z2112⟩,⟨(R Z2831 u56 56),(R Z7449 u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z673,Z3841,Z673,Z673⟩,⟨(R u91 Z1421 91),Z5162,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),(R Z6929 u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7740 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z796,Z4188,Z796,Z796⟩,⟨(R u91 Z1598 91),Z5488,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2455,(R (R Z7020 u70 70) u108 108),Z2455,Z2455⟩,Z3258⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3509,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4492,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z6070 u70 70) u104 104),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R u120 Z2685 120),(R Z7251 u98 98),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u27 Z515 27),Z3718,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4912,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,(R Z6610 u104 104),Z2170,Z2170⟩,⟨(R u120 Z2900 120),Z7509,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u94 Z703 94),Z3878,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1483 94),Z5219,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2368,(R (R Z6949 u70 70) u98 98),Z2368,Z2368⟩,⟨Z3100,(R (R Z7769 u104 104) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z830,Z4250,Z830,Z830⟩,⟨(R u94 Z1647 94),Z5570,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u121 Z2529 121),(R Z7036 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u8 (R u4 Z358 4) 8),Z3568,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨(R u94 Z1132 94),Z4564,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1907 37),(R Z6100 u70 70),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u101 Z2738 101),(R Z7300 u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u4 Z576 4),Z3756,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨Z1353,Z5039,Z1353,Z1353⟩,⟨Z2228,(R (R Z6893 u70 70) u104 104),Z2228,Z2228⟩,⟨(R u121 Z2935 121),(R Z7545 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z749,Z4088,Z749,Z749⟩,⟨(R u94 Z1541 94),Z5381,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2401,(R Z6978 u70 70),Z2401,Z2401⟩,⟨Z3158,(R (R Z7799 u104 104) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z908,Z4312,Z908,Z908⟩,⟨Z1734,Z5759,Z1734,Z1734⟩,⟨Z2582,Z7078,Z2582,Z2582⟩,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3325,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z923,Z4328,Z923,Z923⟩,⟨Z1771,Z5767,Z1771,Z1771⟩,⟨(R Z2591 u98 98),Z7109,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨(R u8 (R u4 Z364 4) 8),Z3575,(R u8 (R u4 Z364 4) 8),(R u8 (R u4 Z364 4) 8)⟩,⟨Z1148,Z4580,Z1148,Z1148⟩,⟨(R u37 Z1912 37),Z6178,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2770,(R Z7333 u98 98),Z2770,Z2770⟩⟩,⟨⟨Z592,Z3778,Z592,Z592⟩,⟨(R u27 Z1372 27),Z5079,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2233,(R Z6898 u70 70),Z2233,Z2233⟩,⟨(R u121 Z2942 121),(R (R Z7644 u98 98) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z755,Z4104,Z755,Z755⟩,⟨(R u94 Z1546 94),Z5405,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2414,(R (R (R Z6993 u70 70) u98 98) u104 104),Z2414,Z2414⟩,⟨Z3172,(R Z7804 u104 104),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z970 91),Z4380,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1824,Z5805,Z1824,Z1824⟩,⟨Z2642,(R Z7153 u108 108),Z2642,Z2642⟩⟩,⟨⟨Z455,Z3632,Z455,Z455⟩,⟨(R Z1200 u85 85),Z4626,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1997 101),Z6366,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2795 120),(R Z7401 u98 98),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R Z643 u5 5),Z3817,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1393 91),Z5131,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2284 37),(R Z6916 u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2974 121),(R Z7666 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,⟨(R u27 Z1571 27),Z5467,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2441,(R (R (R Z7009 u70 70) u104 104) u108 108),Z2441,Z2441⟩,⟨(R u94 Z3202 94),(R Z7826 u108 108),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1026,Z4448,Z1026,Z1026⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z6043 u70 70),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R Z2670 u56 56),Z7203,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z500,Z3668,Z500,Z500⟩,⟨(R u120 Z1234 120),Z4684,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2135,(R (R Z6544 u98 98) u108 108),Z2135,Z2135⟩,⟨Z2845,(R Z7463 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z682,Z3861,Z682,Z682⟩,⟨(R u91 Z1426 91),Z5176,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2345,(R (R Z6936 u70 70) u98 98),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7745 u98 98) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z810,Z4206,Z810,Z810⟩,⟨(R Z1629 u30 30),Z5497,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2471,(R Z7025 u70 70),Z2471,Z2471⟩,Z3264⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3521,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u21 Z1096 21),Z4520,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1894 101),(R Z6078 u70 70),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2691 120),(R (R Z7265 u104 104) u108 108),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u91 Z541 91),Z3727,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1321,Z5013,Z1321,Z1321⟩,⟨Z2195,(R Z6622 u104 104),Z2195,Z2195⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z7528 u98 98),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u94 Z713 94),Z3891,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1530 94),Z5274,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2377,(R Z6954 u70 70),Z2377,Z2377⟩,⟨(R u57 Z3106 57),(R Z7774 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4268,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1657,Z5671,Z1657,Z1657⟩,⟨Z2554,Z7047,Z2554,Z2554⟩,(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,Z4342,Z930,Z930⟩,⟨Z1787,Z5774,Z1787,Z1787⟩,⟨Z2598,(R Z7131 u98 98),Z2598,Z2598⟩⟩,⟨⟨(R u8 Z368 8),Z3589,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u21 Z1164 21),Z4588,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1939 101),(R Z6196 u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2776 u56 56),(R Z7356 u98 98),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R Z614 u108 108),Z3786,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1380 91),Z5086,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2237,(R Z6902 u70 70),Z2237,Z2237⟩,⟨Z2946,(R Z7648 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z761,Z4124,Z761,Z761⟩,⟨(R u94 Z1550 94),Z5445,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2427,(R (R Z6997 u70 70) u98 98),Z2427,Z2427⟩,⟨(R Z3182 u30 30),(R Z7808 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3412,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z979 91),Z4398,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u4 Z1828 4),Z5850,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2647,Z7176,Z2647,Z2647⟩⟩,⟨⟨Z475,Z3639,Z475,Z475⟩,⟨(R u8 Z1204 8),Z4644,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2029 8),Z6460,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2817,(R Z7424 u98 98),Z2817,Z2817⟩⟩,⟨⟨Z665,Z3823,Z665,Z665⟩,⟨(R u27 Z1397 27),Z5150,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2307 101),(R (R Z6922 u70 70) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2978 121),Z7675,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4166,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u91 Z1585 91),Z5472,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2446,(R (R Z7013 u70 70) u104 104),Z2446,Z2446⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3465,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1037,Z4468,Z1037,Z1037⟩,⟨(R u37 Z1875 37),(R Z6054 u70 70),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2676,(R Z7228 u98 98),Z2676,Z2676⟩⟩,⟨⟨Z506,Z3691,Z506,Z506⟩,⟨(R u120 Z1242 120),Z4692,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2162,(R Z6564 u98 98),Z2162,Z2162⟩,⟨(R u120 Z2887 120),(R Z7467 u104 104),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z692 u30 30),Z3866,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u91 Z1430 91),Z5190,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2352,(R Z6940 u70 70),Z2352,Z2352⟩,⟨Z3073,(R (R Z7750 u98 98) u108 108),Z3073,Z3073⟩⟩,⟨⟨Z819,Z4220,Z819,Z819⟩,⟨(R u94 Z1634 94),Z5508,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2484 u108 108),(R Z7029 u70 70),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3270⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3530,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u21 Z1102 21),Z4532,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1898 101),(R Z6086 u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2700,(R Z7269 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z550 91),Z3746,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1331,Z5018,Z1331,Z1331⟩,⟨(R Z2220 u108 108),(R Z6884 u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2918 57),Z7537,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z725,Z4060,Z725,Z725⟩,⟨(R u94 Z1534 94),Z5330,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2381,(R Z6958 u70 70),Z2381,Z2381⟩,⟨(R u121 Z3138 121),(R Z7780 u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z894,Z4284,Z894,Z894⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5714,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2562,(R Z7060 u104 104),Z2562,Z2562⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,Z4352,Z934,Z934⟩,⟨Z1814,Z5781,Z1814,Z1814⟩,⟨Z2613,(R Z7138 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z3613,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1184,Z4598,Z1184,Z1184⟩,⟨(R u37 Z1962 37),(R Z6264 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u120 Z2780 120),(R Z7371 u104 104),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z618,Z3794,Z618,Z618⟩,⟨(R u91 Z1384 91),Z5096,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2241,(R Z6908 u70 70),Z2241,Z2241⟩,⟨(R u57 Z2950 57),(R Z7653 u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z770,Z4136,Z770,Z770⟩,⟨(R u27 Z1554 27),Z5452,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,(R (R Z7001 u70 70) u104 104),Z2433,Z2433⟩,⟨Z3192,(R Z7812 u104 104),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u4 Z1001 4),Z4420,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1832,(R Z6030 u70 70),Z1832,Z1832⟩,⟨Z2655,(R Z7181 u108 108),Z2655,Z2655⟩⟩,⟨⟨Z483,Z3645,Z483,Z483⟩,⟨Z1212,Z4656,Z1212,Z1212⟩,⟨(R u121 Z2100 121),Z6476,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2827 u56 56),Z7431,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z670,Z3833,Z670,Z670⟩,⟨(R u27 Z1401 27),Z5156,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2316 101),(R Z6926 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2982 121),(R Z7735 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z793,Z4180,Z793,Z793⟩,⟨(R u91 Z1592 91),Z5479,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2451,(R (R Z7017 u70 70) u108 108),Z2451,Z2451⟩,Z3237⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z3495,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨(R Z1041 u68 68),Z4484,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1880 37),(R Z6066 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2681,(R Z7248 u98 98),Z2681,Z2681⟩⟩,⟨⟨Z510,Z3708,Z510,Z510⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4724,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6602 u104 104) u108 108),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u120 Z2894 120),(R Z7504 u104 104),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z698,Z3875,Z698,Z698⟩,⟨(R u21 Z1467 21),Z5213,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2365,(R Z6944 u70 70),Z2365,Z2365⟩,⟨Z3077,(R Z7756 u98 98),Z3077,Z3077⟩⟩,⟨⟨(R Z827 u72 72),Z4232,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u94 Z1643 94),Z5550,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2497 57),(R Z7033 u70 70),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3277⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3563,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1111,Z4552,Z1111,Z1111⟩,⟨(R u101 Z1903 101),(R Z6094 u70 70),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2729 101),Z7279,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3752,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1350 94),Z5026,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2225,(R Z6889 u70 70),Z2225,Z2225⟩,⟨(R u121 Z2932 121),(R Z7542 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z739,Z4076,Z739,Z739⟩,⟨(R u94 Z1538 94),Z5377,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2388,(R (R Z6975 u70 70) u108 108),Z2388,Z2388⟩,⟨(R u121 Z3149 121),Z7793,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z903,Z4296,Z903,Z903⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5737,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2571,(R Z7074 u104 104),Z2571,Z2571⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3375,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z945 27),Z4368,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1820,Z5789,Z1820,Z1820⟩,⟨Z2627,(R Z7148 u104 104),Z2627,Z2627⟩⟩,⟨⟨(R u65 Z434 65),Z3617,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1196 u85 85),Z4614,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1972 37),(R Z6320 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2791 120),(R Z7375 u104 104),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z630,Z3811,Z630,Z630⟩,⟨(R u91 Z1389 91),Z5106,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2247,(R Z6912 u70 70),Z2247,Z2247⟩,⟨(R u57 Z2954 57),(R Z7662 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z774,Z4150,Z774,Z774⟩,⟨(R u27 Z1564 27),Z5463,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2437,(R Z7005 u70 70),Z2437,Z2437⟩,⟨Z3198,(R Z7816 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u98 98),Z3441,(R (R (R Z87 u68 68) u70 70) u98 98),(R (R (R Z87 u68 68) u70 70) u98 98)⟩,⟨(R u4 Z1008 4),Z4436,(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u4 Z1837 4),(R Z6038 u70 70),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2662,Z7190,Z2662,Z2662⟩⟩,⟨⟨Z495,Z3661,Z495,Z495⟩,⟨(R Z1223 u56 56),Z4672,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2117,(R (R Z6537 u98 98) u104 104),Z2117,Z2117⟩,⟨(R u120 Z2837 120),(R Z7450 u98 98),(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z675,Z3854,Z675,Z675⟩,⟨(R u91 Z1422 91),Z5163,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2329,(R Z6930 u70 70),Z2329,Z2329⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7741 u98 98) u104 104) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u8 Z797 8),Z4192,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1606,Z5491,Z1606,Z1606⟩,⟨Z2460,(R (R Z7021 u70 70) u108 108),Z2460,Z2460⟩,Z3259⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3510,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4504,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1889 101),(R (R Z6071 u70 70) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2686 120),(R Z7253 u98 98),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3719,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4955,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2175,(R Z6614 u104 104),Z2175,Z2175⟩,⟨(R u120 Z2903 120),(R Z7522 u98 98),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z704,Z3879,Z704,Z704⟩,⟨(R Z1499 u85 85),Z5220,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2371,(R Z6950 u70 70),Z2371,Z2371⟩,⟨(R Z3101 u108 108),(R Z7770 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4252,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u94 Z1648 94),Z5609,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2537,Z7037,Z2537,Z2537⟩,Z3291⟩⟩,⟨⟨⟨(R u8 (R u4 Z359 4) 8),Z3569,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨Z1134,Z4566,Z1134,Z1134⟩,⟨(R u37 Z1908 37),Z6122,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u101 Z2740 101),Z7301,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z578,Z3762,Z578,Z578⟩,⟨Z1357,Z5065,Z1357,Z1357⟩,⟨Z2229,(R (R Z6894 u70 70) u108 108),Z2229,Z2229⟩,⟨(R u121 Z2938 121),(R Z7549 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z751,Z4092,Z751,Z751⟩,⟨(R u94 Z1542 94),Z5383,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2403,(R Z6979 u70 70),Z2403,Z2403⟩,⟨Z3160,(R (R Z7800 u104 104) u108 108),Z3160,Z3160⟩⟩,⟨⟨Z911,Z4316,Z911,Z911⟩,⟨Z1735,Z5760,Z1735,Z1735⟩,⟨Z2585,(R Z7085 u98 98),Z2585,Z2585⟩,(R u120 Z3310 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32155 ok32155)
