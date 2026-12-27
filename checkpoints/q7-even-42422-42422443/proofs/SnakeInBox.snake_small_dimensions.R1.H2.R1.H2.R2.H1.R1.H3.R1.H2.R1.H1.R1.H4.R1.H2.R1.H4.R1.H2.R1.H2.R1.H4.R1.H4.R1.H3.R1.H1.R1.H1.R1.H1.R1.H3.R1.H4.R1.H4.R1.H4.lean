import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s18628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134999473396383784) (lf 57349) (lf 57349)) (node (lf 1342130966160048162) (lf 6174572556) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 68725987057693) (lf 3260685)) (node (node (lf 9961593105864873598982) (lf 1135012667536048192) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1466531) (lf 8560009910810986151962) (lf 1466531) (lf 1466531)) (lf 131407143526599) (lf 3211591)) (node (node (lf 102265185853586) (lf 98416626008090) (lf 102265185853586) (lf 102265185853586)) (node (lf 95509714830349899919622172) (lf 891802892347424804) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 2023669) (lf 3473791)) (node (node (lf 864779649745649816) (lf 74774039003144) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12027664488512300269574) (lf 1153043558988349534) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 114852675792889672658288700) (lf 7084387479601361141788))) (node (node (node (lf 872488965) (lf 138550008840236) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 140746079043596) (lf 3020201997) (lf 3020201997)) (lf 140202699579551) (lf 3244321)) (node (node (lf 12147957907) (lf 16912449648) (lf 12147957907) (lf 12147957907)) (node (lf 1515687) (lf 999883785980575770) (lf 1515687) (lf 1515687)) (lf 136904835915945) (lf 3244381)) (node (node (lf 103364831715482) (lf 135802974339142) (lf 103364831715482) (lf 103364831715482)) (node (lf 139100905906333) (lf 1044938474623041596) (lf 139100905906333) (lf 139100905906333)) (lf 8389566549) (lf 7822194189957278826520)) (node (node (lf 99517413499043) (lf 846754799297871884) (lf 99517413499043) (lf 99517413499043)) (lf 7449731143) (lf 9445881521099734106334) (lf 10469900316))) (node (node (node (lf 4764917767) (lf 11677728814) (lf 4764917767) (lf 4764917767)) (node (lf 909359) (lf 6051252710184853962766) (lf 909359) (lf 909359)) (lf 7181492323) (lf 3244337)) (node (node (lf 2080563219) (lf 74771354509320) (lf 2080563219) (lf 2080563219)) (node (lf 8120705081) (lf 891800691847757856) (lf 8120705081) (lf 8120705081)) (lf 68727060930667) (lf 3309929)) (node (node (lf 122606218076303) (lf 74774038544392) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 122053039210564) (lf 12819325103) (lf 12819325103)) (lf 974935) (lf 9371657643955939688476)) (node (node (lf 6912548903) (lf 1044919782924828684) (lf 6912548903) (lf 6912548903)) (lf 16376307922) (lf 70926889590849) (lf 1144000075715706908))) (node (node (node (lf 1188972293469052932) (lf 1135009369001164858) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7583686697) (lf 78072573886478) (lf 7583686697) (lf 7583686697)) (lf 128108474425509) (lf 3522875)) (node (node (lf 10268893321) (lf 12013240332) (lf 10268893321) (lf 10268893321)) (node (lf 8254873627) (lf 8560289137286418513952) (lf 8254873627) (lf 8254873627)) (lf 110621361578709332567638062) (lf 3539315)) (node (node (lf 35736342732825) (lf 720650713344245768) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197728441) (lf 8781695123058330501190) (lf 141300197728441) (lf 141300197728441)) (lf 8523849851) (lf 774704904257503260)) (node (node (lf 3825541129) (lf 891802890870751244) (lf 3825541129) (lf 3825541129)) (lf 6510256153) (lf 141304157634752) (lf 774711501327269928)))) (node (node (node (node (lf 286727) (lf 7822203208151649861676) (lf 286727) (lf 286727)) (node (lf 1417261) (lf 130849266237452) (lf 1417261) (lf 1417261)) (lf 12839492374438441861148) (lf 3211535)) (node (node (lf 95668115988614) (lf 138552693194836) (lf 95668115988614) (lf 95668115988614)) (node (lf 11363716799950966136882) (lf 846761398515499034) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 9076870067985174806694) (lf 3162443)) (node (node (lf 51129505521691) (lf 98417028857888) (lf 51129505521691) (lf 51129505521691)) (node (lf 139101174472891) (lf 1071946878650384420) (lf 139101174472891) (lf 139101174472891)) (lf 2007219) (lf 6862891440528599253016)) (node (node (lf 811043) (lf 999873890375925768) (lf 811043) (lf 811043)) (lf 127008023044231) (lf 140754468946108) (lf 837755299040804892))) (node (node (node (lf 4630618117) (lf 94565516967980) (lf 4630618117) (lf 4630618117)) (node (lf 7315234829) (lf 1153043558988234764) (lf 7315234829) (lf 7315234829)) (lf 6510338141) (lf 3178789)) (node (node (lf 12147990681) (lf 116555749523540) (lf 12147990681) (lf 12147990681)) (node (lf 1466519) (lf 8560289133987883630618) (lf 1466519) (lf 1466519)) (lf 128108541542568) (lf 3162463)) (node (node (lf 52229017165847) (lf 140746079174707) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362592315) (lf 999902478617788476) (lf 4362592315) (lf 4362592315)) (lf 16980582645) (lf 105563317338136)) (node (node (lf 95119098552453) (lf 999877188910170124) (lf 95119098552453) (lf 95119098552453)) (lf 7449731087) (lf 2105473) (lf 8412670146501176623132))) (node (node (node (lf 11208302727) (lf 136351119769646) (lf 11208302727) (lf 11208302727)) (node (lf 7449468943) (lf 720654012952870926) (lf 7449468943) (lf 7449468943)) (lf 126459139874978) (lf 3391797)) (node (node (lf 10268893319) (lf 74774777397256) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 87968178536480) (lf 12416622761) (lf 12416622761)) (lf 68726792429613) (lf 3260781)) (node (node (lf 7010483411371519295630) (lf 6936615357632695353352) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 1071984262045827140) (lf 17114325167) (lf 17114325167)) (lf 2023639) (lf 7084306414808068325404)) (node (node (lf 11342766215) (lf 738678302235164684) (lf 11342766215) (lf 11342766215)) (lf 122609976631495) (lf 70926621089889) (lf 7084324430306089467934))) (node (node (node (lf 92919001325701) (lf 12885688384) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583834157) (lf 999877188910809102) (lf 7583834157) (lf 7583834157)) (lf 1099005867797004452) (lf 3350935)) (node (node (lf 828750302635278472) (lf 135804584968204) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126004373065261234) (lf 8781695102167609573408) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 17047609518) (lf 3449251)) (node (node (lf 10625612834976808796184) (lf 738665112927502344) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1153027620231151776) (lf 122053039210588) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 17114833147) (lf 9150359765465805717532)) (node (node (lf 128104447402121) (lf 90167201529868) (lf 128104447402121) (lf 128104447402121)) (lf 1549291054145634328) (lf 3416479) (lf 783718700582027304)))) (node (node (node (node (lf 9518817198302440767492) (lf 105564659515436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 892973) (lf 1044943972181000204) (lf 892973) (lf 892973)) (lf 69825498701911) (lf 3326223)) (node (node (lf 10738581640) (lf 16912449632) (lf 10738581640) (lf 10738581640)) (node (lf 12685058213) (lf 84668569911322) (lf 12685058213) (lf 12685058213)) (lf 57731273498665) (lf 3293515)) (node (node (lf 33537319477261) (lf 90167939989540) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557138605) (lf 103360267583548) (lf 106115557138605) (lf 106115557138605)) (lf 1859795) (lf 7084261376612771282968)) (node (node (lf 1017911383462019235) (lf 1152996279988224008) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 126458200121478) (lf 115457138711704186634747966) (lf 105563585773596))) (node (node (node (lf 1351813) (lf 1116987273641852972) (lf 1351813) (lf 1351813)) (node (lf 59927477723149) (lf 130849266565132) (lf 59927477723149) (lf 59927477723149)) (lf 70925010329633) (lf 3408169)) (node (node (lf 14295670937) (lf 136347495825504) (lf 14295670937) (lf 14295670937)) (node (lf 1368215) (lf 1071941381092376602) (lf 1368215) (lf 1368215)) (lf 7449976939) (lf 3318163)) (node (node (lf 88521357615255) (lf 720650709317550088) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341807) (lf 108858899480644) (lf 4228341807) (lf 4228341807)) (lf 16980549861) (lf 10201464856)) (node (node (lf 125905692565637) (lf 1152999578522468364) (lf 125905692565637) (lf 125905692565637)) (lf 117661972979858) (lf 70927023808625) (lf 9371909845535072895004))) (node (node (node (lf 13355835527) (lf 954858786031042606) (lf 13355835527) (lf 13355835527)) (node (lf 130854635823270) (lf 738668411462385678) (lf 130854635823270) (lf 130854635823270)) (lf 64328745951333) (lf 3359031)) (node (node (lf 14429642887) (lf 87964353036300) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 8560181050895361425440) (lf 12953526425) (lf 12953526425)) (lf 13429788191944845590572) (lf 3285391)) (node (node (lf 8191210140627843072142) (lf 8190993954647226564616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362575905) (lf 1153052355081388100) (lf 4362575905) (lf 4362575905)) (lf 141303956283625) (lf 756690506821730332)) (node (node (lf 11745419399) (lf 87967104499724) (lf 11745419399) (lf 11745419399)) (lf 1108007568553951382) (lf 116061638510497148122693696) (lf 864777996316704798))) (node (node (node (lf 147337511018500) (lf 136352327729216) (lf 147337511018500) (lf 147337511018500)) (node (lf 1369155863667130412) (lf 1152999578523107342) (lf 1369155863667130412) (lf 1369155863667130412)) (lf 108203214782563847118798918) (lf 3547567)) (node (node (lf 10404368998033204142098) (lf 78069889392654) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860085) (lf 9445804910420125663264) (lf 68723570860085) (lf 68723570860085)) (lf 7584211053) (lf 3375485)) (node (node (lf 10625756967207516209176) (lf 8191201120230085984264) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 581699) (lf 1071984262045827164) (lf 581699) (lf 581699)) (lf 68727732019293) (lf 95667980976156)) (node (node (lf 128105521160329) (lf 891816085010481164) (lf 128105521160329) (lf 128105521160329)) (lf 8255152219) (lf 3211529) (lf 11275075624)))) (node (node (node (node (lf 1204359) (lf 9371810775139363586092) (lf 1204359) (lf 1204359)) (node (lf 4094009357) (lf 122052099670028) (lf 4094009357) (lf 4094009357)) (lf 69825364418591) (lf 3293467)) (node (node (lf 1728659) (lf 136354743648356) (lf 1728659) (lf 1728659)) (node (lf 516119) (lf 1071941381092048922) (lf 516119) (lf 516119)) (lf 66527500738601) (lf 3227993)) (node (node (lf 10805813403) (lf 12013371460) (lf 10805813403) (lf 10805813403)) (node (lf 139101174472877) (lf 1071960072789721148) (lf 139101174472877) (lf 139101174472877)) (lf 8121131109) (lf 756688307798474776)) (node (node (lf 88253503491431971867082756) (lf 1071931485487726600) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 876611) (lf 141304358887647) (lf 9298023790048298139676))) (node (node (node (lf 2617319431) (lf 98967723868206) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 7305604285601620901902) (lf 1433647) (lf 1433647)) (lf 8657838113) (lf 3309867)) (node (node (lf 954862087519273106) (lf 98415417589768) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 3825639465) (lf 8781388857392947822624) (lf 3825639465) (lf 3825639465)) (lf 8255299691) (lf 3457381)) (node (node (lf 122608365609119) (lf 891787497707765768) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 127550328897604) (lf 12953575611) (lf 12953575611)) (lf 16443416757) (lf 6862900449926877265948)) (node (node (lf 8412490009117514285188) (lf 84666958954508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 51132995625029) (lf 70927023743041) (lf 1144000075715575836))) (node (node (node (lf 9740061028098481635332) (lf 12080513076) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154485289) (lf 891790796243107854) (lf 3154485289) (lf 3154485289)) (lf 64328745918533) (lf 3522871)) (node (node (lf 1677910025) (lf 12013043724) (lf 1677910025) (lf 1677910025)) (node (lf 16711622809) (lf 999887084515459104) (lf 16711622809) (lf 16711622809)) (lf 69826572574767) (lf 3359091)) (node (node (lf 53328528793629) (lf 693629113969360904) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691421857) (lf 1071965570348056646) (lf 106115691421857) (lf 106115691421857)) (lf 9445854497302812360888) (lf 6862963500321660567580)) (node (node (lf 1384489) (lf 1071944679626637324) (lf 1384489) (lf 1384489)) (lf 8120885333) (lf 141304224751809) (lf 1144001175227334686))) (node (node (node (lf 1215997190170861574) (lf 105560633245760) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 483379) (lf 1071934784022609934) (lf 483379) (lf 483379)) (lf 128108608643271) (lf 3260741)) (node (node (lf 837756402579759250) (lf 78071500005390) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311925) (lf 1044925280483311652) (lf 68723839311925) (lf 68723839311925)) (lf 7584194665) (lf 3359103)) (node (node (lf 10805813401) (lf 891787497708224520) (lf 10805813401) (lf 10805813401)) (node (lf 1459221259480481796) (lf 1153052355081388124) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 70926889361469) (lf 9150368772665060474908)) (node (node (lf 1044936279962468488) (lf 103361341259788) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 6376087579) (lf 3326217) (lf 138549740404776))))) (node (node (node (node (node (lf 155653) (lf 1026913081534218280) (lf 155653) (lf 155653)) (node (lf 1342130966965370924) (lf 122052099473420) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 68725718556701) (lf 3293453)) (node (node (lf 10671480967) (lf 9372062987713613070400) (lf 10671480967) (lf 10671480967)) (node (lf 1466515) (lf 720660610022637594) (lf 1466515) (lf 1466515)) (lf 131407143297191) (lf 3227975)) (node (node (lf 1286173) (lf 1071955127940530202) (lf 1286173) (lf 1286173)) (node (lf 95509714830349899516968988) (lf 999889283538714660) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 2056437) (lf 3211649)) (node (node (lf 1335331) (lf 1071931485487398920) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 9445804944504986124382) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141304224768189) (lf 102265050841116))) (node (node (node (lf 2483101701) (lf 954857685445673004) (lf 2483101701) (lf 2483101701)) (node (lf 7315234853) (lf 1044957166320730124) (lf 7315234853) (lf 7315234853)) (lf 17047478486) (lf 3277089)) (node (node (lf 14295441555) (lf 17046683760) (lf 14295441555) (lf 14295441555)) (node (lf 1515671) (lf 1044919782925369370) (lf 1515671) (lf 1515671)) (lf 136904835899561) (lf 3277149)) (node (node (lf 1302559) (lf 122057803939932) (lf 1302559) (lf 1302559)) (node (lf 7084401006900703232156) (lf 103361341521980) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8389566517) (lf 774702705234247704)) (node (node (lf 125905692565667) (lf 78069889089548) (lf 125905692565667) (lf 125905692565667)) (lf 5302181903) (lf 9445881521099734106302) (lf 136349911810076))) (node (node (node (lf 4765048839) (lf 125356003328046) (lf 4765048839) (lf 4765048839)) (node (lf 7449468967) (lf 720654010268516366) (lf 7449468967) (lf 7449468967)) (lf 15504023779) (lf 3309873)) (node (node (lf 5838725143) (lf 74774777200648) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 87967104794656) (lf 8120639529) (lf 8120639529)) (lf 68727060930661) (lf 3178861)) (node (node (lf 122608365592731) (lf 1071931485486940168) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 1071978764487606340) (lf 12819325087) (lf 12819325087)) (lf 2040055) (lf 6346436651858344083484)) (node (node (lf 6912598055) (lf 84669643309068) (lf 6912598055) (lf 6912598055)) (lf 1761367) (lf 70926889525345) (lf 9298275991627431346204))) (node (node (node (lf 10268778631) (lf 1144016568390123578) (lf 10268778631) (lf 10268778631)) (node (lf 7583834159) (lf 1071934784022282254) (lf 7583834159) (lf 7583834159)) (lf 134705812644005) (lf 3195197)) (node (node (lf 10805780617) (lf 7986708492) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 8781650066171335786528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 140203773452463) (lf 3252619)) (node (node (lf 53328528777241) (lf 738665110243147784) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197728417) (lf 1071965570348187718) (lf 141300197728417) (lf 141300197728417)) (lf 8389615675) (lf 8412490002516081475612)) (node (node (lf 7046766601) (lf 90166127788044) (lf 7046766601) (lf 7046766601)) (lf 8120868889) (lf 3162371) (lf 8412490009113151242280)))) (node (node (node (node (lf 286739) (lf 783720899605282860) (lf 286739) (lf 286739)) (node (lf 368677) (lf 140746078846988) (lf 368677) (lf 368677)) (lf 12839492372788973043740) (lf 3244303)) (node (node (lf 1171593) (lf 14362214486) (lf 1171593) (lf 1171593)) (node (lf 11363716797751741530148) (lf 846761399589240858) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1908841) (lf 3195211)) (node (node (lf 33537051025421) (lf 1071944679626792992) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399665325) (lf 999889284478255140) (lf 103916399665325) (lf 103916399665325)) (lf 2023635) (lf 7084252369413516525592)) (node (node (lf 11208532131) (lf 1044909887320719368) (lf 11208532131) (lf 11208532131)) (lf 15436792007) (lf 139105000128700) (lf 8412553052910864777244))) (node (node (node (lf 4630814725) (lf 1116987273641721900) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 127550597431308) (lf 33538124849165) (lf 33538124849165)) (lf 70925010329693) (lf 3227941)) (node (node (lf 14295474329) (lf 9298185950421209350228) (lf 14295474329) (lf 14295474329)) (node (lf 1564839) (lf 999883786920116250) (lf 1564839) (lf 1564839)) (lf 1117020816129425576) (lf 3211615)) (node (node (lf 52229017165839) (lf 140746079264876) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592303) (lf 1153024867290677308) (lf 4362592303) (lf 4362592303)) (lf 16712114405) (lf 864774697781821464)) (node (node (lf 125905692598437) (lf 1044913185854963724) (lf 125905692598437) (lf 125905692598437)) (lf 102157552558725185994768402) (lf 70927023841401) (lf 954848890426392604))) (node (node (node (lf 13355786375) (lf 138550143057966) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 738668408778031118) (lf 131403384938639) (lf 131403384938639)) (lf 1876069) (lf 3424565)) (node (node (lf 14429659287) (lf 135798813589512) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 1071944679626932256) (lf 12416622745) (lf 12416622745)) (lf 13429788193594314408036) (lf 3309933)) (node (node (lf 8191075032088930599054) (lf 639585918440816648) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 1153049056546455620) (lf 17114325151) (lf 17114325151)) (lf 2039929) (lf 92369446043676)) (node (node (lf 15503532199) (lf 846764694902669324) (lf 15503532199) (lf 15503532199)) (lf 118211661586583) (lf 70926621089857) (lf 94568603549726))) (node (node (node (lf 11342651529) (lf 125357211287616) (lf 11342651529) (lf 11342651529)) (node (lf 7583834153) (lf 1044913185855602702) (lf 7583834153) (lf 7583834153)) (lf 134155788370084) (lf 3375425)) (node (node (lf 32437673631771) (lf 12013371404) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548349) (lf 9445777888822361391136) (lf 1548349) (lf 1548349)) (lf 139654017630382) (lf 3539321)) (node (node (lf 10625756950164884652056) (lf 846751501300236296) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1153027620231119008) (lf 1071978764487606364) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16980598971) (lf 9297933718055750565916)) (node (node (lf 101716168319113) (lf 1071946878649925644) (lf 101716168319113) (lf 101716168319113)) (lf 12691900407449786155032) (lf 3547567) (lf 102265856147496)))) (node (node (node (node (lf 1106053) (lf 864785692898099244) (lf 1106053) (lf 1106053)) (node (lf 4094009381) (lf 108858899480588) (lf 4094009381) (lf 4094009381)) (lf 53332690001951) (lf 3162395)) (node (node (lf 1204243) (lf 17046683744) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 999883785980379162) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 66528037642343) (lf 3342667)) (node (node (lf 51129505521677) (lf 98417297293348) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557138589) (lf 999902477678051388) (lf 106115557138589) (lf 106115557138589)) (lf 1728691) (lf 86871619387416)) (node (node (lf 1351717) (lf 999873891315466248) (lf 1351717) (lf 1351717)) (lf 745551) (lf 115457138711704186634616894) (lf 864776896805077020))) (node (node (node (lf 1105927) (lf 1135001672419770412) (lf 1105927) (lf 1105927)) (node (lf 1417380) (lf 140746079174668) (lf 1417380) (lf 1417380)) (lf 8657838173) (lf 3457321)) (node (node (lf 14295670941) (lf 138546787516512) (lf 14295670941) (lf 14295670941)) (node (lf 2023591) (lf 9445804907121590779930) (lf 2023591) (lf 2023591)) (lf 7315742819) (lf 3342687)) (node (node (lf 105014166282395) (lf 738665108095467528) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341791) (lf 1071965570347876420) (lf 4228341791) (lf 4228341791)) (lf 16980549845) (lf 139648178307096)) (node (node (lf 125906229436549) (lf 720660604922314764) (lf 125906229436549) (lf 125906229436549)) (lf 1744981) (lf 70927023808609) (lf 1026906483659112476))) (node (node (node (lf 13355901063) (lf 95665028595758) (lf 13355901063) (lf 13355901063)) (node (lf 130853629116558) (lf 846754799835119630) (lf 130853629116558) (lf 130853629116558)) (lf 59930430971973) (lf 3408183)) (node (node (lf 7895918115861830975622) (lf 98417028366348) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 891800694397911072) (lf 16711688377) (lf 16711688377)) (lf 1957999) (lf 3309935)) (node (node (lf 1318945) (lf 8559928836122088685576) (lf 1318945) (lf 1318945)) (node (lf 8657575997) (lf 999907975236386886) (lf 8657575997) (lf 8657575997)) (lf 136905641238713) (lf 9150341751067296202780)) (node (node (lf 15503581351) (lf 999887084514967564) (lf 15503581351) (lf 15503581351)) (lf 1108003719927611542) (lf 141304359002361) (lf 10603986974))) (node (node (node (lf 147337511141389) (lf 138551351017536) (lf 147337511141389) (lf 147337511141389)) (node (lf 1369155863667130408) (lf 999877189850349582) (lf 1369155863667130408) (lf 1369155863667130408)) (lf 108203214782563847118798886) (lf 3178821)) (node (node (lf 10404369013426501156891) (lf 98415820701710) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570860077) (lf 846766896073637924) (lf 68723570860077) (lf 68723570860077)) (lf 7584211049) (lf 3391869)) (node (node (lf 10805829785) (lf 8560136001704948105224) (lf 10805829785) (lf 10805829785)) (node (lf 680003) (lf 1153049056546455644) (lf 680003) (lf 680003)) (lf 68727732019261) (lf 783712103512260636)) (node (node (lf 828755251310133384) (lf 103360267517964) (lf 828755251310133384) (lf 828755251310133384)) (lf 6241869851) (lf 3227913) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 116559775957036) (lf 1335431) (lf 1335431)) (node (lf 7315365933) (lf 127550328897548) (lf 7315365933) (lf 7315365933)) (lf 105785658228184424664186958) (lf 3490079)) (node (node (lf 10403111059) (lf 15435956326) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123072213014) (lf 1153006175592677402) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 66528037642281) (lf 3277145)) (node (node (lf 103914654638235) (lf 130853897093188) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472861) (lf 1153024867290349628) (lf 139101174472861) (lf 139101174472861)) (lf 8121131093) (lf 9371702677753190219800)) (node (node (lf 88255274378863047984037892) (lf 693632409685573644) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 876635) (lf 141304358756543) (lf 116558702215196))) (node (node (node (lf 4764803079) (lf 102266258800686) (lf 4764803079) (lf 4764803079)) (node (lf 385063) (lf 693632414114856974) (lf 385063) (lf 385063)) (lf 1859683) (lf 3326251)) (node (node (lf 954862087250788484) (lf 74774776741896) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8120639541) (lf 846764697050382368) (lf 8120639541) (lf 8120639541)) (lf 909419) (lf 3359079)) (node (node (lf 87421577519247) (lf 74772964802568) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575599) (lf 7248511044) (lf 12953575599) (lf 12953575599)) (lf 991351) (lf 7084261378811794538524)) (node (node (lf 8412526037914533249156) (lf 891797393312530444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6241820741) (lf 70927023611969) (lf 9298185919634883772444))) (node (node (node (lf 1188963496369373188) (lf 98963563479092) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362461229) (lf 78071500144654) (lf 4362461229) (lf 4362461229)) (lf 59930162274341) (lf 3359035)) (node (node (lf 2214797321) (lf 16576446476) (lf 2214797321) (lf 2214797321)) (node (lf 1531963) (lf 1044923081460252704) (lf 1531963) (lf 1531963)) (lf 69826438291503) (lf 3391859)) (node (node (lf 35736342749209) (lf 693629115579973640) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744829) (lf 1153030364848685126) (lf 141300197744829) (lf 141300197744829)) (lf 1153058410315284664) (lf 7084324429206577840156)) (node (node (lf 2751782921) (lf 1153009474127265804) (lf 2751782921) (lf 2751782921)) (lf 5839167513) (lf 141304291885304) (lf 6420241649148895789096))) (node (node (node (lf 1216014782356905990) (lf 1116998268757999680) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 417827) (lf 6936696432321592819738) (lf 417827) (lf 417827)) (lf 131407277777095) (lf 3293509)) (node (node (lf 86871888846994) (lf 98415820898318) (lf 86871888846994) (lf 86871888846994)) (node (lf 68723839311901) (lf 90167201792036) (lf 68723839311901) (lf 68723839311901)) (lf 8657969261) (lf 3383707)) (node (node (lf 106113677893785) (lf 74772965261320) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953940565910645915652) (lf 1044957166589247582) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68727329366109) (lf 6862999529118679597084)) (node (node (lf 1044936279962452104) (lf 1071960072789655564) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 6107586587) (lf 3178765) (lf 954855486422417448))))) (node (node (node (node (node (lf 286725) (lf 7084333445201925619756) (lf 286725) (lf 286725)) (node (lf 1342130966965354530) (lf 127550328700940) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 12839492374438441861204) (lf 3326221)) (node (node (lf 11745222791) (lf 14227865684) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 738675008532152346) (lf 1482805) (lf 1482805)) (lf 9076870068535266394278) (lf 3260743)) (node (node (lf 18143888236557) (lf 1112519960179884058) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557187765) (lf 1044925280483508260) (lf 106115557187765) (lf 106115557187765)) (lf 2007267) (lf 7516979267)) (node (node (lf 303139) (lf 1152996279988027400) (lf 303139) (lf 303139)) (lf 12027736550504384708614) (lf 141304224719037) (lf 7822257242551085383708))) (node (node (node (lf 4630585349) (lf 9150539918246993887276) (lf 4630585349) (lf 4630585349)) (node (lf 4094009357) (lf 122053039210508) (lf 4094009357) (lf 4094009357)) (lf 14967029918) (lf 3293473)) (node (node (lf 14295474323) (lf 138555109113976) (lf 14295474323) (lf 14295474323)) (node (lf 1564851) (lf 84669643849754) (lf 1564851) (lf 1564851)) (lf 136355080093924) (lf 3293533)) (node (node (lf 18144022454287) (lf 12013371484) (lf 18144022454287) (lf 18144022454287)) (node (lf 9298023808194401697948) (lf 1071960072789917756) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 7852564565) (lf 9150359763266782461976)) (node (node (lf 125906229436579) (lf 891790796242665484) (lf 125906229436579) (lf 125906229436579)) (lf 7449862223) (lf 9445881521099733975230) (lf 138548935098396))) (node (node (node (lf 9597689991) (lf 126455514972206) (lf 9597689991) (lf 9597689991)) (node (lf 7449600047) (lf 720654011879129102) (lf 7449600047) (lf 7449600047)) (lf 15369789603) (lf 3326257)) (node (node (lf 10268893331) (lf 74772965122056) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 999887084515262496) (lf 8120639513) (lf 8120639513)) (lf 62129722662957) (lf 3195245)) (node (node (lf 122606218043535) (lf 1152996279987568648) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 1153043558988234820) (lf 17114325179) (lf 17114325179)) (lf 2089207) (lf 6420223628153316507676)) (node (node (lf 11342766243) (lf 1071941381091704844) (lf 11342766243) (lf 11342766243)) (lf 6376054867) (lf 70926889525313) (lf 92369580261406))) (node (node (node (lf 92919001325703) (lf 116561118134336) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362444841) (lf 1152999578522910734) (lf 4362444841) (lf 4362444841)) (lf 134155989721314) (lf 3277117)) (node (node (lf 12416458905) (lf 16576643084) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 9445732852826087604256) (lf 105016045559963) (lf 105016045559963)) (lf 17047609574) (lf 3375481)) (node (node (lf 53330676293661) (lf 738665111853760520) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695649) (lf 1153030364848816198) (lf 141300197695649) (lf 141300197695649)) (lf 8523833435) (lf 8486276978811053899804)) (node (node (lf 89464347826474012186542088) (lf 999889283538255884) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8120967193) (lf 3252619) (lf 774711502401011752)))) (node (node (node (node (lf 548883) (lf 783720900679024684) (lf 548883) (lf 548883)) (node (lf 499757) (lf 108857825738764) (lf 499757) (lf 499757)) (lf 12839492374438441811996) (lf 3260687)) (node (node (lf 1319055) (lf 917600) (lf 1319055) (lf 1319055)) (node (lf 12685090997) (lf 8781496940485470027802) (lf 12685090997) (lf 12685090997)) (lf 62129454243941) (lf 3244363)) (node (node (lf 51129237069837) (lf 1071944680231256096) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399599773) (lf 9445732855025110859812) (lf 103916399599773) (lf 103916399599773)) (lf 2056419) (lf 85772107743256)) (node (node (lf 15235063971) (lf 74774039199752) (lf 15235063971) (lf 15235063971)) (lf 14362927238) (lf 140754468896956) (lf 9150422815860589019164))) (node (node (node (lf 1122437) (lf 1135001672419639340) (lf 1122437) (lf 1122437)) (node (lf 59927477723173) (lf 1071984262045827084) (lf 59927477723173) (lf 59927477723173)) (lf 53332690051105) (lf 3309861)) (node (node (lf 12147957893) (lf 117655261151318) (lf 12147957893) (lf 12147957893)) (node (lf 1564823) (lf 8781650062872800903194) (lf 1564823) (lf 1564823)) (lf 136355080093864) (lf 3244383)) (node (node (lf 52228882915343) (lf 639585914816921608) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592287) (lf 108857825738820) (lf 4362592287) (lf 4362592287)) (lf 16712114389) (lf 116558433779736)) (node (node (lf 125906229469349) (lf 78072573444108) (lf 125906229469349) (lf 125906229469349)) (lf 14430150867) (lf 70927023841377) (lf 9298113862040845713436))) (node (node (node (lf 10134610055) (lf 139649654702126) (lf 10134610055) (lf 10134610055)) (node (lf 131404458745999) (lf 738668410388643854) (lf 131404458745999) (lf 131404458745999)) (lf 59930430972003) (lf 3473717)) (node (node (lf 14429642899) (lf 98415820259340) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 1153009474127560736) (lf 16711622837) (lf 16711622837)) (lf 13429734148749317144620) (lf 3342701)) (node (node (lf 8191210140627843104918) (lf 7305550239107557474312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 130849266565188) (lf 1581121) (lf 1581121)) (lf 8658034793) (lf 7822176177757792567324)) (node (node (lf 11745419427) (lf 87965493886988) (lf 11745419427) (lf 11745419427)) (lf 122609976533143) (lf 70926620958785) (lf 8412490003615593103390))) (node (node (node (lf 756688309476966532) (lf 126456722931776) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369129474180087848) (lf 78072574083086) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 134155989721252) (lf 3408193)) (node (node (lf 50031738724379) (lf 16576774156) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738222026805) (lf 1071944679627259936) (lf 35738222026805) (lf 35738222026805)) (lf 139654017630382) (lf 3187075)) (node (node (lf 10625756967207516225564) (lf 7305757404690416893960) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1153027620096901280) (lf 1153043558988234844) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 17114816699) (lf 9371720694350722990108)) (node (node (lf 128105521160357) (lf 1153011673150554124) (lf 128105521160357) (lf 128105521160357)) (lf 1549304248956272664) (lf 3383707) (lf 105564391079976)))) (node (node (node (node (lf 1204357) (lf 864785693971841068) (lf 1204357) (lf 1204357)) (node (lf 3020201997) (lf 1071965570347876364) (lf 3020201997) (lf 3020201997)) (lf 69825498701855) (lf 3195163)) (node (node (lf 1237139) (lf 126459138850916) (lf 1237139) (lf 1237139)) (node (lf 466967) (lf 1044919782925172762) (lf 466967) (lf 466967)) (lf 66528037642341) (lf 3162451)) (node (node (lf 51131384602653) (lf 108863664209988) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472885) (lf 1044938474622844988) (lf 139101174472885) (lf 139101174472885)) (lf 9224480056518695862450) (lf 711652310450946072)) (node (node (lf 55528357437477) (lf 8781650052977196253192) (lf 55528357437477) (lf 55528357437477)) (lf 876623) (lf 115457138711701987074490430) (lf 864776897878818844))) (node (node (node (lf 1006706695) (lf 1144008871808729132) (lf 1006706695) (lf 1006706695)) (node (lf 1540269) (lf 1153052355081388044) (lf 1540269) (lf 1540269)) (lf 6510321697) (lf 3162411)) (node (node (lf 810733705035399300) (lf 1144050653250650208) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 9076653869361316282518) (lf 738678305993293856) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8255283307) (lf 3514795)) (node (node (lf 122606352326811) (lf 846751500762972168) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341871) (lf 1153030364848504900) (lf 8523341871) (lf 8523341871)) (lf 16980549813) (lf 954846690329395224)) (node (node (lf 6641602578041397330052) (lf 738675003700232204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6241820755) (lf 70927023808577) (lf 85769423945756))) (node (node (node (lf 13356032135) (lf 7084387492795500675124) (lf 13356032135) (lf 13356032135)) (node (lf 130854635823246) (lf 846754801445732366) (lf 130854635823246) (lf 130854635823246)) (lf 59930430971941) (lf 3424567)) (node (node (lf 1253401) (lf 87968916439052) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 8781541979780278698016) (lf 12416524441) (lf 12416524441)) (lf 69826572574823) (lf 3342703)) (node (node (lf 18144022470681) (lf 639585921125171208) (lf 18144022470681) (lf 18144022470681)) (node (lf 8657575969) (lf 1044943972181180486) (lf 8657575969) (lf 8657575969)) (lf 141303956185273) (lf 9297915703657241051164)) (node (node (lf 15503515783) (lf 1044923081459761164) (lf 15503515783) (lf 15503515783)) (lf 1108007568553853078) (lf 141304359002305) (lf 10604118046))) (node (node (node (lf 1206988891270258692) (lf 139650862661696) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1369155863667114024) (lf 9445732842930482954254) (lf 1369155863667114024) (lf 1369155863667114024)) (lf 108203214755541699262988326) (lf 3195205)) (node (node (lf 10404369013426366930962) (lf 78073312083982) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570860061) (lf 846766897147379748) (lf 68723570860061) (lf 68723570860061)) (lf 8657969263) (lf 3416479)) (node (node (lf 106113677910169) (lf 846751503984590856) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459221260487139394) (lf 130849266565212) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 70926889492573) (lf 8412499009715336232988)) (node (node (lf 1044936279962468516) (lf 999902477677985804) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 6376087635) (lf 3260681) (lf 11275206696)))) (node (node (node (node (lf 1335443) (lf 11543511084) (lf 1335443) (lf 1335443)) (node (lf 7315234829) (lf 7248510988) (lf 7315234829) (lf 7315234829)) (lf 105784551419033653416149022) (lf 3178785)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (node (lf 1515699) (lf 891797394789285914) (lf 1515699) (lf 1515699)) (lf 13282160193960349040680) (lf 3178845)) (node (node (lf 12684861595) (lf 108857825738803) (lf 12684861595) (lf 12684861595)) (node (lf 103915996946589) (lf 891816086486958140) (lf 103915996946589) (lf 103915996946589)) (lf 8121131061) (lf 6420241640352802766872)) (node (node (lf 95119098552483) (lf 720654007852449804) (lf 95119098552483) (lf 95119098552483)) (lf 1486246157188972610) (lf 140204578824415) (lf 10469769244))) (node (node (node (lf 1543626759) (lf 105564793733166) (lf 1543626759) (lf 1543626759)) (node (lf 516143) (lf 8559982882616152113166) (lf 516143) (lf 516143)) (lf 6913040483) (lf 3178801)) (node (node (lf 954862087519223940) (lf 806222407751811080) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 4362543145) (lf 846764698124124192) (lf 4362543145) (lf 4362543145)) (lf 876643) (lf 3408231)) (node (node (lf 122606218076311) (lf 999873890375270408) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575583) (lf 130849266434116) (lf 12953575583) (lf 12953575583)) (lf 1040503) (lf 7895918118056491204636)) (node (node (lf 8412526040113556504708) (lf 84668569567244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7852499029) (lf 70926889590897) (lf 1116978477548830748))) (node (node (node (lf 1188972292462395396) (lf 105565599039546) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7583686701) (lf 999877188910612494) (lf 7583686701) (lf 7583686701)) (lf 107598678076773038304280612) (lf 3391803)) (node (node (lf 3825410057) (lf 135802974158860) (lf 3825410057) (lf 3825410057)) (node (lf 4094124059) (lf 87968178733088) (lf 4094124059) (lf 4094124059)) (lf 110621361578709332567834670) (lf 3424627)) (node (node (lf 53328528793625) (lf 693629116653715464) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744801) (lf 999907976175927366) (lf 141300197744801) (lf 141300197744801)) (lf 1121531563521933496) (lf 94568469331996)) (node (node (lf 2751766537) (lf 846766893925957644) (lf 2751766537) (lf 2751766537)) (lf 6510272537) (lf 141304291885248) (lf 7084324435803647606824))) (node (node (node (lf 1216014783430647814) (lf 1135012667535917120) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1482931) (lf 720660607338283034) (lf 1482931) (lf 1482931)) (lf 131407277777063) (lf 3342661)) (node (node (lf 102265185861787) (lf 78073312280590) (lf 102265185861787) (lf 102265185861787)) (node (lf 68723570810909) (lf 1071946878650187812) (lf 68723570810909) (lf 68723570810909)) (lf 8657969257) (lf 3408255)) (node (node (lf 12953329821) (lf 999873890375729160) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 9445777922907221852254) (lf 1630279) (lf 1630279)) (lf 68726792364093) (lf 7084360458003596869660)) (node (node (lf 3959808045) (lf 1153024867290284044) (lf 3959808045) (lf 3959808045)) (lf 68725987057749) (lf 3195149) (lf 9298113868637915480104))))) (node (node (node (node (node (lf 155655) (lf 95669054717996) (lf 155655) (lf 155655)) (node (lf 1342130966965370914) (lf 7248314380) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 12839366271999406669852) (lf 3162383)) (node (node (lf 11745353871) (lf 14227996756) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 846761396904886298) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9076843046387410583718) (lf 3342663)) (node (node (lf 33537319477275) (lf 98417028661280) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115557187757) (lf 90167201988644) (lf 106115557187757) (lf 106115557187757)) (lf 2007251) (lf 5829873772398985314328)) (node (node (lf 319523) (lf 891787499184635912) (lf 319523) (lf 319523)) (lf 98531217821735768159698950) (lf 140754468946164) (lf 7896044218846057807900))) (node (node (node (lf 2483134469) (lf 9298113870836938735660) (lf 2483134469) (lf 2483134469)) (node (lf 7315365933) (lf 1071978764487606284) (lf 7315365933) (lf 7315365933)) (lf 17047478430) (lf 3326241)) (node (node (lf 10537345157) (lf 1026937269984690260) (lf 10537345157) (lf 10537345157)) (node (lf 1466535) (lf 1071941381092245530) (lf 1466535) (lf 1466535)) (lf 1117020816129425576) (lf 3342685)) (node (node (lf 52229017165851) (lf 130853897093212) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564735) (lf 1153024867290546236) (lf 1564735) (lf 1564735)) (lf 7852564533) (lf 95667712540696)) (node (node (lf 99517413531813) (lf 78071499702284) (lf 99517413531813) (lf 99517413531813)) (lf 6375989263) (lf 9408965512754617893054) (lf 954848889352650780))) (node (node (node (lf 10134560903) (lf 11677859886) (lf 10134560903) (lf 10134560903)) (node (lf 7449468943) (lf 8560009904213916385294) (lf 7449468943) (lf 7449468943)) (lf 15504007331) (lf 3375413)) (node (node (lf 10671562903) (lf 98415418245128) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 1044923081460056096) (lf 12953526453) (lf 12953526453)) (lf 68727060930605) (lf 3244397)) (node (node (lf 122608365592719) (lf 6051171642093026263048) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 127550597431364) (lf 12819226783) (lf 12819226783)) (lf 2023655) (lf 6862945485923151052828)) (node (node (lf 11745435815) (lf 1153006175592333324) (lf 11745435815) (lf 11745435815)) (lf 6376054855) (lf 70926889394241) (lf 6420241643651337650206))) (node (node (node (lf 10268778629) (lf 117660629778496) (lf 10268778629) (lf 10268778629)) (node (lf 7583670313) (lf 891790797719519246) (lf 7583670313) (lf 7583670313)) (lf 127558718603428) (lf 3309885)) (node (node (lf 12416393353) (lf 122057803939852) (lf 12416393353) (lf 12416393353)) (node (lf 855787295844221082) (lf 1044923081728786464) (lf 855787295844221082) (lf 855787295844221082)) (lf 16040902830) (lf 3408249)) (node (node (lf 53330676293657) (lf 8191093033839028895752) (lf 53330676293657) (lf 53330676293657)) (node (lf 869299194305118368) (lf 1044957166320730204) (lf 869299194305118368) (lf 869299194305118368)) (lf 8523833403) (lf 774704905331245084)) (node (node (lf 128104447402149) (lf 1044925280483049484) (lf 128104447402149) (lf 128104447402149)) (lf 1549304248956272724) (lf 3318163) (lf 95668786282536)))) (node (node (node (node (lf 548899) (lf 9297942734051098345516) (lf 548899) (lf 548899)) (node (lf 368653) (lf 999907975236206604) (lf 368653) (lf 368653)) (lf 1826911) (lf 3293455)) (node (node (lf 1319049) (lf 16643981408) (lf 1319049) (lf 1319049)) (node (lf 12416622757) (lf 891797393312874522) (lf 12416622757) (lf 12416622757)) (lf 66527500755045) (lf 3260747)) (node (node (lf 51131384569883) (lf 90164517298212) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021037) (lf 891816085010546748) (lf 139100906021037) (lf 139100906021037)) (lf 2056403) (lf 702645111196188696)) (node (node (lf 15235080355) (lf 1071931485487595528) (lf 15235080355) (lf 15235080355)) (lf 15436669062) (lf 2089087) (lf 9297996768450533867548))) (node (node (node (lf 11074084997) (lf 1144008871808598060) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 1153049056546455564) (lf 59926403915789) (lf 59926403915789)) (lf 6510338081) (lf 3375401)) (node (node (lf 14295441541) (lf 1135032458745249888) (lf 14295441541) (lf 14295441541)) (node (lf 2023615) (lf 8781695098869074690074) (lf 2023615) (lf 2023615)) (lf 136355080077480) (lf 3277151)) (node (node (lf 86441664369572614550798358) (lf 693629111150673928) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523358271) (lf 999907975236206660) (lf 8523358271) (lf 8523358271)) (lf 16712114357) (lf 10201333784)) (node (node (lf 125906229502117) (lf 1071934784021839884) (lf 125906229502117) (lf 125906229502117)) (lf 14430134419) (lf 70927023841345) (lf 963856088607408156))) (node (node (node (lf 11208351879) (lf 954858784957300782) (lf 11208351879) (lf 11208351879)) (node (lf 104465350049934) (lf 8560027918612425900046) (lf 104465350049934) (lf 104465350049934)) (lf 59930162520133) (lf 3522869)) (node (node (lf 14429708439) (lf 135799215603724) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 891800693324169248) (lf 12953526441) (lf 12953526441)) (lf 13429788193594314407980) (lf 3211631)) (node (node (lf 8191210140627843104910) (lf 639585920051429384) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592289) (lf 140746079174724) (lf 4362592289) (lf 4362592289)) (lf 113643749955258445950943288) (lf 756690505747988508)) (node (node (lf 15503515811) (lf 891800691847462924) (lf 15503515811) (lf 15503515811)) (lf 1108007568553951430) (lf 70926084087873) (lf 105563719991326))) (node (node (node (lf 147336437276676) (lf 12885819456) (lf 147336437276676) (lf 147336437276676)) (node (lf 1369155862459154472) (lf 1071934784022478862) (lf 1369155862459154472) (lf 1369155862459154472)) (lf 1892455) (lf 3440961)) (node (node (lf 10404224882845128286226) (lf 140749501890572) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311931) (lf 1153009474127888416) (lf 68723839311931) (lf 68723839311931)) (lf 62129856946281) (lf 3219847)) (node (node (lf 10625756967207516225560) (lf 846751502910849032) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 565315) (lf 127550597431388) (lf 565315) (lf 565315)) (lf 2072701) (lf 7084333436405832597532)) (node (node (lf 128104447385737) (lf 103358656905228) (lf 128104447385737) (lf 128104447385737)) (lf 6376104027) (lf 3178761) (lf 864783493874843688)))) (node (node (node (node (lf 1335429) (lf 9298023798844391161900) (lf 1335429) (lf 1335429)) (node (lf 7315234853) (lf 1153030364848504844) (lf 7315234853) (lf 7315234853)) (lf 69825364451359) (lf 3277083)) (node (node (lf 1269907) (lf 15301738596) (lf 1269907) (lf 1269907)) (node (lf 516135) (lf 84669643653146) (lf 516135) (lf 516135)) (lf 62129454227497) (lf 3211609)) (node (node (lf 51131384569869) (lf 12013240388) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557073053) (lf 103361341325372) (lf 106115557073053) (lf 106115557073053)) (lf 8389599349) (lf 8486258962213521129496)) (node (node (lf 55528894308389) (lf 9445732839631948070920) (lf 55528894308389) (lf 55528894308389)) (lf 745539) (lf 141304358985967) (lf 9150449837458353291292))) (node (node (node (lf 1543577607) (lf 9372062976718496792620) (lf 1543577607) (lf 1543577607)) (node (lf 12617883812) (lf 693632412504244238) (lf 12617883812) (lf 12617883812)) (lf 70925010313249) (lf 3195179)) (node (node (lf 954848893111255172) (lf 74770213339144) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4362543157) (lf 738678307067035680) (lf 4362543157) (lf 4362543157)) (lf 893035) (lf 3391845)) (node (node (lf 122606352326807) (lf 74771354189832) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341855) (lf 122052099670084) (lf 8523341855) (lf 8523341855)) (lf 16443547829) (lf 6346391615862070296604)) (node (node (lf 8412526040113757855906) (lf 846761396367736844) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 5704933445) (lf 70927023743073) (lf 1116978477548699676))) (node (node (node (lf 1122313) (lf 105565196386356) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 846754802519474190) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 57731139018789) (lf 3473719)) (node (node (lf 18143619768329) (lf 135800423710732) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622825) (lf 9445624766435030515744) (lf 16711622825) (lf 16711622825)) (lf 62129856897071) (lf 3482023)) (node (node (lf 35736342749213) (lf 8781289765007005958152) (lf 35736342749213) (lf 35736342749213)) (node (lf 96718788228421268288241696) (lf 108858899660870) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1153058410315284712) (lf 6420241642551826022428)) (node (node (lf 8486285992611741450374) (lf 87968178241548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6510272597) (lf 141304358969537) (lf 1134993975838375966))) (node (node (node (lf 1171471) (lf 954868680561950784) (lf 1171471) (lf 1171471)) (node (lf 434227) (lf 1044913186124136462) (lf 434227) (lf 434227)) (lf 131407277777123) (lf 3227973)) (node (node (lf 102815008792731) (lf 135799216046094) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977629) (lf 999889283538518052) (lf 35738221977629) (lf 35738221977629)) (lf 70926084186217) (lf 3539325)) (node (node (lf 12953329823) (lf 8781496930589865377800) (lf 12953329823) (lf 12953329823)) (node (lf 1459212463387459588) (lf 140746079174748) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 70926889492541) (lf 783712104586002460)) (node (node (lf 1044928033423917192) (lf 1044938474622779404) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8255168603) (lf 3293449) (lf 136350717116456)))) (node (node (node (node (lf 89070240841860) (lf 11543642156) (lf 89070240841860) (lf 89070240841860)) (node (lf 4094009381) (lf 130849266434060) (lf 4094009381) (lf 4094009381)) (lf 105785658223678075989245982) (lf 3211553)) (node (node (lf 10537345171) (lf 16643981424) (lf 10537345171) (lf 10537345171)) (node (lf 1564857) (lf 8781541976481743814682) (lf 1564857) (lf 1564857)) (lf 128108608659625) (lf 3195229)) (node (node (lf 12684894365) (lf 108859637858374) (lf 12684894365) (lf 12684894365)) (node (lf 139100905971885) (lf 999902477678247996) (lf 139100905971885) (lf 139100905971885)) (lf 8389566565) (lf 94568200896536)) (node (node (lf 99517145063587) (lf 738668406630367244) (lf 99517145063587) (lf 99517145063587)) (lf 6375989319) (lf 140203773386943) (lf 125354795368476))) (node (node (node (lf 4764852231) (lf 864786792409727022) (lf 4764852231) (lf 4764852231)) (node (lf 385039) (lf 693632415188598798) (lf 385039) (lf 385039)) (lf 6778806307) (lf 3211569)) (node (node (lf 954862087519273092) (lf 1112467182413004808) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4362543129) (lf 8781496943784004911136) (lf 4362543129) (lf 4362543129)) (lf 1007723) (lf 3457383)) (node (node (lf 105014032031887) (lf 1044909887320064008) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 1044957166320730180) (lf 17114341567) (lf 17114341567)) (lf 974951) (lf 711654509474201628)) (node (node (lf 8412526040113757855876) (lf 999883785980035084) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7852433477) (lf 70926889590881) (lf 1134992876326748188))) (node (node (node (lf 1188972293469052934) (lf 12483166266) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 4362461225) (lf 1044913185855406094) (lf 4362461225) (lf 4362461225)) (lf 107598678058756990325784612) (lf 3506491)) (node (node (lf 10805780631) (lf 6174433292) (lf 10805780631) (lf 10805780631)) (node (lf 4228341787) (lf 1071944679627128864) (lf 4228341787) (lf 4228341787)) (lf 110620845065368920025317422) (lf 3473779)) (node (node (lf 53330676293663) (lf 720650711733633032) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171361) (lf 9445732873716808532038) (lf 106115557171361) (lf 106115557171361)) (lf 1153058410315186360) (lf 7822194192156302082076)) (node (node (lf 7046766629) (lf 90164517175308) (lf 7046766629) (lf 7046766629)) (lf 8120967253) (lf 141304291852480) (lf 94569274638376))) (node (node (node (lf 1216014783430770703) (lf 1144019866924875840) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1532083) (lf 720660608948895770) (lf 1532083) (lf 1532083)) (lf 128108608413863) (lf 3162439)) (node (node (lf 102265051635858) (lf 135799216242702) (lf 102265051635858) (lf 102265051635858)) (node (lf 95507501207548606221221916) (lf 1153011673150816292) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 111830139851395718072385586) (lf 3441023)) (node (node (lf 12953329817) (lf 1044909887320522760) (lf 12953329817) (lf 12953329817)) (node (lf 12027736550504854511682) (lf 1071978764487721054) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 114852675792889672658419772) (lf 9297969746852769595420)) (node (node (lf 1342104577880981538) (lf 108856349327372) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 53332555767837) (lf 3244301) (lf 92366493712424))))))
set_option maxRecDepth 524288 in
private def p18628 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184633486108d131bbc34446b78dae1ae2358c6f50db51aa637a86f28d371bd435b465d8dea1972333c6b10ccd1a66368869a8d2b1b8c34c46838dc61a0a1d5c6ed07551956376865480231bb400846918dda1aa227fc6e109fd1a3e36e84fe8d1b1b7c27f43ab8d2a0eaa1cec68f07391a2e346839c8d131a2c1ce46578d220e7232ac68907390a6e32b829a8ca7195414d45e38ca60a6a008c5e300212e8e1d18ba2981b0ebc60642558a8a09522acc2d70ab1121e2a3848697af150c5eb45a78a8a169a2aec5430ab9155e2a185568913151c2444b8d8a8e2e32242c547090906461408190971315245c443cf8a920f3a1e8c54907a10f562a483d497bb128c5ee46af8da21aba64ec2b501ca0a3c05a4c9b8cea17c264ac3c7073a0e0434586ef0d011b4e35886d28bcb00a4117845b0bc9011e0238c94993308740384c9783b211bc2544c9580920ad2649c4b109c1324610e8074991f0de4646c6c70999322e1ed805a8bf319a42fc4c898afa1022643c03b1849321606d843502e1320e01d8c6e975b0a6c27f8bad0ca506fe0f682b4836f06fc00b81b6990304ec15a4c7f801603d2630c0290bc9311e0f882b48cb30a6c338865897c3177462385de8c2b1bbc30a462398c2188a34fcbe10d3d2a2625784ad0886122253dca7b139626dc08489f294f729ec0828113151129ee55d810d14f531f60f1805e98f717c42fec6ef0bf91a8e35186d10cf131e61f0840a98ef15f42674c758042078c0388bd104e931ce5e8827098e308d44084c6f81b6016a636cc6d0222041c08a89bc98db31b408b810f136531b64e8810b14fd31ae21b84088aef15dc2be8a7098d30a841284c6786a209c2632c5550bbd19163348644836b0a3c0da46b580261ad236dc6db09fd318e00d81b88d6b006c0da461b8d6a186a630c6d10be9317e01484530bc9317621a840698b7078c62cc0db00bd30ee093842f01b605aa2f9c5dd187613a2030c6e30be6017e030800100bd315e1dd8bfa98ab0ab41b34c538c0230dc0b84c51838e0942627c6750c3d0ba613f82e88c4f19a43134bf98a922fe2626c35102d9312e10884ce989310cc2024c478a52162a622c56b05d1310e11f82708cc71bbc3314c4185a20d9a215c42b081130fe31a86c2987b039c15a4c3b84720d3413846658da2199261cc227044a284a302c6690c0930de3688622986b18fc1384c338dde1a7a1e9c54907a530c65e38408985f04542044c2d812e03ea615c02100e130a62a485450845309e0f5806c893b12741bc45538aa61452612c02100b9185e36886168b0b166421345838b06161428a44ed849e13b2611c47b09c930861148c1f983201c260ec57d0462045c267862b00e50d9636586a486bb0d741b282b498370a0c140801e983318ac2674c1783ba066260ac36105692f5601081e317a9304e06a816700da076413a46438d62190a608c1f101ce01b2365c6b10d95303e16a80e8981b03341e845a58a8a1692303c6070dda17ba605c0710bfa1bbc2f8805a8d271a4c1ce455b8a86156a604c05d180f1b8c2f9455f8a86157a5f3c24f03a6139237ccbe70df1301630486c58dde1b125dac54317690b8e13c82e298070a8c14f81488df71bec37c4c0187f204b40784bff855a0daa33ac6ef0ce92ff630985fa97f70dbc5fac02917ea01ba5fcc3ad07a52fde1b7807117eb0ddc5f9c6050cd219f25f8c2b102912fbe34186e30c152fb61d1803f00e62e7403d464b8dd2192a32dc6fb0cb519261a3824e8bd317a4324828897d7053c14445598a86128c2ac4be9867a0daa327c34909cd17ae2f5864e851309dc14445a18a8a15a42d04be78df61b92319c6d70c65053e39086e68297052c156814e97cb05ac5f1c5fd17c31bbc30f450d8a1a161a5efc33f06d51b665518a1b020a2b6a232c44308c91afe36b86be8bdb17b436c84fe890f110c24347258cda1c8637a86488ca317b4328829a8d771bec35d45a38ad21452149c27d052509562b485a284a7094c15582548b1b1c941ef87208b13062c0eb45038b1a140c2c44bdd8a8614ac5eb42e784fe0b9a236c5330b15119e2a381cf088e12121b6c4670a0a11b21b4c36d053e0da2360c2d503f1179e5e68453093b19ec24e85e70d812f2e5e58bcd0d8f1b1c33bc6e30ced1a5e33a86ef0d2d2f6e2a182d70abd2f66281850f078107ee2cc84e883ef07dc15081fa97af0b5c2ae4bd580e22f4e1378bd18bfa1bbc31f4bcf89f22f2a31ac6ed0c692f361b78453004a0de22f2c0710bfe179433b83789797114c2664bc98c022f1e36886a2978b0dbc22d802b06f12f0e0e781cd09cd18e62f38638978319ec316c6b10c5918de3778636977f091c03e4bbd80fa2e665cc86368533009c14c8070977700ac0ee8bb9807601725dbc4bb048208025dac5290ab52ece01581df08ae066a5d8c2d703e52ebe168836a975b1bd436d467f8dda19fa5d5c4f109992ea625b84cc974f0a6c32386fb0ca12e9631a86ed0bf52e8e01f807c974301f45cfc39504012e762fd8b9b8dda181a309c6ed0c252e6637786088c571b2c35886028533066c2ff86e30c550a5614a829906ad2e5e1fe85210b012e5604f80a7003d2e4e2a381cb05692e46168817f01d12e3e246889e971b072c2424b8b891a10f422e4b8981960f425c3c43d08e52e160ce81a9003d) (ReplayFast.packedGroup 6 0x1c2401c1df10052bd61148af48dc7184c5cd83a70dc5372e01a803f12712ee664d8bb8974300a45d04af5844a088457a421f9b9627e410f89e89b9b00d403c4dcb8452088c11389dc9a8f14746a34bf780522fda6e4c5470a8a13926e3c03500b93716029838e9b8700c405a4d75812a02d23fbc031017202dc13e8d748fe7011c03644978fe6125c44b8499113d125e24b849b11311fce3fa87f7092a1fca6e0c22909e2133a6dfc123084935766ae86009b7b2f242034dbb820a08a40394db98052363a60ccc1900e936de351840a9b6b0eec6d9c3770d46101a600c035180209646124db181ce0a3405a4daf8c06183c038800100f536b625b82049b5700ec1c04da9805201ba0e6c01f1836073415a4335866a16426d3c013003606f26d2c2410405368e02586de97af177c2ee852917ad31861b78c609b4315842c84d9f958615d45644d9d865e0d5a6cdc32d06ad16962b485a488570fbc2154d99804e365e11780709b2b000403745a78696169a6c9c6550d86133a319c6330c990d0e1a18c2c9b2300846c7c11300dd363608683f3080d362e1ce8bc70809362608c81351859350666283ef1a81066e0c2819a9b0f0fcc3444d8582ae09c26c1cb9b0c79309e0738c269b0308fc5cd86351a9235fe0048d509afb11fc15a4c8f86de114c27c8c8e9af72e6c6b04d79804a32c26bbc1411859355e29b8d569aeb025415a4ca7994e195a6b9c00900b9349e11c8d269ae313e45e54d5f8caa357a6b7c023197d35b61e3841c99b300ac66c4bc19782066a69bc2111a6d35ae01283bb18ba1a8c1bb4d09874234226b4c5f900b9359e25b82110c761332375c6590dd53596015845b06f5358e1f98c5c9ac300fc1d1807a8d171a0c3454d5f8d3a31726aecbc718b9356e62e869d0d42184c33b80f100060dda6acc6111759355e0d782929aab10741e1838c9aa7091c03f4d51896e08441004d4f847e353625b82009a9707bc0dd4d4987522efa6a3c2bb0a753516158825086870d0c07f4d438d321a12311c62302d535065e3839c9a7f18443534d3d89be1b4c3074c5d87763172223c1cf088e064269dc45b175534e606783d4975712c45d5469786ee1a5c1f44c4783d2311a69bc4b7179d34d61fc8d33874a1952698cd1500e934be0898d1a9a5b092c12682b49a5700245db4d2987b605aa1d7c3af07a533862168ce08fc3097c3f04ca39946320a65fcc8300760e7c1e38cbe994717c42fe8ca29a4f048c04443b181320f241d841a5834a007a330c66109fd349609383f901e13206026804f056904fe09f8c80999b0fcc0928ccd01e1346e1b88d1a9a4731ec6414d2181c20ad268fc05505692eb61d3812b00f52e7601f83a3024a041403d8b9d00dd2e8668a806e85c308fc0c28ba085bf0b7c1708bac9a2711ec2544cd9976618b433d8cd89a0714bc6814ba39a262e8a68ec2cf03e9346e1dd8bf49a33067c00f4539816a14e405b4d178052088422b80711a2b2fcc1bc4d138c1217f40384d11805233ee11f8cfb1745343e34186a09a1b0f1c1c04d0b841e12ec61586050d2533d60108cf49a1312ec3444d07874e3002682c1d900b933be1d38cee9a070b342ad4cf399e6321a5f7c38317de2e8a67ac3bb06ee19f405fc60519e902e605f80150171340611081dd19ff30ac63d8c2499fb008467dc60919f317f467bc20f00e1085610a807088bb1af434d845c8ce30d043384cf5841e30aa5ddc221177633ce63d8c2a99e3301c02d4cef825a01ea36bc6030bf618e45cd86d699db009c0c28075174b2e945db4ceb8da233a630485fd00e515b62fd8074868b0d142b685a699cf13cc5ea468d88ba1adc346429b8d7e0a6a672c3ad07a130461d48c1099c7326c1bb4ce187de101a069c3cd01a533161f78cc499bf18140374cdd8702336e1bb867f0ce5336622b837899af107466ac6af0d09334e01286771961308e2cc8c2299a319dc1bb4ccf8b32108a666c6170c1a01ea665c18504013326288846a998f11ec1c54cc58852101a661c57509f6133a660c23f188a182403e4c458c6e12dc11f8c450d1132fe2f7867f07012ef611f8bbd0de518ee32a86c28893080431d8692831b06342244cbd8d621af265dc119185932e628783d2996f0fbc3494cb580a208e40444cb3805232c61dd8376995f062c00f4cad899e32ae1cd8408970f04645c34ca98b32177264ec0311939329e36984de994b00d402d4ca3804201ba650c02906ed327e1e386dc98bf12dc32a4c45801e080223bc03500f511861148c2a81cb037c07282b48893118423b8448982300d45df4c01806a01f25c7c05101112e1e04b80b68deb08fc03f46f3896e08fc10146ef884e1bb62b6834505d11ba61238ba28dc704b4600800700f51b86258824709c11b7e23d838e8dbb00fc1c046db806a17ec5cd807c8daf01f400482008da308fc5d146b9847e01f224ec36f09391a3e1b78c5e8bcb0dbc2f24593805a30422a7c53f170d11d629f847488e314fc23844738a7e11ca1bbc36f06ed0dee1b7837a86eb0dbc1ba437986de0de229dc53b0a9d14f629e85928b2b14f42ca45918a7a16421c3c371070d0dfe1b8837e870b0dc41c2438386e20e0a247c48f171d0a1e13b8286851709dc145438186e20e02338c27f1889198633886608cd31ba434746538dd2194a31dc6690c75)) (q (ReplayFast.packedGroup 6 0x8ea24ec46f0939312e25b8c4a9cfb11bc1c74e7b83b206ea736c0db1cd939e61d98dd4899f12c42674cad844e15f408a8cac9cef06ec00e80bc837b02f400e81bc88bb10f422e84729ceb0a446ea419b833619ea61fc4f9187d397e0738e5e9b7f000c3098dbe9ce719ec738c6cb1a6d35161568d449cdf18d46a84e6d87761a5a735c2f9029d39a60c18d4c9ccf09f414081ba9ccb0a0c13e80ba997b000c6df423d876e32f211dc23b047a178a731c11d01fd39861e3841c8fd3099412d87e89cbf0a3c6e14c67844e319a72ac241108d30fe22984b7042230fc0028c8c9ab70eec1f981091ab5185e1f9810f0c2d30fe69b8c3f1aa135f62c98d7d071d393e1068e5483d712ec72741b5805e07ac0da4cb584e2048c65a4e5d820e3132126c24d171d396e22d819b84461b2c25b819b175131de1138c76975308445d4419b8c7218b40cd82611995101e1f984069cb305c434f840c9b2712c42788d92880f042420341e983d211f425641bf83ce06fa2c4c47d0b11107609383f90839395e362863e9cab0d4408382dd04e207fc31e4e53812e04746e14e5188b6088c2664e4f8482137a726c33d06cd35561aa82749a0b04542168d550d3e31320d9c11102d906960d981a489c300cc68284e09c9704040904e4987e6043420443918a8e152402883909c8f391c0858117154d391e546810d16492afe55f811715bd39161d683c097e701d45f9837699c3044c6704dab874236aa721c3f90ca934ce1f784bb1a6539061fc812701e538fe141827f01fd38f61dd8bf69c77025c08e8031052202f271cc0291a2a322a149c537052538de2a480cf056937c60898ba0879703341e54bc180562f0260cc231183133360848ccc977b08445de4c45842231122aec10d0ab9379e1cf8de69ab30e8c6ac4ced841e33b26d8c02518dd1b8627886e084f7008c13d414f8576053a006c00f0019327e1d18c9e9ae308446b843ab805a36c2069c05301a50dce1b983aa8de708443794def891a37ba29ec02d1be10cbe197853c9bd712446f54e35826a1612646cc8d06f1051e0a38349011130362a48c0c8ab314ac2ac415188de1862063c0c702a138ce1aa82709c63083c5fb4d5d89e2137a60bc3ef083914e66ae8db88797032c1e585388c9f193c2724b8d8886127c5c6427b84f609dc60b4e2f89f213326e8c03b1ba134ee1118d3a8267046c172813301f138b621783c7073e1072715c5050a5612242544c8b805233da595c02919f12c6e645838093fb2c6c4fe4b27874a329a58dcb2716562c6c714c3bb043a2fda713c0a1003d334e66985fe9c4b0fbc2044e238226315a710c2290d1d37e66fc85fe9c3f17e46414e1d83c635a45e64e1b86e20fbc1cf86549c3300ec6364e17807617ec33f8c6c9c2b0e9c5d64bc197820de2170c1dd041600d401182e0873304ac1d3842d07de0e62080c09702010b8602e85ef173617c431b82e09ad335a433e4e13874e1ae21e7c3ad079d38461f78d3289df12c427784cc9b2f088403a4671861e19c20a7cd97029e351a707c09701f1343602a8cae98db0e7c686457f8a3e158c261857e8513149c1444a7b98da29ea6f7c1c309ae153a161c2c30a75365e28e828699d714d414945578a52155a63fc56305c514f62d785610a790d061a084e883ff18d4309820303fe0e6c63f44678752119a5fec0291b2e2fcc6b245a5869216922aec3f31bde2ff403940f18a5e157203dc07b01e11576166855c87270b34297829280f70e4c03d4bd1841e33aa2e8c27517a201ca09cc59b0272109a1ccc399083915e618b836886a70d4c2bc85d09adb0fbc6b64e0d822601ca705c26f057a09c2704c185176d085601382149c0f079c23f85889c0b077411082749c070b941284ddd806e3772700c03700b1360e60882471b0511de1d384769bff1ae46c1cd8304dd37f61a881151909369625d8da49bf70b540f94df9980e31622f4c5e30a4e17a2613c02f184d119e233807c98c703540b845398a720f0405b44e18026318a233c60f0da6138200dc01b08ce0e3a5dfc3a107051866025838e87331acc308807a872f17bc5cd8bbe82632f4c03940f5841e281a006c397001a0e6407a82dd0c3218e410240f585ba043c07a409b813604c407d4df7822a31326fac0510dbd37ce08e8d769be3025407080ba9bdf04340784ded979201ca60cc57d096230626f5c1c108e937a6018829103760074140818b193911d621e84748dbb0e8c36e4d71896e35c230bc4b704360b741ce86570c2e18e407a800b1b59356664f803f1ab21a1a6f3c03b078e335c1c04dbf87e604240784d55822a10b41f78c88975b0fbc3488b9b085a2eb409580331aa91b7633f8b9b007e1b7403d83c31b7d0e0e01d83829bcb077402e4ca38042044c65146a386ee1a8c2024de38812337e66f86a69bc3043462b4ddf8d4219dc1ba4dbd9b7a01ca68fc0531a3d377601c8650802f007400b80ba9bb720ac1f1882285d30ba407f4dd9820a36a26ebc05107190f4e06583d2981700d40108c0a9bab00c405d8dd3803a06ea57ac3c314ef0e8c36e4a5180c217fa23bc12d08ed08ae1158074949f29dc5258a4f08a6294253bcaf508ae116c53b4af594c2115452f421f85560daa057c38f07a5028e05780a3003d032657a821e818b0324062801e9ba3009402d4dcf8052) (ReplayFast.packedGroup 6 0x30aa5f7c03f07462fba629cd910226314a66ac12b1aa531760d38c5c838b071400f45198a32125429d46ab885e0fe4093839f1cc2335435580071a490646222819098633aec3644bc58776377c2064725978a1c9433c839b18611c960158e888d170e7c34543898a2214141e042898e4a0a22068cc0d003e0e2406883d49767015c07446298c522eca6dfc3ef074e00d45454d95804a3872684c1011d861bba61dc10918750e661d3811307311b8e08286e30bf63762660c167112131761648cea97d714745f58d46980307740f189e697eb116c4f3404f83ce013a5d6c3711c852c8e1b88d088dc30ea43704b17841638221a1c09706850ebe2968e44819b03341d742df84f20b7a545c211198127e6764889080c3078c030497592ea2c5a3e3c4351b79093e12787c692eb25d44fc8abd13f20dbc5fa83bb1645295e092843507760fcc62e8db31b7e1a724bacb23011a295c0478975077635e4339867d173618142fc89f917ee2a2c60083a713e90ba604b834305d10e665d683990bf63652774c03f0b322fbe27484e5047211bc5f74a8b951636a26bec04b1af9379625883a51ab92f061b88bc095172af46c48a8a950f36245434dc1804637926dcc4b10c762eaa327c64f049d35566088e830c1130961aa89fc965312c46e04b1f89fa3552589c3bb02263ba46dc49f5962627d459482291c7a2c7a595c035165617c46124d538752354a754c21d1d51338e6718ca49e0328cc2788a349dab3b545a384fd169d3b5627d84f9169538c61dd8e309cd70fcc214812d0c65395e298850d08d538b61108229160d144e154851307a12c164ff803f13452be60148ed500e9279e4f38e2d160a2be42ff8677196538b66458af88deb182437a4cd598da335471644a7845208fc2534e339c9603f266bc4b109e231da657c141084d31ae1148e0d0c0618043658bc719860e6c6354cab842208fc6618e571c6522d60108074910704946b0487f80e6180c30086cb178e32ac26845538416154a319c3a7078e335c53b45c18b8239aa285c2870c660792174c0971cbe1404284802f008e0ba40708caf05690ba604b8bd91ca60ba2280c5010a1514262898509078121ee43f888310f616e445a48838b6e173c441487f8b9617242d8887e91cf238421488e69d5708747554eff821a01ba74cc4371d313bf61078e0c9df701441c74ef98a12144c13e8283078202f26eec005176d1cae1078eaa8cd73774335466983ba321a1dac3b50cd11c2e11f880482ab1c2c0ae81550f251c2e39581590e153bde1cd840a9af735ec2fd4ef580963bd2178c79905e21e0277ac02d18353bce05b82cb017925c64b8896e8c47188c02f4ed9822a3b62778c5831ddf17842ee85550b360ad2776c3b31c753bae0b58c170d221872774c601178e10d42064ee785b6392a772c0970241084e1098cca9dc704145484d238042348c64c4ee18bfe301c6d84ed59daa17fa76fc6391a993b760a084249db705040804e63812e398a345c37107de1a2c70c4ed98afa10326f3c3ef1bcd08ae013822a9daf032c1ea4ed58cee0dea763c1131d8d0c8e0828aa6840b0f1c1bf41bd823e0a4419140f3852200c40de40ef81de03cc005839b04092a2e545810b022e2a92545ca8b021a2c8a769ccd300e93b4618e80ba957b2af4088811715b92af655e8113164506f61bc837708960ecc0de4ecf80960e32346c1cd03a20ad225fc4bf0d193b361d18b1a9d970b6c0804eab89763aaa764c88d0b8a21a2763c10515492a0e56e810d1505142e28583c09d8b0cfc2744e979d2e0de2761c11d18593b062a3854309593aae0148eaa9d7f0444089896e858f09f41634e918bf232922c4cdab0cfe17ea027c04f0b1134ce6998e90993b046464e456d8ada35e2744c45b1d113af61d38654873b0e7475dcbc708153ae628785869d6f14c42c34eb5873610124b8c3ef12e1327604b8c9c9a07340c6ea4eb386ee0ecc5c34eb18a8615142ef4eaf8cfa18142304ead8b1e1772755c3a91d53092436bc6d700e1129e03886030bf618e45cd84a69d4f182c3418c9e894f129c03e4c19822e3062221c4430a6212ba221c4af095a110c2354e87824608e46e6456d9d0e19ca0ffc2dd021607fc2b640798472048c03c4c6b822615d46354e538522394a58dc03b163524861c889209cf3112c73c4de9823e37a2752cdeb09b908560ee8a5104293a8e6f5832f09b910761d2841c9d4310bc7304d2987ae34a274fc10502d538962168e2483030d8c08d81809c870e7c7214e9d86220da274dc13f171d3a661aa8170886310c41aa816e9c6713ec71944b989720fdc32a46f98a6211aa2c8c6f90b212f4e5e98c98883f163c20f42c7858e0ad274bc44b095d2c9e1fc8b269b6f0eec6db4e9587760fcc087857d1b6f36dc6bc4e9397b211b2748c6731af1129e0048d4c813302641e044638a2a118c2534bb9804a2f340f18bb8994f12c46534e8f851e02e2746c3fd06ed154e12084bb030a1122253c2b5037e154c2534e8b8afa043c20445d58baa0952744c3790d8e1342743c67f1c313a162588e109cb315f472c4d73875a2e2405a4d258c2a34925e0c4b107421952111c025178a116c11181dd0cfa2f042fc8d729b27089c2be8d929c8303540ec8dd4820f041c16e8e409d0719d46bc4e818cfa17e462c4e7f8d62))) (q (q (ReplayFast.packedGroup 6 0x20aa3bac23f14c51dae2db85c9106d16ce41888350b6620a23b2c20f1a291d8e70c8e910d0d07362788229039a091c0008bd28ebf3ad4661458b80d6303a2b5c56b0b1516362c683e107ca20920dac1b5003a397a375c1c31c4d0d76143835d17150c7e18f8c5c8a373204044450b81d6056428d41978a4e065c285453b8dd614ea3acc17f175d1d562a381d305691d4e6018e4c8e9b13940e984e88e83304412383a91a7917461a881110ba1129e114823f094e1ae625b8005000208045cc86b88e0b114c5fa46f18422083c10589e88d470eec35146db92ba256c71489588db300a464c46c1830639ea35bc363195115262a4854707151a262b78b288cbf326c63e464d9da202da1e0c5330781008e0ee80230a1d186e155829f03f104be19982e3025e186c32f45d984522eac36186cd173618146a480011931175e025806c8b57083c4eb45918a36083c4d9455b89e6078c6c14543806a365229bc23f187d14be02a8483071d14860128b1b06ed146e4d98a7d17ee0eec53f450f806a371c3038d48895b180c31c8b16893712dc63b449980260e32222c36f1a6510461078ddd19ed100e014810d07e636ca1efc57d1bc50e4e14880311ced0d9e29182f9050d0d7635b864c864f02dc05d829102410c4e258868a862310d439a42f389620ea434942c78afa2f12161c923025623ea15dc7050d110a4e0108c1e842f1b6c61541d5885a305a0e8cc2b0c562eaa0e6c247075237fa0e4c43d0d7a1a6c22f4191896e30720bac2bb17d5038e5d48c050d7102b667c85f0814318dc665406983c633fa032cb9101c60194148806300d20b2c05080ad003e11140c8853703aa11a40ba8065062a176c3d784ac8323019414882cb00d20284056836b00c60aac0c8801e835b0cec1b5417580ca0a4405080b1015a01a42a1831106260c541658bdd02ea02a440f81ad04c21f7a0d6c1ad100d067e0cf8a00835b0cec0e881cc834b0cfc2eb836a83431eac3da83fd0f7d01a60588068832b12dc6554175910a1e6a034c17500ca0c4c18a806900ca05d40ca831106260c5410881a4832b019414881a1059607540ba831106260c544f481a5032a06b20bac17f042e019414880a103420c4418983050392022c0ba41c9842e019414881a106220b2c0ea89e3127602a40ee87e282eb05d470789e313a2269c4de812503921f3210bc0650522068450e8a0108b6278a0d0c2cb03aa06820fecec7150507560bf82c283430194107817f03420c44189875d03aa12bc03283051cc605ea0eac49703432e442978065059603c42ad835b00d6068425441c9842e2872034c89500d1069670e81c9034a20b20e4c4030802208a0d6c1c9035a10041fe874c83931ff440083ff0ea902a671680a8835b21fc3a741a587fe209a0d0c54703aa0b1a0bdc6d902f627040898a8082f705ec36c419f9dc62b0a0bdc109021a2752054c20b13c501a63dd87a907fa1eca032c2cb00ca0aac1b3406582f6122c0788889014202a40bd806509320b2c44480a1015205ec03287a31aae1d2c3b882590eb9019624582cb03ea1b0403480651a3105ee165819f0a6a05ec2ec855a82f7067c29a80a9014222243d8833d064e0abc3d1874102f609f40d088970b520d740d2840f08222e24287858a834b0b2c67580e90162018c03581ad084e07240d284ae8393288c59f83df17f506b63c4849b0f71068644480a902f61e8c0cf878d0ef207f43de876904c231743a9419f833e1d045c880e30bb60da20cfc2cb033e1ec4157827d0a5e0e4c0d0855b06ba03a403181c8833f05ec3d1888901521d040d68293041a06b4058817b111202a43a087a305261e940cf82f307be1d82161c06b01d10a4e05882930b221dac3af876d0eb21d5c3b485630b5638243788b970ec10a4e2c8819f8726064c16580b10ed61d7c3b687570a421d8c3a1819f039201940fc84a10eca1d9c26a81c3098611720d6c0a911121e8c3a0817b0a360a4c1c982c3035a16443b9c7570e861d8e1308766852702c4165829305871e2c3ba81fd0ec50a4e14981ad05861646108897485871dac3af876d0eb21d5c3b487430a4216ac70486e50585146e0bd888901521e0a179c78d0f860bcc3b4449b8ace1ee43b987a70f6e1ed43a7851b09b2164424d82c2912f05fc1b4479f841a25d224cc4990f3d106624784189113040c3d8833d02f605fc7078a7a910b22141ff84031121221644284011111225644a83ff080222aa44ac8a7080622ba43fc7fb080620023d8c2cb06cd1e8e165833b06cf05fc1b341ff843207fa0a6c33d0299074619d81d1058d05d60ba87a28f5f07543a041b9831606e23d6c3a909623aa23d2c75f0f0a0bcc3d6479b8f361e941fe879c8f071e943c182f30eb91e8e19e87248e83151419f82c68e7b0cec2a381d3058d1c9607f8148891f123c44e8495113512663a584990f45106644c88950926225a0eac1cf03aa0722116c115045a15f4392417b85960ce40bd8366882708c42be887e82f705d40bd8339185a0b9a208c41108261ebc20c87b88827105420987b088231cfc39e84110e81389e26b845c9c3b1d843b583fd0ebd07260568e26838b07240e24e098ace1bec12083348c6704ac21683ef0c6531e61f98c791c91377e21985751c9110ae2ba842a9bb3009465f4d2587463ba268ac0251a2a) (ReplayFast.packedGroup 6 0x7ae3f0880a83931b1431b86d31752312c28f895d03d6061c0e484748fc31f844094bf388f6331c6e283d097e332d40b44bef838e146a44bc59909c915162a288968ef3009473647339c320f1c3bc44d98e661c9c26c87308a1b14142864b93981a03ea006c935125e00344a046158bfa185465e8d8e907f130c20641bd85b606f2340cd870d01121e2ba883e846308c4243400d84360032174c29105d120364068ec2888f18640258446807b00f45334b7198be17ec6484af7983a0e6c2434abf846a163255cc57d0c0618043658bc71dee31da2bbc57714a900f65ab8c990bf62e6c30186d30c86247401e8b56904b08a44128070914b30e44ba822913e11e7e108879e904b180c41285fa9127089463980728c2f1ba41f98616807b247c01e435f88f206067588ef0826b04d40c0435986be0d6415a403d807a2d620cdc02b033520ae15a85551055223e2b786b68baf047c3d0402f805e175a3f7c2db0de5193e1dd864e8daf009c6cb4411848e0ea425d820f08221b5c30487ee90f70e7c62f483798021fd2412c6430da62e6c01e480d8686031c72945d783de175a0cdc45b03363592401c4b11049038e07186c3001239ba3f7c0011a911fa61dd8cdb193d1b361b786cd18211bd61f783a70256311437a445589f2115204dc34301351f366068d730179121e08b8ded090d1ef6406825f1029115622a88028f6f04ac682479781b610bc1f4479584d60c0a3c9c3ef0f8d1dfe70b84608bb30e9c253429b885222320e6cb3f08aa2bda0e0c1251cb900f611484f10962091c1d485d9039a352437086e91aa6382c26f81c11bd600f419b829a8d9b1844179449b86a2089c24d86cd0c8a310a1bac453077639cc1ba477d95722c2408989ea843309041078411186903be10c80ee8eef04743da4723835a0cec634458d8b1a1c8a2dac87b0b6916e644688690b72224a2dac86f113e16d445143bd90de0ef442c476f90de171c45045cb8b96223a3a8c3911d3517465b88abe8b4715142d1432780620c9a1aec52706b90ae611285d0832f0ae40cb46eb891a1baa3a4c5c910e109663f482590fdd005600a8dc28e47376c391461b8c361d243de85cd0f291d262e787968c371edc3da85cb0f2513a630d82cf09d1181e29786068e8b22942e488a086830d043ca875104be1dda1a0c34104c609843a443418e8a09ac3b742e78dda0d0417342f185e21dec3bf82ef0ef9193e0148bf281ff025c07f44e98f9a193c0fc401d8062399c0dd801d031602d472f8d20868f0d2c1a384e88c9f2e4c41b45a38a66168a2dec5331c8914f644688910b7a223a00bc0170a7a30f2174c09700620ba405e46079c6e347c1c6407d847e00d41d38dc70c0e01f202ac0550c9d2fae6bc8c9b1b812f7e01a8e1297bb17fc6038dc697a7334c61541d58c022f1c61b85fb0d22044c09583a703aa33825e4c02d1739111e016844717392a06540826c83670d440d941d59a5207520fac28d03e9037e0188291023e037c6ba43bd85f22282115c11704562f2466243b5877a0ed23cbc5c90f2d2e8e01f8ba2978b043463c44bf82222f4225ec4bd097d2ebe1aa843702d92e8e7538cee90f30d5421b8878840b0e7c10247c782261f1a5cec097003d193e32784e68fef00c405d8ee50fed2e660128d6906f12e465bf8d8915612e2e08686da9713362454a4b71822604445924a87822e043454389f4899700244ae44518af611442654b23823e0e4a58bc59d17dd2be61f98e8a802b00546e94a899b1224ba541c5fb1c1926d66c489b4950307641358c6300d91fde74787f69157114c4554a7f993e2da204dc09b193920fe2be89fc84b3096441f40a181421b4253ec0db0e5d0286105823f0142182252bc57d185d26ce2138e37084525761208d50825f0d4461240c184c22012008c011018204ba491c4e9010e109a457c10d0b2110462fe8637082122ae1dd8374914f3a9c36846179646182212bc34717e2095a006c00d0c2d227610885aa8e1f008401289cc890f045c644406581c201920abc1cb093e121a0aac15502be056c0ab870e8e8312c42788740800700fc1d18ccd00062e7244cc2dd0b21225e1a4868c912b1c14630488986e20fbc64a4885820a33a444141d78092075a43fc4f918e920de0e384e6906320c45b784f316e920c627884f916e120be1518c54905b091c0148ba29057311c257482780d637ea412cd650d8e3942411c15f1b35200618e823485c7158c19482e28ffb0b3c5ef47e3805234c23e6c2a3056207e23e1c9d10afa272a005c1050015034e04a80d28f770e7c750424b80520de20d2c2d30349013e125804e8f73015470345d5867e17523d9ceb11ddd1ec62168eea843f0a8410f47af9d822a2225cc10914ad12461d284b8832f12440e082ed032d0c3618686ec8c7712dc31d8c4a8a5714ac23547ab8a5215a42c340f5842203d23d4c33b1d891a4e31386928f4f08fc52d47a585ae2ed21b3c2b706cd1dd612087748f470e8c25340ef85ba03ba3cdc2cf035913b61f98bc0855f151c15782b30a8a13b23c7c3e317ed100e0f1850e80f70eec201400b801600243098b9b00f5034e07080d28f170a8c5ff47839ab228323bccd4307d10bc617882ed05f21e3a08dc11b026a03f204cc0b9013202d203dc12500f51dae1dd8af88b6716cc3b5882f0b62)) (q (ReplayFast.packedGroup 6 0x2232076c359138501fe21a87d2808f27046ad8a048017025c08e8e3f07560e2a002c0770122001450e8b3b00162dbc6d18d1116ad002e0148d17160e08fc1078cf717ee180c2fd83b30c722e6c71d8aa5024a002c5cf807e800b011c0f4800504520f2c02381e9000a0e0409280ec8703344454e40ed8db217ec5cd86030c7208a46b080fb1539001650089bd141a04941d1803f11061824305860d0c6e19d43418c37070208445458bbd1a9e03b40028d2906ed0e5e2908229072e0ea41e5ca91110a2cb21d4c6e31ab22a721cbcaa1024a0e5a0f4cda3008e0fc41d48da303d10ea61148077152236ec30185fb0c72002c3d38d4c83d308a436c868f0c0617ec551818f8c7203ee0058d4e808f01dc04b811d1c7e0eac1d480fb05d20d0c09e83cb08060abc02382b5188e2f2423e81e9031e14ac254440381520fc444a824687e3280429b8a1a879718642a386068753047404b83ab1c7e0e2c2908ec3024617641cbcb3716a635ec36c43918d1e2cdc6ac8b2c847b08f45b3438b805a1864767854709060f2c1a182b4830b06145494389937e35644dd4359937214dc4e043258afa2c4a163c75b0ea61cda15dcaf90d3e0702139c7150fa2058439f424983aa3832123c7a3165908f66ac8b5484270d4472c40798b3207ec03c8426830b26fc5558e211551038e339867d1736181436c86d1141d00f627b88b10aae22ca00ecbe500e5004609286150c3e1f82006c03d00ee0034208823c801b134c03b8253007a0044018824704e600341d4841113ae24c410884b109e227341b783bb01c60a4400e859107e6359c224844b08a6060c6a589d4803b003401e807704e610444eb89cd042224c400e801081c7275c10882350f860614404401d89e2235c12383a901c6360422584530d8618f44ea8cd7189609c40f789cb0ade0d3408e8291064a0b9400e418597b211b4407415186de357a01ec21300ee00f43958390807b00f4109843507760aec0a8872b138505460c28151007a09241748974849310d412384d300ee0bac12982350f3e202a0c2c4d300ee094c12384350de208cc4054151807a084c139872b128100f610984f1048e0ea4269807704920b1c1c88029045220b41ac803d02a20612163c4f1048e134c03b8435058d0bce4fa84bf165d08960898351044a224c70686030c02190c61b8a8084270bcc59d807704260e421acc6cf0daa1b4c2fe86451b5e361403942f3886a104450384f1048e134c03b82c784a6214a15dc125080e34fc6a9428180ee0242139c057049301dc00680908437036c21a8c52842f01cc31584ee84270ea412487ad043a1ae2106c6ef0201082676c82090d42001466842099db2086c76f86a4840f1c1416341c999be3312006c1c90e560724104808f040e00344a08445144908260e4815300ee1cac11e420783923aac0e4808f040e0eec258836f001a0ea410483ef0852384432b8d8b0ce61b4c2b785750afa35e44a2893506c63ab437042099aaa24f2103c1c900ee054c755823c839307242088a0683931044258815300ee023c00683a9047a280c49b83ef0852304427882bb0c1106f666b857d186106162588d5c801b054c03b84110019060608e880c8233037c6f4410b873e35b2077c10b01dd028625b84bc81370e7c44440178502005a040c1190135003600883a909a60e44123808f010202842a4818506de0eec6aa88b9128213c412987b910a20e246c4892f001a0fcc653863b08de15d46e2838b128a0d641e48180830b02841be848b03260ea449b8a07182213c430481c90c1d02860508d551272362430b892e814327fc49b8371182218446c489b907e60bcc50340818722023c12380811aaa24fc61f89408103023c1238a05126e13cc0f1855b0806304410480050c12183c31b864304e60d3425d820d040e06f44f7402387de10a41184011882200440118391139227344e983ef06de0ea42a9401b8096006a008c411002100ae213859b10550046207802307520e444e489cd06de00ac0508931006a35e433d86730c722e6c12484bb030a084c10380810caa0fcc1f880108143008c4e489cd07220dbc1d484bb0aa602841f989cf088e1642011c08f00461cac12383a9072e009c110821708cd0e5e4b18021072d008e1c880230776355437489328047008c4ef46e989962502011c023126d1b361f983ef136a27922b2c57d178a016a233c8c1118620944c043979222243c4128afa8723269c11e8a1d048e28041cb893b0722286466a860f0c161b4c3418de5193e11bc30c8a0c872313c412384b107520e44506861908de119a1cbc3a9006a0e5a290c78314310ac64f782dd137103a615884851b89031606280e88a1f211c3f3826b1079137e0958125137d0e5e1cb8db0847b269c4e884df06fa023c49d8a1d1822183c36986090cea237c47187410dc2280401286cd0a1e0de42b28377089e116411e8dea89bf269c50683a909be24ec60886090c1619d460386830a42280226fc08f13a1132e278880288cf137c36786d50c6e18442658d48872313c42588247007e1ba4233860b0b1e1a0c57a842284b30e4446e41eb84b207aa00dc01b17912ea60918eca94ff29fc5ab43e987760fa2174c11d05d11bfe11389a0876b0ed437f4813957a3b0c0fe47e1824a3a7a071c23f01c62ea223ac25f1aa1) (q (ReplayFast.packedGroup 6 0x29ec03b80730c0618043218c37005610d45538067024a012c1638169182608dc06a802f106100ae00681c1154e15f45898a98803b2c94546843500f62c6200dc00d1462287c4e289fb086a0aea008c00b00060034008801d041e174400d8b7512ea10d47068601186e3134091820c8037003400e820f00e6180c3008639186e00ac1a880470246050c09e816d17da10d45ac8c29124e35f400d40478fde0402015c00d164a388c58c401d9462287c4fd84350afa089c08a802b003a1032015c11506a21a9435386670c4e0c045d48df68023002c001800d0022083c2e8802b008e2dd41248b7e808f00340e680730c0230dc5e38c4d02562dac76c83bb168500ae0068047164900465188011143d00761dd8a08802327ec3db8a2680170194001800d00ee05840088091001601ac00e8125005a083c1f984350aba1f1c04983b30c9a207200ec435005a0034558822918d638341248ab30c022ab461b801d024600ac5e88a9e80572414481802d0c32012c069806d03962e3401581b2803b00345588229120600740b68ecf0c32012c1a683cd079201b40e5835f036501ae006800300ca002c4e284b91411019e50f8209154e22145ac401d95622a7c1148bec8023000c032800d00ee02440a481eb01ce0384035806701aa00340b0801d031e02ac04f80110c3e3a640b58171024a0d3448189c515322acc1dd8b1303aa15bc2a285dc802300342fe8c33040e00446d48a98840f27146b18a08831f01ac06a800d00ee1cfc0928ab1138a08a47068601186e05c41a68253068100760b08a1f04122a9c092801c829301dc04880e100060194006825702920cf40c781eb886a002e5ba8a1f0412002c553418f824601ac06a800d02c205ac1a0861f015617f4103818f077628240088a98831f2dd450f86d9167905860b08109022627120b0c323143d02d6089801c80cb01dc04880651ca601dc08e8097000600b405a825304661bc47318305031e08fc38e81611009063e03b8253031d019603b809101c2025c08e83ab005a01dc71f8003001a01941d9850104a60d0c17482b504661bc40e287730efa07ac21a823f101507ae5ba8a1f17fa2cf2032c02d023a025c00180771c7602f40328e630616094c378822500d607ac0b2870a844b1d6c3ab806b04be1d0a104cb750452287a103c87703ab213c12f87fa839b10bc21a8b6a836b03540b3827283672a643478aae831f08fc3ab40c98776066a005cdbb0c06063c2fd40038016000c03b80c90122002c001802d03660da44178599199e07ec3d484e5019a2fe439e8c41017506ce001800b036604bc3cf8c7083671664667842717c2033c65c414b8c9213aa064c14b012208dc064802d0c323b3c0258da31dea151c24183cd00fe0ad4073806d1a3a0b5c2c685bd0bc204bc408414b829602420c1c439086a26420a5c6191d9e012c77a854709060f3461380fb856a01fe2cf8347084d002e0058281000601fc4ba80fb0296289425f8b5c8297000c10481d481f7000c03f89750192368c07d8435022a052c5128b0b16822dec22b876a80ff000c11b80c9030606cc4fa8351036a044403986030c02199c61b81cd086a15f403f8df70602048c77341cd96062cdc22d87e2836b27945018a19086a08b20d9c42f025606d412481b31ab22c720dac5210f6e35644f84183805a000c06486191d9e368c0c189f5036a10d408a82071406073420941b59606286459b8d1716cd060e1e18da3085e04ac0688183036a1edc1cc8e1513ee27bc31489dc836b06d411281b3822201cc5f181b2844b278c5008cd9143506d658889f315e6345c590400b801606d2104c633114a092450941d592ea03ec1078520836b06d400189750f3e03ec08a820914262d740ea8efc841318cc5e88a24836b000c4ba879f01f610d40a58a251c462d020a5c12b1c2a18746fb40fb96d2287459d842f025606cc5f18dce81db24ec3d18986818f087411389348017002c14040479c1a07544fa400b8062000c11f800b086a1bd44fa857d093613e4063804716260bca023c435008e0eec10440c78096368c1128a2280ff04543b0400b8016040c0638da300fd031e10883f1094e01cc1d38603166e39c45b3400b800608d411f821100ee002c141827f05520a9415382c30e4a093a005c003046a06d4108803100ee0abc0058da303de0e5c1a18c2d018e1fca03fc5210f46129c1d38b528017002c29083910479002e1c58a7b0eb9000e03b80030121001649b8dbf1405000e002800b029601fc0898c5701f62cc400180ec81f7044c62b8113045201cc30186390bf603ec0fac7a3151d065659787a31681061611987608297002c002807700fe06140a584b9138626ec0ca8d25138d06164dc8a0713fe2c141f983a31515052e1c484df1ab6011a03fc005086a0ba437882331039011e501863313fd002e00284350c323b3c0258da30a9214bc240800b008e044c03f83c9029603b409286150c3e2ebc0b6834d00f62d3c2cc85dd1232160a0a5c113005a10d411480730c022f1c0a581250022157420380d501260ecc036832703ea02ea0a5c113045201cc301864318d6388c54a8a9b09f216642f989010b0503b67118a9680ff3b3c1e18005008e0e6403b800b1b46052c0c2812500fd011e002800b1b4610d407681251ab6011c0f4ca0709f2) (ReplayFast.packedGroup 6 0xdbc21483ef1d7a1a8c260888c80d73a544fd406989f62de202ac0b90a5a0ebc24c809880a70fcc0878db6809716640a58584808f18d45cd823f0de603ac6e6403d8a0e3ae2015c4b7184100160018047000a014c01f802b1302008459d803d169e10cc0258077003a33ec598404b969e2d1c76a854d03c6012a01ec021006a38d454b8eff0bf62e6c03c402b808e001401f800300a601ac015803d00d211843008bc700aa000c6c481f51bbe1e8c59a4069930a08a427d84330aea20a457b88b312d60c8418787b502362e2a01ec0031c6a308c03e8035004211842ff8601180e2f1c6528d25151e2f142b2856f0d6e2c3a015c06b000a011c01f8053017e00f42308601178e000c0158068817f01ac0238005007e014c05f821108c218045e385ff180e008401a80031c6a302c0158a95178a15942b786b7162902fe0018e3512fe2e2c11484f900e6180c3658643047e312c138856f069a32a2035c047000a01dc035801d048d01f63d1897880d700fc002804712f600ac59c403d92fe00f44c240699696377c5c4403d886600f2029c005008e014c0ca85d9114e2cc2029c005008e01dc00e803f00a625fc5a38b3f1b7e2ce2029c03f00d200fc015805280d326040348b40807b15d42a6803c80d3078c010807c80a717644be4005808e281c002805313fe28046928b17141613ec21985751166161c29485330a0e22c445483e307b21cc41e988ac80a727fc5018003193e1a143578a01085239ac08589b9024632ea002c077003a011c5038005007e24dc50088d9140a13e40f180530866282c2cc87f509d22f5a029c1e91409012e3ff8bdb116100160238a01140e00fc00240478006011c01a8053009601a403580d3001a064c05f8b2b0cfa1a1c0f181db1af232841258b57077e0e8c22e838280d7011c029804b00d2000c012822919322fdc68a8c0b1c7a180c2fd85ff076e0efc1ed844f01ba036431c867f180e29dc6e381db123e362454e82df0de501a6034806a81a703b42f88d891b822a146f08b0680d702fc33e8d790496112c59581d903c6344c5b74069800600941148c9901a62fdc68a8c0b0bfe0ecc22580d5180e371c0ec8d131baa00440788abe8097011c029806900d6083c025406b804a17941148c9917ee302c71e85fb07b619fc53b8b01004a32641148bf718160f6c2fd867f14ee2e6c06a83b31c7a000c5a9803108ee2e1c1c04069808e014c012805700d203b42f88dc700d63002076c5fd0cea30ac6bc80a881a7015c2f285430452279c0768d1480d301a405f867d1af233f45ef8b6880d300940018543045232645fb8d15181638f42fd85ff0766112c06a8b9b180e371c0ec8d1316ce00c45c384771545014e023803500a601a4069812513d22fac50e41258446278436e86731af2278a069c0d3142628746bc80e38dba19ca069c02501c6349436e85ef0ce6371c6528d7906ee0de40ec80d514420ecc1f183e1089613ec06940e3800628341dd8d791b1219cc33c89bb17362f1c1f98065142e16642138e8703f501a6023805301c6088c03489e113ca15b44f140e39426289470c86870c222f7a034c053008e038c0348d7881c700940018a19141a1d8c5d1803101aa26f40348eb281a7340c45840698ce6038c5cd8bde80a7011c029806905c227a2034c053008e009402b80030a86088c4f380690896034c4f1837917e60eec3668679178e308c03289ec80d701a40698bf280a7011c09288eb11da05240c686df08f6331c297805300d604aa0a4c025006a28ac0f1805d0be219d4096cd79143904960238003024a063436f847b198e14bc2a4801300a604ac1e4807f09ca167423185091df205e4732412b998e0f0c00185490a5e11ec012851317e60eb409583bb1af2221c33e85f91b8e32940ec826704d60354689881b10ca06bc0be80b88257286404083a7137a11dc1fc812d0c1a1abc20f84e480d70f2403f806b09c9049602380030a86286c1dd8d790cf619cc33c863917362f1c6df8a231b1227041f98065145e0fcc11f86f31b9a0b7407589f7111e102a080c53108c903b6225806881a7141c66440698a5e11ec6898bb1094901962ba8c48808f011c01f806500d101ae2ce846280d3083c71e898c80cf15d4219875e80cb00fc023822900ca38f4076406584521a3c03b801d1c7a262a02ac0770039012e6e785fb0cfe38f453f4047808e00fc4a0404780ee00fc29b893f1276007425b80031272372c1d1809b151624f41f98a88807f023c0014011804a047c1488393002a0ecc06a8ce28007000c006801113b22b2c001800d002238c456f402b804211840f18bdc803b11ec02a86de8023000c03b801d139a00ac5638011005f368c048402b800600744e6820f0056257c01a80688057000c00e89cd047e01dc564801109f2129c30c83a70a5e2b1442384e30c92109a00ec0770122000c00e802b005e000c6d18e311a222b3a017cadb15ce083c64584a7096e180c2fd83a70d9618e45cd8ae11986353c575800900f100ae71880030a6e2b7200ec00313a2275c25b853713aa368c4e7803f0136274c69289db003710cc27d888c80232b243d18ac08017055438381b50e75000e03b80910016000c0068011003600740158b75156210d409286150c3e0702015c00d0006002c008801b041e00741a8802d0242))))) (q (q (q (ReplayFast.packedGroup 6 0x54209ac3ef06de3894352869d0d96312c27883011b4621ec1af406783e20622031c2a703ca0ea409a8177045a06cc047817302fe05e411f842508c2180c3658063086609242c2824709e22ca42b784010bc20ebc0d04063875206cc153808f047e11843008bc70bfe1a5430186cb02ee08b409a8173084a0f0c114817f01aa07940318d8d07d6019c1c5854b049238d42f08689048d06ce09a80d5054e07941d48305022610d40318229042636f405a824f07e6048c761838a82ef04d415381e5075210a40318177060a08a43c94177885205e41ff413587220a9c1d481b3011e08fc23085fb0cfe04d427c84f109f6081c1238249026e08b470c801d042904de09c85850b3207ec44b8177026e31943aa413588c218045e386030d9608a40f283f900ce092409a829b045904d6230840f026a093c5438ab8826b04d41c5810d0bad06ce15381e507520c140898435045231ac03982490c022f1c0d98cc5081a3b646c6822d0ade093c1c5877707220ea427c84f1040e091c44b859900fe11f42ed8555136506ce1d4830503ca0a9c1e98c6b0492044c114807303760e5c1c883b307f613e4278802d040e091c6d18215036608b466788970b3207ec03f80cd08fa109c05d89b3019e0b3439e85de87a70794182843514fa08fa031c3fb080605e408182a703760f4c1cb839103ca0ea411484f909e202440398207048e018c07080e71b462e5410a8bc303660ad403f822c8807079415383ff060a044c3ce43ff854e05cc616838b021a1e721fdc1e5111a0fe421a83ff060a05e43d043f9911a0f8439840e38422038a1f8c4fb0055000e00186fe87c7000c2bb43d98006293a1e9c00311ed0f2e001899c876b000c4aa43ad8006255a1d5c00314750ea60018a60874f000c52443a38006269a1ccc00311f90e5e00188f48723000c479438b800628da1c4c00313350e0e0018a388703000c51e4365800626821b1c00314a90d7e00189a486b3000c4a643478006299a1a1c003129d0cbe00189488653000c45f43238006292a185c003128d0c160018a428603000c4d742f3800626aa174c00312590b8600189b0858f000c46742c3800628fa15dc00314d50abe0018a70854f000c4d14281800626b213fc0031351095e0018a6e849f000c529424b80062912124c00314c9091e0018a62847f000c4a5423d80062542116c00314b908ae0018a68844f000c5394225800629d210ac00314b108360018a788413000c4a942078006297a0ffc003148d07d6001899e83d7000c52041e9800629320f2c00314b5075e00188bc83ab000c47f41cd800623e20e0c00311f506ee00188f08317000c46640ef83fe349c0774017852206ec0c58016837f0ecc2258392836b089c08a80350cce199435286c9195906ce1cf83c708520fbc2fd86010d22386c5e3810b083612cc25a8cc50856102419b83b51b4106be0a08d0882c308a40b04187830e06bc045824109a6094c2788846835f000c536808b030d06560018a6c830f24ec0c384f11319061e4c6818712ca12b46cc41898aaa12ba0c3c98d032a06bc30186cb16522eac28f86390da6190c2fd8193096223144648241043225746d2826f1c16061c0c483290ac60bbc4bd845303ca18bc31886bb0cb617b43548c7f07f616045e085af1d4906be36c897a832b000c0ca808b041e269a0cac20f1275063e26786c706ed01560a989fd086e01520a1c1431a1105f619d83490bb90586039862b1651052e3e287f102be1fb20a4c3f30a7104ae66b836514ad049676c836519ad046e2378de4823313c4138832f1925043e06d821481e337f46278d7881db0a4407140eb8cae038e12084f10d96190c31c8bab04de2edc22586c081a712c42788c1c817f00246044099877608aa007c20f00420e941f78d0b19ee003c5d2407d843a317c541407780fe16645f381fa80d7044c457406586de32da02ac50306d204bc4fe857510f9011e27c8a2e807f0da42818798806b0d442be8300802311f40eb400d92c626041b6897f03ee1152002cd371315000e0238005001a015401f8011169a260c2308601178e08a401a8b3d0ade000c6808c0b15fa03545e2803115322e1c7298e9280230034002807d0ade003400280030052179436c82290c0617fc71e8bf718c2199c603898f16120ecc2258ca51b8e00c406a83e103b22e1c0088dd5164a391c14287951119011e0068005143e282451880550ade000c0478943004a35e43398077144e36244e283f3008e36da02ac00d000a0154032806b169a1e8c599406b800a000c006802900d62d8c5ba87e91a3604345c8406b801a0014014803f0db208a42fd85ff17ee38f433f8c07131e3b345ac406580aa00140068a09142a287c01f89430ada35e40718a2680ab0014001800d011e01940358b4d1306008464c8601178e17fc60385fb173608a40068005167a00d40018c0b1b8e370406a8afd01322d0c6c48a991bbe15945a88055163102662148d0704c22232035c003011e0014006806b00fb266467a8b7480d7000c0478e2900d501e60df811880d70014006898f04522fdc6308c0b07c22244261888c80cb000c0478005001a28245188a1f0776250c01a80251af22fac33986790cfa27ac5e385f9194a035403b8a271b1227141f98065146a01ac02ac363023e0a4402a85e080ef) (ReplayFast.packedGroup 6 0x10d405a802f115213c40b6403f80ee012c0a8803f06a224d40178435021a000c6f9892f07e6102435286cb018e05b609b8942818f026c2788c4a807f012c0a8843500ee043404d816d018e00fc11a876082db012c0a8843500ee043404d80031be624bc1f984090d4a1a9c365862702da048c6258173805e01dc04d84f10b0a250a01fc02f0096054421a80770006026c0908173030613c44a1402f8096054421a8077021a026c4a2835509f615d4017803f03060482017c09b00ee25140258151021a00ba0d0c1231ab5060e03b80030136012c0a88df31db624d416d81b480ef026c10e8076819b033421140918226193a03bc04b0306003404881371b9e03dc3008bc700960544089800d01360eec21a8df1107e012c03b81508307026c0d084fb009605440c1888c8343026c00686d90bfe19dc0c58cb11321026e006804b02a22504711898c8003000404d419b88520f7a0a0c141195e1bb47194099813200320c0c08d07590436001804b021a054209ccbf70019043608181091aee24ba085cd79141503967408d78815f26e421a877880b70244025cd89011a016c161808d0716012c714800280b7012c046800300b602bc23085ff0cee35e40468062815f0234085808d0006016c114804b021a193a02dc08d0752012c001810d07760ea45fd8002809702340c08003032a08a402d81e504ae023c1a18461044634545fb868f0bf617fc0f4844b07660aec33f8c0718460d1c01d8cf31ba207641ed803116460e14237804b046a06e202dc08d0302000c0c38021096207540e0822909e211840f286030bf617fc5e586cb0cfe301c15d8d3b099a07a42258139032e0d1c5fb888d07660f841eb83f900b6222c1d880cb01ca00cc05781d30f71065e6798c97177d06060cb808d032a12dc10e81e50052060464782ba830302341578195032e079427d8029043a12dc0c084610056180c2ff83e30d96396c33b84cd03d2112c0cd8347003a095c12982410432171c420419b805233cc1bb83b303b22c8a0cbc08d0005062e014802100190606046808f068505fe5f782b482c3162423040619b5201842ff4055844a05fc02a8b5f170228a4010822508c217fc6038c8302c105fe045899680ab08940468b6d044a022c4cb8a2915ca01446c885ff0cee015436f8b7d170208940458997179a2d1202ac2250116265c5148ae51b22180c5c1817f00aa2c320bfcae51452044c6768b8280ab00c43658a29170208a466b80ed00a905e67578d7882c3023457240d38db624ba05ac3bb0019024e1ba800d847e05dc4c08937043a260449b897b096e05844be817912b2049c216815301a6260c11f8dbb0f2602d42ae85fb076603540498bad064e25e46fa800c82f308fc0bb8981126e087425b817902c225f40698983047e25ec3c98e0d076617ec70d897900a21b7c71d800c82f325ec11f808d02a225ac49b816112fa0fbc2168231130105de046815082c325ec11f8981126e02340a880d3130631ac4c28599084e08fc0698983130224dc046815118d62614098c08703f5034e49b8981030e034c0c3823f126e2604114808d02a2383430186cb175618e43698c6b130a044c0b0856f09e212c40bb896b0482080c10c8131069a1ed441485dd063a163c42d819709b905de11f808d02a210d40c34151926205444b04173828216120aec00719650546718895e82871efc4408579106504f663d8c8a826f16644914135873e2dc2085c08f047d03de0c3898e819f1ca4434815d0f9d01fe38d871709aa1c62033c65f1799010e01d8b988007000c180828109e2010a01ac025086a00d200dc4070d3e30ea001c00305c20a0400d83a2800716a4001404384a63952020c11d017100d66bc83bb01b619f434b85f9078636c4019838c800f0f1c1cf83bb08520fbc33986790cfe1a4434c8bc718da0dfc085841b07ce0fa420280070082010c19b85610a2e0b1470d83730cb2110427f400385c20e8c14080630006023c1748067199e09fc01a82f3198e01fa01ac4f903c636545dc85e7006639f41af400385c20a041d183cb000609fc2168035111901fe2b6835e806b09fc1e5806309f204d41dd811502120d941c481810069000e1e582810746062c2cc807f0e9a26cc06785550bbe0d841b281150005033e14082f309f201de21a888c80cf0a04012818b00ce09fc09b859905e61394229807680cf00941e1806706be0e7c01d83bb19b9019e0128281003a0bcc229806700ef13e40f1849c80cf0a04153861905d20e3c0198d94806b066c0fa402f8aea10dc27d88790f6a0c6c459400383160f2c163809106ca000c2be8351005e048404b8143006a392c091813d1afa0d7c03b86cb0cce335c1818301050a019c1708503086e13ec4594067805a333c0fd889707861a34237806701ce164c22580bb006613441d9839507360e1c687840a80ef1894067403585b603dc01a84270cca198c2c786c90e06335c180859905c210dc27d8352805f0f2c1b283510afa000c031803f005e1894352815105b600d433286c919ae01dc180415186ca0f2c0a88e331ac60e220a8c3cb0246033e21a8c4c805f0d942be83cb06a200fc00186cb0cce335c01a830105b6333c2cc807f005e109c06780cd0e4904d61e5842d05e602440318135111a0f2c1f784f109820c046d1835f073e)) (q (ReplayFast.packedGroup 6 0x8e047804f00c60874000818b00e20eec0078023049d01c6038811717ee093a038c0750bfe180433b8bc71af2331400740639c620ea2027ce2300c501260ec80d5089600be1d98e748017002c0aa827302c60594388402789e208a40108c990c06190c0388601186e0d4415c811118ce078412285e30252035c0b44017845e00846cc8299017e17fa008c049039e2f2400b8003011e0044125806b18ad004600b80110092073c5e48003011e009c7118e210329009e0ff8381057605ec0a440178092073c5e480730716004410382a1011e000c1828105004e005c017855f049210e42a684fd1161005e02481cf17920e2c10381cb048e13cc082802d05560acc3ba8e4f041e093c00b844b042e0ea2017c1d3090608540fd86ab0459009e082820703a60c8c01786d703be180c2fd86430d222c7c1248ced048e120c10a81fb0f7608b2008c011009e023c013800280e7072c0e78049005a028c036404f80c60044001847f009d00460e581cf03a6004402b805880cb097c3fa4059830e095a027c435039e0124697807b17920e0a007c305009608b2006cd2b1b610016002800d0962000c000802108c208a42788c1d183e180c2ff85750d96190c3168c07099a01c40078d3b04f638140ee826f048a0e5c02781990012016406d84610c06190c2788e0503ba17fc603802100b20afc114826f048a12c4316827b00e2307c2ba8c1d06ae19bc06c8652809f008415b804f00ca17a2027c2b705120d5a007c00d000a13c400182290962000423086030d96133431c800f087e2572007c00d000a13c400182290962000423086030d9613342ff86770042307c2bd800f0d36013a038c24303b609ba027c24119ce35e422f400f801e001400684b109e2000c00084610452180c36584cd0da6190c0108c1f0dfa1af4120804e80cb035c700404f89e212c408c827104de0e84751402f84420c8a007c001000a003c00140279c620c12006c003000a083c0008003004201c42ff8c070c0618e40078bb7044e002402583a71b620ea2003c0f112e90016001820d000211842ff8677048e35e412b400180020d0c002832f0006045c017823d07de0ed400384f109f20eb4104801d06b2062c1b88134800f00041a18005065e0ed40c88002800b00040038343000a0ed471d830b01920032002c02f000208f41f783b5096e000c1148b8b001a062c1b7807516e2180c1d2839f0d960eb41ac8bcf003a0822000c093000a00040468151001a0c940138005000202340a88113041e01cc006836f012601dc03286030d9600bc4b8807900f9009e0028001009e02340a88113041e001c71d811d0466009c2168760804f0014000808d02a2044c10780730c0600bc013896681270014000804f011a0544089820f000e00bc4c9842d012638ec08e8184812700140468151005e264c21680010226083c0398601186e25d41a88c4d0246024c4ba8005000200bc4c98031013225a2049c975009e02340a880050002044c10780730c0230dc0178993085a05c406a86030cce025c00380b701760a1477382fe80f300bc4fa839f1a6e25b46fa897280ef0004002820f001a062c03b8074809f0234000800517160544069800d000a05240004027805e264c00080271cb60032002c001000e00bc4c6898901ee12dc006818b00f2180c2fd86cb1cb600144b2804f1c76034c5d68df5130d013e00388cb01ee263400680790c061b2c00280010316396c4b2808d02a2013c3008c37005e262475f896f06a2024c14f828f0fee035421781708127231c46580f7131a003403c86030d960014000818b1cb6259404681510bf6184c017898912de041c4ad8351046a013c018863906de12dc107813f012609344c3839f0caa30b472586ed0672206420b87c8812704fc15a851b009a08e47348b9c80f30004645800c800324ec4a084b7005e24f445b88bb00f224e4000800c80f301e44a080510dbe024c49f4079801a250c4a0802f127a13c42148007077622a203bc36f005e180c2fd86cb1d0a335c4fa4065805e03dc4ca897712860fbc08b818b0335001e003800c807f380c07c4007800e03dc1d9802f007e26644ca894304521e4c0c08150807f001c07b803f12820ed4032802f007e264c00380f7128200a41d981c8807f01dc258802f007e24f41d2800701ee00bc49e836f0766350201fc07709e20ecc265800701ee00bc0148229007e306403a896713ea180c01880ec80ef001c07b802f00ee24f4032823c80ef0e9400380f707de13c41d984cb06de01dc19481d700060c2c01482291832044c5c58db9065e054404b844b08a6037c0998079041101de1d2800701ee0fbc25883b309960dbc046815102260454499893500620a4410880ea80cb044c0bb403f87de0e94258836f00520194742839d0c0a19cc03a84c906f5001e003820f076604e2003c00d128224ec0038375127d001e4a0802f127a22dc45d8003096e00046fa89388003001c0008cb0805f01dc49d809b00ee000c0258151086a00fc2be89351be624bc05a84070d4219dc017893f11560032017c131018e01dc001809b007e15f449a8df3125e012c0a88435016a101c3508677005e16a4086848b0f6a00340598d6510b6053c45883af03421092098c0770006026c01784f102e604c44a140c780ee000c04d804b02a2) (q (ReplayFast.packedGroup 6 0x1da03cc15300a6004406d8a03003627fc06e8733076601e203fc07f07aa3b5c69c83cf00ea054c00880db0e521cb441783bb1d86037400d407f981a144c03a8153002201ec04d80c7006a282423f801b0206045406e89ef007e0204064824119ca02640204075811a054c00880531402016c24588df11c628640128cbf141a026c50f80c5078601fc4de80db00f602c403a810302e2187c3108675180e1a5462c83ed03b2152c74b4075943e004403a8869020a2e4c04384d8816303146068a1f018e004408e803f00ea020426c8241013303ec41e408d8022014c500805b0916237c4718a19004a32fc506809b143e03141e1807f137a031c23f8c0d11c2036c1a6835113e6047401f80750192136412082d50a1d01fe06d8127083a1ab43598c070d2a189c6d88c590f2e0fb40b78431006e00e40f083bf069e14ea02dc01101b6016c50d806d80ce287202dc1530022036c1dd8d790cfa17e463e80350119006e029801101b62804501801b0766016c50281e318fa188c2fa8127186e26e46fe89ef023a38ec016874e80b7054c5018a01002201b44dc805b00fe026c1d28a0880db006c1d98a031402004406d80790136282403683a5013101e65018a0113fe38646b7868513be30dc71d8dfd00f1026605980c502460f0c3d8407f81b6054c02d81270f620f0c062406d8472280c504801b07662804008807b00da189430e86d30cfe38644ff80c70236281a036c097010e054c504801101b637f44f7811d1c76383c01f89df05ca0d140ee8c51010203cc5d9807e8037280c50080530022036c39989ff00a2331400d86a10d4e26e46038627012e31f46fe816b140a27bc091809b023a022401f80c680a710d42178a18800f0364008804b14f601b40298099000e03c41738a088133036c0908a7b13e60d4438681050f21014e02589d1139616444e680530f86275a036c04b024229ec07b806d0e12036c4e88591139a1c3c1f983bb1b6a1e141ee83e50f0e0ebc3c6406d8096048453d80f7020a1e0407f8bb301321ce4036815f0f1101b60908a7b13a2272c2c889cd0776014c3c280b100d903fe025812114f60b6416a82cb0f1a1d1c3bd81e301fe27444e58591139a0be402940ff809603fc2d4835102e9041641780fa81ff0da4097878081ef004407f804b14f60ac407880f681ff26f416e89f281f70b445d940f79132272a003c0f7000e0042078c0f11ad60fcc4db4007800e281a07bc04b14f6012c07b89cb0b2227341f983bb037903de07b89ef136e0fcc07ccd6b002103de21a812b024a0fcc1dd89b881e70a8414f825081df13c4120821104e1015e02b81f881db015c0f9402d80ae07da000c02d000101160228000803710a400d40eb9c561eba06cc04b01b10206154808080db15bc0364073855201ca073c5d30f55038617782e281bf275c26589c881bb26e44e68109033d02966fc8460809f00946158bf70bf617fc33f8c071635011e02780471465020e0418b94803f029400f400382fe000a06cc1410005034e5f8800281931d4400140c79df6000a062cdd7000502fe6968002816b248400140b3971e000a051c1470005026e6fa8002811302240014085810a000a026c04d0005011602280028133051400140838106000a043c0870005014602880028127320c580408f95d213c4573408d943627545118a11086a036c399408b826e000a040cd4500e500fe001808703a600fa03ec9d10ada273203bca0f1376273c093807680f7000c12c88e911b615b4472407993de27d44f9856d13e101de03b89ba80b7103c4e68127085a016a03bc9cf141a356c4ff4075868a03fa039c00305460ab409d851a80e32c8456d811114350106146804080db0bc417d82fd05ea2152035c0db15a5018e5178aeb16e637c45a5405b9406379c4ff405984661bc43a1404f84d209ac52888b480671f2c408815b0e3d00ae0d7800280533b7400140279be6000a011c04b004201ac769401d86b63052008c0110005003e0078ad9002f0234001400f80962744001804b001e00460458000801f000c56e8223191608a47108ab50bfe31845fb8adb180e112c1d9800f02420a440088df5159d00466798e411ba1003e001805715ba388456d822918c2112c64585ff0cee301c2fd86130c0618e41118ab50052164400784e101e603bc55d400f806208d41c9829103da067406280b8800b08a40e84003801e00140f282bb0022000400b822b000600140ca836f038207540e683990452118468a8bf70bf61794227845907660edc33f81e91c3200c41a3801d04ae12c42488d350d620eac04b8e3b1a1a0d8c04080270495005e02d8011801e001415d8195038207940ea805700b2368c001834704521b645fb85e518c217ec0f4844b0cfe07bc254846f00220814115801707b60f5c397805700b207040ea80e101ce03ea00bc1ef005a0e14019859300da038407d400f800a003c0018e2103c9003e0ca80058006013c0318023005600140008e31001e0c8c23081dd0bf619fc70c8215003a0f6400b402b811e0c1406481ea8047013c031821d004638f41824023809600c40278063043a008c08f82910f9a023c000800503162f4c0078397037610a423084b70c0617fc34586cb180e085400e820709f238bc63e88ad17aa00ac228844d01b203741e285711cfd) (ReplayFast.packedGroup 6 0x1292001c05b0016177c758808703b2004400b803300be17c42fe867500c6019423081c7104e0b541a48085010e00c460d8003003616646a240658066033c389815f0e5d018e031812d140d018e010881300dd00ce06a80cf02ce056c3e9400b8086005c008805b010e01cc0ec85030066018c035800b01aa017c2f885fd00ca2d3c5bb8a33004a363a032c0650e9221a2035c033002e16ac56e89d71c7a2b22031c7a50085011e1aa85b90b6e21d2019c1d9002e004402d808700e600cc02185030016004406a805f0be219d42fe84fb08c2042c51040338022005c27d84f909e2276c57580b1045233ca005c00b019e0c8413480328087005c008805b010e01cc03b804100860b5c16a85e10016033c0818269006601ac27c823303da018c02384c3198101ae5a78b77012228ca021c07703b2004400b80430bc2023401f80c700d2281c0728a1c80d30084056805f190e01aa021c01100b6071c02b848b01da064c0208077002e021c039823903b2010c5a7892916ee28cc49580251b1e044c30185ff17422fec31c8c070a4a0ee402e8009041e02841004041808227e2021c011038e015c0768085047207640348dc90136025c50588ef142e02fc0218211098602545c28820812f08a46158021019101a62788f0100d2388c5a8408d80b601dc0ec817d18a2004404580a5003501de00b801100b6021c0428073038e08e40ec807500ee025c44888210b9e023427c84f1046606a45c28c1b0132015c06888d713b627642f085dd0b2e02fc0c68551013a1452068c01100b6005c043807303b208e403b80971122173c03a808d0e1e30ac064c6030bfe18e46038d7f00b902c6578809b15ad026616b81ed0bc22baa046c1d90119025e00b801103b2016c11c808700e601dc03a85c50106023657789d70bc233cc01f80c715a5020e0088017098613e42788079185631842ff8ac701032b2c603809b190e2b0203cc011002e27344ea89d90086026c4e7407780ea1c3c13688730c7e17f433a8c2b13ae2734261837880eb09a42d584c710e501ce11c81d9111a21bc3ea832d02be01cc450889d0e1e09bc31f85fd0cea30ac4e68e8d13a101ce387823903b201dc44e881f04de19c418f863f0c82217c42c85fd180e09e417682b7185601741ab88d50cd5016e008801700e62234437884700b6096c40f807902ca01d43d0407980ee15bc0ec8079113e02040418c2b0bfe301c1f2805e8107276c4e889d903f610a44e940818e1e02044eb89cd13a20eec0c740819856180c2ff86cb180e2ca402f878f159101e642381d9007e039c27380c71136228c26d8ad519e6276203bc5cd0b76227c07388a280b721bc423832b111a016c44f803f113614fc0e1825b103e08cc450804110de064c0d3819d10b20ef413b82b706ce191c39086510cda0a5406b882302ca1cc43ea80830f41016e450888d108e21bc2a5825b103e016c0e58077005a06ac20c807880ef211c12d881f03ce08ca02dc54b114221bc03b848b00f2209c02d40798326069c2e0885880ef015c16a805a80e700440398869107a01dc43885c900f21784439825d102201fc261886b035608ca03fcb4f16ee28cc03dc3fd17ed01e6039883d00f20974408407980e60044434807710e220f42e4807910da01ec4358495063e215c11a82eb02e901ee24f810080f3135c0e1849304ba204418f88571a8e1b9435d8def08e621ac21d81ab0df101de41e803f10da135c12e881100ee21cc07388750b6e01e46f7886b0356128c1b640798d7e1c0419a8567046a0c3c42e4077807e0974408886d0466064c0d381ab10ae21ac29384c30dd501ce008801704c6210403984e7108a09a44038077046609a440385cf03b2064c0d381ab1072210c15b8527091a10f403c835d050e130c27886470e42212c35d86fb0cda039c2a78471109a0a5c6798d9d0b2a10b450f407985d60bb417c883b109614a42b5407784d2201c42284e71082173c424849300ee064c0d381ab107212940a78351011d01de119880680e7098c42085cf0022072c01f884900e609a44038077005a03b411b848b05920bac0ba883880ef09a44038193034e06ac41c8843092a17040a7884b05d6140a039c263002200fc42482c1039621042e785e10bbe09a4403831f1072147403981571086125428c86e70e4201dc3b88321046e064c145407785ee053c1f28193104e1c9a03ac321046901ce2b48011018a02cc21085a7013600b40d4819d01a101962e785ca807f128401f405b8e620f9444f40538a1e014c032886e80a7098413187ec80831dbc2e785c310e500fe0e582d700ad006e00880db00ea016c00d80791af219ec33e86390bf236c46e88c59001211d4509401b82a601dc00d80dd02a6014c008807b01b6016c03b835113de0d3400d8103007e0104043807280ef01d401a801080e7006c0818b93018901060088a0518fa17d434c8073140a03141e18ce507a20fb471d85070a22152c0168469092d00fe04b88d9013603140638a09007e11fc03980c919ca01042c582410a1d016e03a815300a6004406d8077018a0f0c03f805b1406006c502811501ba078c63e89ef0bee17d43218c370d3205bc3cb8123076602cc71d823913be082c136407780ea054c029801101b601e46bc86790cfa30dc2fc816f02e237440918103185a)))) (q (q (ReplayFast.packedGroup 6 0x40c0228019062a011c29980b905a2004c03740478b52005c00c85870ad201ac2d94045802216a40248069003200f4022804700a2031407483d0809301a42d48019008a005c2218003043e01cc0328049067602ca037c01700dd011e00c8075008a011c22182d3000501d60348045008e0a8424280c700a101be2d4806e80d300642d4850c80a301a441b4047809600642d4803d00a20c6c5f481ad01120f040234051803216a45da80510b6901be5f481ad0111014600c85a90ad20144282858680a308cc2d4801904aa0aac2d080a300a212242ea8045008300642d48e5701ce010400583550fba12ac6004045803216a403785a104aa028c155829f01da0112037c0750466002c0378829102a16ec41a40758b520b3c00b821f01da004200cc0190a7a00643a285c30b7e227a039c2d317d1006600c80170b52000c035c7a900c90066005807300ea000c005806b002e16a439182d317d215e474e80890027006400980bc80eb2234005807300ea01de1a6800280eb08d400580170b5201d40a1888102060b4c5f4830701fa1f5c285886080eb08d400580170b5216b400182d3034a2fa42bc83070fb203f43e0850b10c501ce00b806f106620a42e385ad102a069441a406f802e13ec27a8aed16ea10dc40e406b876613ec27a8b4d17ee28c2034c01109fa13d44f38b49145a2eec5b04041802e00442d4802b0e1e003c6cf804080cb0b4c1b5405d9d6e06da02dc00f1595015e18d836880a708a443f404d88f2031a024c48901d611ac25440478032004c0268ef3176602da020cac907e22b3201fc78b0e460534044402b80562732017c0170057003c4e9801500fa273a00ac02b11a2003c4e988d506de026c4ec80c7074a12ec120846f13ae002c2788de5194e2c9c36786d507ee0fd436286370c8a312c5d58da501de1164227866101c1003e00a804b001e00ae4ea8d7113ad0056007804b002a273c04d89d913ae010400383bb1af2037c01f867a802b012c0158591001e00944eb8041008e276400584b7005e001c0258223139200ec0128e830be201746e881d9002900be025844b191a13ec04589da802b03540258025005e19ec3658cc313b616641488015036e0c5c19085dc805f00bc1bb404787e6088c4e4803b004a0dbc1d08bc11b2617bc33989cb00ba37441bb804906f1010e0ec80d51cf1010602589d08057003c011c027000d003e015820f0082008c025820f191617ec33f840f001e2b7c56e84f1000a112c0cb8acf018a0f345fb800301f60fe2020c04b00822b6c7108adc8083083c01140018082004400b8001020614240218bfb053a0aa45d98509122e241c06d831080870a741548bb3008e234c06d87348083005c0088043053a0aa45d982830a1209f405d8031018a144c029808b0082246c48c84f107f1014e00b82a5053a0dac0014043853a0aa45d982830a1209f405d803100860eec46c890719462452023c8e111ce10d402588d280872384489810f1211000600b800080830eec49288e10bca244a000c509053a0aa413e8283017202f45d98000807f00c414880e28017083c00580f5042228743cf80331386009c00d403387e6042407c401f8fe221a416780568017005c44e4003802e000c0298087008600cc00f803f0fda1f3c1338811001619c43c8885d01fa142a01fc26b04d21f7c3e2800b0ce21d2c07e850b0fd500ce3f8826b10d1007e00b8043002200cc03a80410006014c0428087008e078413581dd102221cc01f801f0f2210045618add13a2130c68a401f861a2174725856305d60c7442b8523050e17ac37b857f172e21ac4328233034606c400f4047802e1fe40418add13ae01ec5644043800600440198053010e005c446886f0fea1f5415e826503ba207c02188a10082011c3d0806500b6208a032c2eb0469016e337864b06ce200442c40478206100417d8ac313a22ad455d8d15037e2fda021c81f0faa002c33887a101fa142c42f4033800600cc446886f02be1f5404380528067000c0088017008600cc0298047010e01040a5806503c209ac0ed81dd04ce21a43e7881110e6056403f87910bc20c34725831d00aa2174175885710ce09e41998523050e15040618ba68067000c00b80330bba011e0298087029609ac13388690f9e20440ac800b0f2100ce0218047000600445a78b771466016c02980251b222d9404385ff007600cc678405b808600445a7803516ed010e0018011002e010a02ac0cb05b22eca021c4fb00a6021c0a5806503c209ac0ee826710d21f3c40881590f22002c439803f061a392c42e82eb063a158c42b8523050e17ac37b8b970156219201fc7cf10d2109c43a85dd082a0152005c6710642392a001c011002e076402d808700e6010c001803f01ce031c21384e50016006c05280688017002c03584f10b56275c6798ad280d72b8c56a89d915be242c486815c80172b242788aca8007002c00b801100b6021c03981d90bbe000c035806f139a2b2423084f1010217fa037c0170022076402d808700e6002c2ef800300d6122c03b84f100de1d9403c40778b562b7471e89d680df13c42ef844b098a129427189d9159638f456f406b80d601bc57389d5011e13142718cf3018e2b42037c4f9091e13cc2718aec80d701ac27c85ab13ae3454564406b93aa38e4563406389c6) (ReplayFast.packedGroup 5 0x4a000c00d096213c4063847f018a118400282930c06112c2b78643009a01440ec8239031202cc000834b067a1772001c007001a0114001809b00ba00ee27880648063001c596800d1402014c2308b390c06026c321806d1679001e006804f000e2cdc0258ac31a462802003c00d00e600ec00380770005001e006804f00e600ec00380771431001e1be8073001a01d40128079000e036c64182910be217dc2fa80310cea30dc1bb83b301c6287c2cc80cd017a040c02a8123084d01e6039800d007601de770846080eb003411180250152278c6e785ff180e024a039c017009e003c56c404f80e60e7c03a802f041e013a03acdd900e700343bf8a0080df005c015405380ee014a036c07701dd01ae03b821a80d301dc069406580ee0862000c0011c6d018e03b8c8480c301dc40b40038006288202ec00316f101660018acc80af000c59a405580ee05a2028c07704e1013603b82748093000c56b404580062d6a010c00315fd007e0018a0a803b00bc500400d808a00840248017001a007456e813d190500760228cf50091003603b8017008a0034569821b16ad003603b8017008a007c006809b16de086c573401980020f3400e8018801b002c022804917ee0eec0228049001630ac2ff8c070c0618e400b8b75001a2b7200fc077008a007c02684f3001631d200fc077008a012468b8017003e2af40fe805100163bb45fb4051956e086c583401f80ee01140f1804917f60184245852f07c2007a026c077008a005c576821b16e9012602480171591012603b804504362cea022c045140e011e00d802e808b281c0178a1d004600cc4e140439b9e17fc33b8c0700423744679837700863452020c00b1a9a2dba01fc0550e610066063847f018a013400083c90b06006201ec0031416288401989c6805b01b4500401980020f343d94003803216a400185028027001c00d4003800616a400c801306360c5418c8309002e00b401e80410a62002c07e84270b66011c2ac86b5007d01066d381b70f36022201ec01700320c6418a80130b5215a43fe805c805b005c00c8319062a16a40098be900e60b3c00581b70a62161c2b485b2802700b40228013003208cc00580030636011c3b3876d0a5216c43b4402d808a004c00b8011003216a401e85a509c6395c073823300c600b4600805900ae010201ec0190b5200f400080690b4615a42c3853500a2039c00980490c360c84032800b003216a401e800100d2168c073858c80cb029c413809f0389014600c85a906360cfc3ac80b880930d04190800b009201443de40138466002c009800280a309ac06040498fca1f6c13187dc8027)) (q (ReplayFast.packedGroup 4 0x18c25886928017000400180251af200cc33e8e1f137500161e1800500160f0c0128003086a39b2005c005000200340018009004627fc50480af06e236ac1d084b10d0100160258001001a003c02d802b02c22b02000c003001a0014005809b002e00ac23082290bfe19dc00a800102f2016200ac0031af22b2a005c00b000a005c001800d005638a4563400b800a0034029806e800f00bc00f4005801a001c30f85fd08c218846038675000a000c6bc8c5b1409001e0038005800601ac2a48003000a00d400f40078012000c0318109000d00260358002800f003400d80db0046270403389b88007000c0038a1b003a036c01640078006001c006805316aa00c4001800d0bca002c012801700a611841148adb0c0617fc3008bf718c2036c3218639180e30dc1d9844b00be31bc0ec8009002a01a41308040802b040c1c980708017000c006805313cd000e0068031002e001c0018acf002a026c01d8ade8007000c0068007141a11842ff8c070c0618e4114891f123a00c425b8bf71b62316468a8525076e002401b803903c2113c6a68dad0476098419882df0cba1ac4149857318fd000e006800b018a000c0188017000e02d400284610c0617fc31c8c0701b636c462c8d15001207642258d4d095e098401f4005818e11fc062801b0032) (q (ReplayFast.packedGroup 3 0x340038229000a000c2438503046a0182007c005001e005c1b4400f800a00261488009001e005c02c400f800200340038229000a005c021804880130024003c005000e006c00980270079002e67a8002800b002c00680050002000c00b802b08c208a42fd8e3d0cfe2b0470c808b1589002e002800300d6022c00d4005800a002c0238001001a000c50189ff06262822005c00100060034114806b1c7a002c00b8ac08017000c035800d08c217ec33f8e19002e2b12002c04b000a00a40058001001a11842fd82290096000c0358e3d00b616442768ac08017000400680030056002c4dc89ff01ba28241f983710742) (ReplayFast.packedGroup 1 0x440068001000a000c00384610bfe301c00480570cd20082004c00b000d000e0028009001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18628 : (runProg 6 (evenMask 217) (s18628,get4 s18628 0) p18628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h72 h74 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u100 := (R u104 (R u102 (R u72 Z2050 72) 102) 104)
  have u112 := (R u104 (R u102 (R u72 Z2052 72) 102) 104)
  have u120 := (R u104 (R u102 (R u72 Z2053 72) 102) 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s18628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5401 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R Z6995 u70 70) u98 98) u110 110),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2345,Z3376⟩,⟨⟨(R Z326 u5 5),(R Z5748 u120 120),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7303,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2632,Z3644⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z6254 u98 98),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1524,(R Z7533 u110 110),Z1524,Z1524⟩,(R u121 Z2930 121),Z3884⟩,⟨⟨(R Z826 u112 112),(R (R Z6845 u98 98) u118 118),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R Z1787 u36 36),(R Z7847 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3181,Z5127⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5471 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1107 24),(R (R Z7026 u70 70) u110 110),(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2427,Z3471⟩,⟨⟨(R u74 Z488 74),(R (R (R Z5784 u36 36) u100 100) u120 120),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1380 91),(R Z7383 u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2682,Z3745⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z6580 u110 110),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1546,(R Z7719 u110 110),Z1546,Z1546⟩,(R u57 Z2952 57),Z4957⟩,⟨⟨Z914,(R Z6890 u70 70),Z914,Z914⟩,(R u37 Z1970 37),Z3258,(R (R (R Z5153 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5544 u36 36) u100 100) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z7068,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,(R u57 Z2499 57),Z3547⟩,⟨⟨(R u27 Z524 27),(R Z5989 u98 98),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1401 27),(R Z7444 u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2755,Z3799⟩,⟨⟨Z765,(R (R Z6728 u70 70) u118 118),Z765,Z765⟩,⟨(R u91 Z1590 91),(R (R Z7760 u98 98) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 (R u27 Z3015 27) 57),Z5072⟩,⟨⟨(R u27 Z945 27),(R Z6928 u70 70),(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R (R Z2164 u98 98) u108 108) u110 110),Z3277,(R Z5189 u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5703 u120 120),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 Z1208 24),(R (R Z7134 u98 98) u118 118),(R u24 Z1208 24),(R u24 Z1208 24)⟩,Z2571,Z3596⟩,⟨⟨(R u74 Z593 74),(R (R Z6078 u70 70) u110 110),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u21 Z1467 21),Z7479,(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2830,Z3841⟩,⟨⟨Z789,(R Z6787 u110 110),Z789,Z789⟩,⟨Z1645,Z7792,Z1645,Z1645⟩,(R u57 Z3106 57),(R Z5095 u112 112)⟩,⟨⟨(R u24 Z1006 24),(R Z6950 u70 70),(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u44 Z2236 44),(R (R Z3316 u112 112) u120 120),(R Z5320 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5422,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1095,(R (R Z6999 u70 70) u98 98),Z1095,Z1095⟩,(R Z2353 u38 38),Z3384⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z5759 u36 36) u100 100),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R Z1330 u10 10),(R Z7347 u110 110),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2646,Z3661⟩,⟨⟨Z675,(R Z6326 u110 110),Z675,Z675⟩,⟨Z1530,(R Z7555 u110 110),Z1530,Z1530⟩,(R u121 Z2934 121),Z4909⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z6869 u110 110),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1811,(R (R Z3208 u110 110) u118 118),(R Z5131 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5490 u112 112) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1111 24),(R Z7030 u70 70),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u44 Z2436 44),Z3488⟩,⟨⟨(R u74 Z497 74),(R (R Z5798 u112 112) u120 120),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1385 91),Z7388,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R Z2696 u100 100) u120 120),Z3750⟩,⟨⟨Z731,(R Z6705 u118 118),Z731,Z731⟩,⟨(R u27 Z1554 27),(R Z7724 u118 118),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2973 121),(R (R Z5002 u36 36) u100 100)⟩,⟨⟨Z921,(R Z6896 u70 70),Z921,Z921⟩,(R u37 Z1974 37),Z3264,Z5159⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5548 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1164 21),(R Z7079 u118 118),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R (R Z2537 u97 97) u117 117),Z3564⟩,⟨⟨(R u91 Z546 91),(R Z6007 u110 110),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),(R (R Z7450 u98 98) u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2771,Z3814⟩,⟨⟨Z771,Z6737,Z771,Z771⟩,⟨(R u91 Z1597 91),(R Z7764 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 (R u91 Z3041 91) 121),Z5077⟩,⟨⟨(R u91 Z970 91),(R Z6932 u70 70),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2207,Z3281,Z5211⟩⟩,⟨⟨⟨Z181,(R (R (R Z5710 u36 36) u100 100) u112 112),Z181,Z181⟩,⟨(R u24 Z1216 24),(R Z7158 u110 110),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R Z2591 u98 98),Z3613⟩,⟨⟨(R Z616 u108 108),(R Z6084 u70 70),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1495 u85 85),Z7484,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3861⟩,⟨⟨(R Z798 u8 8),(R Z6803 u118 118),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1656 u88 88),(R (R Z7834 u110 110) u118 118),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u121 Z3132 121),Z5099⟩,⟨⟨Z1025,(R (R Z6956 u70 70) u118 118),Z1025,Z1025⟩,(R u44 (R Z2245 u36 36) 44),Z3331,(R Z5333 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z5454 u36 36) u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u24 (R u21 Z1099 21) 24),(R Z7005 u70 70),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,Z2388,Z3390⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R (R Z5772 u36 36) u100 100) u112 112),(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R u74 Z1350 74),(R (R Z7356 u98 98) u110 110),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2651,Z3668⟩,⟨⟨Z685,(R Z6363 u98 98),Z685,Z685⟩,⟨Z1537,(R (R Z7691 u98 98) u110 110),Z1537,Z1537⟩,(R u121 Z2942 121),Z4926⟩,⟨⟨(R Z878 u85 85),(R Z6873 u110 110),(R Z878 u85 85),(R Z878 u85 85)⟩,(R (R Z1817 u97 97) u103 103),Z3233,(R (R Z5138 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5503 u120 120),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1115,(R (R Z7034 u70 70) u118 118),Z1115,Z1115⟩,Z2445,Z3509⟩,⟨⟨(R u74 Z501 74),(R (R Z5847 u112 112) u120 120),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1390 91),(R Z7395 u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u37 Z2703 37),Z3756⟩,⟨⟨Z751,(R Z6716 u70 70),Z751,Z751⟩,⟨(R u27 Z1564 27),(R (R Z7738 u98 98) u118 118),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u121 Z2977 121),(R (R (R Z5017 u36 36) u100 100) u120 120)⟩,⟨⟨Z928,(R Z6900 u70 70),Z928,Z928⟩,(R (R Z2112 u97 97) u109 109),Z3269,Z5171⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5555 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z7092 u118 118),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2552,Z3572⟩,⟨⟨(R u91 Z558 91),(R Z6041 u70 70),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),Z7457,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2778 u38 38),Z3823⟩,⟨⟨Z775,Z6743,Z775,Z775⟩,⟨(R u24 Z1620 24),(R Z7768 u98 98),(R u24 Z1620 24),(R u24 Z1620 24)⟩,Z3089,(R Z5084 u120 120)⟩,⟨⟨(R u91 Z979 91),(R (R Z6940 u70 70) u110 110),(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z2219 u108 108),Z3288,(R Z5261 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z5714 u36 36) u100 100),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R Z7162 u110 110),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,Z2615,Z3620⟩,⟨⟨(R Z640 u5 5),(R Z6129 u98 98),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1507,Z7488,Z1507,Z1507⟩,(R u24 Z2863 24),Z3873⟩,⟨⟨(R Z803 u8 8),Z6834,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7838 u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z3166,(R (R Z5105 u36 36) u100 100)⟩,⟨⟨Z1035,(R Z6983 u70 70),Z1035,Z1035⟩,(R u37 Z2284 37),Z3352,(R (R (R Z5375 u36 36) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5463,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1103 21),(R (R Z7022 u70 70) u110 110),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2401,Z3447⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z5776 u36 36) u100 100),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1372 27),(R Z7360 u98 98),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2662,Z3727⟩,⟨⟨(R u74 Z698 74),(R (R Z6558 u98 98) u118 118),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1541,(R Z7695 u98 98),Z1541,Z1541⟩,(R u57 Z2948 57),(R Z4948 u120 120)⟩,⟨⟨Z904,(R Z6881 u118 118),Z904,Z904⟩,(R u37 Z1883 37),Z3245,Z5146⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5511 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z7059,Z1148,Z1148⟩,(R u44 Z2454 44),Z3524⟩,⟨⟨(R u74 Z508 74),(R Z5954 u70 70),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1396 27),Z7409,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u37 Z2714 37),Z3780⟩,⟨⟨Z760,(R Z6722 u70 70),Z760,Z760⟩,⟨(R u91 Z1580 91),(R (R Z7755 u98 98) u110 110),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2982 121),Z5061⟩,⟨⟨Z932,(R (R Z6922 u70 70) u98 98),Z932,Z932⟩,Z2122,Z3273,(R Z5177 u112 112)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z5613 u36 36) u100 100) u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 Z1202 24),(R Z7128 u98 98),(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2558,Z3579⟩,⟨⟨(R u44 Z574 44),(R (R Z6062 u70 70) u98 98),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1430 91),(R Z7474 u110 110),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2815,Z3833⟩,⟨⟨Z781,(R Z6769 u98 98),Z781,Z781⟩,⟨Z1635,(R Z7785 u110 110),Z1635,Z1635⟩,Z3100,Z5090⟩,⟨⟨Z989,(R Z6944 u70 70),Z989,Z989⟩,(R u44 Z2226 44),Z3303,(R Z5309 u120 120)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z5734 u112 112) u120 120),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7170 u118 118),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2623,Z3637⟩,⟨⟨(R Z665 u69 69),(R Z6145 u110 110),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1513,(R Z7527 u98 98),Z1513,Z1513⟩,(R u24 Z2872 24),Z3880⟩,⟨⟨(R u72 Z814 72),(R Z6839 u98 98),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7842 u110 110),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z3174,Z5112⟩,⟨⟨(R Z1040 u88 88),(R (R Z6989 u70 70) u118 118),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u37 Z2291 37),Z3359,(R (R Z5380 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5404 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6996 u70 70) u98 98),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2348,Z3378⟩,⟨⟨(R u72 Z331 72),Z5751,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7304 u118 118),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2639,Z3645⟩,⟨⟨Z671,Z6286,Z671,Z671⟩,⟨Z1526,(R Z7552 u110 110),Z1526,Z1526⟩,(R u121 Z2931 121),Z3888⟩,⟨⟨Z830,(R Z6846 u98 98),Z830,Z830⟩,⟨(R Z1788 u36 36),Z7848,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3188,(R (R Z5128 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5474 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1108 24),(R Z7027 u70 70),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R (R (R Z2429 u103 103) u109 109) u112 112),Z3472⟩,⟨⟨(R u74 Z489 74),(R (R (R Z5785 u36 36) u100 100) u120 120),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1381 91),(R Z7384 u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2688,Z3746⟩,⟨⟨Z724,(R Z6654 u110 110),Z724,Z724⟩,⟨Z1547,(R (R Z7720 u110 110) u118 118),Z1547,Z1547⟩,(R u57 Z2953 57),(R Z4959 u112 112)⟩,⟨⟨Z916,(R (R Z6891 u70 70) u98 98),Z916,Z916⟩,(R u37 Z1971 37),Z3259,(R (R Z5154 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5545 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1155 24),(R Z7072 u98 98),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u121 Z2516 121),Z3550⟩,⟨⟨(R u27 Z531 27),(R Z5991 u98 98),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),(R (R Z7447 u98 98) u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2764,Z3810⟩,⟨⟨Z766,(R Z6729 u70 70),Z766,Z766⟩,⟨(R u91 Z1591 91),(R Z7761 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 (R u91 Z3029 91) 121),Z5073⟩,⟨⟨(R u27 Z954 27),(R (R Z6929 u70 70) u118 118),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2170,Z3278,Z5190⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5704 u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1210 24),(R Z7135 u98 98),(R u24 Z1210 24),(R u24 Z1210 24)⟩,Z2582,Z3599⟩,⟨⟨(R u74 Z602 74),(R (R Z6079 u70 70) u110 110),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1470,Z7481,Z1470,Z1470⟩,Z2850,Z3854⟩,⟨⟨Z790,(R Z6796 u98 98),Z790,Z790⟩,⟨Z1648,(R Z7794 u118 118),Z1648,Z1648⟩,(R u57 Z3112 57),Z5096⟩,⟨⟨(R u24 Z1008 24),(R (R Z6953 u70 70) u110 110),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u44 Z2239 44),Z3317,Z5321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5424 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R u21 Z1096 21) 24),(R (R Z7000 u70 70) u98 98),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,(R Z2354 u38 38),Z3385⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R (R Z5764 u36 36) u100 100) u120 120),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R Z1331 u10 10),(R Z7350 u118 118),(R Z1331 u10 10),(R Z1331 u10 10)⟩,Z2647,Z3663⟩,⟨⟨Z679,Z6341,Z679,Z679⟩,⟨Z1531,(R Z7558 u118 118),Z1531,Z1531⟩,(R u121 Z2937 121),Z4910⟩,⟨⟨(R u65 Z859 65),(R Z6870 u110 110),(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R Z3209 u110 110) u118 118),Z5132⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5491 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R (R Z7031 u70 70) u118 118),Z1112,Z1112⟩,Z2438,Z3491⟩,⟨⟨(R u74 Z498 74),Z5805,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1387 91),(R Z7389 u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2697 u100 100),Z3752⟩,⟨⟨Z733,(R Z6707 u118 118),Z733,Z733⟩,⟨(R u27 Z1558 27),(R Z7731 u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2974 121),(R Z5005 u112 112)⟩,⟨⟨Z922,(R Z6897 u70 70),Z922,Z922⟩,Z2086,Z3265,(R Z5161 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5549 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R Z7085 u98 98),Z1193,Z1193⟩,Z2541,Z3566⟩,⟨⟨(R u91 Z548 91),(R Z6008 u110 110),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),(R Z7451 u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2774 u38 38),Z3816⟩,⟨⟨Z772,(R Z6738 u98 98),Z772,Z772⟩,⟨(R u91 Z1598 91),(R Z7765 u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3052,(R (R Z5078 u36 36) u100 100)⟩,⟨⟨(R u91 Z971 91),(R Z6935 u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2211,Z3282,(R (R Z5212 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z5711 u36 36) u100 100),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 Z1219 24),(R Z7159 u110 110),(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R (R Z2592 u98 98) u118 118),Z3614⟩,⟨⟨Z621,(R (R Z6090 u70 70) u118 118),Z621,Z621⟩,⟨Z1500,Z7485,Z1500,Z1500⟩,(R (R Z2857 u103 103) u120 120),Z3864⟩,⟨⟨(R Z799 u8 8),(R Z6829 u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1657 u88 88),(R Z7835 u110 110),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u121 Z3138 121),Z5100⟩,⟨⟨Z1029,(R Z6957 u70 70),Z1029,Z1029⟩,(R u44 Z2246 44),Z3339,(R (R Z5353 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5457 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1100 21),(R (R Z7006 u70 70) u118 118),(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2389,Z3441⟩,⟨⟨Z406,(R (R (R Z5773 u36 36) u100 100) u112 112),Z406,Z406⟩,⟨Z1355,(R Z7357 u98 98),Z1355,Z1355⟩,Z2652,Z3670⟩,⟨⟨Z686,(R Z6378 u110 110),Z686,Z686⟩,⟨Z1538,(R Z7692 u98 98),Z1538,Z1538⟩,(R u121 Z2944 121),(R (R Z4927 u36 36) u100 100)⟩,⟨⟨Z883,(R Z6875 u118 118),Z883,Z883⟩,(R u37 Z1879 37),Z3234,(R Z5141 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5504 u120 120),Z88,Z88⟩,⟨(R (R (R (R Z1144 u70 70) u85 85) u88 88) u118 118),(R (R Z7035 u70 70) u118 118),(R (R (R (R Z1144 u70 70) u85 85) u88 88) u118 118),(R (R (R (R Z1144 u70 70) u85 85) u88 88) u118 118)⟩,(R u44 Z2447 44),Z3512⟩,⟨⟨(R u74 Z504 74),(R (R Z5848 u112 112) u120 120),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1391 91),Z7397,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u37 Z2706 37),Z3757⟩,⟨⟨Z753,(R Z6717 u70 70),Z753,Z753⟩,⟨(R u27 Z1565 27),(R Z7739 u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2978 121),(R (R Z5020 u36 36) u100 100)⟩,⟨⟨Z929,(R Z6917 u70 70),Z929,Z929⟩,Z2117,Z3270,(R Z5172 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5568 u112 112) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z7118 u98 98),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2553,Z3574⟩,⟨⟨Z560,(R Z6042 u70 70),Z560,Z560⟩,⟨(R u91 Z1427 91),(R Z7458 u118 118),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2806,Z3824⟩,⟨⟨Z777,Z6744,Z777,Z777⟩,⟨(R u24 Z1621 24),(R Z7782 u110 110),(R u24 Z1621 24),(R u24 Z1621 24)⟩,Z3093,Z5085⟩,⟨⟨(R u91 Z980 91),(R Z6941 u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2220 u108 108),Z3291,(R (R (R Z5270 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z5715 u36 36) u100 100),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z7164 u118 118),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,Z2616,Z3632⟩,⟨⟨(R Z642 u5 5),(R Z6130 u98 98),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1509,(R Z7516 u110 110),Z1509,Z1509⟩,(R u24 Z2866 24),Z3874⟩,⟨⟨(R u72 Z808 72),Z6835,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7839 u110 110),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z3167,(R Z5108 u112 112)⟩,⟨⟨(R Z1036 u88 88),(R (R Z6986 u70 70) u110 110),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u37 Z2285 37),Z3353,(R (R Z5376 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5464 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1104 21),(R (R Z7023 u70 70) u110 110),(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2403,Z3465⟩,⟨⟨(R u65 Z443 65),(R (R (R Z5779 u36 36) u100 100) u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1377 27),(R Z7361 u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2665,Z3729⟩,⟨⟨Z700,(R Z6562 u98 98),Z700,Z700⟩,⟨Z1542,(R Z7696 u98 98),Z1542,Z1542⟩,(R u57 Z2949 57),Z4951⟩,⟨⟨Z906,(R Z6885 u70 70),Z906,Z906⟩,(R u37 Z1885 37),Z3247,(R (R Z5148 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5522 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z7062 u110 110),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,Z2488,Z3525⟩,⟨⟨(R u74 Z509 74),(R Z5955 u70 70),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1398 27),(R Z7438 u110 110),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3784⟩,⟨⟨Z761,(R (R Z6725 u70 70) u110 110),Z761,Z761⟩,⟨(R u91 Z1584 91),(R (R (R Z7756 u98 98) u110 110) u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 (R u27 Z3003 27) 57),Z5062⟩,⟨⟨Z933,(R Z6923 u70 70),Z933,Z933⟩,(R u44 Z2128 44),Z3274,Z5181⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z5634 u112 112) u120 120),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 Z1203 24),(R (R Z7131 u98 98) u110 110),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2560,Z3589⟩,⟨⟨(R u44 Z583 44),(R (R Z6064 u70 70) u98 98),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1447,(R Z7475 u110 110),Z1447,Z1447⟩,Z2824,Z3835⟩,⟨⟨Z783,(R Z6773 u110 110),Z783,Z783⟩,⟨Z1636,(R Z7786 u110 110),Z1636,Z1636⟩,(R Z3101 u108 108),Z5091⟩,⟨⟨(R u24 Z995 24),(R Z6945 u70 70),(R u24 Z995 24),(R u24 Z995 24)⟩,(R u44 Z2227 44),(R (R Z3311 u112 112) u120 120),Z5313⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z5735 u112 112),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7296,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2626,Z3639⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6146 u110 110),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1516,(R (R Z7528 u98 98) u118 118),Z1516,Z1516⟩,(R u24 Z2874 24),Z3881⟩,⟨⟨Z815,(R (R Z6842 u98 98) u110 110),Z815,Z815⟩,⟨(R Z1737 u38 38),(R Z7843 u118 118),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3175,Z5115⟩,⟨⟨(R Z1041 u88 88),(R Z6990 u70 70),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u37 Z2294 37),Z3372,(R Z5383 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5420,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z6997 u70 70) u98 98),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R Z2350 u38 38),Z3380⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5754 u36 36) u100 100) u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1307,(R Z7317 u118 118),Z1307,Z1307⟩,Z2642,Z3647⟩,⟨⟨Z673,Z6288,Z673,Z673⟩,⟨Z1527,(R Z7553 u110 110),Z1527,Z1527⟩,(R u121 Z2932 121),(R (R Z4659 u112 112) u120 120)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z6847 u98 98),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1789 u36 36),Z3197,Z5129⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5478,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1109 24),(R (R Z7028 u70 70) u118 118),(R u24 Z1109 24),(R u24 Z1109 24)⟩,(R (R (R Z2430 u103 103) u109 109) u112 112),Z3473⟩,⟨⟨(R u74 Z492 74),(R (R Z5786 u36 36) u100 100),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1383 91),(R (R Z7385 u110 110) u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R (R Z2694 u100 100) u120 120),Z3747⟩,⟨⟨Z726,(R (R Z6662 u110 110) u118 118),Z726,Z726⟩,⟨Z1549,(R Z7721 u110 110),Z1549,Z1549⟩,(R u57 Z2954 57),Z4963⟩,⟨⟨Z918,(R Z6892 u70 70),Z918,Z918⟩,(R u37 Z1972 37),Z3260,(R (R Z5155 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5546 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1157 24),(R Z7076 u110 110),(R u24 Z1157 24),(R u24 Z1157 24)⟩,(R u121 Z2523 121),Z3551⟩,⟨⟨(R u91 Z541 91),(R Z6005 u110 110),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),(R Z7448 u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2766,Z3811⟩,⟨⟨Z768,(R Z6730 u70 70),Z768,Z768⟩,⟨(R u91 Z1592 91),(R Z7762 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 (R u91 Z3038 91) 121),Z5074⟩,⟨⟨(R u91 Z964 91),(R Z6930 u70 70),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u44 Z2171 44),Z3279,(R (R Z5198 u36 36) u100 100)⟩⟩,⟨⟨⟨Z175,(R (R Z5708 u36 36) u100 100),Z175,Z175⟩,⟨(R u24 Z1212 24),(R Z7136 u98 98),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R (R Z2588 u98 98) u118 118),Z3602⟩,⟨⟨(R u74 Z603 74),(R (R Z6080 u70 70) u110 110),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1476,Z7482,Z1476,Z1476⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),Z3858⟩,⟨⟨Z793,(R Z6800 u110 110),Z793,Z793⟩,⟨Z1651,(R Z7795 u118 118),Z1651,Z1651⟩,(R u57 Z3117 57),Z5097⟩,⟨⟨Z1013,(R Z6954 u70 70),Z1013,Z1013⟩,(R u44 Z2242 44),Z3322,(R Z5323 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5427 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 (R u21 Z1097 21) 24),(R (R Z7003 u70 70) u110 110),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,(R Z2355 u38 38),Z3386⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R (R (R (R Z5770 u36 36) u100 100) u112 112) u120 120),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u74 Z1345 74),Z7351,(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2648,Z3665⟩,⟨⟨Z680,Z6343,Z680,Z680⟩,⟨Z1534,Z7560,Z1534,Z1534⟩,(R u121 Z2939 121),(R (R Z4911 u36 36) u100 100)⟩,⟨⟨(R u65 Z866 65),(R (R Z6871 u110 110) u118 118),(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z3210 u110 110) u118 118),Z5135⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5492 u112 112),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1113,(R Z7032 u70 70),Z1113,Z1113⟩,Z2439,Z3495⟩,⟨⟨(R u74 Z499 74),(R (R Z5819 u112 112) u120 120),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1388 91),Z7390,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2698 u100 100) u120 120),Z3753⟩,⟨⟨Z739,(R Z6713 u70 70),Z739,Z739⟩,⟨(R u27 Z1559 27),(R (R Z7735 u98 98) u110 110),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2975 121),(R (R Z5012 u36 36) u100 100)⟩,⟨⟨Z924,(R (R Z6898 u70 70) u118 118),Z924,Z924⟩,(R u121 Z2093 121),Z3267,Z5163⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5550 u36 36) u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1194,(R Z7089 u110 110),Z1194,Z1194⟩,Z2542,Z3568⟩,⟨⟨(R u91 Z554 91),(R Z6030 u70 70),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),(R Z7452 u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2776 u38 38),Z3817⟩,⟨⟨Z773,Z6739,Z773,Z773⟩,⟨Z1606,(R (R Z7766 u98 98) u118 118),Z1606,Z1606⟩,(R u44 Z3069 44),Z5079⟩,⟨⟨(R u91 Z973 91),(R (R Z6936 u70 70) u98 98),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2214,Z3283,Z5216⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z5712 u36 36) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R Z7160 u110 110) u118 118),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,(R (R Z2593 u98 98) u118 118),Z3615⟩,⟨⟨Z628,(R (R Z6092 u70 70) u118 118),Z628,Z628⟩,⟨Z1501,(R Z7486 u118 118),Z1501,Z1501⟩,(R (R Z2858 u103 103) u117 117),Z3866⟩,⟨⟨(R Z801 u8 8),Z6830,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1658 u88 88),(R Z7836 u110 110),(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R u121 Z3144 121),Z5101⟩,⟨⟨Z1030,(R Z6958 u70 70),Z1030,Z1030⟩,(R u44 (R Z2248 u36 36) 44),Z3341,(R (R Z5363 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5460 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1101 21),(R Z7007 u70 70),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2392,Z3443⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z5774 u36 36) u100 100),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1365 27),(R Z7358 u98 98),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2658,Z3697⟩,⟨⟨Z687,(R Z6534 u98 98),Z687,Z687⟩,⟨Z1539,(R Z7693 u98 98),Z1539,Z1539⟩,(R u121 Z2945 121),(R Z4930 u112 112)⟩,⟨⟨Z896,Z6876,Z896,Z896⟩,(R u37 Z1880 37),Z3236,(R Z5144 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5505 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R (R Z1145 u70 70) u85 85) u88 88) u118 118),(R Z7036 u70 70),(R (R (R (R Z1145 u70 70) u85 85) u88 88) u118 118),(R (R (R (R Z1145 u70 70) u85 85) u88 88) u118 118)⟩,(R u44 Z2448 44),Z3517⟩,⟨⟨(R u74 Z506 74),(R Z5851 u112 112),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1393 91),(R Z7405 u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u37 Z2708 37),Z3763⟩,⟨⟨Z754,(R Z6720 u70 70),Z754,Z754⟩,⟨(R u27 Z1571 27),(R Z7740 u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2979 121),(R Z5022 u112 112)⟩,⟨⟨Z930,(R Z6918 u70 70),Z930,Z930⟩,(R u44 Z2118 44),Z3271,(R (R Z5174 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5587,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z7122 u110 110),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2554,Z3575⟩,⟨⟨Z565,(R Z6043 u70 70),Z565,Z565⟩,⟨(R u91 Z1428 91),Z7459,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2811,Z3825⟩,⟨⟨Z778,(R Z6745 u118 118),Z778,Z778⟩,⟨(R u24 Z1626 24),(R Z7783 u110 110),(R u24 Z1626 24),(R u24 Z1626 24)⟩,Z3096,Z5086⟩,⟨⟨(R u91 Z982 91),(R Z6942 u70 70),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2221 u108 108),Z3294,(R (R (R Z5273 u36 36) u100 100) u120 120)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z5716 u36 36) u100 100),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z7166,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,Z2618,Z3633⟩,⟨⟨(R Z643 u5 5),(R Z6131 u98 98),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1510,(R Z7519 u118 118),Z1510,Z1510⟩,(R u24 Z2868 24),Z3875⟩,⟨⟨Z809,(R Z6836 u118 118),Z809,Z809⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7840 u110 110) u118 118),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z3172,Z5109⟩,⟨⟨(R Z1037 u88 88),(R Z6987 u70 70),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u37 Z2287 37),Z3355,(R (R (R Z5378 u36 36) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5466 u36 36) u100 100) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1105 21),(R (R (R Z7024 u70 70) u110 110) u118 118),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2404,Z3469⟩,⟨⟨(R u65 Z447 65),(R (R Z5780 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1378 91),(R Z7364 u110 110),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2670 u36 36),Z3742⟩,⟨⟨(R u74 Z703 74),(R Z6577 u110 110),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1543,(R Z7699 u110 110),Z1543,Z1543⟩,(R u57 Z2950 57),Z4952⟩,⟨⟨Z910,(R Z6886 u70 70),Z910,Z910⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3251,(R (R (R Z5150 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5532 u36 36) u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z7064,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,(R u57 Z2490 57),Z3545⟩,⟨⟨(R u74 Z510 74),Z5958,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1399 27),(R Z7441 u118 118),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u37 (R u21 Z2719 21) 37),Z3786⟩,⟨⟨Z763,(R Z6726 u70 70),Z763,Z763⟩,⟨(R u91 Z1585 91),(R (R Z7757 u98 98) u110 110),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 (R u27 Z3012 27) 57),Z5065⟩,⟨⟨Z934,(R (R Z6926 u70 70) u110 110),Z934,Z934⟩,(R u44 Z2129 44),Z3275,(R Z5187 u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z5653 u36 36) u100 100),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 Z1205 24),(R Z7132 u98 98),(R u24 Z1205 24),(R u24 Z1205 24)⟩,Z2563,Z3591⟩,⟨⟨(R u44 Z585 44),(R Z6068 u70 70),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u21 Z1455 21),(R (R Z7476 u110 110) u118 118),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2828,Z3837⟩,⟨⟨Z784,(R Z6776 u118 118),Z784,Z784⟩,⟨Z1642,(R Z7788 u118 118),Z1642,Z1642⟩,(R Z3102 u108 108),(R (R Z5092 u36 36) u100 100)⟩,⟨⟨(R u24 Z1001 24),(R Z6948 u70 70),(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u44 Z2230 44),(R (R Z3314 u112 112) u120 120),Z5316⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z5736 u112 112),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7297 u98 98),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2627,Z3641⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z6147 u110 110),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1519,(R Z7529 u98 98),Z1519,Z1519⟩,(R u24 Z2877 24),Z3882⟩,⟨⟨(R u72 Z817 72),(R Z6843 u98 98),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1765,Z7845,Z1765,Z1765⟩,Z3178,Z5116⟩,⟨⟨(R u21 Z1044 21),(R Z6991 u70 70),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2341,Z3373,Z5388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5421 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z6998 u70 70) u98 98) u118 118),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R Z2351 u38 38),Z3382⟩,⟨⟨(R u72 Z334 72),(R (R (R Z5757 u36 36) u100 100) u120 120),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1329,(R Z7343 u98 98),Z1329,Z1329⟩,Z2644,Z3651⟩,⟨⟨Z674,(R Z6310 u98 98),Z674,Z674⟩,⟨Z1528,(R (R Z7554 u110 110) u118 118),Z1528,Z1528⟩,(R u121 Z2933 121),Z4904⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z6850 u110 110),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1791,(R (R Z3205 u110 110) u118 118),Z5130⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5479,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1110 24),(R Z7029 u70 70),(R u24 Z1110 24),(R u24 Z1110 24)⟩,(R (R (R Z2432 u103 103) u109 109) u112 112),Z3475⟩,⟨⟨(R u74 Z496 74),(R Z5796 u112 112),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1384 91),(R Z7386 u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2695 u120 120),Z3749⟩,⟨⟨Z728,(R Z6666 u110 110),Z728,Z728⟩,⟨Z1553,(R Z7722 u110 110),Z1553,Z1553⟩,(R u57 Z2955 57),(R (R Z4969 u36 36) u100 100)⟩,⟨⟨Z920,(R (R Z6895 u70 70) u110 110),Z920,Z920⟩,(R u37 Z1973 37),Z3263,(R Z5158 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5547 u36 36) u100 100) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1158 24),Z7078,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u121 Z2529 121),Z3563⟩,⟨⟨(R u91 Z544 91),(R Z6006 u110 110),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),(R Z7449 u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2768,Z3813⟩,⟨⟨Z770,Z6734,Z770,Z770⟩,⟨(R u91 Z1596 91),(R (R Z7763 u98 98) u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 (R u91 Z3040 91) 121),Z5076⟩,⟨⟨(R u91 Z967 91),(R Z6931 u70 70),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2175 44),Z3280,Z5208⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z5709 u36 36) u100 100),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u24 Z1214 24),(R Z7139 u110 110),(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R (R Z2590 u98 98) u118 118),Z3603⟩,⟨⟨(R u74 Z605 74),(R Z6082 u70 70),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1494 u85 85),(R Z7483 u118 118),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3859⟩,⟨⟨Z796,Z6801,Z796,Z796⟩,⟨(R Z1653 u88 88),(R Z7833 u110 110),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u57 Z3118 57),(R Z5098 u120 120)⟩,⟨⟨Z1019,(R Z6955 u70 70),Z1019,Z1019⟩,(R u44 (R Z2244 u36 36) 44),Z3326,(R (R Z5330 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5429,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u24 (R u21 Z1098 21) 24),(R Z7004 u70 70),(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,Z2382,Z3388⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R (R (R Z5771 u36 36) u100 100) u112 112),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨(R u74 Z1347 74),(R Z7353 u98 98),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2649,Z3666⟩,⟨⟨Z681,(R Z6361 u98 98),Z681,Z681⟩,⟨Z1535,(R Z7688 u98 98),Z1535,Z1535⟩,(R u121 Z2940 121),(R Z4914 u112 112)⟩,⟨⟨(R u65 Z872 65),(R Z6872 u110 110),(R u65 Z872 65),(R u65 Z872 65)⟩,(R (R (R Z1814 u97 97) u100 100) u103 103),Z3211,Z5136⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5493 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R Z7033 u70 70),Z1114,Z1114⟩,(R u44 Z2442 44),Z3508⟩,⟨⟨(R u74 Z500 74),(R Z5841 u112 112),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1389 91),Z7393,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2699 u100 100) u120 120),Z3754⟩,⟨⟨Z747,(R Z6715 u70 70),Z747,Z747⟩,⟨(R u27 Z1560 27),(R Z7736 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2976 121),(R (R (R Z5014 u36 36) u100 100) u112 112)⟩,⟨⟨Z927,(R Z6899 u70 70),Z927,Z927⟩,(R u121 Z2106 121),Z3268,(R Z5165 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5552 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z7091,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2547,Z3570⟩,⟨⟨(R u91 Z557 91),(R Z6032 u70 70),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),(R Z7455 u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2777 u38 38),Z3820⟩,⟨⟨Z774,(R Z6742 u110 110),Z774,Z774⟩,⟨(R u24 Z1614 24),(R (R Z7767 u98 98) u118 118),(R u24 Z1614 24),(R u24 Z1614 24)⟩,Z3074,(R Z5081 u112 112)⟩,⟨⟨(R u91 Z977 91),(R Z6937 u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2217 u108 108),Z3284,(R (R Z5258 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z5713 u36 36) u100 100) u120 120),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z7161 u110 110),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,Z2594,Z3616⟩,⟨⟨(R Z639 u5 5),(R Z6098 u70 70),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1504,(R Z7487 u118 118),Z1504,Z1504⟩,Z2860,Z3868⟩,⟨⟨(R Z802 u8 8),(R Z6833 u110 110),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7837 u110 110) u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z3158,Z5104⟩,⟨⟨Z1031,(R (R Z6982 u70 70) u98 98),Z1031,Z1031⟩,(R u37 Z2278 37),Z3351,(R Z5366 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5462,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1102 21),(R Z7008 u70 70),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2398,Z3446⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R (R Z5775 u36 36) u100 100) u120 120),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1371 27),(R (R Z7359 u98 98) u118 118),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2660,Z3726⟩,⟨⟨Z691,(R (R Z6546 u98 98) u110 110),Z691,Z691⟩,⟨Z1540,(R (R Z7694 u98 98) u118 118),Z1540,Z1540⟩,(R u57 Z2947 57),Z4947⟩,⟨⟨Z898,Z6877,Z898,Z898⟩,(R u37 Z1882 37),Z3239,Z5145⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5507,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u118 118),(R Z7058 u98 98),(R (R (R Z1147 u70 70) u88 88) u118 118),(R (R (R Z1147 u70 70) u88 88) u118 118)⟩,Z2451,Z3519⟩,⟨⟨(R u74 Z507 74),(R Z5953 u70 70),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1395 27),(R Z7408 u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3776⟩,⟨⟨Z757,(R (R Z6721 u70 70) u98 98),Z757,Z757⟩,⟨(R u27 Z1572 27),(R (R Z7754 u98 98) u110 110),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2981 121),Z5058⟩,⟨⟨Z931,(R Z6921 u70 70),Z931,Z931⟩,(R u44 Z2119 44),Z3272,(R Z5175 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5598 u36 36) u100 100),Z141,Z141⟩,⟨(R Z1199 u88 88),(R Z7125 u118 118),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2557,Z3577⟩,⟨⟨Z570,(R Z6044 u70 70),Z570,Z570⟩,⟨(R u91 Z1429 91),Z7460,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2813,Z3830⟩,⟨⟨Z780,Z6746,Z780,Z780⟩,⟨Z1629,(R (R Z7784 u110 110) u118 118),Z1629,Z1629⟩,(R Z3099 u108 108),Z5088⟩,⟨⟨Z985,(R (R Z6943 u70 70) u118 118),Z985,Z985⟩,(R u44 Z2224 44),Z3297,(R Z5308 u120 120)⟩⟩,⟨⟨⟨Z300,(R Z5718 u112 112),Z300,Z300⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7167 u118 118),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2621,Z3635⟩,⟨⟨Z647,(R Z6132 u98 98),Z647,Z647⟩,⟨Z1512,(R Z7526 u98 98),Z1512,Z1512⟩,Z2870,Z3879⟩,⟨⟨(R u72 Z811 72),Z6837,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7841 u110 110) u118 118),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z3173,(R Z5111 u120 120)⟩,⟨⟨(R Z1038 u88 88),(R Z6988 u70 70),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u37 Z2290 37),Z3357,(R (R Z5379 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z5469 u36 36) u100 100) u120 120),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u24 Z1106 24),(R (R Z7025 u70 70) u110 110),(R u24 Z1106 24),(R u24 Z1106 24)⟩,Z2408,Z3470⟩,⟨⟨(R u74 Z486 74),(R (R (R Z5783 u36 36) u100 100) u120 120),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1379 91),Z7368,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2677,Z3743⟩,⟨⟨(R u74 Z709 74),(R Z6579 u110 110),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1544,(R Z7718 u110 110),Z1544,Z1544⟩,(R u57 Z2951 57),(R (R Z4956 u36 36) u100 100)⟩,⟨⟨Z911,(R Z6887 u70 70),Z911,Z911⟩,(R u37 Z1969 37),Z3257,(R (R Z5151 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5535 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z7065 u118 118),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,(R u57 Z2497 57),Z3546⟩,⟨⟨(R u74 Z511 74),Z5960,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1400 27),Z7442,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u37 (R u21 Z2720 21) 37),Z3789⟩,⟨⟨Z764,(R Z6727 u70 70),Z764,Z764⟩,⟨(R u91 Z1586 91),(R Z7759 u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 (R u27 Z3014 27) 57),(R Z5066 u112 112)⟩,⟨⟨Z935,(R Z6927 u70 70),Z935,Z935⟩,(R u44 Z2131 44),Z3276,(R Z5188 u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R Z5668 u36 36) u100 100) u120 120),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u24 Z1206 24),(R Z7133 u98 98),(R u24 Z1206 24),(R u24 Z1206 24)⟩,Z2565,Z3595⟩,⟨⟨(R u74 Z592 74),(R (R Z6077 u70 70) u110 110),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u21 Z1461 21),(R Z7477 u110 110),(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2829,Z3839⟩,⟨⟨Z787,(R Z6783 u98 98),Z787,Z787⟩,⟨Z1644,Z7790,Z1644,Z1644⟩,(R Z3103 u108 108),Z5093⟩,⟨⟨(R u24 Z1002 24),(R (R Z6949 u70 70) u98 98),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u44 Z2235 44),(R (R Z3315 u112 112) u120 120),(R (R Z5317 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z5737 u112 112),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7301 u110 110),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2630,Z3642⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z6148 u110 110),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1521,(R Z7530 u98 98),Z1521,Z1521⟩,(R u57 Z2929 57),Z3883⟩,⟨⟨(R u72 Z820 72),(R Z6844 u98 98),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1786 u36 36),(R Z7846 u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z3180,Z5125⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z6992 u70 70) u98 98),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2342,Z3375,(R (R Z5399 u112 112) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18628 ok18628)
