import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s29262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 990900775847247886) (lf 57349)) (node (lf 125905692565637) (lf 1144009972192886830) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197728417) (lf 9371846801737359360040) (lf 141300197728417) (lf 141300197728417)) (node (lf 57731273269289) (lf 103366105989162) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 352267) (lf 3244381) (lf 120956614574106) (lf 352267)) (node (lf 33538393350157) (lf 1135023663659057236) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731143) (lf 8486367060699206123566) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 7305631303900850290696) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 48930482233365) (lf 878307490654584856) (lf 1062939679261392932) (lf 48930482233365)) (node (lf 466983) (lf 1026907583170199580) (lf 466983) (lf 466983)) (node (lf 66526426865737) (lf 8486457146985404858440) (lf 66526426865737) (lf 66526426865737)) (node (lf 113643749955258445950943320) (lf 720652909414711308) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 86441664369572614550798350) (lf 1035935127282958366) (lf 120959567364166) (lf 86441664369572614550798350)) (node (lf 68723570860061) (lf 1117018059967332380) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329689) (lf 1112470481216372748) (lf 70925010329689) (lf 70925010329689)) (node (lf 9445881521099734106334) (lf 8707908114877520871436) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1204363) (lf 3260715) (lf 6936669407425293664276) (lf 1204363)) (node (lf 11745419427) (lf 864793392365174842) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 7379481350381815316524) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241481) (lf 16577429564) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288604687) (lf 3309929) (lf 990879885126090784) (lf 3288604687)) (node (lf 61026184060971) (lf 1117015865977405536) (lf 61026184060971) (lf 61026184060971)) (node (lf 123159128408264) (lf 9298113871936450363438) (lf 123159128408264) (lf 123159128408264)) (node (lf 111830139851395718072385586) (lf 108860778528776) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6789122479188201341064) (lf 86870746972188) (lf 14764703786) (lf 6789122479188201341064)) (node (lf 1368215) (lf 837764092583575580) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 9150620998433449492552) (lf 14967070931) (lf 14967070931)) (node (lf 16980599019) (lf 76969035513868) (lf 16980599019) (lf 16980599019))) (node (node (lf 53328528793629) (lf 1008913530189774888) (lf 1044956066809086040) (lf 53328528793629)) (node (lf 103916399665325) (lf 7379472335485979164702) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490593) (lf 135799081992204) (lf 141302345490593) (lf 141302345490593)) (node (lf 14167680482238152835136) (lf 1044919782924828686) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 10000375941) (lf 3440955) (lf 999880487445331988) (lf 10000375941)) (node (lf 92919941079177) (lf 963877535526600768) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012041) (lf 9297996777246626889772) (lf 15638012041) (lf 15638012041)) (node (lf 16846266603) (lf 5682227753418909384712) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 3375481) (lf 120957017227296) (lf 46732801155093)) (node (lf 3288719401) (lf 1135043458626453624) (lf 3288719401) (lf 3288719401)) (node (lf 121510330785941) (lf 9371846811632964010042) (lf 121510330785941) (lf 121510330785941)) (node (lf 9224480056518695862450) (lf 693631310173945868) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236557) (lf 116561319460892) (lf 14764703792) (lf 18143888236557)) (node (lf 12416622761) (lf 1135002771930857500) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218715) (lf 9372081013107238862932) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419772) (lf 1071933684510490636) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 106113677910169) (lf 878307491996762156) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 9150539910550412492830) (lf 4362592287) (lf 4362592287)) (node (lf 64328745951333) (lf 12013207566) (lf 64328745951333) (lf 64328745951333)) (node (lf 17249018081) (lf 11006148622) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 79791760605869319544422404) (lf 3260743) (lf 87971265249306) (lf 79791760605869319544422404)) (node (lf 90068884532267570048622602) (lf 1026930675532202056) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1925315) (lf 9371909854331165917228) (lf 1925315) (lf 1925315)) (node (lf 15906676909) (lf 74772696383496) (lf 15906676909) (lf 15906676909))) (node (node (lf 7822230218758660702340) (lf 3408255) (lf 11006197796) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 9150485864056349065240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 7822320312737077985344) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 81373255860236) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237020685) (lf 878294296917508126) (lf 1071977664975962160) (lf 51129237020685)) (node (lf 138001394393243) (lf 1135017065582231580) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 98415417606152) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664395965) (lf 8191246158425383026700) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 55528357437477) (lf 837765197531136046) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 6862972514117985091624) (lf 17114325151) (lf 17114325151)) (node (lf 108203214755541699262988326) (lf 1112510064575086618) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260685) (lf 130849266073614) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 120952453791758) (lf 286739)) (node (lf 8412490009117514285188) (lf 954870335466537012) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151776) (lf 9150539916047970631720) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66527500509225) (lf 130853897093162) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3020136461) (lf 3162463) (lf 1153006175592841242) (lf 3020136461)) (node (lf 59926403915789) (lf 1008923977362178134) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731087) (lf 7822320302841473335342) (lf 7449731087) (lf 7449731087)) (node (lf 17248936169) (lf 8117306057544056471560) (lf 17248936169) (lf 17248936169))) (node (node (lf 84628054144109948558278664) (lf 963877532842246168) (lf 393258) (lf 84628054144109948558278664)) (node (lf 93696104730989123072213014) (lf 774711497837576220) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526963769369) (lf 8265105225299742343240) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445145505848) (lf 720652912099065868) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 122606352326807) (lf 1135014319085289502) (lf 14898937944) (lf 122606352326807)) (node (lf 35738221912093) (lf 1135033558256893980) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313249) (lf 98415686270988) (lf 70925010313249) (lf 70925010313249)) (node (lf 9408965512754617893054) (lf 81367081844750) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597587) (lf 3178801) (lf 6936696429023057936404) (lf 1597587)) (node (lf 15503515783) (lf 1008908580441292858) (lf 15503515783) (lf 15503515783)) (node (lf 7896134315035445444742) (lf 9150368781461153497132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016073) (lf 16577708126) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288604681) (lf 3309933) (lf 891800691847594016) (lf 3288604681)) (node (lf 91276186993368266130636814) (lf 1144037463741677664) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14698586323) (lf 9150593962542034059310) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 127552476479496) (lf 2007251) (lf 2007251))) (node (node (lf 828750302635278472) (lf 94567328481308) (lf 1062970465587003434) (lf 828750302635278472)) (node (lf 1515577) (lf 1026915279751708700) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 9372081006510169096264) (lf 16846119067) (lf 16846119067)) (node (lf 17114816731) (lf 990868890009813004) (lf 17114816731) (lf 17114816731))) (node (node (lf 4362346527) (lf 1116985075893731368) (lf 4362346527) (lf 4362346527)) (node (lf 139101174472885) (lf 9150359766565317345310) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821409) (lf 1062947927746248716) (lf 17248821409) (lf 17248821409)) (node (lf 141304359002305) (lf 87963749056526) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764803079) (lf 3178813) (lf 9932832788) (lf 4764803079)) (node (lf 128105521160357) (lf 1026927930309902400) (lf 128105521160357) (lf 128105521160357)) (node (lf 876635) (lf 7896107278036934131756) (lf 876635) (lf 876635)) (node (lf 1941613) (lf 76974940848136) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371656237074) (lf 3473785) (lf 140748226822176) (lf 83418980840616371656237074)) (node (lf 4362477613) (lf 1144052856904466556) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364884) (lf 9150539925943575281722) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131093) (lf 846753699786244108) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537051025429) (lf 123158389325852) (lf 15972810800) (lf 33537051025429)) (node (lf 12953526425) (lf 1008908577555300380) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811344076) (lf 9372081014206750490710) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224768221) (lf 8117414146134136815628) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 105563922088088) (lf 963877534184423468) (lf 105563922088088) (lf 105563922088088)) (node (lf 8523341883) (lf 9150611968144450551838) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681061) (lf 129754385448974) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482770506747171569856) (lf 103358119886862) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 92919001325701) (lf 3195211) (lf 738675004505620506) (lf 92919001325701)) (node (lf 33538393350187) (lf 1117002671837872200) (lf 33538393350187) (lf 33538393350187)) (node (lf 8634058124478226382986) (lf 9150611975841031946284) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1957999) (lf 5682263782215928414216) (lf 1957999) (lf 1957999))) (node (node (lf 5838675991) (lf 3309953) (lf 90165859450916) (lf 5838675991)) (node (lf 103916265447573) (lf 8412670144302153367576) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603593) (lf 9371846814931498893376) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443547829) (lf 6051225687487578062860) (lf 16443547829) (lf 16443547829))) (node (node (lf 85837127663781805736280084) (lf 878297595452440606) (lf 1071984262045827120) (lf 85837127663781805736280084)) (node (lf 1126003273486450842) (lf 1035944469373550620) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025162911) (lf 846775145363636232) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345000124) (lf 999876089399148556) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88255274378863047984037892) (lf 954858784151855150) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 70922862567457) (lf 8486285992607378423848) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407143297191) (lf 1112492472791433248) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326223) (lf 1044938474622779406) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 999920069864292366) (lf 1138821)) (node (lf 1368103) (lf 1026919680415924276) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 8412724196293774934056) (lf 1630403) (lf 1630403)) (node (lf 13282196222757233557544) (lf 2023472) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 112161729912970) (lf 3342687) (lf 738678303040503840) (lf 112161729912970)) (node (lf 130303739076749) (lf 1117010368419266646) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 8486403089496225153070) (lf 14966972615) (lf 14966972615)) (node (lf 1941737) (lf 9127198728) (lf 1941737) (lf 1941737))) (node (node (lf 84628054252200188107194376) (lf 1026927927625547800) (lf 127550328537130) (lf 84628054252200188107194376)) (node (lf 1515671) (lf 954855485616750620) (lf 1515671) (lf 1515671)) (node (lf 103972048137830297449857048) (lf 9371909869724328706120) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531563521933496) (lf 8707583855704349605900) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140627843104918) (lf 878297596123529256) (lf 122060555403356) (lf 8191210140627843104918)) (node (lf 68723570810925) (lf 6346436652957855711262) (lf 68723570810925) (lf 68723570810925)) (node (lf 12987084341976450695200) (lf 846775145632071692) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023841345) (lf 990873288056143886) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1409359877) (lf 3473717) (lf 738671705970737172) (lf 1409359877)) (node (lf 57727649128485) (lf 1116994971498381370) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 9297969755648862617644) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 17181335680) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403094675) (lf 3260783) (lf 1044923081459892256) (lf 10403094675)) (node (lf 15973343398) (lf 1135032459752079460) (lf 15973343398) (lf 15973343398)) (node (lf 8043744303020015894674) (lf 9150611976940543574062) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023635) (lf 8117459179931387346952) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 107214463729692) (lf 12616958000) (lf 50031738740763)) (node (lf 8120639541) (lf 1144008871808172060) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 8412724220483030745172) (lf 53332555767837) (lf 53332555767837)) (node (lf 9372081034554964132026) (lf 846753699786522636) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342732825) (lf 1144021519011135528) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401697964) (lf 7822257243650597011486) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772459235) (lf 12012830734) (lf 15772459235) (lf 15772459235)) (node (lf 17249067201) (lf 891800691847462926) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 129752305074196) (lf 13355786375)) (node (lf 1044936279962468516) (lf 1116999922857476160) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1794253) (lf 9371846803936382615596) (lf 1794253) (lf 1794253)) (node (lf 13429788191944845393964) (lf 666607512983814152) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 117110136283283) (lf 3219847) (lf 990879885126467616) (lf 117110136283283)) (node (lf 483379) (lf 8264852997332330070040) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 9150548933142830039098) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 990868890009583628) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569883) (lf 126456924258332) (lf 120952453791792) (lf 51131384569883)) (node (lf 16711622809) (lf 1135009369000722460) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703500) (lf 9298194964217533874272) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 139105067049149) (lf 120955675049996) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123158188531864) (lf 1026927928967725100) (lf 123158188531864) (lf 123158188531864)) (node (lf 12953575599) (lf 6420241649148895789096) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229092) (lf 16577101844) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3383707) (lf 140746078633998) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900803497552822404) (lf 3342667) (lf 10335158298) (lf 900803497552822404)) (node (lf 24741897609229) (lf 1144024269602144328) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315496973) (lf 8412526041208705155118) (lf 7315496973) (lf 7315496973)) (node (lf 13503584176538449985582) (lf 693629112627183624) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10268893319) (lf 711652313336627224) (lf 103365099356196) (lf 10268893319)) (node (lf 134702859460757) (lf 9150593950447406153752) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526963769431) (lf 9150548936441364922432) (lf 66526963769431) (lf 66526963769431)) (node (lf 974951) (lf 84671790792716) (lf 974951) (lf 974951))) (node (node (lf 1302559) (lf 864777999202385950) (lf 122058407919676) (lf 1302559)) (node (lf 35738222026797) (lf 1008923970718318620) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265145767599913156766) (lf 1112511162878771208) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023726687) (lf 1152998479011446796) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 125906229436579) (lf 1026916381881040942) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288241696) (lf 7822257249148155150376) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 98417296883748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 720910) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138823) (lf 3522857) (lf 1044957166320730126) (lf 1138823)) (node (lf 11342766243) (lf 1116999922052169780) (lf 11342766243) (lf 11342766243)) (node (lf 56630687899719) (lf 8486529186987256873000) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638257865) (lf 127555362160688) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214715405) (lf 3514795) (lf 8560027928508030550048) (lf 2214715405)) (node (lf 129753983254668) (lf 1026943869671735392) (lf 129753983254668) (lf 129753983254668)) (node (lf 1843407) (lf 7896161322331974303790) (lf 1843407) (lf 1843407)) (node (lf 1007733) (lf 1062924286098276360) (lf 1007733) (lf 1007733))) (node (node (lf 88520954912905) (lf 1134990678310223896) (lf 1044938474622779434) (lf 88520954912905)) (node (lf 1466519) (lf 1116985074618007580) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 9371954905720602493000) (lf 14967087323) (lf 14967087323)) (node (lf 8389615707) (lf 90169349013516) (lf 8389615707) (lf 8389615707))) (node (node (lf 1318945) (lf 954855489308098600) (lf 127558247841886) (lf 1318945)) (node (lf 95509714830349899516968988) (lf 8264898036627138740254) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 141302345490653) (lf 891811141905858572) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590881) (lf 84665616777230) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483200005) (lf 3408183) (lf 9932455956) (lf 2483200005)) (node (lf 89464347790445215167578120) (lf 1144021520219095098) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 57730333745161) (lf 7896044227642150830124) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742763) (lf 127555362160728) (lf 7315742763) (lf 7315742763))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 846764696781946912) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 1117019164512288870) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133264076821) (lf 9298194936729743179822) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056371) (lf 8560280116893024223240) (lf 2056371) (lf 2056371))) (node (node (lf 981871590588432522) (lf 107215269134364) (lf 1062952873400696880) (lf 981871590588432522)) (node (lf 3825541145) (lf 963865983540641820) (lf 3825541145) (lf 3825541145)) (node (lf 105180088500219139439820828) (lf 8486529211176512684116) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70926889492573) (lf 990868890009862156) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4362346521) (lf 878300894926897196) (lf 4362346521) (lf 4362346521)) (node (lf 1135012671898681516) (lf 7822320294045380313118) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15772442787) (lf 1466382) (lf 15772442787) (lf 15772442787)) (node (lf 141304224751809) (lf 1044923081459761166) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1122313) (lf 3547567) (lf 6051252716781923729434) (lf 1122313)) (node (lf 1044936279962452104) (lf 1144021520621748288) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1794255) (lf 9298113870836938735660) (lf 1794255) (lf 1794255)) (node (lf 16980484331) (lf 74769609375752) (lf 16980484331) (lf 16980484331))) (node (node (lf 117110136283269) (lf 3441021) (lf 8191345248612301635616) (lf 117110136283269)) (node (lf 1466515) (lf 9150359763266782461976) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 9298167921729048674362) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980582645) (lf 5682263784414951669772) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477261) (lf 138551552344092) (lf 130849266401328) (lf 33537319477261)) (node (lf 94905178124558541550665770) (lf 1008916274136809500) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690001951) (lf 9372081019704308629600) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653501) (lf 130851279847436) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15235080355) (lf 1135001673426501676) (lf 15235080355) (lf 15235080355)) (node (lf 12819325087) (lf 8412490009113151242280) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611172) (lf 1112492472388780058) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326217) (lf 5905973262) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900812294652502148) (lf 3227993) (lf 1044919782925008922) (lf 900812294652502148)) (node (lf 59926403964941) (lf 1026937272601968724) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906611405) (lf 8486340039101441851438) (lf 15906611405) (lf 15906611405)) (node (lf 17114718439) (lf 8117261021547782684680) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429708439) (lf 783709907374686232) (lf 120957285662756) (lf 14429708439)) (node (lf 9002857885867424759956) (lf 864777994168942620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882073) (lf 9371954901322555981888) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023655) (lf 8559982881516640485388) (lf 2023655) (lf 2023655))) (node (node (lf 17044242358287) (lf 963857191004717086) (lf 140750105870396) (lf 17044242358287)) (node (lf 33539064504349) (lf 1117015860944044060) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 1071955126732570632) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 9445723834631716569100) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517145063557) (lf 1116988374428614702) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691421857) (lf 9371783751342576058408) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731273498697) (lf 1062947929356861476) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522841) (lf 15838576654) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 999907975236206606) (lf 155653)) (node (lf 125906229436549) (lf 878304193998700596) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695649) (lf 7896161319033439420456) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500738633) (lf 135804584968234) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155211) (lf 3277149) (lf 127553684439066) (lf 1155211)) (node (lf 59927477755949) (lf 1135023667417153620) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302181903) (lf 9150449847353957941294) (lf 5302181903) (lf 5302181903)) (node (lf 16040960233) (lf 8117288043145546956808) (lf 16040960233) (lf 16040960233))) (node (node (lf 48929945329673) (lf 900827138058944536) (lf 1071946878650351652) (lf 48929945329673)) (node (lf 466967) (lf 1116979577059786780) (lf 466967) (lf 466967)) (node (lf 66526426865689) (lf 9150539933640156676168) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950943288) (lf 6936696424625011425292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357615255) (lf 1116979578335592478) (lf 127556637229126) (lf 88521357615255)) (node (lf 35738221977645) (lf 1135032458745249820) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690018337) (lf 806229005090111500) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445881521099734106302) (lf 9445795892225754628108) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335435) (lf 3326251) (lf 84672327663636) (lf 1335435)) (node (lf 15503515811) (lf 878307492936286266) (lf 15503515811) (lf 15503515811)) (node (lf 118210990497927) (lf 7822203208151649861676) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241449) (lf 1112510066856788028) (lf 15638241449) (lf 15638241449))) (node (node (lf 2214699017) (lf 3178861) (lf 1044923081459843104) (lf 2214699017)) (node (lf 61026184060943) (lf 1135030260728823904) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 9150548926545760272430) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 9127526408) (lf 2023669) (lf 2023669))) (node (node (lf 720660063086346376) (lf 107212987154460) (lf 15838576682) (lf 720660063086346376)) (node (lf 2023591) (lf 900814488306286620) (lf 2023591) (lf 2023591)) (node (lf 16846151899) (lf 9371981927318366765128) (lf 16846151899) (lf 16846151899)) (node (lf 16980599003) (lf 846753699786473484) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214846489) (lf 1026913083346157608) (lf 1153042459476590680) (lf 2214846489)) (node (lf 139100906021045) (lf 7822194193255813709854) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821469) (lf 1112510063635562508) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002361) (lf 1071941381091704846) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074117765) (lf 3473723) (lf 103364025614356) (lf 11074117765)) (node (lf 128104447402149) (lf 1008911878976176192) (lf 128104447402149) (lf 128104447402149)) (node (lf 127556839325832) (lf 9371783753541599313964) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040943843) (lf 630578717441228808) (lf 16040943843) (lf 16040943843))) (node (node (lf 46732801187861) (lf 3408249) (lf 122056528871456) (lf 46732801187861)) (node (lf 4362477615) (lf 1144050654123114616) (lf 4362477615) (lf 4362477615)) (node (lf 134705007206549) (lf 8265096210403906191418) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 720652908340822028) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477275) (lf 117657073008668) (lf 14898937904) (lf 33537319477275)) (node (lf 12416622745) (lf 1144009971319816220) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766869) (lf 9150593984532266614870) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658288700) (lf 1152998479011119116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123705863954585) (lf 900827139401121836) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523358271) (lf 9298113863140357341214) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971941) (lf 120958292295694) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249018049) (lf 90165859352590) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 92919001325703) (lf 3293511) (lf 720660608680460314) (lf 92919001325703)) (node (lf 90068884532266470469812234) (lf 1026930679290298440) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1925339) (lf 9150593961442522431532) (lf 1925339) (lf 1925339)) (node (lf 16980484301) (lf 990866690986328072) (lf 16980484301) (lf 16980484301))) (node (node (lf 954862087049461892) (lf 3441023) (lf 990882084149346340) (lf 954862087049461892)) (node (lf 93091568007182266614972436) (lf 9371846792941266337816) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108007568553853078) (lf 7896107289032050409536) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 666609716570521612) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569877) (lf 774706006654812190) (lf 1044957166320730160) (lf 51131384569877)) (node (lf 855787295844221082) (lf 1144024264971190300) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 1112473779482869768) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104127525053) (lf 8560181039900245147660) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 55528894308389) (lf 878304193596047406) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 7379481348182792060968) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 1112511164086730778) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293453) (lf 12616957966) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 122052099637262) (lf 548883)) (node (lf 8412526037914533249156) (lf 963877534721294388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231119008) (lf 9298113868637915480104) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196222757368004680) (lf 103366105989168) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 81000834017453136196747268) (lf 3211615) (lf 8191345245313766752282) (lf 81000834017453136196747268)) (node (lf 59927477723149) (lf 1026938372113596502) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695943) (lf 7896107279136445759534) (lf 1695943) (lf 1695943)) (node (lf 1958121) (lf 74770012258312) (lf 1958121) (lf 1958121))) (node (node (lf 84628054252200188107210772) (lf 1008889888743620632) (lf 5905973290) (lf 84628054252200188107210772)) (node (lf 1515699) (lf 783718697226534940) (lf 1515699) (lf 1515699)) (node (lf 66526426767385) (lf 8412679177889687191624) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153058410315284712) (lf 8117288045344570212364) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122608365609119) (lf 1144001176099864606) (lf 15570108504) (lf 122608365609119)) (node (lf 68723839311917) (lf 1135043453861691420) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010280481) (lf 135799081615372) (lf 70925010280481) (lf 70925010280481)) (node (lf 2105473) (lf 846758097832804366) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597603) (lf 3375413) (lf 87970862596116) (lf 1597603)) (node (lf 8486285992611741450374) (lf 1008913531397734458) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 9297942734051098345516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016041) (lf 15570722920) (lf 16712016041) (lf 16712016041))) (node (node (lf 1204243) (lf 3342701) (lf 87966836195360) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 1035953271707844708) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 9298167915131978907694) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 129751499767816) (lf 2007219) (lf 2007219))) (node (node (lf 828750302635262088) (lf 107213926793244) (lf 1044957166320730154) (lf 828750302635262088)) (node (lf 4362543157) (lf 1035922479140667420) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675162) (lf 8265105231896812109908) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816699) (lf 999876089398771724) (lf 17114816699) (lf 17114816699))) (node (node (lf 6509830175) (lf 1116999921246863400) (lf 6509830175) (lf 6509830175)) (node (lf 139101174472877) (lf 9297933719155262193694) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564941984) (lf 1112518859728715788) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249067257) (lf 87964151709710) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 4764852231) (lf 3244349) (lf 120956211920916) (lf 4764852231)) (node (lf 128104447385737) (lf 1035933476740448320) (lf 128104447385737) (lf 128104447385737)) (node (lf 99740291233317385855844362) (lf 8265042159511796252716) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 68726792429613) (lf 7305541231908302716936) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980840616371656237060) (lf 3506553) (lf 891800693055733792) (lf 83418980840616371656237060)) (node (lf 4362477609) (lf 711652306021744664) (lf 4362477609) (lf 4362477609)) (node (lf 134154714497172) (lf 9298113878533520130106) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121131061) (lf 9395355660) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069845) (lf 125353654517788) (lf 17180917808) (lf 51129237069845)) (node (lf 16711688377) (lf 1026922976333217820) (lf 16711688377) (lf 16711688377)) (node (lf 1008927827197329612) (lf 9150612004428334268512) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 141304224768189) (lf 8560136003903971360780) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123156108132504) (lf 1008900883859898412) (lf 123156108132504) (lf 123156108132504)) (node (lf 8523341871) (lf 9150620975343705309214) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 130853897093134) (lf 130307766132901) (lf 130307766132901)) (node (lf 3318163) (lf 344078) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370117) (lf 3244363) (lf 6936714446720102334490) (lf 110511187370117)) (node (lf 26941055131661) (lf 1135017066589290568) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 9372062976718496792620) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 81372987424776) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838725143) (lf 125353654517827) (lf 990882084149395492) (lf 5838725143)) (node (lf 101716973625493) (lf 9150539907251877609496) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882133) (lf 8486457142587358347328) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443416757) (lf 693631311247785996) (lf 16443416757) (lf 16443416757))) (node (node (lf 85837127663781805736280076) (lf 810734803673841694) (lf 108864268189756) (lf 85837127663781805736280076)) (node (lf 1126004372998078618) (lf 1117009263874179100) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862815) (lf 1112492471180820488) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513899808129212) (lf 1044912086343942156) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 95119098552483) (lf 963877534318641198) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862469153) (lf 9150368779262130241576) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076870068535266394310) (lf 135800424169504) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178773) (lf 1071960072789655566) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1044956066809085966) (lf 1204357)) (node (lf 3154452519) (lf 1026927929504596020) (lf 3154452519) (lf 3154452519)) (node (lf 1728707) (lf 8486511172588747358248) (lf 1728707) (lf 1728707)) (node (lf 15638257893) (lf 108863664209968) (lf 15638257893) (lf 15638257893))) (node (node (lf 3154370575) (lf 3375457) (lf 90170691190816) (lf 3154370575)) (node (lf 130304812884109) (lf 1135024766928781398) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714439) (lf 9150485876150976970798) (lf 16040714439) (lf 16040714439)) (node (lf 2105581) (lf 891787497708060680) (lf 2105581) (lf 2105581))) (node (node (lf 88520954929301) (lf 1035935126880305176) (lf 129749620228138) (lf 88520954929301)) (node (lf 2023609) (lf 1008898681950502940) (lf 2023609) (lf 2023609)) (node (lf 6376104027) (lf 8486511190180933402696) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315186360) (lf 9445453618654073847820) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 999903581619609754) (lf 878300894658461736) (lf 127558113624156) (lf 999903581619609754)) (node (lf 68723570810909) (lf 6420223629252828135454) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450662432) (lf 1112492471449255948) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 70927023808609) (lf 1153002877057400846) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2483101701) (lf 3506485) (lf 6936714443421567451156) (lf 2483101701)) (node (lf 57727112224777) (lf 1116999922454822970) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 7084387488397454164012) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 135802974306374) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 3285391) (lf 1062937480237809696) (lf 14161191059)) (node (lf 15973466287) (lf 1135032463510175844) (lf 15973466287) (lf 15973466287)) (node (lf 1744981) (lf 9298185929530488422446) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 990866690986934280) (lf 2023603) (lf 2023603))) (node (node (lf 85232590831888008332066826) (lf 102263909990428) (lf 103359999082544) (lf 85232590831888008332066826)) (node (lf 4362543145) (lf 837765192095219740) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 8486511196778003169364) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 9395634188) (lf 2072701) (lf 2072701))) (node (node (lf 4362346525) (lf 783720902490964012) (lf 4362346525) (lf 4362346525)) (node (lf 1135012671898730676) (lf 8264979101420431556638) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15369789603) (lf 12012879886) (lf 15369789603) (lf 15369789603)) (node (lf 141304358772929) (lf 87966836064270) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 140747421515796) (lf 13355901063)) (node (lf 1044928033423917192) (lf 1135012668542779456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925325) (lf 7896161321232462676012) (lf 1925325) (lf 1925325)) (node (lf 110016824868412175078228012) (lf 693629111150690312) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 99516071190661) (lf 3375485) (lf 999887084515426336) (lf 99516071190661)) (node (lf 1482931) (lf 6420241640352802766872) (lf 1482931) (lf 1482931)) (node (lf 52232775721031) (lf 8412724206189379584058) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852564565) (lf 999876089398542348) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888187405) (lf 136348770959388) (lf 122052099637296) (lf 18143888187405)) (node (lf 9150449853405299277976) (lf 1144016568389681180) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135030266232471756) (lf 9371981940512506298464) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304224719069) (lf 122055186694156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2885984291) (lf 1035935128222482476) (lf 2885984291) (lf 2885984291)) (node (lf 12953575583) (lf 6862963506918730334248) (lf 12953575583) (lf 12953575583)) (node (lf 1062977070778040484) (lf 1112477079225761818) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178761) (lf 103358119936014) (lf 3178761) (lf 3178761)))) (node (node (node (lf 900812293645844612) (lf 3391829) (lf 84668301312026) (lf 900812293645844612)) (node (lf 59926403964965) (lf 963886881576763476) (lf 59926403964965) (lf 59926403964965)) (node (lf 1810637) (lf 8486313017503677579310) (lf 1810637) (lf 1810637)) (node (lf 13503584176538181550126) (lf 6936669400828223897608) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429659287) (lf 878288798956634136) (lf 8117414159328276348964) (lf 14429659287)) (node (lf 134702322458773) (lf 756691601501437980) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 8486511185782886891584) (lf 53332287348761) (lf 53332287348761)) (node (lf 974935) (lf 693631314334793740) (lf 974935) (lf 974935))) (node (node (lf 18144022454287) (lf 878307491057238046) (lf 127555966140476) (lf 18144022454287)) (node (lf 35738222026781) (lf 1144031961552699420) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161194654) (lf 1044933528968298504) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 115457138711704186634747998) (lf 8191345237617185357836) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 99517413531813) (lf 1026927929101942830) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788228421268288176160) (lf 8264979106917989695528) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9076870067985174806694) (lf 98417296932900) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408153) (lf 14764703758) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1153052355081388046) (lf 1204359)) (node (lf 11745435815) (lf 1135006071473012788) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768226848834) (lf 9150611973642008690728) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257833) (lf 135805256138800) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288457229) (lf 3457381) (lf 87964151791648) (lf 3288457229)) (node (lf 129754989961356) (lf 1026943873429831776) (lf 129754989961356) (lf 129754989961356)) (node (lf 1679561) (lf 8265096203806836424750) (lf 1679561) (lf 1679561)) (node (lf 958515) (lf 1071931485487235080) (lf 958515) (lf 958515))) (node (node (lf 101715631349909) (lf 1135014318682636312) (lf 1062952873400696874) (lf 101715631349909)) (node (lf 1564839) (lf 1134999473395925020) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 8486529204579442917448) (lf 14832853203) (lf 14832853203)) (node (lf 8389615675) (lf 738667310608580620) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022470681) (lf 954870334661230632) (lf 140752387571806) (lf 18144022470681)) (node (lf 106115557187765) (lf 9150341752166807830558) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025212065) (lf 1112497969007476748) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590849) (lf 10334978062) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9932505108) (lf 9463472261)) (node (lf 89464347826474012186542088) (lf 900825487919087680) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15638012103) (lf 8264979109117012951084) (lf 15638012103) (lf 15638012103)) (node (lf 7449960491) (lf 1112511168515915868) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 3391859) (lf 8117414157129253093408) (lf 1220629)) (node (lf 35737416622125) (lf 1135033563021803622) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262711230546) (lf 9371981913024715604014) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1859795) (lf 8560289124092278980616) (lf 1859795) (lf 1859795))) (node (node (lf 981886983952621706) (lf 109960491499548) (lf 1071960072789655600) (lf 981886983952621706)) (node (lf 8120639529) (lf 1008901980485435420) (lf 8120639529) (lf 8120639529)) (node (lf 105181121531399715726917660) (lf 9150611997831264501844) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 70926889492541) (lf 999876089398820876) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6509830169) (lf 837764098019508268) (lf 6509830169) (lf 6509830169)) (node (lf 1564735) (lf 8486403080700132130846) (lf 1564735) (lf 1564735)) (node (lf 8634112179769926238370) (lf 974862) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249050849) (lf 1062937480237678606) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2751668233) (lf 3162439) (lf 720660605593452570) (lf 2751668233)) (node (lf 32438747504683) (lf 954873085252239432) (lf 32438747504683) (lf 32438747504683)) (node (lf 1925327) (lf 9371900847131911159852) (lf 1925327) (lf 1925327)) (node (lf 15906726061) (lf 74770012028936) (lf 15906726061) (lf 15906726061))) (node (node (lf 810731505810817156) (lf 3539325) (lf 8560280130087163756576) (lf 810731505810817156)) (node (lf 1482805) (lf 8265006119719660945432) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 9371954898024021098554) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114405) (lf 5903624713299868942348) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521677) (lf 139647305891868) (lf 999920069864292400) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 1026930672914726940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701855) (lf 9150621013826612281444) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224522429) (lf 140746884644876) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1017911383462019235) (lf 1135014320024813612) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114325179) (lf 9297933724652820332584) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 12013748250) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 120952453464078) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106507) (lf 3277145) (lf 1153006175592513562) (lf 106507)) (node (lf 33538393350181) (lf 1026937276360065108) (lf 33538393350181) (lf 33538393350181)) (node (lf 14832738445) (lf 9150422825756193669166) (lf 14832738445) (lf 14832738445)) (node (lf 16040911023) (lf 720650710391455752) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642887) (lf 878297595049787416) (lf 122056797306916) (lf 14429642887)) (node (lf 9002839869819446395028) (lf 954849988058529820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 7896161336625625464904) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023639) (lf 8707556834106585333772) (lf 2023639) (lf 2023639))) (node (node (lf 52228882915351) (lf 1008893187278503966) (lf 990895278289256508) (lf 52228882915351)) (node (lf 68723570860085) (lf 1135030259721961500) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051161) (lf 1153019920025387016) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304358887647) (lf 8560289126291302236172) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229469349) (lf 1116999921649516590) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744829) (lf 8412616109902717845544) (lf 141300197744829) (lf 141300197744829)) (node (lf 57731273498665) (lf 1071955128611618852) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162395) (lf 15972810766) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 548869) (lf 3522845) (lf 1044943972181000206) (lf 548869)) (node (lf 6641602578041397330052) (lf 878307492533633076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 869299194305118368) (lf 8265096200508301541416) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500738601) (lf 127555362160682) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1269899) (lf 3293533) (lf 990876586591584282) (lf 1269899)) (node (lf 59926672416781) (lf 1144030866671910996) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 9298023799943902789678) (lf 7449862223) (lf 7449862223)) (node (lf 17248936173) (lf 738665108900970504) (lf 17248936173) (lf 17248936173))) (node (node (lf 48930482233353) (lf 954870333587488792) (lf 8707854084876131860516) (lf 48930482233353)) (node (lf 516135) (lf 1134993975837704220) (lf 516135) (lf 516135)) (node (lf 66526963769417) (lf 9298113886230101524552) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950812216) (lf 87970325725196) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 105014166282395) (lf 1116999920575774750) (lf 140750776959046) (lf 105014166282395)) (node (lf 35738221977629) (lf 1144039658134208540) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313305) (lf 1112473779751305228) (lf 70925010313305) (lf 70925010313305)) (node (lf 9445881521099733975230) (lf 693635708220506126) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597579) (lf 3408175) (lf 8117261028144852451348) (lf 1597579)) (node (lf 11745419399) (lf 954865384912748602) (lf 11745419399) (lf 11745419399)) (node (lf 127007083520135) (lf 8264925065921484406828) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835899593) (lf 1466456) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288440841) (lf 3195245) (lf 846764694902800416) (lf 3288440841)) (node (lf 25841409253391) (lf 1135030264486920288) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107619411) (lf 8412724199592309817390) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 120955406614536) (lf 2056437) (lf 2056437))) (node (node (lf 828750302635278484) (lf 92368305192988) (lf 15972810794) (lf 828750302635278484)) (node (lf 2023575) (lf 954857684640038940) (lf 2023575) (lf 2023575)) (node (lf 14967070875) (lf 9298276015816687157320) (lf 14967070875) (lf 14967070875)) (node (lf 16980598971) (lf 9395585036) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342749209) (lf 1026927928699289640) (lf 1062971565098647640) (lf 35736342749209)) (node (lf 139100906021037) (lf 7895981169550786134046) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101304993) (lf 1112511163147206668) (lf 15101304993) (lf 15101304993)) (node (lf 17249067261) (lf 1153006175592333326) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 8117414150532183326740) (lf 11074183301)) (node (lf 128104447402121) (lf 1008913531800387648) (lf 128104447402121) (lf 128104447402121)) (node (lf 876621) (lf 9298023798844391161900) (lf 876621) (lf 876621)) (node (lf 16846282987) (lf 630578717843881992) (lf 16846282987) (lf 16846282987))) (node (node (lf 83417800140907063963435012) (lf 3424633) (lf 127554087092256) (lf 83417800140907063963435012)) (node (lf 35737416605737) (lf 1144050657881211000) (lf 35737416605737) (lf 35737416605737)) (node (lf 134155184283858) (lf 8412670162993851039802) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389599349) (lf 76968632631308) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521691) (lf 117660831105052) (lf 15570108464) (lf 51129505521691)) (node (lf 16711622837) (lf 900822184887795740) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 9298167937122211463254) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852565098911132447113276) (lf 103363488743436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123708011454623) (lf 954857688331354156) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341807) (lf 8412724190796216795166) (lf 4228341807) (lf 4228341807)) (node (lf 13134604255219359170596) (lf 135804584968206) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 141303956119745) (lf 990882084149297166) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 110511187370119) (lf 3342663) (lf 8117288053041151606810) (lf 110511187370119)) (node (lf 1417261) (lf 1035937878545055816) (lf 1417261) (lf 1417261)) (node (lf 1794187) (lf 9298167914032467279916) (lf 1794187) (lf 1794187)) (node (lf 16980484269) (lf 1044909887320080392) (lf 16980484269) (lf 16980484269))) (node (node (lf 954862087250813060) (lf 3506559) (lf 1062939679261016100) (lf 954862087250813060)) (node (lf 93091568025196665124454420) (lf 7896161310237346398232) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798001593970114710) (lf 8265042170506912530496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 8117234002149041668108) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569869) (lf 878296495940796446) (lf 1062971565098647600) (lf 51131384569869)) (node (lf 1126004373065261234) (lf 1008922871206674460) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424664121374) (lf 806234502379896840) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131228) (lf 9445624755439914237964) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 55528894341157) (lf 864786795295408174) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738221944865) (lf 8264925063722461151272) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407277777063) (lf 1112516661644951578) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211535) (lf 103359999082510) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 129749620555790) (lf 548899)) (node (lf 8412526040113556504708) (lf 1008905281906409524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620096901280) (lf 8265105207707556298792) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 13282128667113555558440) (lf 135802302988336) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 112159649513604) (lf 3277151) (lf 8560280126788628873242) (lf 112159649513604)) (node (lf 103915460010125) (lf 1026938375871692886) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827023) (lf 8265042160611307880494) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 9127149576) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252196339615170568) (lf 1008913529116033048) (lf 120952453464106) (lf 84628054252196339615170568)) (node (lf 1564857) (lf 837761893560287260) (lf 1564857) (lf 1564857)) (node (lf 103972048137830297584173128) (lf 8486466154184659615816) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 9445854497302812360888) (lf 8191075021639542636556) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 855771900802187414) (lf 1144021518340046878) (lf 15972810840) (lf 855771900802187414)) (node (lf 68723839311901) (lf 1144050653250650140) (lf 68723839311901) (lf 68723839311901)) (node (lf 12986944728738600517664) (lf 98415686320140) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 70927023841401) (lf 9932275726) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 720657310145576980) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1026922978950807610) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 6862999537914772619308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638012073) (lf 16577790056) (lf 15638012073) (lf 15638012073))) (node (node (lf 1812111379) (lf 3211631) (lf 990879885126139936) (lf 1812111379)) (node (lf 12752117926) (lf 1117018061242564708) (lf 12752117926) (lf 12752117926)) (node (lf 14698602707) (lf 9371954891426951331886) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 130851011411976) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 95666840125468) (lf 1062977062656868394) (lf 1269787)) (node (lf 3825639465) (lf 1116987273641295900) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 8412679184486756958292) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 1044912086343565324) (lf 16846250171) (lf 16846250171))) (node (node (lf 53330676293663) (lf 1134999474403246120) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100905971885) (lf 9371720695450234617886) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 1071955127001006092) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969537) (lf 846764694902669326) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10134560903) (lf 3277117) (lf 122055723565076) (lf 10134560903)) (node (lf 128105521160329) (lf 1035935129564659776) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695949) (lf 8412616112101741101100) (lf 1695949) (lf 1695949)) (node (lf 13429788191944845590572) (lf 630578720528236552) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 99516071190675) (lf 3539321) (lf 8117459193125526880288) (lf 99516071190675)) (node (lf 11215908654132681343016) (lf 864774695634042904) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1098999269653364884) (lf 9371900854828492554298) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566565) (lf 891789696731037708) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537051025421) (lf 125357412614172) (lf 108857557303344) (lf 33537051025421)) (node (lf 12416524441) (lf 1035930175722176540) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520916) (lf 9298185957018279116896) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067180253) (lf 108861046964236) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123158188531870) (lf 1008913530458210348) (lf 123158188531870) (lf 123158188531870)) (node (lf 8523341855) (lf 9298275992726942973982) (lf 8523341855) (lf 8523341855)) (node (lf 134706081079461) (lf 140749501890574) (lf 134706081079461) (lf 134706081079461)) (node (lf 3514795) (lf 5905924110) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261243017) (lf 3260747) (lf 84665616908314) (lf 110512261243017)) (node (lf 59926672416811) (lf 1135017070347386952) (lf 59926672416811) (lf 59926672416811)) (node (lf 7315628109) (lf 7084360467899201519662) (lf 7315628109) (lf 7315628109)) (node (lf 13503584176538450182222) (lf 666607517547266056) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10268893331) (lf 83572212072472) (lf 999889283538354212) (lf 10268893331)) (node (lf 103915996881045) (lf 8265105198911463276568) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603545) (lf 8265105220901695832128) (lf 48934106603545) (lf 48934106603545)) (node (lf 991351) (lf 693631311650439180) (lf 991351) (lf 991351))) (node (node (lf 85837127663780156267462668) (lf 878300893987373086) (lf 12617187388) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 1135023662652096540) (lf 1548349) (lf 1548349)) (node (lf 140202699579551) (lf 12013600776) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872510601273245884) (lf 1062926485121859596) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 99517145063587) (lf 1008901983371526190) (lf 99517145063587) (lf 99517145063587)) (node (lf 96716463925156082222497824) (lf 9297942731852075089960) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9076870068535266394278) (lf 1112510064977739808) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227925) (lf 1153024867290284046) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3375401) (lf 1062970465587003406) (lf 1335429)) (node (lf 6912548903) (lf 1035935128759353396) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 9150593959243499175976) (lf 1859779) (lf 1859779)) (node (lf 128108608659657) (lf 135804450734128) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 81605370723245044522893318) (lf 3440993) (lf 738678305724858400) (lf 81605370723245044522893318)) (node (lf 103365704188044) (lf 1144031962425442390) (lf 103365704188044) (lf 103365704188044)) (node (lf 16040845519) (lf 9298059828740921819182) (lf 16040845519) (lf 16040845519)) (node (lf 2105577) (lf 74772696662024) (lf 2105577) (lf 2105577))) (node (node (lf 84122774184073) (lf 1116976279800709144) (lf 12616957994) (lf 84122774184073)) (node (lf 1564851) (lf 1026913080728420380) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 9150593976835685220424) (lf 6241869851) (lf 6241869851)) (node (lf 2056315) (lf 738667307924226060) (lf 2056315) (lf 2056315))) (node (node (lf 999903581619609750) (lf 878307491728326696) (lf 129757136912476) (lf 999903581619609750)) (node (lf 68723570745373) (lf 6862945487022662680606) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976316444704) (lf 12013633548) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 70927023808577) (lf 720660604922314766) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1409392645) (lf 3522869) (lf 90169885884436) (lf 1409392645)) (node (lf 57727649128457) (lf 1135009370007896122) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933166964745) (lf 7379535393577343860780) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742819) (lf 1112511167039520838) (lf 7315742819) (lf 7315742819))) (node (node (lf 10403111059) (lf 3309935) (lf 1071944679626768416) (lf 10403111059)) (node (lf 130854635823270) (lf 1144039659006836836) (lf 130854635823270) (lf 130854635823270)) (node (lf 51133264076883) (lf 9371972905825460846638) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056419) (lf 999873890375893000) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957988797898440714) (lf 107214866432028) (lf 990895278289027120) (lf 85232590957988797898440714)) (node (lf 4362543129) (lf 900815587817930780) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 9150593983432754987092) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889607277) (lf 891789696731316236) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6509830173) (lf 878297596391964716) (lf 6509830173) (lf 6509830173)) (node (lf 1135012671898730668) (lf 9150422816960100646942) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15772475619) (lf 103366105989134) (lf 15772475619) (lf 15772475619)) (node (lf 17249050873) (lf 990879885126008846) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 990873288056700948) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 1135014321366990912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679499) (lf 8265096202707324796972) (lf 1679499) (lf 1679499)) (node (lf 13429788191944442740780) (lf 720650709317566472) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 117108257235077) (lf 3391869) (lf 1071944679627096096) (lf 117108257235077)) (node (lf 1532083) (lf 7822194189957278826520) (lf 1532083) (lf 1532083)) (node (lf 52232641470535) (lf 8486511182484352008250) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564533) (lf 1044912086343335948) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477269) (lf 136352529055772) (lf 127550328864816) (lf 33537319477269)) (node (lf 1531963) (lf 1008911876090232860) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 9298276029010826690656) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 127552744914956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11208532131) (lf 1116987274916986924) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 7822194198753371848744) (lf 17114341567) (lf 17114341567)) (node (lf 1099005867797004452) (lf 135800021139482) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211529) (lf 393230) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454317793297612932) (lf 3359063) (lf 990876586591256602) (lf 7379454317793297612932)) (node (lf 33538124898317) (lf 1008922874092453972) (lf 33538124898317) (lf 33538124898317)) (node (lf 1941709) (lf 7084387489496965791790) (lf 1941709) (lf 1941709)) (node (lf 16040943847) (lf 84671522357256) (lf 16040943847) (lf 16040943847))) (node (node (lf 14429642899) (lf 774702708119928856) (lf 8707709969688055742500) (lf 14429642899)) (node (lf 6936804533563976614036) (lf 774706000279355420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882121) (lf 9150593972437638709312) (lf 66526426882121) (lf 66526426882121)) (node (lf 2040055) (lf 8117261023746805940236) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165851) (lf 900806796221415454) (lf 129754989428796) (lf 52229017165851)) (node (lf 68723839311931) (lf 1026943867054456860) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161129118) (lf 1112516660436992008) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 115457138711704186634747966) (lf 8560280119092047478796) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 95119098552453) (lf 1035923581135798318) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268019740704) (lf 9150422822457658785832) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1908841) (lf 12013830180) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 14898937870) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 5903651739295679725588) (lf 1335431)) (node (lf 11342766215) (lf 1135014320561684532) (lf 11342766215) (lf 11342766215)) (node (lf 98530627489893313900199942) (lf 9150620980841263448104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915945) (lf 129754385449008) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2214715401) (lf 3359079) (lf 10737762336) (lf 2214715401)) (node (lf 1062952877763625100) (lf 1035951072684589152) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1843405) (lf 8412670156396781273134) (lf 1843405) (lf 1843405)) (node (lf 1007715) (lf 103363220307976) (lf 1007715) (lf 1007715))) (node (node (lf 101715094446217) (lf 1143997877564981272) (lf 1071960072789655594) (lf 101715094446217)) (node (lf 1564823) (lf 1144006672784883740) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 9150611991234194735176) (lf 16846135515) (lf 16846135515)) (node (lf 8523833403) (lf 8117306059743079727116) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214846493) (lf 963877533915988008) (lf 1044943972181147718) (lf 2214846493)) (node (lf 106115557187757) (lf 9297915704756752678942) (lf 106115557187757) (lf 106115557187757)) (node (lf 17248821471) (lf 76971719942156) (lf 17248821471) (lf 17248821471)) (node (lf 70926889394241) (lf 84668301131790) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 81369766428692) (lf 10000343173)) (node (lf 89464347826477860678582280) (lf 900827140743299136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13490512009) (lf 8486340038001930223660) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 1112516666208354398) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004497941) (lf 3424627) (lf 108862389141536) (lf 29139004497941)) (node (lf 3288719405) (lf 1144040762276560998) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 9371846808334429126708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859763) (lf 8781695088973470040072) (lf 1859763) (lf 1859763))) (node (node (lf 981886983751221386) (lf 109964249595932) (lf 13288128560) (lf 981886983751221386)) (node (lf 8120639513) (lf 1026916379263352860) (lf 8120639513) (lf 8120639513)) (node (lf 105181121517887267174711324) (lf 9298185950421209350228) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 70926889361469) (lf 1044912086343614476) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53330676293657) (lf 878304193461829676) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592315) (lf 9371846796239801221150) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 2023438) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 1153009474127265806) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4899151881) (lf 3211591) (lf 720660605996105754) (lf 4899151881)) (node (lf 90067113590792198824411146) (lf 963880284506996808) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695883) (lf 8265105209906579554348) (lf 1695883) (lf 1695883)) (node (lf 16980484325) (lf 846751500762988552) (lf 16980484325) (lf 16980484325))) (node (node (lf 954846693886673028) (lf 3359103) (lf 90163175047204) (lf 954846693886673028)) (node (lf 33538661720085) (lf 7896107267041817853976) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951430) (lf 9298276008120105762874) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 666609713886167052) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384602653) (lf 139651063988252) (lf 1044956066809086000) (lf 51131384602653)) (node (lf 105016045559963) (lf 1035937872303685660) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 9372081023002843512934) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527069) (lf 891789697939456012) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1351717) (lf 1144008872681259052) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9371720700947792756776) (lf 12819226783) (lf 12819226783)) (node (lf 61029942616135) (lf 16577151002) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195149) (lf 122052099309582) (lf 3195149) (lf 3195149)))) (node (node (node (lf 122891) (lf 3178845) (lf 103364428267546) (lf 122891)) (node (lf 26941055082509) (lf 1035944475614822484) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480269) (lf 7379562416274619760686) (lf 15906480269) (lf 15906480269)) (node (lf 17114718415) (lf 6936696422425988169736) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 878300893584719896) (lf 127554355527716) (lf 1253401)) (node (lf 9002857884217955877012) (lf 963857187447488540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 8265096218100487585864) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 6051252709085342334988) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 1008913529518686238) (lf 8707908141265799938108) (lf 52228882915343)) (node (lf 33539064438813) (lf 1144037459110920220) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010329693) (lf 98415686041612) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358756543) (lf 8707863078881247084556) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 99517413499013) (lf 1135002772938129454) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744801) (lf 8486403086197690269736) (lf 141300197744801) (lf 141300197744801)) (node (lf 66527500755017) (lf 1153019921904435236) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244315) (lf 17180917774) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 286727) (lf 3359007) (lf 1153030364848504846) (lf 286727)) (node (lf 8412526040113757855906) (lf 900827139937992756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231151800) (lf 8412670153098246389800) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731139051561) (lf 129754385449002) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1155085) (lf 3342685) (lf 999883785980543002) (lf 1155085)) (node (lf 33538124849165) (lf 1008923973604081750) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989263) (lf 9371810776238875213870) (lf 6375989263) (lf 6375989263)) (node (lf 1958125) (lf 90169080578056) (lf 1958125) (lf 1958125))) (node (node (lf 84626873552489231146975240) (lf 963853892469833752) (lf 103358119936042) (lf 84626873552489231146975240)) (node (lf 516119) (lf 1144001175226662940) (lf 516119) (lf 516119)) (node (lf 53332287234073) (lf 9371900862525073948744) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643491687329514818043960) (lf 7305631306099873546252) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 122606352326811) (lf 1134993976845107230) (lf 14764703832) (lf 122606352326811)) (node (lf 68723839311925) (lf 1117019159478976540) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555800609) (lf 1112477078286237708) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445881518900173848766) (lf 720657306387382286) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1335443) (lf 3457327) (lf 720657307461222420) (lf 1335443)) (node (lf 15503581351) (lf 954870335869190202) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 8486285994806401679404) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899561) (lf 2023512) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3288604685) (lf 3260781) (lf 10737811488) (lf 3288604685)) (node (lf 61026049810447) (lf 1144037459983581280) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430150867) (lf 8486511175887282241582) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 122054918258696) (lf 2007267) (lf 2007267))) (node (node (lf 828746454143238280) (lf 107213658325020) (lf 140746079010858) (lf 828746454143238280)) (node (lf 9076653869361316282518) (lf 1008900880973791260) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 9372062992111659581512) (lf 14698569883) (lf 14698569883)) (node (lf 17114816747) (lf 76971719868428) (lf 17114816747) (lf 17114816747))) (node (node (lf 53328528793625) (lf 1035935127954047016) (lf 9445732885811436437596) (lf 53328528793625)) (node (lf 106115557138605) (lf 8264916051025648255006) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345474209) (lf 1044933529236733964) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002337) (lf 738678302235164686) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 108861583835156) (lf 1006706695)) (node (lf 101716168319113) (lf 1026926277485690944) (lf 101716168319113) (lf 101716168319113)) (node (lf 876611) (lf 7822320301741961707564) (lf 876611) (lf 876611)) (node (lf 1126030764565946594) (lf 6936606350433440595976) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 83418980732527781374738436) (lf 3449251) (lf 129753110380576) (lf 83418980732527781374738436)) (node (lf 3288703017) (lf 1144052853146370172) (lf 3288703017) (lf 3288703017)) (node (lf 120960574963860) (lf 8486457139288823463994) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121131109) (lf 76969035284492) (lf 8121131109) (lf 8121131109))) (node (node (lf 15944730714125) (lf 123154631229468) (lf 15838576688) (lf 15944730714125)) (node (lf 12953526441) (lf 954865381221548060) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218701) (lf 9371954913417183887446) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792886373586534460) (lf 846753701665669132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 123708011454617) (lf 963864887586111532) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 9298167906335885885470) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132963) (lf 127555362160654) (lf 130307766132963) (lf 130307766132963)) (node (lf 17248821441) (lf 3221569550) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 110512261111943) (lf 3162443) (lf 8560009910810986151962) (lf 110512261111943)) (node (lf 26941055131685) (lf 1117002668079775816) (lf 26941055131685) (lf 26941055131685)) (node (lf 1925259) (lf 9371954890327439704108) (lf 1925259) (lf 1925259)) (node (lf 9298226494919463764140) (lf 1152996279987585032) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 3539327) (lf 11006246948) (lf 1237015)) (node (lf 103916265447589) (lf 8265096191712208519192) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348821) (lf 9150485886046581620800) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547861) (lf 5903651734897633214476) (lf 16443547861) (lf 16443547861))) (node (node (lf 85835946946058649289785356) (lf 783713205909569566) (lf 1071978764487606320) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 1026937269984591900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862871) (lf 135798813229064) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345131196) (lf 990868890010189836) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88253503491431971867082756) (lf 878307492130979886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862567473) (lf 8412499016312405999656) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608413863) (lf 135800423841824) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244303) (lf 990895278289027086) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 140746079010830) (lf 1106053)) (node (lf 8412526040113757855876) (lf 1008913530995081268) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 581699) (lf 9150548923247225389096) (lf 581699) (lf 581699)) (node (lf 13282196222757367775272) (lf 1466416) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 918828891447050372) (lf 3318163) (lf 9445723842328297963546) (lf 918828891447050372)) (node (lf 130304812884133) (lf 1035945575126450262) (lf 130304812884133) (lf 130304812884133)) (node (lf 1958095) (lf 8412616113201252728878) (lf 1958095) (lf 1958095)) (node (lf 17248919785) (lf 846751500763267080) (lf 17248919785) (lf 17248919785))) (node (node (lf 84628054252200188107210760) (lf 1026904287253135384) (lf 122052099309610) (lf 84628054252200188107210760)) (node (lf 1515687) (lf 900812289282998300) (lf 1515687) (lf 1515687)) (node (lf 103972048137830297584173080) (lf 9150548940839411433544) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 1153058410315284664) (lf 8560009903114404757516) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 999887088878043286) (lf 878296496611885096) (lf 17180917848) (lf 999887088878043286)) (node (lf 33538661785629) (lf 1144052852273938460) (lf 33538661785629) (lf 33538661785629)) (node (lf 106390194929471084095537184) (lf 135799081664524) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 70927023841377) (lf 81369766199310) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1089541) (lf 3424565) (lf 8117288049742616723476) (lf 1089541)) (node (lf 26940786647049) (lf 1035935129162006586) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466157489704943750) (lf 7084360466799689891884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835670185) (lf 15839158380) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10134659219) (lf 3244399) (lf 999887084515098656) (lf 10134659219)) (node (lf 130854635823270) (lf 1117018065000661092) (lf 130854635823270) (lf 130854635823270)) (node (lf 14430134419) (lf 8486529190285791756334) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 140746616209416) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 107214061027356) (lf 1153049056546455594) (lf 32437673631771)) (node (lf 3825639449) (lf 1135001672419213340) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 9150548947436481200212) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 1152998479011069964) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830105) (lf 1135014319756378152) (lf 2214830105) (lf 2214830105)) (node (lf 864795044787683500) (lf 9150368773764572102686) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15504023779) (lf 98417296834574) (lf 15504023779) (lf 15504023779)) (node (lf 17249067233) (lf 10737680398) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 127553281785876) (lf 11208302727)) (node (lf 828755251310133384) (lf 1116998270033264704) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679555) (lf 9150485875051465343020) (lf 1679555) (lf 1679555)) (node (lf 13429720636300764741676) (lf 8117197971152999383048) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108257235091) (lf 3187075) (lf 8560181050895361425440) (lf 117108257235091)) (node (lf 434227) (lf 1008889885857382424) (lf 434227) (lf 434227)) (node (lf 134155184283796) (lf 8265105217603160948794) (lf 134155184283796) (lf 134155184283796)) (node (lf 8389566549) (lf 76971719639052) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129237069837) (lf 126453166161948) (lf 990900775847247920) (lf 51129237069837)) (node (lf 16711622825) (lf 1116994970222805020) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520908) (lf 9150621011627589025888) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139105067180221) (lf 9395961868) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1008911880453079192) (lf 1026915282369413164) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575611) (lf 9372062969021915398174) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611234) (lf 12013699092) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3547567) (lf 120952453414926) (lf 3547567) (lf 3547567)))) (node (node (node (lf 756688309476966532) (lf 3293515) (lf 846761396367917082) (lf 756688309476966532)) (node (lf 33538124898341) (lf 1144024265844047944) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241755149) (lf 7379508373079091216430) (lf 6241755149) (lf 6241755149)) (node (lf 13503516619794991923246) (lf 8191020976244990836744) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671562903) (lf 107212584484888) (lf 1062939679261065252) (lf 10671562903)) (node (lf 134702859460773) (lf 9150548914451132366872) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348809) (lf 8486466149786613104704) (lf 53332287348809) (lf 53332287348809)) (node (lf 1040503) (lf 6936669403027247153164) (lf 1040503) (lf 1040503))) (node (node (lf 85837127663781805736230924) (lf 837756401438113822) (lf 120958896275516) (lf 85837127663781805736230924)) (node (lf 35738222026805) (lf 1144030862041055260) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194702) (lf 98415418212360) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089087) (lf 1071933684510818316) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499043) (lf 1008913530592428078) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268288241712) (lf 7379535391378320605224) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076843046387410583718) (lf 1153057305031344160) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277077) (lf 13288128526) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 1153042459476590606) (lf 1597573)) (node (lf 6912598055) (lf 1116991672963498036) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 9298167911833444024360) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 135804584968240) (lf 16712016103) (lf 16712016103))) (node (node (lf 1006739465) (lf 3490145) (lf 8117306070738196004896) (lf 1006739465)) (node (lf 129754989961380) (lf 1144031966183538774) (lf 129754989961380) (lf 129754989961380)) (node (lf 1695945) (lf 9371846805035894243374) (lf 1695945) (lf 1695945)) (node (lf 140753462198504) (lf 990866690986606600) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 88520954929289) (lf 1116999920173121560) (lf 103359999082538) (lf 88520954929289)) (node (lf 1466535) (lf 1035920280117379100) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 9298167929425630068808) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 6936714439023520940044) (lf 8523849851) (lf 8523849851))) (node (node (lf 999903581552459926) (lf 900827139132686376) (lf 140752253354076) (lf 999903581552459926)) (node (lf 95507501207548606221221916) (lf 7822176178857304195102) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15101321437) (lf 16577036300) (lf 15101321437) (lf 15101321437)) (node (lf 70927023611969) (lf 84665214124046) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 81367082024980) (lf 2483134469)) (node (lf 89464347826477860678582308) (lf 1135014320964337722) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57729259986953) (lf 7822257251347178405932) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255283307) (lf 135804584968280) (lf 8255283307) (lf 8255283307))) (node (node (lf 14161240211) (lf 3342703) (lf 103364830920736) (lf 14161240211)) (node (lf 130854635823270) (lf 1144039662764933220) (lf 130854635823270) (lf 130854635823270)) (node (lf 64327672078421) (lf 9150620984139798331438) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056403) (lf 1152996279988191240) (lf 2056403) (lf 2056403))) (node (node (lf 837756402512576650) (lf 105562444922908) (lf 1044938474622779440) (lf 837756402512576650)) (node (lf 8120705081) (lf 954858784151683100) (lf 8120705081) (lf 8120705081)) (node (lf 105181121531399715726983244) (lf 9298167936022699835476) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 70926889558109) (lf 76971719917580) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 53330676293661) (lf 810742500255236140) (lf 53330676293661) (lf 53330676293661)) (node (lf 1135011022429913260) (lf 8265006123018195828766) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15504007331) (lf 417806) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751841) (lf 999887084514967566) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 891803995751907463) (lf 3522881) (lf 1153002877057957908) (lf 891803995751907463)) (node (lf 1044936279962468488) (lf 1144019867797536832) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695939) (lf 9150539918246993887276) (lf 1695939) (lf 1695939)) (node (lf 15906726117) (lf 738665108095483912) (lf 15906726117) (lf 15906726117))) (node (node (lf 117110136316053) (lf 3416479) (lf 1153009474127724576) (lf 117110136316053)) (node (lf 1466531) (lf 8264916047727113371672) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 9150593969139103825978) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 1152998479010840588) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521685) (lf 138547794247708) (lf 129749620555824) (lf 51129505521685)) (node (lf 33539064422427) (lf 954873077803057180) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825498701911) (lf 9372063005305799114848) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224653533) (lf 129751768203276) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15235063971) (lf 1116999921515298860) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 8264916056523206393896) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260004) (lf 135800021188634) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293449) (lf 108856349163534) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900812294652502150) (lf 3408215) (lf 999883785980215322) (lf 900812294652502150)) (node (lf 59927477723179) (lf 1008922877850550356) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679501) (lf 8264979110216524578862) (lf 1679501) (lf 1679501)) (node (lf 17114718443) (lf 693629115311538184) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546503) (lf 878296495538143256) (lf 11006574628) (lf 10671546503)) (node (lf 9002857885867424759972) (lf 837756396002066460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106505241) (lf 9298167925027583557696) (lf 48934106505241) (lf 48934106505241)) (node (lf 2089207) (lf 8191048000041778364428) (lf 2089207) (lf 2089207))) (node (node (lf 52229017165839) (lf 954870333990141982) (lf 130854501072956) (lf 52229017165839)) (node (lf 33539064504365) (lf 1035951066443415580) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918370892693662) (lf 1062947927477813256) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634616894) (lf 8707854071681992327180) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905692598437) (lf 1035935128356700206) (lf 125905692598437) (lf 125905692598437)) (node (lf 96718788228420168508112928) (lf 9297996775047603634216) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 66527500755045) (lf 98417297260580) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490073) (lf 15570108430) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 693635709696950292) (lf 1597575)) (node (lf 15503532199) (lf 1144021519816441908) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 9298275998224501112872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016101) (lf 130853897093168) (lf 16712016101) (lf 16712016101))) (node (node (lf 3288457225) (lf 3408231) (lf 87966836146208) (lf 3288457225)) (node (lf 26941189349391) (lf 1117015862219309152) (lf 26941189349391) (lf 26941189349391)) (node (lf 1843401) (lf 9150539919346505515054) (lf 1843401) (lf 1843401)) (node (lf 811091) (lf 8117414143935113560072) (lf 811091) (lf 811091))) (node (node (lf 101715631349897) (lf 1144021517937393688) (lf 13288128554) (lf 101715631349897)) (node (lf 2023615) (lf 783720896249823260) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 9371972920119112007752) (lf 14832853147) (lf 14832853147)) (node (lf 17114833147) (lf 9445471633052583362572) (lf 17114833147) (lf 17114833147))) (node (node (lf 35736342749213) (lf 1008898684836642856) (lf 999920069864292440) (lf 35736342749213)) (node (lf 139101174472891) (lf 9371702681051725103134) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321377) (lf 76973800620044) (lf 15101321377) (lf 15101321377)) (node (lf 70926620958785) (lf 990876586591076366) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 990873288056373268) (lf 11074084997)) (node (lf 89464347826477860678565896) (lf 954870336271843392) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595147913) (lf 9150422824656682041388) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726115) (lf 1112519964743286878) (lf 15906726115) (lf 15906726115))) (node (node (lf 46731190542357) (lf 3252619) (lf 10738139168) (lf 46731190542357)) (node (lf 35737416622121) (lf 1135043454868357240) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308436063486623764) (lf 8486403096093294919738) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1728691) (lf 666609712007069708) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 116557561364508) (lf 720944) (lf 18143888236565)) (node (lf 12953526453) (lf 1116988373152940060) (lf 12953526453) (lf 12953526453)) (node (lf 105181121531399715324264476) (lf 9298276022413756923988) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 68726792364093) (lf 1062926485121531916) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6510092321) (lf 864785695783780396) (lf 6510092321) (lf 6510092321)) (node (lf 4362592303) (lf 8265096195010743402526) (lf 4362592303) (lf 4362592303)) (node (lf 59930430972003) (lf 108863664209934) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304224555201) (lf 90163174998030) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4899282953) (lf 3227975) (lf 6936696432321592819738) (lf 4899282953)) (node (lf 90068884478223274941366282) (lf 1008916280780783688) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794243) (lf 9150548925446248644652) (lf 1794243) (lf 1794243)) (node (lf 15906676941) (lf 9126920200) (lf 15906676941) (lf 15906676941))) (node (node (lf 954862087250813074) (lf 3383707) (lf 846766893926006820) (lf 954862087250813074)) (node (lf 93091568025198314593337380) (lf 8265042148516679974936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951382) (lf 9372062984415078187066) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 6936642381429482881036) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537050976269) (lf 756691608145297438) (lf 1062970465587003440) (lf 33537050976269)) (node (lf 138001528627387) (lf 1117002666804314140) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825364353055) (lf 1112466082901360648) (lf 69825364353055) (lf 69825364353055)) (node (lf 139104664527037) (lf 8117459182130410602508) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 29140078370853) (lf 1144021519279570988) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 6641611585233067819048) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798886) (lf 135800021516314) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244301) (lf 127550328537102) (lf 3244301) (lf 3244301)))) (node (node (node (lf 221195) (lf 3195229) (lf 8117414153830718210074) (lf 221195)) (node (lf 59926672416805) (lf 1117009268907638868) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 8412580084404233699374) (lf 6375989319) (lf 6375989319)) (node (lf 17114718383) (lf 87970057289736) (lf 17114718383) (lf 17114718383))) (node (node (lf 18143619751945) (lf 864774700667502616) (lf 891802892078989348) (lf 18143619751945)) (node (lf 516153) (lf 1008893184392282140) (lf 516153) (lf 516153)) (node (lf 53332287332377) (lf 8412670170690432434248) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926621024345) (lf 720652909012058124) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 86441664369572614550798358) (lf 1026907585788018718) (lf 13288276038) (lf 86441664369572614550798358)) (node (lf 68723570860077) (lf 1035953265466703900) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051105) (lf 135799081385996) (lf 53332690051105) (lf 53332690051105)) (node (lf 140203773386943) (lf 9445732841830971326476) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229502117) (lf 1135014320159031342) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171361) (lf 9150485872852442087464) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500754985) (lf 12012879914) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326235) (lf 108857557303310) (lf 3326235) (lf 3326235)))))))
set_option maxRecDepth 524288 in
private def p29262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6e447852bb918e20ba95cc0c105c120f646f883ca56f06b447852b5834a06f44bd52b3954606f448c52b1877a0efc4f052af84360ab41868250a53f4a7c4ee52ad922a1e5448e52a3a54624dc0d48920a55702140418f0d1dce05f476152a9829e408a953c62324254a9630d929ca54706740d98970a54302141d18368a53f26fc3ca89d4a53b087c2f7529b87a24a5294cd02b1dc205048115297a4a20b8280ec6f5069e407294ac21b05594a4e37a86270e194a4637a901ca51f1b8432e8764a4a71bb41989252a51b0f7c33f82b784360ada945c6f5069e1b64315870ca51318ac91a52578dc2495a92dc08324b54a1e1a3926187aa101a8f2d26123c91da6232845505a61b941a182f90ed246d606b854a90eb1bb436491b50e0e49d443a5285877e0fb2941c6e505f5499e1de83eca4c34984933526f82c63bd2535c9470f32255a41ac3db24dd1f3e3e7883485c30b3c17049ad94d626b2940c6f70e3e1e0293fc8d710e549f6042818f01de15ac0c6895b07a61e5449b527b810a020c93d8e4f0296390293dc161028e39e293cc21300be497a920c0bb010a020c92080850106054c09f81571de949de16983a9067e1b9417c527591be230292fc33b0dda497a40bc8b9102d49ce205830f055949c6042856b031d49be042926d85aa1cac1b54eff9dfe3ca40a28eeaa4d7020c14d808300460044330820b052949a6332876aa4cf295c3cf8aa6a0672154462c8c7118928365068aa70f1a2a8a506c7990f262b1a4cfc947133e099401180210022081450680db03be40ca932c1a712e1498e3e688ca85fb0b4c17e52618f261e5452152398cfe0ac2835c08505aa48e2819c085010640cc83581471e2d497e11e870724bb205c45c88c8a4b7199414d52598cca1d9a92bc65d0ecd49564cf87991359494e38382df24a320b4461524fa49e2a8c3cd8a42a49f1e643cf8a52a49b272c3cc89d8a49703bc1f0818ca49303bc0c9c3d30319063e0c7831d032549069208161248f052c773522d8f222b0a909c6e10cba173c35a87649353484c4d4522b87c248aa50bc953142e0214923839306f248b2923c953142e021404180210022245406d80bd1dbe4086810814f208949163728768a4871f3c42b5241810a020c785902f028e419291fd08d1eea050486d523d8b5e173a91dc8c70fe948e61e78362a457021407c922aa46f016c08752358dea1b7c1a2870c8fe7235c3f952338b5e17ba606c309181a0fb2918c853105b235c41648378e561e123e8c7d1106e0c2244ec8df113948be113867b0be1407636c870c9cdf056c80e4a6b80be29aa734c6e905f539460428e511cde05f473447f7829e050481747cd8f9a1fda916cabf06d228c2915c56d032d48a63928764a44f0b5437b872b0d810bde16982f685f70b4c17d52258106008c008820b04120eb414d5223a28e1ce48a04e9b9cb63a2c1538e9aa443053c73852158106485490fd21f22260a24790521f84e209cc79f521d957e2b0c3c88a4ea437020c8898f2124330a2c8835217878a096c38d835985a20d624d4caad1352008c008820913aa078415c9215810643be8778f1504f24372909c0830046004414d829904160e9c1d68a4f24231e7455f520f85320e9c1054a679352017c533520d88e209e431c865085671c7c3c142b185620c6c1594ad9869a483256acad909fa2b52906c0f3024d1fbe45987eea417129c265476d8a3e04e217ac2d305e91dae3b686a50ed50da616a872506d1482637a86db23c5481e16a8362a40b1bd49024999933e26a427e8998a38f0efc1fa8309181b471c42845d98dea30322e9c6f9044616dc2f6440d8d4a1adc264412b8ba61a9c2ec412382560c440914409881a0c342045205869e1b7438852038dce173a900c7b307aa1e128ffc34d04ad47f602191baa3f7049c8f9c08323e52286094818b064d1f2e3e588a0a3f3020c148847d0086023a8fbc31b080d47d623d91f3808202328f8c34b0e2547be208842aa3db1bd48f5c34f0e2547965618a9f0f2e293a267d1e5063a1e1a263c4c70d52133a8f4c6a50d6e1312413c8b9104d479e1a682d901da46c28f2c6f709be1adc3c04259843e17c2129c253061e09628f1c34f0e21477e07780ed0ae211940164aeba3be2bac57784e715e1478606b84ca981f0d443894c0d86a21c42601cc03181e30542738c089807300c60684eb1809300e27884fd1805477e5728aed09d62b9a572c4f109fa2b928eec2270b5e17b28edc6db0e1546ee04191ba84bf020412f51d9919e206a8ebc53b23ab1f84441c8b31105474e08c80da903b234440e47e58fca20728e8c63b0542097a8e7c6d90e1d216e467885aa39b203446887d4a397007400a8072a39318e432751c791be20da8e2c7e30f9622a432751c39036233c3ed51c1849601ca8d9c3e10e3e46ca8dfc117064d1fee46787fa8fcb23443f251bd9152223c3f151bb88ee023a407c8bf101d46e6181830707e146de29786cf0e85225e44c889686e30ef4168825b06e20d628dac4a309ad46ce37b856b0f4e1e128d8c6f9043e0c9a8d7c3db0e560d9a8d6c34d01e613842ef812709220144036842aa357089c2f951a9843e17b2574c4fd0a1213c45744d2d86560b3c0f2838305bd2ba65748d2d0bbf03cc26f41f58b5a177a0f5c1eb03ea00b2380c6ed0e01) (q (ReplayFast.packedGroup 6 0x96c4fe491d81063cc47e991070d261a3414d9139056244ec13c891c94870f8c200906b0106280451dc693053528064ba893306fe24a24bac381072a26ea4afc921012624b248ec2a713650f8e1f187c707c625d40da8de71f56426c8a5891d24e6257c50089871316259c3c682a7130642d434591f0940306d47d5914b1bce021482e817d012642bc50089fd0b2e1e3485689f90e721c4c34890b292bf06d47d5808312be3c024bac1b51f56020c78083d50f66102c4afc5830ef7025c73d43e3836a3eac042905d01063c041f1817d215e23fc04b8e7b0b064b8a1f1c1b51bce3eac0418f0108ca115422e80971cf6128421e90ab21520f8c4bd858325c623fc857857b09a642b44bc8549094e13722c1c01100320d241a3806e87c702140c788ff12ea4b8a0dac77b12be160c0cc83e3147624744bd81b5124128ee3de858287c71dec1f1846508aa4b7c4ab477b92be160c1f1819914761dec4c3859d123928ee4af858303321efc48e840924e60eac1cf896725c2258c12d896e91ff119422e8575256e15ba3bdc3e3033202140c7877a91bb49d446e48a591a22292450ca5713ca293c51d8a4b0cd617f48b445838b06228452181b3128d22860df81b5126d160e8ef83e31142160c0dc89188b0722848ef88ff010a06640c789750b0649242ce914aa4931e2c8e781b92559473e37a91ce9143066447f808501de063418d8315063e477c4ba818f0b060f8c00880190b3a452c4509249158e1e5455f849f25b6303a924c085033223fc0c7859725ae16748a580ef031a0c7c215927d12a5477e0cc88ff010a49240c75167810a4b0247fc58311fe459c8ef897125a649262cb92d7126d477e8a583e30352262c4c3879513061bd421592bca2cf23fc8a5858308ca11742ba92d312f625c43cb898a91ff160c232845d11fe15d496992bf12e123fe2ce85a325a64b5c490477ba5a6261a2c1c3e3033202142c187a50f5e294c55181ad2566492c4c345838b064ba40cc9271257a23fc0d189708b0706642c192712545160e8a5876f0332160c2c591df22ce49922c1d1df148510ae1a891ce87c70f8c2c192491486477c2c183e32492290c0cc877b0e66119404280250032117455392c90f22063c4ba80ef031a452c2b7831f063610aa924c1990ef6021495a87b124924b262c183e308ca11744bd857525a54ad63bd834903324b222c1c77b0332160c95a83492593102c1ea92e4a56b06643bd858322961e743c791670b1649969648970a2cf0214077891d031a0f8452b45838ef60f8c399819908ca0214012801908ba160c0c7897501de063418f831b0efa0f4c2b7842b8f921a3434a81290e221aa435384e10bda10f421549078b5e480a2c1c3e308ba1194483857503561a3497082b112ce45642c19167054e3f72483c1ab07c6477c3d889708ef70f8c95a877b245649943d88907256a0f8c3bd922b24ca0f540cc914b08161e642c5834b2592260a483d2b507c61dec915890b034625ea47cd1111fbe0a9c8b4477ba56a0f8c3998199010a4b9c1f0818d06420ab447c890b150e27b44838a430ef624743d6915909f22a7a483c3e323be4ad247cd2b525ce06641f187330376241c8ef83e1010a063419082ad11f223fc3bd891d0f5a456427889148ef725d4042818f0dee1dec8a5891d25a21a2c38952e787c6119422e857125cd4ad61f1819908ca021422e92b50ade063c969897912f623c44c584f30aae454a95ad2b507c60664232845d256e15d49735159a2163f641539158a56f02141e980f903194ad61f187330332119422a808508ba49940c789750ade1bec07c92b50f921a5438886dd0a924b5c4a381bf126d4ad637d8025003211748a591e525961c4c35484e10876185c2155265a4ca290c95a890aa4cb499495b88fea4cb06f493252eb8c564b3a974d1df148606ec47f52e7833202140c792d312f606ec47852e587c60664232845d229624742ba92d312f61e3c4c552e387aa1ec420552df8a9e4b5a964c0851fb205cc83943e387c6257e04280831faa05cc04c8eec87c74b240cc92df07c625c48a5873308ca11544af840b063a0c7c1ea898b0f1a260c49081af25ae23c42a8870f098604924afc083002200641a4834711e2257c037805b1c8a026472d527387a249ca970c0831f8e026479052dfa5920f8c2ce92d30f8e25c296bc08501064b5c776815b20e90d6e168812f06b54b76168835aa5930664042818f0b3a06644ba8085031e49c41f1914b123a295c3c68a4f0dea452c2cb87130d22488a4bac08506220c340c6491d810a4b221f1c19907c6452c3c8879b12ea49c456186f5033249c40088019093e06e448e80ef06a2303c09492db8c5601ca4bac3e322961e6c3c881a9002200644c58983093e48e437b92bd12ea259c607862b0d16257c039805f1d350f8e04281990b3a063c1f192a2a5b30ef41e1896f106a262a96bc141028a3ce296ac8df11b94b4e04292d320ee05cc7ee52d3810a05d40bb8f98a5a3493c52752cf8dea0d3c38641338a2e05f409952cd863a102a965c70f23c94b261e9840b062206328f5c62f23d54b1e25384e0a58b004401081d10752036a961c50911e94b061ee82ad064206328efc199010a009401180110032117495f818f0ada0f840c691df037206fc48552bf835206fc4bd52bd8352) (ReplayFast.packedGroup 6 0x22a2bbc88f115115ce2bb84590ae519f622d84630ae119de33e867708d120be07a84de8feb1bdc1ed88368f0b1bdc3c2477b874a1c943b34363810a0b541b1470f836a020c008802112ce267c38782e901b6046c08e8f010ef63eaa387c7f50e1e20bc4b589830f820f8c3fa81b512ea119422a808310ad25ae38787f512ea0f8c0da846508aa020c52988578a9e0734521482f8e1e1fd44ba83e30dfa25ac4178971025e294c42b8a2092d71c3c3fa897507c6261c0978a53146a215e41a87c8905f1c3c3c5896706da06d419b83f710ae216446d8855118e20bc37e87f5133e02ec4ba83e30d8a0b844b788350f92294c4b5898b05da0e8438b89630e82192490a4a53836a020c5298fab148605f42cc90ae94a716842d38a53029e3f6c0be915a94a7020c76389ad82fa3cea4b7c70f0f161fd44cf897512ce0db41f181b501060ed41d982ed053219243a387410a5a053c299871b14863b1c514896f02fa168479d470f8fea25d41f1914b0e1e283409788a1106a28844d4ca350f3628c2450d21d135a294c3c68a568e1f267c4b3801100421bd438782f10dba038a3fac967133e0f8c04181b512ea26a45218a6b1bce0bb43fa83d9076a0a6434983e312ce1fd41ec83b5133e020c0da89751352290c5358de705da0a641f083dd06360c7c17880110042452c4af92cb0386037424f86910d0e131435d85ed114226b49168abe935b1e543cd8ac68feb259c4cf83e3010606d44ba89a9148629ac6f382f105da02ec1b68085004a006422e819701ce0c8419280f902260ab474783b505322b0c8a5895f1496127c3488687085209443c385f111424ac4956833507da215446387f5020e26b43cd8a669587259c4cf83e3010606d44ba89a9148629ac6f382ed1d1e2b0c1da4e8f87c6259c4cf8083036a25d44d48a4314d6379c169808506d600840088197022647a406e4e0d854a471a6f3c085002200841d980db07b2044c0cb4a6b810606d44ba89a91486267c4b383e3010a062c53586ab0d4a0bc41b583b294d729ac37a87110d2a1c3a535c083036a25d44d48a4307c6379c535914a9bcf020c4cf896707c616843e48835076a0ecc1768ac38d260a62535c59f14974b449279211153d290e780814f215926a623284550a9e165c22a84650a9e02142d2818e933f25d40da846508aa020c4d48f011dba052c4cf8f3894771adc35284ca942f0c441868196941b25c44c3879b130526a64ba81b508ca11540a78147207e267c8134975836a119422a808501064174776897520ee26a480f816120ea27b62cd854e935302144ba907701063bb47cc81b520ba0f8c04b8e710232167c0e84975810602147768f99036a41744b383e300220064010855512ea41d40b0901f012e39c408c80710392036c037844105d20bb412883210636065a438c871089525d604281b520ba119422a899e92cf06d42328455010a25d482e899f12cd25d60da808312ea3c040a690a492eb1154232808312ea267e2d2854e86c70f641b1497592ea05440a78f3092eb3ce40a6913492cf02140418a3a92bf1bd4387491d937604bc4b1491986ae0534499490b8dea47aa1f1c91d22960f8c232845508ba24644b3895f0942242c0e0854f1436292c4ba8983153e290c3c78093158648e44fc4975810a1e64506897b106a48e451489ed025e024c7cc490b923a452c48c895f08ba11542508a1b1216259c1f184650a9e072c1e98a4b14d641ac203833f068e49ac50b8975249a1e644cf490b88aa1174250868b08821a443168621056226a43cc9255121627b46b3c05b1d3526a654f89a913f129ae0428a6b20ea41cc83c85330dfe2a7a535c0110042053c0a3915122ba40fc37f80db074e02244ea4a4b94d6254a521c0851f323f6c7ec814f0b0a251a50dc6f51c19257e4b38919123a0f8c2d281c7038a004400c849f00e2257c4fecfdb012e3a5a4afc011003201c48a580850e72257c7cc8e5b029e23b402e893a92bf02144fe895f012e48824fec2b10d0e025c74c4967923224748a583e3010a020c00880211dda3b1c79089fd0b3e16940e381c51e763ce40be873d0e7224847988f3f02963b7406d839b074e25bc4b1825b0d0e0ac44b349fd923224748a580831e423b1c23284550a9e3ce439c8f3f0d0e0ac47a082a713da14cc4964919923a452c2328455010624644fe8aa30a9e3ce42c28f3693fb020c76380851dda0f8c2cf81c51e7605f44c3491994860f8c0428011004227f40e381c512ae24644c3808913b20e741d38a351436036c09780bd203d27f6521891d08aa11742508de713fa119422a89570a9e053c7ed49fd9bce0f8c1ff914b012e292c6b389fd157d359e6b38e0d8c5247c2525cde7229611044fe8abf0e271bd438949fd95460f8c2328455141a48e44fe8093130e07044ab854f1232053c2849150948724748a584550106117452184a120de38347988fd3012e3a3c220913323e2292c89b506fa0d628d4042808320de3bb41ab8f20a0df115422e8a43094224746f3814d12ad379e8a580851bae3e6404b8e71088241cc8f8907914971bfc55f4a43a0d628d41f18085010616940e28957130e04bc51dd06f1dda059483a491d87c6100448e8a430106292c51d89d894970f8c200906b123a290c5258a34949f024c12d8fc694971a4c346921b0562))) (q (q (ReplayFast.packedGroup 6 0x193c433c57710cd21ae42f886aa61b07fc17b530b853e097e31c825ea6131ce42c4853ea60f0cc438153058a9e152c37187210d811cae39583db0f054c0e1ec813c8fcb0a9c3f253019106112a97fc4fb09ce10723fec85f0ff94bf607c84e2849b091412652fb8dc2174297cc4851075221e1a182f88fe3031c3f88886a5ef12bc27052f5816204f2979c469027a1cb41b252f18a321522977c0b309b212c246ac1f1005921de31d825e89af120446a44bd8946135c25e927f10ed4bb608e91aea5d3007410552e7822a0c9a972c055064d4b86319864ea5bf0d0c09445e38926178a96dc57d0a6d4b6601d808ca5af1fbc3f052d38dbe4a4a968c4d308354b2e1a38250a59307b401652c781b61bac06e52c18b4e153a20dc4810bba106a95fc6410c7e1b0295ec0db01ba1bac17b52b7830e04e295ac0ad028e04ca959c27115c94ab642f8880a54b134c20e4ae58c76074c57252a38dfe16046a148698c7621a294ec60316314a4e1a2895e81cb009c10440df81ca004c06f50b38eba1d3489a90b30d814a2e1eb884ea50f19bc45688af103a217c3798007800e107a93ec5af0bd949d625384dea37f047c8df45398a2614e2939c5850dfe34d2932c563111a2182305c60f03c2182a3e9c85b0fa5495602880708fcb02543f2825ea4a711ec048524f808246ea925c46d0e721952924c01b00e148ce0e9825e8a7315ec29c522f80a200b28f0c81d00fa18e414f8869001a097a8e8c86f110121c6438825ea35b46bc0374871904621c27a0c6ef0d42238a572c2a704bd2afe41f885291d3075401648e7908e239a46fc161006a022a46bc515015a04d246ac5dd083d234620f866f119f22d443148c7816204e245fc1191e81046e089811b064d22f605880dc9177009c06d45e38bc647ba41bc07b106d22e625391ac91671b2c92948998f16257a43ac4eb10e91dfe24a877e826701fc09947f7828e1fda42cc6eb23c1133e37b84ce8eef1424572425d81020972131c08104c507d637881f48bc31bc42f0426181020982379c08123a1135e37984d68e0b1bb438247098dda1c22381c6ed0e051c1e37687068ddf1bbc3bb47738dde1dca3bcc6ef0ef11dd63778774826b01fc09a441b881e106a20fc40f083d0b9616782e485bf0b3c16f42e3859e0b8a04ac07d01291076207841c811701ec045484f85aa2afa423c859108d206642c8818900b216440247f990b21fe2350c8c70d410c2646383089047213c4114813909e204a3ffc84f0ffd1fc642787f08fd3213c3f4486991a221a2406c8d11019200e44c8802913722e444d488f91ae22ea444c8d711a920fe46b883e9003235c400480791be201a43dc88f11d121e6459887a90df22fc43c485f917e217a41dc8cf107521b646788888d4322f4350444b90da112a435c86b089521a6434844a90cf21bc225483b90ce112a184c83b061120e641c8308a45b02140c7442b8dea10aa50dc7c31435488637c929ca43b1be4952482f895e20ba159c6f70565486e1a79292a4231be491752098df248ca900c7b1250d47c637b92008edb02143b651db8dea476a8f1c6f523e1477637a91e2a3571be48ee42598df2096209dc085027504de0428136827b021409e442f882210ba3c0c6f70f010dae16a836a8f131bdc3c447838dee1e0a09cc085027112c620984b08123020c04847118dea1c42386c6f50e191c2e37a870a8f0f1bdc3c340b985b202e217cc2d305f117be37c85eea3531be48d545f38df217ca2f5c6f90bd534b636a8d2c92eb1be48d445ed8df217b22f8c6f90be110a620884288b7710542dd41db85ae076a047c083011d0236041808c8bbf1bec2ef44dd8df61372272c6fb09c9137e37d84de89c71bec27146b38d6625d28fac7b5251547ae1e092d88c4f189c90448b191622236459888ca26b147489a51df889a11642a548b5911e22d28e2c07b0c7209e441b51af809a013c1935169810611ec046513b8c6619c23ecc4950a32166c2b8420f810611ec01d808c80f3213c3ec407780ee003c03c42078e7e14ea00ac20f002a081a89bc34101b544d628d86c0849b0934193505fa0be3c0c77781451e91417e82f814102b641fa82fd0bb029e417a852c28521491f7646887dca16b07dc12950b3882611a2854d16f0e7245e2852c26d1e45426e16a91aea0ef291452c879314a141be28c854a9ccf02947334ef7a0de3dcc0a88ef6a0df05340b2908aa04f1ca43c24fd38e7e19427a0c03d00dd0d9e16a83d906cd3b9e77381590286057477a4ee79e8205940a88ee69e833c2c0a69064981f1bd46074f3185aa0d9a1b2c2d506c9138637d84e0917722ec35048099132202274dc08323e93a662b786fb01f213823f6c8bf0fd92256462889493db14644f64e8f807601ca439c6fb258d1fce3f988729bcf11cc2d284a0958f00a4234477f8efe15d2561c03f023e091c03c4abf8e4a0d92535c4150d81299e1a4840494af15f429d4a53823201c2426c043052d20a6459884c9037206c467882890ff234443f499f8dc61d9a4c3c08501621db24c1c6fb0dee15ba4bac3170d7a17b23a5c74b0eaa1b024b7c5771109100e1fe8403064d25ae16c82d70059259e8de86509153223c4548650885b10448d8832723de10b410c845d092200b425784de90af01cc038834d024920de2388035238a) (ReplayFast.packedGroup 6 0x4fcc8a953f5893e01ca9f9c147029e41529f6c46508aa16942a792770399454e81693ef12423a540be809b0b3e454a736d02d022e4fbc9f68147012e39b29f6c0ef205a045c9f789211d2a05f404b859f1d6940b69f78343024a0c7419080ef27da4a0c156902d1f66029c7ec5283a13e4fc47e6502da7e240b4855814725054fc60a0817312414fb604292131f394a0e14f892ca42702648315073813641ca8e2c0991f9905d68e28fb302ea402a8e2c17d02e6434a8abc44100da4fca74ac94700223a5281ec279201b11c40454f6f82963bca74ad3f108aa0214041802308ba0d0c2508e9500da11049f984c7230e2a04372928305f20eb410485bd242619742e7868d0f4a16bc158900d1ede3b8c779814b27d9403681e809b1f1e3f348e2900ca07b40f48859157238b05848e24a81a7ea14c42998a80a7eb24fc2978956a7e7119422a80230686152c2a786eb0c9a132c17c86bb075a4e0c10453f182323a529f7c0831e9d3a560418e951c9a3b3c04f8f369d2b3a5404b80a51fb13a56730809b1d2925e62ab855b12f14fb6496894f0cd6256a759c0831d663d9c04b9008a7d710442099388a4c30d2c3d69260a7d31b742ec53e78efa062c2ba48b18ce622c42b053e5981e47b403b53e3843e09429e5d3cb1d56451c7fc809b25ca3d5a9f0c90b181e01ba9efc0710c5a01ba379c1d30de54f763b086c0a7b7146424693da84930b9c1248204a7b7165c2ba53cba796451a9eac04327a94f660219372a7af118434053d5851a023a9e9c04301194f461a691fb0642093a9e7c59f09414f363de81d0a797027c7fc53c986860bd29e3c05100e54f1602584d6a787188409553c188c200b29dfc2870115448e8918f5704ea45d23b6c0b1118e149c3b693bda58e131406e401d803a174c8f7441f8902107a9ddc7710b02355a9dcc7711aad4ede33788b7904622da9dac48b087a4ece02891eea76316bc2f553af8dfe340a9d6cf57275711dc04847d38fa601829d4c03b23754e9e1ab8151026902d605a818302714e961a082f4a7470bb410253a184820754102539f8b9a172436042e386620b8a9cec48b08854e6e39f863312cd4e661a180d7024d2b1e10a85e18b5a17821b0c0850a520d84563539788ea1d8c2d286670a9e17342e49134a72b082400a81d705de1b029c9c47d052602429c8c47908c619642a8441f8092107a8d5c59709412ffe1e882ae90af184c8d5432f887a01c421480f310ad0c0e22884a082230cbc5ff410982220c0c084538f86621c12972c47725b1014e02992e4a71b11cc2a5538b846e4974383538981e61382186c31d061a04a2563cac702794e1e1ec8364a5d34ba403753858b4a152a20ec48308394e0e3b187610b9d4e0628186c90e094dd62a286e30ec94c4e2b583e10f0d4c3e7e08ff90b863fda90cc47b011d45f6270931309bd44b606a80cf005930be1458c2ea227444c896828b2231444e13c827522f9343e13a828115e2444a622d3751e6930c6144827921bd30be13a828721c930b66168c4518620dbc6204c2d985a30cc1bd8c2e985b0dd41c38c2c9a1702049874af184f2486225ec55909792b7681d814920e1195607781968c9b035c56e40f1886a460a076c0f101da00b2222c64d088a1952577c75b0a992bb62e18f5495c303d40164adf89a6170c6854add8dd60bea283c50715ba2bb456f84f115c12bb627c84f31a292b762838d0915ba1424687450795e2141c576850515dd141e28585071a852bc627784f509ee2bc2449d2d511250806100812aa38f0afc10991c6a6ff012c2418094a60f1b2c983537d8da20e4c17087470f9e236a9bdc83d11a53a4e02580471d254de602280daa6ef02bc06d4aeb8b8637d23bbcaeb0eee4ddc27984ed1a694dde69784ff1a851dde281877709f234aa30ac61524114dd679d84d31e6d154e14286508a9b15342288552a6e711dc046537181ee03bc0385329827a4ca409c536f802602324b3c47112ce022a9b6c4d3083b012c20e536b88ea12829b4c4b90a714d9e21e84a0a6cb10040e853638fb6022a9b0c30f024d4d7e23b91f2a6bb047417480daa6b708542fd823aa6b30814104861f24694d5e3c38781061a1a944af53558c5e47729a9c6c70e014d4633d82270bd94d3e292813aa69b159c8f886b70bbd4d2e016896b04420c9a9a4c7210e4611a29a3c65f0c42173a3bac3cb0ee9178e21f80510bc54d1623d854a8f4f1c7c3d38764a6871b2c38353418e3a4b7299fc6cf0a6a1d0a99ec7170ee94cee3d283df0cfe0aca931c6c90a06042c9318704a67319e43c3533787820fc299ac6770f05347635186b10995346e27e870497ff03040854bfd8cc6151c3b54bfb9a362ffc5fe85f717f5346e68e86050bfe346a68ecd210bf63472999c3c120671e6c19b870520660fc2998c71f0f09295e2898a56a65f146424a8468a633103c98c460d8c1a1f2c431478987c21e22996c83b1146194233ec45b0cfa15bc1f08782a657205c4185303a606231a994c3d9109d4c9e28f854aa64b118c2a540418082023a991c51f02794c86399854e8897112c29bc8830a6d4c7e0c388c6a56f149495b531d8512446a98dc1870399204e40988aaa633135c319886aa62f074c0f453158b32153a989c49123dd4c462928194a61b1ba49864869890221a2987c63904da)) (q (ReplayFast.packedGroup 6 0x3bcc1aa88ed054a255c0b98f47074e24dc1d08933077a40cc4a983450dbe1c444af8f37053e24b434482b082e702141b683571cda24cc49288350e6e481c1b1833912b624dc1eb89210f2224b40b981791c190a9604a8da1010602147598ef31e4e4a847c7893306ae3d1a04ac083010a3acc7798095054a0ba41d492771e8e050c0a88f0915023d9a174c2a5012a020c0428eb31de60d54174814303a23c22174d2a11b42020c0428eb31de60d547a383ad11ea272c4df89bb066a06dc84a812f077a3dc41f889630eb621544288f6724764b540a585310216271407380e9138e48ac25389dd09be155488b42a5812a3684759835501060a942b28f4705d20eb478488f5036226fa2b2c095010602147598ef306aa0044010814902a23b8c7e18f6685d34a846d08083010a3acc7798f47075a26ec0978963236625c43c592d3253d0a9604a8083010a3acc7798355002200841d492771e8e03740a885451ecd025604180851d663bcc1748095028605448ab409591321e2c96982e91b42020c0428eb31de63b3c1aa8f47012a3c240b982a5114249c450642a5874e06bc47a409581063acc7a382e91b42021477980950e6e0e9c0e2891c812b06640418eb311321e2c96982e9010a3bcc1aa88a1106a48e446b92b1135204bc5068095066a0cdc48a40958ede15e404180851de63b3c7938d9d1b3e006422e8171262615ac91583e10cf23da40cb842f090e145c2b280e71eba224402587e9012a0a7c1528c0c91af1e2c96988a12472020c7598ecf1e4e235c4f2489985d2020c0428eb31de63dc444c8f47149616a447849718b523dc2478c083010a3acc7798ecf06aa3c240a281731ece454c9168971036223c2525c0831d6602147798f7111323d1c6d083550e6e1f141d3840113b223d44ea89bb1e120cf4362871b028a1c143a18889118522660a181511e12169c7b342e9810602147598ef308ca11542a78f67029605440a285891dc63d1c78486eb05d23acc0418da106aa22649b28f709133226475a8a4a9b433acc0418f271b423db41368f36a2af3c242d28f669b43471475980831e4e3cdc1338f1b05ce0bbc6d087111ed71a3c4af4da181063acc7938ecf1e6e0a7c8e291571dc602147798da124ee1d643b18f711ece052c49b8953125a1e5491c895a9b433acc0418f271e6e099c78d8ecf053e455c132846708aa199c86b85cb0b923dac6d08953125a24949a8894f8bfe253a6d0c0831d663c9c79b82671e36099423391c522ae3b8c0428ef31b420b4c09f814b1e124e5c7b351c581063acc7938f4704d23cda8abc0831d663c9c79b826704d23c6c1768f46a20309c413c9100a0671b148194eb5874e0ea475a515388ca11543ad9314a2671d6c2a751178e3a1bba843c177210d435e1a086e903f60bea85cd0b904d609d489950b9a2160a0488b509f8e3a156c377502d8dbe40b284ac78b0f3a1e7c4ec89d50dca4a4a839c34505f140b61a28710a0170d1436f82f69f87151406e4f8f875a24a275ad24d13a93ace73b8ff09d2b074c0f34e77813644fa736c08303e60a52706c29f1c192a061aa833f08ca11542a792c503960f4c53ac7bd080d1cde1cd906a8b132a04551853514e90d5604280830b123e747799213010602142c48ef31f3a0d5408c8e6c8b134fbc74a8e770b120d5406b814f0e6e04647308eb28e6f02140c7873721a13a5673b858901de0d5406b8085127e3a540c7818d1f1e1cdc1f083d312ae43444ad89370a5e1e444a3859d21ad3a560e18e949cef1624077835501ae02140cc818f031a0f7439b8e77238a02648048589010a03bc0cc818d07a60d541ee83e101ae063c39b8e77028224dc4ad80991d6a255c5408791128e16748074e7781063c9c7678f67028a24b446bc29f1e6d1cde23284550b2e152a2c4c35501ae119422a80831cee1cdc2c48f271d9e05cc4908143028a3d1c7b382ed0aa23c6c3b183ad1eda09cc4b145898e6e235c73b858906aa0d0c941814127e224840ba85970b3a40248078eb512ae1cf47f282f105da257c7e1895304e21e6c8054eb586aa4a8449983571fca0bb41d68eb51f851cde46b8e770b120d5406b846508aa020c784909f0e6e05340a790b921a20bb42cb8551212a05d41d6827112c51cde46b909f01063c2473b858906aa0d0c49081750b2e167486890d71f1e255c39e873721720bc4176895f212a254c1389333201724a41d389369f1f427c0418f091f1e0d522c4c35501ae119422a80830a961624784909f21a2053c4a38a811f1f4a84499835721720bb41d690951d6b09c4494458988ca11542a580830b123b3c7b38173028a24822c4c46508aa152c22e814127e2251c4909009035a16245408175126e403c3d485749cef02147ce80831de6484c46bc355010a020c08c88d71f3a3bcc736c0971ced235e9f7835501ae398408c8eb311ae053c74a89210b3e3f640be80971d69398623284552709235e04d80a51cc11fae1eb920686ab02141aa8f9d20e64fba1aad02d27de39b47c781471d2a070c7368f8f27de051c07e82db006a02b406287ed11021fbc3f087eb0ff63f348168e9527da16a42cf81c72012403c805851508de235c46f8a57274e0d541328733076a3f92736d02d27de0d0c22a801108ba39b4093915303863a54250915727e5454e81693ef27da) (ReplayFast.packedGroup 6 0x11ec993494b80fa012c21993189267129c26e490f8a264be247cc48d279d23c61d2928a91d70ddc928930691d302c409b48a188220154474489188fe4a923fdc0f302491fae38d87428f9f1b5417047799dce417a344c6eb01ae221a342c46508ba23fc0e085748d071b1c302857986761c0a2afc33d27010da6042839f06d10d161e4909e821703a40854339a03e053c76e42e98dba4d52098c1310d260ba42bc8aac85d30ba4098846708aa0ce45588667068a157c5168683148e1a1c34982b113e20b044d19201068e39b455a840714221e341e9837b12fe024c7f646838d0e1a222afd06b0fd6291c16189f0868b2ac41f18a470f36159219cc2e9026219944e783450abe291c3de914b0d221a1c19c82b1217227c437f88f88abf19944e783450abe1596349914a85d304c41748779155a1a14147866515621f3c523879b0aca452c34182c3059627c495789a28f9f1994558868506da19241f1839d074e28b44a58a110d0e0cc436282b113e20b044d183470f9e1e343cc8ab515320f543c3859f25c51f3e1e2871b0e82236446992bb107a0b841ac80bb053e23c2342c64908ca11543c5875915621a142b28a470f8e0e9c200894b0a9e2a6450892410a660cc49be4779826215e43ac87c30d0a291c2b2c6890ac915e62bc87378c5647b22bcc0110032268c2bc806f12e201ca2bcc1310d221a1c8f18c0f0562291c48789f10596359a174c13108ce115433387590ebe0ba455686910e150ba64e783450262119c22a86670eb2452c041855f148e0e7c4a58a2d01123c8419c825b0d060ba22afc3450f3e1e5454c8ab5106a48e48d98a2d13e2293c4bf44fb81263f1a1bbc6cb05bd0b9619f82618dca0bda0dac7b90696473a098c2610af20b9452388eb010a06d4161868913e219fc10d9167055a2ad44bf83d7035228b41bb92ab01363eec7d48f951f6e11c4098855f1a150dde130857905ca291c0da82c313e21a2433f8ab504360ab41eb8a2d0e3a459c8f5866901061cdc1bb829b06da1fec508832b0aaa1de4470868d105a1f3c16f41b581061cdc1bb829905ca291c04281b521563c0482e8fab012e39ec12584fb153222844bf91eb02fa22442ce90ae914306d491691670b3a27c41df889086ef008c00883768ff709842bc82e5148e020c0ee82990ff60b244e742e58e6e008c00882e506ef273c106834524290b9639b837706da4a6c4f883471422020c1d5839d05322ac41f18a2d1296077438d83c525c62ad4172882b107a4b541ac92dd054204bc3bc897f0aaa48b2172cab10da2252c232845505be0b941989241155a1544315920486ef4a6c4f8808320d628b414d8a110106008c00889cf041a096c1bb90df263a3c8a39bc3411142291c94d89f112661cdc4bf83d3080924ce1d383a9139e252c1a2870e9143020c45089cf03e60a62450c94b1142020c1a280891e0122860d9894a8af322844998579148d25c63148c0e9267020c011801112e2082c1d3829a8e6f1cdc5168093126602147d48fad06ae3e524b8c0830531256e049819d025e3e52499c19d129524861398f1089f713ec530806d121e142427f892089f7141427d8921955a481453c491d8a122456365938e91eb1b6438548f1810a020c7d28ed7028e3e4a2bcc9a3059615e2476c08305351fae04287ea91af3cbc7c182731e3d226638d92dc8aff1e44152c7170ddd098644c8a4704c2167c0e2894b12fe15fc4e7834501120a922bfc899148e09840e2897f038e16942cf890f1296020c00880190042127c530807105360a6402e83a726f249ec72842619132291c1308455010611742508a1b155a235c14d829908020eac2bf83e291af273c1a288a10c5a1a5c3de83e29143273c1a280230022082490a489984c20ac44f883bf04c21a24011801122b21fec44c85790411226613086890ff607740cc84550106008c008845d11321e2c2d48695153212844508a11041a0cac14d83f506da215495d82df0d861b2c8ee8aac9143228455686df23b9228627884fd0a122a2c53c890f01ae01b456c48998332452c44892d3155a1e6c3ca879f15622ad454c859f250122463fd81dd0106008c0088a1106561f3c106829b06da0fb491882de8ff7020c90a8299139d1f3e36186cb25d62ab2344c2c305d30ac44f842618332020c34682e904c20a6c14c836d03ba1a2c1aa8aad0afe291c19b82c3059627c44d1923903e62ad450883c30f2a1b2c16f923107e115fe0ee836d08ca11540118011074e0eac1ce894b1422082c5588a2d0da20cc494d871b05be27c441583c5107a4b741ac812f053e25fc0e28a990a9e1e64299901684c30ba4346819904c11036206937484c3020c345829b05320db40ee8355155a15e40f98a1106621b2c16f882d10a6252c38783ab04c2291c9338a2c8af3020c14c92250acb1c3c4a543558046004496991ed04150ba604189cf05d23ccc1a2c2bd05920b1c4f88a472536268a19cc0831e7a452c37f8f3685d3273c044894a854b02140418ec7135a3bb2130c085074a0da212ec2731e3505e638b83c3105620b43e792d510a6236c37783f10afe1d0a0b9d1d90ff6098412e8449001204d204acda1010602147598ef31d9e3c9c6ce8d9f06aa025449488ed054a255c0b98f47074e24dc0dc80951b4224a40418eb31b3e36747938ecf010a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c38986a7061e17b2143c287050209f48784287a2620a1c8734115898e02c408e8085263a4e748f4803f235e12a406b8115064e455c0ea820b005a1b9c4d644a9898e02c48f492c721461314254921aa63b1a8c98e4dd9829e37628b7c4b922dd3e160a6815f1f09441e1438271220d4f762be85811ecd3bbe02282ed0419394e04d80a51ca52f967a48edf02963bba5ebd3dd17ae0af45f253dd85820b1c61253cf8c7e16ea9b0c32126c1208e38e83588fff12bc07a80b880131ffc4118008a3a700f416982d923a54f1e35586bf05a60b649dfc4c501c54ee63b1854ca76f0b5c1698043052208129d3c2a71bfd18f631e8479265d382613388109c0309b44084b558da205e60bc82de959b2b3415082a31b612b6e034806300592b366e5829f1c11069e13d82671c0106860d081a703362d520d0cadb03422b329d1c4490a794e8640781e6a45f020c01d82d705b21044917539d8d561afc262490f921e1f6a175c47105160baa9cdd2750aa116d62da85eca72f055c7a842cf89e20b3a2e9c2592762174c104536d82824202525c4590aa122ee45d8a4aa4370d9409e48af8686486a306c47926d9107e2ee84370466170c306841e8fa710dc02482330fa6135a29fc33b046d097e0b1873f0a7d001e31984810cde22b4457881d10be001c12f460f8f96183a327c8130c9d4e460b088df271f47549b4538b806e4efa9c2c6650a9d4e0637f93b8a5a310cc96848778c764edc43b5317a09e4c5c823537d9372078c4e848378b8620da98bc43317f5438607984e2899f34642678d08a04b09e48704d8b9b163b8401c8f189b1700dc01a90349b0b09cc98b4d839b0a360c19348119b16362419347ef8fde20427f6c14720fd30c60ad8fec947730c451d91dea04340840a6816520494db63b18a80906f0a2431988368ea31d449ee4c3188b211348ef899f0a9d30be6188c2ea6cb130405980dca62311e42a550f5a62204f2617cc2f223609c487a45118b0a14429b1cb1116d217fc5b5535d830a0d7484f5355893e1dda214c051087a10a29a8c321061e0492631c051087a2842545d39d1516110a131c50309fe318a09ac42b036a0742004c1350012098a9a1c4d31a8f16043b88d46a683118c2a8506f8b2e41ba999c0b101b54cb6894827122094c7e08a91aca63b1ac426250958ec64252976c03d00e64bb403b5319a5a6257c36d820aa62b0b4c16b8204a5f310f49e352f184664c5a8e7d1cf12be1b742a8527185a649c2475c78d11d54bae295846885d71cec17552d786764e2a962c5d70c6135d6441853c9ae735d46b98326a563140c38352ab8b4a11cc2a752a582be022a950c1d101de0732535c4d314d510fe21f93c6a53704640e84ee782ca3b9a851c2ed21454a4e239859725e141660a3905926c54a2e0b0873912cd4a0e20a81d7005949ee11385f091271bbc449858ea4e30cfc19350e584fa09ac87252518086494282cc48520b1499e05984c4a4c7166c28c877ea2c345748a785dd22c1494614691baa49b1bec37b8572a4830a8431d81d310e148e612691bf00ed48c639f81510a7548b63d482b2a4371a2417c86e50a993f0e01f811f1f85485610d8250a4270f442034891809222428f5c02726f147863198481107547763e38408a1730a0c39f90b8a3b30f543c346518c7209b432851678a324c52175c6330ca1047608e82ea800300048b351c9870e23aa8e3c2d305ae082a8e2c31104a1470692882e2a2cf216c4484e6f8bba39ba8acc2d305ae1aac35e85cf0415455e1238241064d454e077832685d70bac9bc511787b20eca737c63b1cdd437e1418fd2a17709b48e446538c724c5c4098652a17318cc9964839907e20e2851c0b126f1427e28f813aa0b301fc82c5065a60a11a2737c2a10cdd1fde3fb8e6f02a605848324e6f8fee39bc81248d584062352072c01301c9426616982d70419425e28a814f0a75425623c93910ccd40a684a816502c240a284ad0bb02be40ba82fc6f9085d21de0e98876a0bb426413890a2a0b3145c41d4feda12e053c82c4fc3848e01ba7ddc4511f1f118c33345118dfe144222dc44d08b6199a427c3cf109d3da637482f69e3f1a9435a85d49e371bec07c83269e2311e43b189ec9de703bc092494b8902252a0bcc78f02f13b9e145939a9cf70ccc8e34e6d84da47822a9c4710aa5394619e926290d3020443448b98df622e2475c33111d50d568ed83549c1b16849f34da189064db2078c43901e1343e1b68d0e95e30a145784d1b807a4d72618c28b186122ce3648d1a859f0b3c4594a2d88fa28b21bbc33106ed367e01f93a08aff0f0c2bf4d9d8792445a563c5fb158d0b8e36582e29acf169c5774bfd8f762ff2685c33126852b661e4934091bf11bc46f4ab588f60102558c47b27a90b961d482e48f6f1edc215464d86861932556c0f310e520be37d882e95331b6c90d4a8b882211a2540c51f0a9d29e6125807694d7144c2b14a618dd2173a45ec03d023222f2529c48b087a379a527c5190b36152a525c0452745031696b80c4948f0d740c28136945b0a4c0474a11807a294a506c03f238127c61a8895e8853122c21449dd918a2102197c03b00a2122c19749cf901e207a4e3c0cd005915062a08468937f11a44d6c41314d526a636e870a9347103c289847f107525fe292931e92e3) (ReplayFast.packedGroup 6 0x50565a48b4f0f262d4a87ad0f5026d50465c18b4b06fe2ca2a07c22304522122a06cea9012e3fda92ec53f0d8a4974380452986860f3c29484049bd337a46c38da302ba364a6f4cde91c4605646f64de982b605946f454079e723b4404f8e4e8a530704a0383cf0a52231c903452988b2117c2288528a81702245d24b739092117c4638e79012e3e7a57ecafd16e62dc42ae8b7c96e7156c2ac8b7295fb2bfc57e8557160d501e1a183cf05f21a941b253ff81363e2a9fdcf3327e33b2c9d0c09f1c914e569928e91012e3f52992c09b014a397a984c46d08e23d4297ec42109c145960528e9e9efb3df4140828b22c93df679d82831ef94bce5938b2f0a5e2c924e3c8d51ed1212606989c6904b0874424471d8e3a20f496a882305421dd215dc3bf05750aae1e282bd04b60aac1ac883f104944e608c93f0a26f01dc872913722714bc62369308a12f161439c909694af1ce452b4d0989ba3422426d169109a494a55fc04322d1212e0f98a86821713e40854849843200b215dc2bb06e22afc1f7439783a60d5c424839705824e8442550878e4e1e02286c4d30b021432831c453264905d60ba9063210e3e72975c34b239d3a2697590eb272a3a22975d2eb22ba08bc75c52eb846208cc74b47e58c761f92956c2a70fbd4a5e2088442a43f15a497e4cf38d761ad429548ab80664bc2438c1d310e116e635288aa83b700ac0ed86bb0d6a16e49754cef8d761a9c2624ceb99e633ac2738ceea177104485d49bf937e431a85dc48b08d126fe2e1909291571ad42eb4813a31603c47544427905e00b421380fb09c514a69038365016214a49794009801222aa3aecd85102642ea3a6c74d0cb21d744df50ef891610ec6f34f1787a6101a633d2ad26d1318623b88f8808311f414980408ae315c42b985231a5d31769bd92dc954f18140f191c8952b084c160805f04792a1e1a0826087ef086c9ff43f385a60d04193419587a607140ca42ff87ee0bfc1f9498b975231ac2ae8c5e92f71b2c94b930692f325e45538a870aba25ea4bcc979152a15644c54ba7a43e43ba5d2cba518ba2e9c2ae8c66974b31845d28557175931862ac855b18c130be8ba8c2f1e2e09cc791460f8c1e218a9f3c22f272b08d487e539182b6054c8224af19a1e2bc267bc79519ed4b0623c92c0a20f09f4883538b88de4e42434c40f10d11bce13386f2a6070d2c9f352f781624c0a411c3c9104546ae23991aaa5df148497752638316498a924c0f9249103d607a92f6a5e70214979442d80a610b2438c08110e122c624288b0a60b471c9ca52bd88c64c128f0c72708d11f5e3e587d6912310d444847d380661f4a89cc07721ca4af40f980daa237103c8f04af195e2446c1359138a62f25fc83e52fb849610fa433c63310ce4b822a9c6330aa5473603091cd25e1215e33d8856a58b197497d5295839607341a48126a49315a493a50e580264922627c28521c9311e6238c4f09d63122908c11903910f7e24e83dea3af05848eb88dea323026c7c650fb81363ff287bc16527154106142827922113ace04d9146919f05840e5811920811f7e9e288cf0cdf177431984810cdd1c2e28a857b08d705f493243df88ee3acc385940708e60464263811709364fec23a847708a211ac22687df07ba0f7c2ba84e321ee33ec39b868d056143de9e594091b160a1404d8ff51f1a4e447f94d8ba07612e48a04c07a0e2450c0be8fd48fbf4a54385c70b007e126c039940f009e0ab2385d407023e126c9fd847508a21134a08870b0fbe1a543458d8b12be301c8d492c4980f1aec35a8c069b171aa43528c07a71234bc2b747dfa7f61c2c24d94112832501c08b811908e611dc3ef94152812301c25c8d029a73026c8a04c079f1a2b7e04d903a8fbf11d49e5812b242211cc263849b0fbe462c8c890f68fbf11cc24d84c7242211d409593cb1a7211dc6038d8b01fa2b7c27086a90bb24c5ca0592b70fbd34e687c91912325301e7aa8f1915da301a3efc8df02c21f7c3f680c7015a41c404d8f9a9a5f19fc1ef878295bf1144226856f19f61eac607470ba82211cca038119098e045c24d93fb08ea11dc23584e3282a4f2c3859211025634bc56f84b919f6303c3da8d39233243ec8c8c5c3180d34e625c857b1a7234c4823caed1e312b7e8c090f923262b7c8c84d2fa09e4134823903515bf10cc56f4d03a282026c7f9470b8d160ac2196c32d0e1533eea068d0319f614146974d0389de13c468154198026006c039541787ba195269cc57b272234c43258d36980f33fc60386011a71505623b8eb2a827026c8045411a80e047c10d92150d160ad4a07c3d107ba0732759ceb31e9d4046808915b01363dcaa06cd2b19fa13d469a540ba04a4f2aa04cf5109723b82a03c49b00ee086c156940587a20f740e754038d76177aa00c3dd05694ffe1ee8f1a99ef1e343c98cf6a7fb0d1c90953fba76a19ec15853f98136439a812c28920494fde9e58f3304fe3c626e3d3cb0b863c626d3cdc71c32026c6d353f388fa4b629f8c03d0ed94b063ab92c0a1bf11b486f51ab891a46aa9f7c6dd0e21425e237909690930d5c0b98849072d49061339240a4cb121c269926508394fb61708169100620ca9f3c7c30c3e1c329cec22300594cae3e2895ea3931e6c8e4521b838e0d243fd470b85be4cac11d44a98c2e)) (q (ReplayFast.packedGroup 6 0x2cba586c78b232a2c3457a8b310ab641ee3e38b26961b0dfc15c8b0ca0c72ccc5a0837f163d3f9e7c88fe716660dfc5a0500f8d921b3c5c54fe79f223f9c5a7837f17153f9e3808e4111822c3458e92d51b393e465978b31165a0a9446e87009e8f2f3432593ca9c830ae496b4b07960e11ec74d8e409ce70cec4594b0786862c1c13091f90f7a1daa583c5bb1ac60f4ca1a941f0a521a241a18e730812071c58392d326562d5c3168b8b09fa2dea316d2d31e8e2df459d8b790a021e345ac917922960dfc1608b270c5a2c4a7a3c4fd0a5e2e34723878f202d2d5e9698b65166e2db45b78b6b0f1e14148bc914b16ae2d7c1608b110c5b07cc3168250960f10240e381990d122c1c5a38afb16ca2db45b7878f0ab60d1447288970b252c1e20481c7160e4b4c7a38b8b171e2d045bd87930126403a7a3d2d31e462df459d8b7901261e348074f238a5e468c77bc7990f1e2e32583cb07160a2bfc3c7852f23453b065bd8b050ab62e3a75fcb49285a2dea739c34305a6358c18f840325ca04a25c3c60716b52c3e5878b869c8f2c0c0498b3e8c0f391c303929c9c8f2e043048b149c834f4c9e440b79ac60f4c29480b708a204ea6f1d1131f023cf41418f4a97b317d42f78bd8816f358c1e985290276116405b8a4b09412fee38088dd1b392d6e5fd8b5a816f14a46b183d3027604dc1a188e905f21b7c05b93c90a3e49dc9a785bb283e177c6f191f9024a0f4c0e383fd16ba2bf4808919b0e7a2e2ca158b7a9c072de45ba86051625378e2948d6307a60d0c4748127068623a417c86e9026e004c036808d053603922ddc5bb1497071c8ee444d889a292a2ddcd6307a614a434485bb0812378c4748e0328661de271dce3b0a6214cc69e4e3b9a6214d46a642f385e6033406982d310924a0c22f846127d612c2701d35f1bc716ec93748af915e4f249a78c6918322f9404781ef005a115c22f85748b77358c1e994350a520ff42dd93c927b2378a6f2d131207e052483a4de3915e1a247f6934f1bca378c0b2816127fe44c26f1cde31c063afc0b18ec89c073b840b1917922e23d1c791857d22de380a6f2cde51ea1380e14f8c9a9bcb379404d913102be40fa6f2cf9102be3f9a6f1d13102c63b726efd131207e057c79c45bb9ac60ff41e9831f0a5223a408c85bb02a24d7c6ea8dd9226241d40a68f389bb3029404f8ed09bab39e4727814d1d3d054608c935f1b5605446ea814f014a39ca6eace47013e3b220a8c16502a2390404f8ec09b5744c40b281511dd921d66a68bc71ab234dc6aa8d450c0a21d26c9cc050a6a305a6b5cdab1ad637540978bc31b262e726eacccb1b262fda6d5cd3f183e364e2988e889ad735ac2988d411942302c3c982c120f535ae84690850dfe423a6adc4fd0f32468a634c44d08a215d23b4cef722e116ee344834305a6153437282610b76075c6ad45bb8d12477c63490630a9a16ec28e938c8b770d0c13086e502321a2416987670ed211e498888490a3644d402b939f0b7610942504d638686101493886a305f2046429481c111d2071c203941f0d12380c6b191311ad6376474d80a51b25358e35182f905ee493437a86fb1b56377c6f18d631baa375c1348ba503e6300c11a86951bc936ae926814d02a238ec6ec86fb1d3615343ab8dab1b1e0a6c1418ba49c77369474d8e3a9c07493437a86fb1c0550d6a0f85290d120d0c1e89213080a49c40e381c10df61a8c37a924d05f223a4a198dd91c072bf45ae8e371bc6380c1ab932a9bb34d7c6ec54338f7a1532a18d24d0df62bf46b8cda51ae2029470b419183820f4c0c84ebb9d763deaa17c3d1044a49c260cc343019a306249fc953127e0252a16c37f164d50ae3c98b8ea8532de45bd94278f1a2df2995cb47169e13f45a4493f927e13f44a3502192824fac4a284eb09ce255499589489f9b024c12d8fcc9fdb22bc5f24e2382b2053483040e591d204dc07293c89bc307541044dd99fda37846ec8e229bc305940a68de09fdb0c8c18f8da31b0605446c94c69889e117c2a54be598d22f9481081611fd92f966348be4a84b03340925045810a020c634904520fe051c7a452d784264b5a80cc7c324693aee75d80972031508e474934183824d1a93cc453268149765968b1f1612140493c4b5f964a2d1c1bf8b6c8f8b2d8c3c68b5e836b257c0da87c50a9921d619d80eb0aba21d28cad25d06fe2d3c5999195161949765848b1f165a4656109925ca15346548549174a32b1cf439d9194a8432d5c5b0852f16b12d165b08b4506fe2c8a9a3c3d321e9449e8d191271ee209d49794cbf8a9a495c35a851d268e152a5aec57315fa45c2500d36309fa2ddc2ff8b1292af28044ec8a3506fa255a587cb0f0bfa182458b4b0f961e17fc5ae4bef997e17fc5f744b189621cc4360541f8dee0f54938541d80ca109402b541b87a21be41139270a1eb43d40c64b8796be2c643008b86a4df0d0c0924dc79e8a09dc7924d5ba26a4e32634cc691ab63b640a88ee49ab705249374c6982be408260ecc1d189b2c3458d837f161130762b98ef7174a0e541be8bf697f72c3c3028b5e97b32f645fd4c1985f21aa405c42ab8cd60aaa5eccbd90bf2181c3018c1c97b32f642fe860118352f6660c86091ab526fe4df8c6917b2182462649bf8bea371c4df8099261d50665c385fb1631) (ReplayFast.packedGroup 6 0x7040e383230a521a2416986c5018a0cec24b86050bfe163c1c0817b226223641188235118a43cc74f8705235e00fc08c82f9208a1aa43748ae90f6222ba2c7c6890686289c5128cc5198e1ba4a0782f8892f1b14299878b038215e446088c325aa22240bd8bb10f6233340ebc55b079a0a920bdc3810fd503165cb8bf1078e04bc1c0871b18ba1faa05bc34300ae0c6c203878b080a07040e385290d1202dc06281d702f62d1c57d8b6516d62c44362857911824b541a287b116dd05ee1a18057063610140e381d7018a02dc20381c1042214a43d8817a884b22542c7417b8e66403c3c5868902f62bdc5a98b4926562d3c1e6871c82f71ccc80781990d120d0c168871b084a2bfc5bc8b7d16260f1c376833b0af22304464889d107a4b543e888170dde4cf40bd8afd0cd22b6475f930d0da62bc420b8ac705622ddc59d8421152a2d62212c52f084a2c0c5c6855b068a239444b8590884b14bc399900f09fa1c04179c8cb112e16520ebc0c5016e0d0c02b831b080a07040e384070a521a243de8b5116da403c3d8862c818b0d0c02b831b0f86101a05bc5f5205a02dc1a18057063610140e081c7080e1a24211941b0f7a380c2a68607084a2c2c58d8af3162214bc27e8093201102de2fa834300ae0c6c203878b080a07040e38199064614a434486e91ed207c4986820305f20334816893f11421ec43de8af105e608a45878497018a02dc62640c596ba45c427085210ae902de9b18e411d7e280473988950b25015e06285f5205a16ec05b8c19018a015c2fa834304a247fc034806300da07ec0f681d70806180c4aa89530059100e4a681310059075e49d893d0059015e0eb80c50b76358c1e9831f286a1a241698a4b0a9a015c7018607084a2c2c58d8af316221e6429780930356405c2018fb4884b18145c18b3d16022d9c29780930849181e5b58b8b167e391c58c852f084b0b047ed4423884650645c0442388462c542fb8b16884717fc3028b7e80af02dc58381d70d12292c2a680c50bea30642dd8d6307a60c7ca0f852906864c3430384250f7e2494032805708462d747208c1d0bfe2d345c4837f165524961a186e905f23da40f8868905e51efe4a9894f1249196622b93d6884b1ba416992090b5e49f42088425084219d44e384650961181e37480c50bea16ec587923d0d0e49f20ebc7bf24ee031405b8c190b76358c18f86890f7a10240eb92570cba1c8c9c6876a83af1a2449f85f50686046412b860716b64a5c069834304c21b9434482d303ae126c24b9349248903161a180c50dca19643dc895e8cb303143de80c50f7e49dc069834304c21b9405b8b07183216ec6b183d3063e507c34482d30812046449f81d70ed6491423a87230e4242ec578865883af11cc2a591df0942147489a8cbf0ece4a0c0eb941d279d1efe0e387bf081119663b592450cb2198c3488723151623e475d471d8ab62c82062c6890a52507c6b183d30b760d0c38e930d14963d2c06286d2969713f48bd46d396962c045c28b6717022dd42ad900f17f503167a58a4b0b76358c1e9941f0a521a2436980c5282a18b477b942716f12ca65b2879916d51b4e36386d316d52c863808bfb11822d4496a82a483df07cc30d8250818b3d2c294941f1ac616ec583871d14962c8406281ef02320a7434984088c5b2e3c5948b6c818b3d2c05b8b070d12292c2a6871d04ca16ec6b183d3286a507c294834301fa0b6c17c81250d860ff4062932b16ae18b45c78b299d822dec5fd8b8a818b42247b89057234602b401a80c511bd2c865838d63068604a41fe914b16423adc0528f709643358c1a1812907fa1a242a685bb07a650d4a0f852926562ca45ab862d171507be344831f03de24fc179811900a22c842044b298d1215342dd8d6307a650d4a0f8529068604a41fe8b5709fa18b45bd4b2187a62bc4590857323321a3c14d4b2187a64e2487084ad091a15d2578c55521c22bf24abc05902511c7605b8b070b76358c1e99435283e14a44ab871d1652292c3448b5f0da6418c2a68ebf15e214bc79c90751e462c841ab910c9e4709d48864af186862d445c78ec1165e2fec12d8b8b0dbe3c848888f6b15e12ca629494350b762c1ca0f871d20c60af45944bfb89fa1e4c5fd4b2992ae1a2429485bb160e507ca1a871d16be1b4c6b183d307762bd45948e411e46292c5934f23965e2cc43c6855b09fa3e4238ec68922623d2c7918b2f164a2cc45908b1f165a1c6c3c691790e3a234c8db907a9e4744c48478f2314963f9a847d131214a45d2791c68f1e453f9e8989179057a2d0c59f879316753d2e1a186df0f86257a594d00b06861b7c17c892912562c7c1608b0903da2124031862b04ad255e58385bb286a507c294895722623d2c36f930316962cf4594825b057244643158b149e9744c434483431e962cf415e8b289e973da40fd8b45214a45d42e58f239e9609ac88c4b45965e2c945988b21163e2cb458486cf0f1a1c74460857892af2c1c2dd8d63283e14a4344941116be255c0e383fd0a9a3afc9698e4109fa3c8ca15912692af0d0c7b486e905f207ec0f884090f86255a586c6252059255e20481dd0d1214a42dd8b5f12ae358c1e983bb063e50d4a0f8343201e2c3409482f31c8201942808b449c832d3c5c5837f16592c363c590631fce2c345c58b1b1c82))) (q (q (ReplayFast.packedGroup 6 0x28483c421d843a076e85880991fbd054602b82d306860ea41cd83a7016e507c1a284971f761144121845b02a20f4c09d82210ab2035c176909508ea12840ed8065109115661a18057016e0d1416983a907360e9ca0f8125092f3eec0e381c107f246fc9c981190276088424b8da51c2e026c6e244978df62bf45d280891b0636040a592ab1b450d1605b941f00ae0ea41d392df038e07041fc9393044249c437d8d7115fa2e940448d5f1b1e027c6bf4225a6da430210ec27d168903160a2814f1e1d02de10e805707520e9c7dd845104860e6c1a182d327261a4480c82250ab2425409392f5019a0bb4178940f26820c6c19181fd08b61a4c34384750942199c32092bf08861e0c15892ef018a108c05b915d1bb23ae2062c0c51d12125c1a2808917a604bc5c840c5818a364c5eb855d029e39c404b8f988abb391479e82331e2903162998d6a816f4bcc05b80c48ab34e64112c21d00ae0e9c112864d03aa00fc10442258d0e0892294cd3518ae302469f8089058e14cc79c44bd8f320b1c8a5445188aa119c3334345a0ea026c7cf42a5a1b23dcc0a0908a844b015c1d3909507521a4480c939306860c6c0fe821d0486116c1cd869308ea102c33384a10382046423384630c7e1904035843d02764cd42ba8de10bd60ac487082a5044a108c5789198844b02245d29011119e466c0a78225013616147ce42a5892e0a942288344892f40447bc8f3927ba2f5a228c22506b716142bd8f7e868b3b8c7b78f66854b108c97990fd1e7a099c7964243889e118433342259b2621d429a8c551a560b1c0448c448443116c6348f8f0ae90876348805706860874036825305da049a10ec05707520e9c1a1831b03fa116c9b541fd838e1f1c20541518d26102a09bc1370a6614c46658bc318b2328467d8fcc826f04dc6618c55193633ec7e68bbe826f14d46aa8cd9178e31946558d4501cb13ac7e640c597062d9c2978b74816f0314072852f16f22d2459d80b716ed03965a38b6b16522cdc5b4825b0bee44ba062cb4117122d445c580b784b617dc15e911080af0d0c2948057063610140e381c1016e039406293c90482049a062c6890a9a086410e80bb01a603344748119026e07f40a88221005a020c062870e8443113c8f980251baa501c5b9814d1bb244c20fec93f104a4fac4a0892312b225244aa8945201e14bc27e80eb097904de80582432059039602b8343063629d205bc34300ae0c6c20387bd0686015c18d84070f8602da062cdd91ba902de1a18057063610140e386890a9a02dc203878b033214a406280e5026e336466e8bf70a62114209bc0b70686015c18d84070f1610140e081c7033214a429a813719ae28cc5188bb517ea0d1416382c1187e31ec3d882250442337c42482a527920be427381fd0d52334445785de826f02dc29a834300ae0c6c203878b080a07040e381990a5204dc5f98b9509fa0a943d88bf8854b1c5c2ad83cd112504de29a834300ae0c6c203878b080a07040e38199042214a409b835b145628a41a282c7058230ec63b930d0f62506c112822119a6336c66a88490c0a1a0c1e693c905f223040fe86a9113a4b5445785e1054a105c2ae84e5199d0d168988345025a05346f2837da6be3ce21adc34300ae0c6c2038405033214d43c58450826f1e2c2288bb281cb03141a18057063610140e386890a9a02dc203878b0382039429a86cf07021c6c0bd913111b2234c46d88c5107a201409b82f90dd206041ad8b4b17321a0c5e2435b816e0d0c02b831b080a07040e384070f62125c5e7812d15b106061e3835a826f066405d811922ca05ba072c2d1018a02dc1a180570636101c3c584050382071c0cc821101ca355460b8aa5178e2a8c37686c906760f1c097813701a60334a078d510bfe15e446088c9113a201c3e8881701d635141be82f703ba228411d853f21c2027c2aa818086fb1aa437484e11a9a105c2f0413786760d0c9e482f903ba1ba46a686050d06232440b823b00b2049a072c0c50686015c18d8405038e1a242a680b7038214a409b826506fa15649e482f903aa1ba410480e500863fb22acc53111d241fc8bd812f09fa2f3209bc0b7018a14c41a180570636101c3c584050382066409b8bcd173a114627e82f31ce504de05b80c50a620d0c02b831b080a071c344854d0382101c294812f026e307c5ed84fd0ab24f2417c81fd0d52125c09d934f08a1125e24b93c88ab323a484241378a520d0c02b831b080a07040e386890a9a14c41a28407026e23a408c8e79046a1a5484641378a520d0c02b831b080a07040e386890a9a101c9e482f90d5204dc24bd3d91fd904de298813702764d3c009845188a20234808855b0ab2177c3d88d48868b41d447481370276377c00984510119031605b834300ae0c6c203878b080a07040e385290d12031469b8d3f19962f0c605812f092e0df462c930d1a7a1a0c46092d5068a1ec46a044978f161ec46a0834511ce2b62062c34300ae0c6c20281c70d12153405b84070f16070429480c5180a34d45df8cc30d8a0f1c09783810e364b748988841108e0b1c46288db18aa1a0c0bd930d1c75031605b834300ae0c6c203878b080a070429486890a6603145e08cc9078e04bc1c0871b25ba41fc42388e911b60be4361817a818b02dc299834300ae0c6c203878b080a) (ReplayFast.packedGroup 6 0xea41d3839b18822eac097819d00ae0ea41d38bab13b627640e3839b0686049406980cd11d2374c3fb8f95012630aa075c1c70bc2015c1d3839b068606444ea89d701d6317c37d921b01a603343fb8c29187e508c0c9895b175103ae2f08057074e0d0c3e3839b187e1c6c1e381c706da20fc2688c6b0792262c5d4812f030203ac4228809033a05fa0c8c19500ae0e9c1cd819117a60c2444a8c4286130cec02b839b074e26ec4de86cf038e018c1b683430f1a1c5c99f88d9118a20e42bc8705186a17fc09284eb187a30e4a0784210c2906460ca86cf0a6a015c1d3839b06da0d0c38d8309078e2f743c68667267e234c41e92d503210f1e0e392e286131c6c16886ed0d9e14d402b83a706da0cec2dd83c70302210442388c511b605ec3a2878d0c9220e4450941f269a084418480eb093e3122450c1c700c6015c1d3834318a2049417693c290730cec28086090e0d16ee3e38057074e0ea41b68343112a16ec0e3883e8b771c6c2dd8bad267e4dec41c48958f8e071c1a183d5081520e638d86cf0f1a4cfc46c88d3118a4b542bc81910c12127c5d041958f8e071c0a885e100ae0e9c1cd836d06862f5462b8c3706761c6c0ca8c5b0f1a2254296883903022e8c41fc3d3081520e641f88e11b3a15542d54195838e054402b839b074e30dc16885e118ae1bb41b6941f269a06541088c5317460f1c0c080eb107122560e3815100ae0e6c1d38c370e36178462b86c506da0d0c0bd88d3107a06040928ba3019a4d02333cbd30cce2e420cac56b032921d60a2814f1b0d064656c8d9d025a15540c845e180c62c342f0484990923c7479c82671e512126424827d04d6438a424d0eb04e24432403ceed20da09c483448059862056c0a7827120b508961128f508b2715544028ba4889b11342c98f1c900b0f543c247f787a250bc9a547bf87aa1eb420546b18f7e3c149cb8ee089931fdc43a8ef51dca04fc78540b79de23d440a58ee080c702dc031939884833d0c39c8f3e80c7015c1d380b70c9a090406b86eb00c61ac426492708d63015c05b80d706860fe409244c98d621322120c03f04811b4e4029420816f201c0698057074e46ec42482ed0da602dc1d488a11e0a071c44a48a1816e1b4c02b880705da034c1d391bb10920ea444a87c700ae0ea41cd83a7016e1b4c40382ed01a621248dd80cd28463c647788f571eb63ccc0a2827f0e722cba44ad3f703b1201e1a18807024921d643a92471db521d60ab81451db1201e40386d300ae0e9c1d481c710924eac43a489382963bb243ac1d91e6609b4792484980ae1b4c03183a727563d42403c6d3016e015c1d393ac900b201429a85311a2d2016682853319f91f46460883d10451efe3df904b02a643023dfc15b02c240aa369c6d3038e1ece3878faf0e3b026c853470f8132029c7ea40a3810e12c485680a31d2d1b4e02b83a707521b4c0ec80631a050bce17993528da702dc34fd041279512ee46488c3113649fc2e2869f0975199e38d818126f605ea316c1d9164e2cbc598878f234d16462c889fc8bc31b7c37a805706860b4c816895f08020fec092812924e2091497645939eee09cc7944591814a026c73144b1896202a40538e4e89633c2c0528e8288cf170c8a2445b9e2a3efc04c9090889b1134144932c889b441413c90e283b34bcc22681d918c9113629a853318a90876226821d0a6614bc588444d9816305c2988b1a868b405c04d8f78843b364c58941d98a6231620dac467278105d6232845f0059018e1a287c706860d140e3815108b6164402b82f1036a0bb40ec851f0a32064428e91f10a36177c03183a7043a0ea405b844108160f442268ba7189e0af446b817504ba12c464b878d1929097612e8f268963140427a8c9882eb12c46498ca3193e13a40ba444d8b2617842268b2c8bc317848c781750b75178628084f518a516ee5d6878d175516de78285b59e66028476545939742311c0ba4591868a163e0e3926e84bb440412e8f6c89633d1c5e4445192423bf2226c98b1752067486141d980ae0ea41a281c702a211cc2a84063868a071c1a1942500c502e628f851b0171018e1a280570752018c2cb84730bbe12b49cd4063868a0d0c031831f038e168c2054063868a071c0a880570752018c1ea87b30b2e11cc813855080c7015c1a281c706860764031421d807648620ecc2f10249018e02b83a9068a071c0a8821d08b6113493c80b7074e0e6c1a182d308a2105403182fb01a62ad40da849703b20f441fd84b100ca076c4df8559a7ee313c5d344b1882a00b42db86810d2d076e0ed8f5483b310541699271235e07640164497904a094210ec455092d018e35a84150d7600fc982821d00c6125e232855088b70d140e392de88a344d4258434580ae0ea42a6939900ae0ea42a6864d074e00fc1a28241848237821a2c0570752153406b82d3068a0fe468e91be868b015c1d481510a990876227845500c700fc03192c883fb458c895826b1689031691f80c51df2056c83341518686035c09240b78686015c1d483a702a207f41e983d107363eec09d87c725a60b4c05b941f068a125c34384750d22127c333863f0b6a4ed410e822185da04920edc1db0136029c7dc421da7260db41a1864d04a242545ec90fd0442031410e8f3d1e5a099c5a240c5818a48fa110cfa120ce)) (q (ReplayFast.packedGroup 6 0x1e1435b84e4808301941a180410251015e05184b11e7101060318057074e0d0c02092512376034c734404180ae01940318343024e0bb4020862304a50106032939900ae070404a8041074e0ea409d859103b2022406286f72861031602b83a700820ea40329399012a04ec2c881d9043a0b1c1a1812705da031487482712215031602b83a70686019409380cd01a60e6c200804107524e6404a81c1027616440ec821d058e452c2f08089026e0bb40ba80630dd240842c287f7018a13ec072413b8276015c1d483a7008201949cc80950686049c1768063280e076410e82c70c42157209dc0652732015c04a8041074e0ea40a2940703b2087409d86d2828b015c1d483a70082019404a93990686049c176859103b2087436982c700be3a141388e8a82770b1c02f8e44826f2c145818aff15e612f457a409580ca010402b83a927321532032c04100c6015c1d4834305a601941fc81191cd202542a681371a3a46ba09bc54d0dd2132c209851b0956153c22a88d4812b019408c84c705a60d0c02b839b00ca07041fc811900c639a40f882030bc2010420083a7275202540b690d7075204dc0a2914b227e064c70a8f39207e46bc039813b02fe1604310915b22ba12342b886ff0c0d04ee0a39075269e04ec813940b22b5064e8a581d90b0a05fc0448edd097214a469b86ff0482172c79e417f96ca2dc42758b78826f0b4c1a18057073601940e083f90232018c73481f1040617840208401074e4ea404a816d21ae0ea410e8c03026e45420b6c6fb27d646bc016882f269e1ffa0a2c057074e4ea402083a9058e07647a8805707520e9c02082c703b2340a09bd4131ecd025686b83a907c60254263893f133216241638eb50689019602b834304420192075c0eb221209e479940eb84da0a14792406581d6015c03283fb0082178403186e9074e0ea41a182d30c9a2bbc0b68175026e46bc357814482eb24fc04a8589109227144e584fd13a905b620a81458baa1a3c2eb41378686018c73480cd01a61ba401685b3026e01cc31185d4826f11042ea41218dd21752075c057074e4ea2032c34300ae088403240e596762d043cc8b3e818b2c9c5a4825b1675019603186e901ca175402b839b074e018c1a1819101ca39a40ca80cd01a6193406280410bc20ea41b686af0d76105435a85af0b66508c0c980eb07aa05140328051271215cc0908b0f15e207f47bd41218a9a048409b8848828b015c1d480410a9a1784016893f0b1223fc2ef8979054903ae1699271235e08aa072c063018a18848e5834300c639a406680d30082102c1e992e30dd203942b988ff27d600b402893890d761a442eb40e585a60d0c02b839b00c639a406680d307520e9c02080c50c9a1884205831f28460f4c97186130a9a1ba407280eb00a246ec870814503b22e941524145875215343488144824315340ec8593054903ae0ba81b50e6226b4016845d010616248f78849054a43842c940e58c9a15348dd843f15e218b4424821d058e116c79d8271221d03160318343018901060318343038e1f1c02080c583f6188c205831b04a1010602b839b0b1e033424f94230686015c1d481c702a21f1c2c7835900820bb41cd8063055605b409080eb0dd2031434885d4818b071c20583d30cbe064435d85af0b8e03142a885190bbe039487e817f1eaa050482e417f82fe09f440340e58c1217fc5f78bbb192234040728d0c818b031442486090bfe20145f78bbb025e05fa1acc1c7068604941ac81c70f8e04840758057074e0e6c06982ed237616ac0a2852525e90d6615580eb00ae0e9c2c782ed156a0b1c5d34309888204aa155c1c706860aac0944145889a201477f8451028a3ba41398efa8557127c2c780d300ae0e9c1a183a9038e1f1c0c891bb05da03340b6812101d60e6c039804f283e4d04474808902fe0aac1848bf917ee2e543c6819d1e250c26097825b173a2e7c3c68f2e85572f840978b9282ff3ba477582671dd905b60e38343024a0aac2f080570752307c075836d038e0544604839b17ea048429a817f17d6485c4228803017602240b6812d025e064c5cd42ab80c61ba402b82ab0b5e184c2c782ed0ba90aae09080eb0112071c1a1812502fe048407587c7038e178402b83a707360ea41b6834301a646ec163840b25c60f4c780819d179a2ebc5e78bb51796084c154c71705550656020812a82ff0d0c3e381c7032104863e381c7068606440758121161605fc24f8b3482ff015c1d48b4107362ccc38d85e1167e1b140e38151166e1f1c1b6834310722304461883d111205fc20583bb07aa0d645a1826d0f1a1d020bfc1c702a2015c59b85e1167e0ea45a086c50a0218243e3834302fe255c92f417f87522d04108941f032a2d0a090c0eb038e178402b839b07520db41a182bd02fe2e2c5a78b19078a096c90b82131086209c1548e472682004c00d80cd093e01cc090417f81d6015c1d4839b0bc2071c0a887c7112a0c2424f82bd06da05fc8a54309912a015c1d480eb0f8e0af458d8b1d032b1e348a5417f82fe2d445b68b61171e096c80787d1107105fe3e286c50f1a2dbc5a9883913ba485a075c057074e03ac58481c702a22c942f087c70686064458f82c102fe127c591417f965a1b240bf8b0883230f44205417f8c124972075c7c7038e0d0c075883f00ae) (ReplayFast.packedGroup 6 0xf16198897a87631b8c262439b8e9e1d7c4d6437b8a261ce496d42f98dca0be21acd349133d08de10982bf046d0d16289848508950c7e28c9132862b04e45f242d7813e44c2166c7ad0f050ad638d81808557086c12742a5891a1484234428d890e0a8c3b8867280ab01542f491ee84ef17741508876800f1774150800684b700fc97d42458a2611b492587390afa090629b88a6844318e413b8fd2843b151c2a041fd866e07ae0cf933683b313e40d89032834f06c405f85030f3640cc1838e5083270d2c386417f87ba454a0bcc6d1070e0b7a09dc6dd13e104de01e8070823703a4087410d8f52041e1d4840681f70b4c02083a706420c949e4811b14cd039619a8833105a1f3442991b9020d034e36f9072819b03ec57040a38c5e40b204ac0e909da0432032c065009e013491c406580e201cc12291be802b005404a8e1d014638640328265019a37cc6ff827904ee36348988043043a188c98a40cd802a025470e806504e637fa04ac0a3002a1a4470c40158146019404a801504ce1a447024015812a0054051869121f9025600a8065012a09fc1368df0812b03940328265275636a200ac01523f21a440518da6802b03340328015050a025200ac0cd002a01941328317062a0c2c16b831905a604dc31180d3041904de0328265062e0c5418582d706320b4c10280d3808638046d4401580ca099418b830b04ae0052066c06504ca00fc98a824b026e028e03280a31c1e09ac04d8db0814717d418b831506160c6405180cd01a620440328265062e0c2c9d48257002a37d2069c13b00ca099418b830b04da36340698df2827701941328317061637e46d480d3802a4ea412b40cd8146034c0668df123f23622069cd8d23f237ca066c0a31b2a17d418586ab0d261c3418a868700ca099418b82af2752095c8fc8dfb1bfa03341508beb0dfe37da051c0a300ca069c705826f1bfd028e051939300ca0c5c18a830b063238246c640a380ca028c70e82671c0d028e032827304fe37fa00ac6bd0d560b4c2e78014812b02946bb40678b861d72032ce0f01a6019497281fc80cb04ec06993b50146019c18b8315012a0ad46df8acd012a372c2ee82d505a62fa463c8c73184e08c46d7817f0b7a19846e4866f115a2294970844508e211b41bd80651af9034e0698db8827736e404a83170d7a17cc069922f03f9028e6dc80a301a7027c6b640a3814638ac03386910d2a1af435585d708821aac185895f0c61028e0338095007e05fc98a86610146456418a86b90d560c2c34a861f0f06101c3b380d282532064466857881a7077418b8315056a2b3416a82d301a604a46438c6d18ea320c1bd88ea82530b2c5ef91c917d5034e5f682cb1909028e033803f262a0a340944067862e0c2c051825104ae04ec0338da7051a4ea2033c13b012a064c18583170146095c9da8251007e0c5415a81790936019c9ea81d90442034c70f85dd1c2505e609d83170146025418a82b502f207665668e1f274e36ca0bcc30b062e094404a81930d56076434b817903d630846498c9103ee096a0f5c1eb048217f461481f71961090661381f7195d07ae2fc8603196d05e61b681dd05aa0b4c3e187b50f561f041d881f7048207ac2fc8c73190232ec65c8ca706561b540bc41eb98fe32cc6528cb503d631c2120cc6f18fa325c64a8c8d03d70cac5aa41d98d264b3c0f5413b812a064c18583170146095c18a82b50d5604ec34992cf03b204dc7078acd03d707ac1208c211926198412dc5f7191d09062fc85fd1852198465841eb9922309c65b86610c0632ba0ecc30b062a04ec349840701461aac96786b9012a1e0c18b82510326095c9da803f056a127c03391f903b2387c8a58db31c32384c6ff91e50bba0a9c0f541d9862a0c5c15a8acd1b4e0884069c1d90bba034a110c9f503d727dc4b5413b812a064c18583170146095c9da8251007e0c5415a86bd0d561afc18c82d90276127c03385cf0e22138484c88ed03d6383c56689fb13e627dc4f789eb0bee13c471c413b8146025434b819306160c5c12b93b504a20c5415a8137044207dc9d4813b1c3e36cc7098dff0bba0a9c613413b83ee02540c98acd1842309c2fe8c290f861ed409d422181460c2c18b825704a200fc84c92e5053504de9728da68147025409b824b0146387c6bc809f1b950876021828d2131028e04a86950d2204dc1258e0f043a4944051421d84420c5c18a82b50d721aac18584070ece0872110cd77013e372210ec21d1ac235ec6b482a307ce1cec642421d813e37346da83e70e762b3464241b58f1a1e3c6544137836a04da0fec09b1b2907666d6809b1b9506d618b830b25ca093a0c9c61b0d6505fe01f91c682eb214c17f416d8de6206c16641458a661d0a04ac095026d04ee16a82d3076230b46c8809b1b6904de70781299b2a039604d8db881a7366404d8dbe812b4b9404a40c58bfa2aba04ac68d1c1e0254051cd6d014a365204ac0950d0e38ba04ac68b1c1e0c2c18b82570146025406686ab0e1a0c5418c80d31af635cc6b285c3018a306a069c68b013e38ac345830b0d561c34718809515d6306c37f8dc0819b4f9c18b831506160c646b982311ac9031637f8d6e81470c2c18b825701461af435593b70ba9028e35586bd0b9d025602191c680cb36bc6e18ab11b69018e2b683e101f2))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc1fd82ac85c7066417f878b0f3634a437085a5066e0bfc1f6879b077a34a4660865d245105fe1c5817f1a510ab665e80bb21ad05e60bc87c10e6d093e3928cc0839f0e245b1417f86da0e0c65e81fb150d01a606a801519d206640bf8d19039e349c19b879f22961f241ee8cbd03b2215495d88c5049e245445984f11a0e344437184a7123a2b8c03481dd05c602ec26541d9861a0dd42d54069869a1e7c19b8a7114de48541288253192e0c84191831b043201a41868adb085a215407a88c51a2213c448a41cf82fe05e668c80d5002a33a40cc86f5069e47d43158d290f3a452c2d98305197a0e1c17f8855257605e40ee825104a60c8418d81cf00d21764902842d0d52341c89f938909ce34420bfcce902fe0cac19b8cbd055a349a0bfc0d519d205fc65e834103e60f7469482ad1a4e1e6c8a585a703b2341c1948ae303862d8c5de838d03fa44c442883a1107a0ad466043298a064544157c53516c5076667486eb0c9a0bdc571836d074233045b181c9077a49240ec8d10855b1f04944417f82fe1b443658d2923ea349a0bfc0d519d206640bf8d29070e0ab43c585a705fe215495d82e101760abc2638d06855f0fec5b142ada2961e6c39b8d2682ff1eec332817f06da0e945b18cc1077a0aba0bfc5bd2261035667482cb05860b246008c9718a20ab40bf878b0a82346406a834f1a4e1e6c6948665065216943b5432999d20b2462882cb18020b0c64b82ad02fe0f9c2a08d1901aa0d0465e834d15c60d3c69386cb057a20b446188330f9a06645b181c9017a042c68892491a0e037c95885030bea042402c80a5093a094c9ea8ee2857b0af417040d599d20b2c60082c3192e0b2462882ad02fe150468c83e704360ca4461882d01aa09440ee81f703e6347c65e86d505bd03563c5862b0c46349c68f879b0d8e34a433283dd197a1f3c05d8b6307f60352194cce9059630041618c9705923144156817f0a8234641f3878b065218ac311861b1a4e348c3cd8d2911e233041c78cbd07bb0eb4425438f8bea347c33285ad071e0f5e683854523d24dd21c7c6c703324ac457181c316c62ef409783fb018620c4419889b100617140b381dd010e0a62194cce9059630041618c9705923144156817f0a8234643c5821b14e229bc128825703ee07cc68f8cbd0e6e349c3cd8d290cca1a5c1ee859f093219ec6838d23276617dc25e8d0b09d63442156c329081905fe1c78851107a215446292bb19d20b0c64b82cb18020b24628817f15c60ab41a0834f197a349c48e855f122a346468384f91a2249240e442ad849e086c12881dd03e632f41eb8179198223c4694424f8bea18ac3118d271a3e1b1c381417f8586325c1658c0104360b24628834d055a33040bf83d7197a07cc127839287af0dbc1eb417f869a005410d836d09f605fc5de853f197a0f5e1eb8d2723ea18ac694825103ba05e229fc36d075a2d8c15a8d2889f70d3435186f51a4e0f5c65e81f305f6093e08c824e87af4c1c1bb85f503ba0942156c21b05590e3e67482c3192e0b2c600821b059231440cc83d7069a0e3c206c32b066e32f469381f30c5648521ebcce90586325c1658c0104360b24628819915c60cd41c7c37519820ab61eb82ac86eb0ef41f8836d06de0dd465e884b1a510c3616183bf07e9073e68c878b03322b8c02c81cf1a4e142448e88cb0f9a042415ec0bd16c5073e15e940500ee086c37a834f0f86073c00a862b09f60c9a15ecc97057a0742182c62b20590af603b834707fa10045b1830518a24ea415e8089226200546c7838f072a46bc65e8d29142249da182c077061a0e4c65e830516c62b8c03b830d072632f405e913125ca3e2c04d8ede872707cc9d2430d807a44da0d1c347080d016e6008ae300ee016c0d18e7c860b2d8c1b68379070a0e4c66085bb19d10abe1f6885525760b841fd80bb01ab341c2a2840c819f1d9c5fe84992691014e1988a7114de2454459850909e2341c5718d110ff62ab437d80f3094e03540678053064e4e748be4237877e0fba07fccbd01fe16f4165913081ff349c65e8aa71a52078c30286c706760db416f8831105a205c4298237192e03fc62888f119822d8c1de82cb03660fb207fcd270c0a32f40f185931a460cec36382df1062205c11b8c970cf6089c4168853058a14fc11f830500b2066407f8ae3061a0aba2dec38516c516ee4278d28820b0cfc1d3840481ff041407f91c10e0d0c161098c9706020c1455383ed1a520dbc1c18cc111e231422d9c32b205a32f22d8c2370b5733044788c968b270ccc2d681e30daa0b7c418889b0b89163e28c854e8b1322640b48803108915f68f093348ae7008400880da82d705a422d816a8ae3249c49881e3129904fe94c845b1e0a04fc7784425884a1c122b6c5090e0d157619f83a7080d151e08980408a831e743cf82cb1a52349c8fa8c008a6f055c0ae8ede8093012408180608a53026c8a2451b853e0a8c89244fb86424dc401f82508607116418144cf843605fa25ed0e1243e0722258c5a7226512ae26985810ee2133a22dc1471f36051c228c09b20e111362c0938088971bfc2864445a26a419221fc7630eb61a5a210cd571ab21e6c67c43fb81860b8210ec7bb0cba1b849a48765043a16c42e743dda6ea1c8c390849d093211a21e4c44f002e023a1e3c28f1ddd) (q (ReplayFast.packedGroup 6 0xcdc2ff8d2310ae325c15f8236819f0b7c0ee80ce81e70b6c6938ce90f361b14029833701fe17dc6008d230df2087c0798915118620b407682e081e71e6c362833701da0b84416885301e62b8c0d384f904ba341a079c0ef069a0c9c26783bb192e0b0c1f740ed817602f457181c3069a3bca06cc5f51a4e03445b180691a520b6c674879b0d8a0cdc0fe885525760b7c17081dd017a2b8c0678d1f01fe17dc6008d23069a4f8a067c5f50cc204aa034c0530f7619941eb8d2719d2014c06880cf197a1b2c5b1833707f620b442988c300d20e9466083bd01da4c1c06c870681db19943dd833714e229bc2fa81b307da0b0c34b8c970932127433d821d1a4617dc68f40d99982033c65e86cb16c60cdc1fd8833100620c444d882b107a030c33287bb0dfe03645de819f030204bc34e871502d2059c29680870eca0a6437081dd0b8a347a06cc4eb1a22140c57180d5038615a425784ad027a063a06ac50309d62b8c68885690bbd01a66938ce900a603440678cbd0d960cdc1fd88331006030c33287bb22f201a4296913107d605bc043829a819f19943dd8a7114de1b941d680ce81a3014c674836d01e634a45b18373070a330465e87250dca1eec92c40698f7649a2029cd2719d2014c65e80691192205c06880d518a203640768d2901e70e345b140ed86860db49868d1f066e0f741308b63180207741b986050b61036606a8c5100a632f406883431a4e33a468c879f01b20f741d68b6318021a2498681b71a0e347c27e85310c0a0bca06cc0d518a2349c0298cbd00d2230c4448ce91a321e7c69487c90d8a45e41d08cc116c614cc3f540d59a4e014c65e8069119a490c6748d190f3e073c5b181b701a903460688c011a3233a457181bd1a4e14240298cbd00d2233492188cb0f9a1e7c19b82cb07ea0c1c91b40d19a3233a457181bd1a4e014c65e8069119a490c3cf80d103e631440e780d585920bfa068c053197a0d0468c8ce915c606f4693850900d2233492188cb0f9a1e7c19b80d106da0bdc13086eb1a521f24683852f0a9a356a068c3f123720efc0878c9700b20aaa034cce91a321e7c19b8a7114de22cc683806915c614240de87050e121b1c2fa8d1f01aa300486b834103f6034406c849681ab0cdc38286c71a3e1b1469487090bea1a6c34c86eb05a61bb42ff8d230df2215c2d78c97258a0efc15f8e7b03fe0fd40748c5110a2344441e84a706e2093c360406999d20cdc68c879f1166341c5388a6f0686193434480d700d2300434181271a3e31440f8820301da04243418d1f06da0cdc38287090d321b142ff8d291a460e8c42b8cc10576325a034cce9066e1e7c4598d0701ae435c68f86c70e0a13c40348d1080a7349c6748d190f3e0cdc0bf80531166341a029cd271a3233a43cf817f122a13c4688817915c616f4365833700a60354600806901760b845b1882d036e05d2034c34d01e601a409240d59a4e4c1c2fa86cb05b60cdc07f85ff1a3e348c37385af10ae325c11b885525760b7c0ee85d480a7349c6748d1902f22b8c3cf817f122a13c468893070b7a1b2c19b80d5105a214c0df805281ab17d453882df05c2077411880bb18020d349f188b880a733a42de879f066e0fc467483bd19820b541dd817915c61e7c06a82cb00a60d34600417f9a4e33a468c817915c616f43cf8337119a490c5b181b703d60bfc1f88bbd07760efc1de80ef192e330416a80d505960b246008c5103b2086c1a687c91bde0c9a0bcc5bd0d961e7c19b891d118620b415e412791661a0c6838d1f03fe1932084c4f1024e34440398051155901a606a8ce9033229c4537806918a205e46938337021234643cf817f197a2d8c0e881cd07120bfc42a88c51166341c32680d703f607b40fc8d1f0d8e1c1438184f10bee0c146888d2323ce062c417417f8f3e0cdc365838305fe215495d88c51a5a0b8445987051a3e02ec68384f10dce482c6884109821201a462880d516c647f40448f32821305e4693817f1a3e1b1c0348c5101aa33a40cc8195197a042437586e51a0e34a43cd838b0c960bfc4298889055e1d1a084c195197a0d040bc8d2700d2314406a8ce903320bdc17d836d01762d8c044810919820e8c694879b05fe2154429923b100207240b785351a0d04260348c51032a32f41a082f705f62d8c04480bb06da05e4693817f1a3e1b1c674833701aa06641de83ed10aa214c462923b100207240b38d07025e2ef40e18ae30a064ac408485f50bee0164691821f04a906560bf8d1f19d205e4693833700d2314406a8199070634b40f2882d10a60fb41e08bbd03862d8c5718089017a3c54927903082ff33a406a806918a205fc8988ce9032a32f40bc8d270d960cdc06a806918a205fc171885525760b845b180c31a0e02ec429880103320ee415684c6860b0d340768adb024d06560bc8d2719d201a4628817f01aa0b8c42a92bb060a214c400923b118a0cdc0cc83411ed2435c05d8b63011205bc0b381c91a0e1b2429a8d29074633040978bbd03862b8c95885f50cba06520e4cce9066e06643268ae30392042c12ed2491a210656628817f05c6435c1a0885525760c147b48b6301120654628817f05c6215495d83051e2a09741868f810dfe16a47c1430d84e63cb437f85a911ad0c160ee81fb06ee32f2156c52d0a8a2d8c68380890d92) (ReplayFast.packedGroup 6 0x22432e8665002a07cc2fa8461089e10540158017004a115c20882430c0a054437b871f21660e6c922820d04c20ab633c85ea84c3113c00b826113a5054600a818f055a1e543c9824f02a2105420886f90bde0e6c157c30f23ed0ab620a8411157a48844d8424f882a104452692211329090e32e8015031e10542088aab0df217ac2f7867907360c3c18d8ab7080e1e54524408980d207cc2fa84150822022412186870bd5090e0c78ab9157618243cc8a6502a3127c54e408980d207cc2fa818f02a22ae40fe8abb134e1bfc3c68abd2402254412193930cc2274c0448f4e8487063c2fa806902a207cc55c8abb0f322a740c98603093e29920a8c415082205442f54193882a104455592211349054620a8411244219e44d589af0f1a26c2034c5f5082a104403485ef061e1c4a070c9af0f2226c2034c5f5246a1bd400a81f30056005c50a80690cca197480e86d9073608244e989a702a2077c15d8a4c80d317d40f9818f157601a455e879123c62932034c1f3157617d40348a4d03260f543528687059901a691a8a150da2063c00b841300521044195879d070e2a7460789a91226038453e92b9018220cc81d87cd07d601a4547856709b908de37b81f98e3e26b20f9c1f303f217d41278243203a08dc12e82550d0e0b24155425d94a217dc524423783e6093c0fc85f50486407412a82370056005c10685db07520af4156825c849f07cc0c78665049e1bf4157849f01890af69fe92010cb1093e11b828f0cca07e40f9818f0d0e0aac12e83e7049e1cdc06242b5956617e4536424f849e1cdc560424f893e063c39b82b5154108de0fc81f3049e1a1c11b42b594a21e3c9008ac4855f17dc54d8799156509564eb85f713a108de15585f504aa4abc15789f30bee27ea062c237018a298a11bc5f9046d093e39b81f983e617d40158017049e19940fc85fb0bfe2abc91a89a9041617ec53d860114c62acc22f844f0d0e127c1558a9b0a9208c429790f883f317d400b801f134a17e42fb899703f226aa127c1f3002a17d401580170486082412782b5134a17dc4d586f5246a4a441cd8993069607944ca82bb870643c215ac5f50bf617fc55792352522284c1a581df14920b14873424f93a217ec4c741f38bb617d40c786610cba07cc1278203056a26bc4d587990bfa268424f8996856b0b1c34382aa812b030404a42878bfe180453441f38d0e07ca130c08f050e3d14799827b1e3107ce54c865d0cc2176c0c7821d05560ab412e81f304c209ac12a42af85420512072c0e513cd0ab61558017050246ec13042ab882245242ee913c843b08744ed89d713861e6424f89cc84c310447a685dd1eb10976208916b0bba45da12ac411223e1774892424f882a00ac00b93590db6175211bc5f714d107f60fe8aba843b275c2fe89d28407275c4e985ff131d07f655c879b1499069e51e8a690f3629b20c7c1a703fa063c86441a7834e3d6a0fec0991ff907e6607806f252d07ce00b8a2c834f4b940d341f18dd6132a0b9c35703a60e5c16582c303ce05cc40541ef889e115c0f6d2970941063e0c781a783d63abc0d38f5a83d7005c9b941a7812e3ff20c7c1a70b4a463c0c781b7098d063e2098411034e167c26e85a5031e46147ad919723364d7c2699053097229ca0d3c18f089e115c2508441034e07ac7ad918f03da29dc0ec8a7e83db4d7c10784c683d7005c00f93e083b3104c208850909e224149c48a72834f12cc0c7845f1eb6463c9a2935f034e465a0e7d2b50ffa36820e4c4eb0a0624220dbc017082600a408c93bc834f12e4829419588be104c26384cb0dc64aaa0c7d0fb229505fe04d914a82f724e4511838114a905e6139865282eb014402684e082df0c4496641698b364a6a0aec0df24ce036a0aac04505da0a3c45d40f388b64aa482540d981e603640ac815d02aa3b920a8c7b9032505168a4851b1ff5049e04d8e66824b026c7484123a05a4814070411189022342087c34d099d042e38f86d90f461d9a084c45b11263ce207fc6c50e2e0512079d02901b23b6c0b18f0a81db2b5427f850918ad03964ff879b13f5036606c93910a6e3d2206cd0291e05035636492b0812b128c04a87f3097d03460dd810e819f1b143cc870480d313b4074811080b703440298d2719d201a469480cf197a1e6c3628b63066e0394381870501aa2b8c0d384f91a0e34449248bbd03fa214441e82b519820e848bc80d906220d0493a85a100b50366076930d1a3d03562fa86c5068603b468f86e903fe198406c8f690ba2193446983a10d76341c41e8cc101aa14fc5de40ed8d0617dc6008d23043e07ba072c79b0d8a2d8c19b88c3119a222492181eb177a039457181c301de05446838535267e05ec38a8cc107424e1a072c79b066e233492181eb177a232c3e681b1034e0fc417f8d07077a49246608d110742042c05d83930596300206cc1ff068619347b48d07074214d40bd8cc0819f349c67480691a521e6c3628b6301a2014c19b82db019e4724381897b03ba232446680bb017a205c9218ae303d62ef407681c31802048c07f80591a3e198409586131a460854165823c819f349c02980d116c601a4694801519d21e6c36283370bea03645de80f31a3e033c4168853021230040fb80ed024a42d4571805903620392092c34d242a325c16182368213))) (q (q (ReplayFast.packedGroup 6 0x5c2088a0504160ddc90e8831149a226c2fb85ad0b89067637f916c8323127c2fe81a682df1b74541834f082610443899389121618745498a6d157613a420c917e82171b6c30f85ce80bf015c012818f1272017c085895502de1e743cb895912ba1b6438f876482df042c4aa816f25a624c20b7c9490216255402f805712720094230844f002e104c22b802905b60cac0b788ef01b606444ac876b0db20db426687650f4e25041b0872512ba1b5c06092b9075e24d4828904b204620ac132846d0a2a20f429d8823110a18e4454419185b6042c4aa805f00ae24e4012818f082a104c3998791215225741d993cb244e1ce436e904b018225020b7c10b12aa017c012818f0056005c60787b713e2256436d93cb0c561ce4105857121f1042e02f8057127200940c7845f0056005c00f8029066e1e6c3cf879512b225244ae876b0f4e4cec8d9871f27964a3c1b686e30dca24bc09c89230806038c498810b021b06a40498fae82170efc22780170332023498482c301260fb47658f9b1fe63e3442a8515257634b48eb405f80ae24e40c7845f082a104c014810d021625543cf87951292257437b933b23661c7c00a892f0272248c3a889ad21361b9449a893106de017a085c05712720434012818f082a104c37a816f12921e5c4ae80150ea2042a0b7c057127204343db88ef0a8a2504014801701ba117c22784130822473c969831112621384060894509da4122086c18f08be113c00b8413005225642a8879b12aa04ec96986dd01b6132a079cef11f36025c73a40959b9e1d4202fc0931fc5015e0f580f300be00949e58095031e117c00b801f00521024086819106920cfc0b7839d075604f406d813f12b2255410e878d0e72257433f91d927be165c02b416f80be04340c8833f06920d1c18982cd004a02540798409002a063c0158017057a09244eb816f13b61e643c689cd13be34bc24f85b90c6105be20a8017082600a43a8892b01b61ac2086c05f004a02540b78409005204341ce93470052117c09e868b028a25a44f1892f033a04bc830410d857a0952079c05f03d60d2c0c880950c56185c30f8025279600ac00b84090f7e19640758145241e26d202fc44f002e023402f802501e60a6c01580950c3e005c315920e80bf009404a80f30dea18a4315805f079200ac00b93590c2e0d2c2ac9261242626d432c814480bf0f2400a83f9057a263c4e183c9002e019402f8e911c92026c72f40f3804a005404a845f002e007c01480f30792081415e892b021a07140e3813912ca4f7c9fd85a50b3e16440a78e53180d0af607593ca821b0fe41ff83c9004a063c20a8017082600a44eb89cd12561e4c3cc89df13b61bdc998871f021a1d4495b8765016e1b8c0714205812a0abc102868b17fd081607983c9012a00941028255936a1a2c0a240f381e600942278017036f023414d40f388be00a41d3839d075604f41fc8095031e117c00b841300521a2c9b992ab01e60b8c10e8783016e1a949df40f388be4aac0c780170052167c0e3878701b602dc4ac89550f1a257204ac18f08be005c209802908220af40f591e305de03cc1d3839d075604f495581b7093e167c0e384dd01b6131c05b894112b22554498893d11de251436781c90662017404a41b788be4aac22784570942087405b81b7252d08764ac89550f322522079c025279607ac075818f057a07ac8f1802527960bbc00a845f082a104c014892b043a0e7c09e80f31c5a3d548418751029e464a079c9d7082a104412a922101e60bfa12ac41513a6080c12a9383254d08764eb845f2556276c3c6873913be464c156821c85ff263c30289d085df1ecc0f585b6857f15ac3fa42ad882a104415642bd804a0af400b801f05de484c1a4806f03d60afc01282ef24260d2c0f582bd002e007c1a4806f067e105420882af0bde113c22b81ed0812117c00b8029093e16940e280db062a2c3a177c41508220abc2f780250d2e0af4230844f002e007c22b868107aa4984203834900de0bbc17f8305061a3f5404b8300861b00940c78017046a02944d589a127f61e648b4876b135d0c1622780171d22397c04d8301811a4fea17fc025057a005c00f846108ae1a5c20a8411055e17bc34083d5080e0d24037914505e73fdc04f8ea885df009415e8017003e118422b8697082a104415785ef0d020f54203834900de0cfc930840908be113c014849f0b4a071404680db02722f9458782bfa81a4fea15ec4150822488415e8696840b448c6e382791a1e4452079c4150056005c09585cf05de081205bc0f3016d009634882bf004a3fdc04d809f1eaa4b9475442e385c60bcc554878d15490bce3c9879915910b8e5608ac50f1e2a8216ac6e309990b3620a84110cf646a211fc12f20f908e611f830104710b169be81df03c2284a15fc0250d22451215dc3db24d902260448ac10f3e2a9215cc97f20e10ace5628791158109861f082b28487063c52a8a510f1a1e6452c9313148905160a282430a360a9c88442439f960a847ea4209812e3a420f9c1f322620fac85b41f387ce0fa485341518f322912044c79b0f3a2a82034c9170f362402012c415082217d40f980690112199432e815104860094302860314ca48844cb4151882a00ac00b841115722abc4eb85eb244219ec4d5820913f6078415c90e6804b) (ReplayFast.packedGroup 6 0x4f406a8057004a063c20a841114a2288c37682d1028629540bd93cb055a1b1439a87390f3207f4522816b12e6090c1f080630ad619a433f8a410f0a039435282170b9e292412e85ad03ea460c8cc889f09aa223a0a1c05714a204fc06a8015046e1b843728a49039218142fb824e81e704fc0c78017005203cc0e480e30dfe1b8c7128236827f00a402f845f011e04f402b818f0286294452c878d14aa07ac09f8159061a02da0acc057028604fc5028a51031e29643c68a5502a2005c014854501c6056209fc18f00ae050c0f58a5114b21e3452a80f3027d050e0c7805f011e03540a1819b0f2a28e41b98015038e07c40ce917283e31054209875127061be47168ab70bee2af20e3c1c7061a09e20e3c02900be117c047813d03d603cc05b419b831e050c02b81510052017c22f808f027a0094227801714660dcc00a80950302069c1d682050335069e20983b105c5060602f8415002e104c01483010a8a1d4450c80e314fe030c6e8409580be009400b80290ed60c042a28a1901c629fc0619042811f017c02b8025031e005c014808f02a206040a18725060a4dd4071827914fe2864061838505fe02548214181831e015c047815100be009400b802914a229643c68a550e4a0c149ba8a0501c628fc365815901861dac947836d074a069c52482ef138105460e39076811f015c0c784150826489c3fa8181011e0224528815114a9023e02f802508be113c00b8029060a1b8c071854b0ed60e9404780b7256e1ac20cdc08f016d06060a382ba81ab015c0c780d503e2294452a878d0f32296452281470576017c02b81f1031e035452a8a510f3229143c68a59028e00949e587390e6a1cec0b589730d16090a0b5ca2308be113c209812f030241f4840884507661544401816b0336216448041f1889e005c046818f01aa02240a18147057607c406a8057076607e20f8c05f031e03540448143028e015c01280eb03e207e41da81ff85da0a620fcc05f031e03540448143028e07cc345931283e707cc3cd8a33047e26120f9ca37047e26220f8c4150826426c1789226828f117c014813d057e04e20a1c2b30f361e5456440eb88be113c20980b703e2154206ac5f500be00940c7845f005203ac0e482d30dca0c1409e823701e603543ca81c703d602dc0a38545123e2a1428180bf2091035616986e5046e015c012818f089e005c52c8793148a04fc04783dd075a26543b582fd110e0cec296854503ba07fc4808a3f1492140c06a86c9097504fe02b818f05a61b9411b8a590f262914014805f08be0094182813d016e169409f40f3804a0c1402f8057031e113c00b80f30ed60eb417681f9011e15643ca89c081e70b4c37282370052117c09e844f002e07cc52c8a230f2629142a280dd01e60eb417689c1011e1562079ca45089e47cc1a180f31c463c140a18ef081e704640e18973025e03ca1a1d07d1e8a04bc0a08973038642da0f9c2d30dca08dc014845f027a005c3ca81c71472151406e81f9047e07cc4c641f985a61b9411b844f002e0eb4176808f0ab2277a0e4c057031e005c01484110392038c06d86e3155a0c342a281f9038e0d0637b871f002a26b20fcca41148a13c43c98e251c4e07e452c430d802e00a407182d58dc6104c26241c980be015c012841304f2281419886cb02b21dac1b681c9118620b41fd82d5147d07261988d0b098e28fc06a84eb12024fac5204159831e015c02f8015089e005c1868a590f2629142a28a3f01860254821837914461c941a081c9205605640468ee0839300a422f8139082610440e180b509c207248244341a086408c1b3814312e640ac7c6859b02fa4132186c71f0dee117c2278415082600a43a889ad0dc628fc2a580c32366410c09c83792136288a13cc18f08261e5413c86e3099509e602f844f002e0c3413c82fb06520234358432980be117c0148315027a4adc3fa427980be113c00b82db004a41443b5805f08be113c00b8029027a0d741d29039011e1ac477092b704f24cc44ef4315889e005c16d430d80be063c22f844f0a960c3418a904307d20e141b9902b143e280c2cd87f4862b117c01482fb236604e484d8315047e280c0618a26847f0dcc11f431592da030c4bb430d882a104c04a82fb0dee00543a842fb950a030c50f4095882a104c6e8809481d7017c02b818f082a005c209802914a20954075854514fe0c0450c80e3070a030c6e88dcf05f50c060c7805f00ae294412a854514fe009422f8415082600a41698305027a28cc1b98301028e245c05f8dd105f71d4482141478dca0b4c227841508260d0c44382fb0ea24f546ee8dd1028e365a180c01700520c0406e43058dca1c941d187668603095422f8029027a28cc1b9820520fa04bc4c281f3838607ca102c44f002e0812075c413076203aa102c3ad05da023c10240eb804a1dac02f844f002e4f2c17f872505c60eb404780eb13ad0b8e00b802901c60b8a17fca7f004a1dac02f802b002e00a43b2928f0dca2abc50c80e301860b8c1d2820d13ae0bbe0f2903485c7117c2278017005204f416dc08d016d095622f844f002e00a40e38aa10dee1c7c00a89ad0dc61b942a580e314fe286429882498186412a10ec41514c1042e20a810a840b15644eb41c7838e2aa43ca8aa0838f1e7c3cb8ac4834f29240ee84150056)) (q (ReplayFast.packedGroup 6 0x4820e4c0250f1613d42808a41151e29cc2fe8063098e282c090c0bb070e0f1208dc017003e10440388913122e240c2fe8812821b043453484f71521043627c850b14b90226188832104ad01a6012868d089e104c22b8411094201a4044811b03ca072426e84e101f206bc3be87ab056e07c4090890111e6043447d41f1948a27bc086897c8393075c17481f11212072448241f183e207242798a7683e32a2427f8a7283cb1f0c3d881af03af07940eb8a890a122a420f2c90d122e13c448441af88be104c22b841109ba064627080f90ae90486209841103ae06ec2848faf13f62a4404984e101f2261208dc0890236071c01281a7082a104490e87c30f620d1c00a8121037606bc4a4411b80d242fa044c44f08ae12840d3819080d3113c22b84a1034e1044034806d088501a60e581d1068e0094200808902361ec4230845f0e620ff43e1844f08ae1a3434981a7082a104490e8015002e104c014808d0a9e07944c1856f0d820adc78d92c704222f9414d895d12a224bc49a892b00d20aa20f2c025080206541fe819903b20a6c03482b7211e45c44e481e511ed0766209841101f2139208dc45f005204f2044c1a7004a1a4c0e887c3032a10041fe87b10d1a1e2c20a8411243a022415b81f11e6207cc0fa8a8f152e24245448a9113d61c5c28481d911ba046a0fac413082213720f8c02503a2100404487b10f861a4c0d384150822487400b84130d4a173c0f8937303e6137414d8a8f1522272454685f71bc507ce22f8457030e15d20f8c02503a20ff420092068113069c012869303a21f0c0ca83fd0d1a0adc0444195882a1b0c36286cd0b9e2aba044c45708be00940e887b109a215bc20087c303321a4c20a8411243a07c48b8808908be113c2a48777233e1cfc8d2408988be113c20980890dd6039e2a784c48113069c012869308be115c0e887b109a215bc20a8411243a06643e1840103e245c400b93731efa00540ca8253052a016404489d711ee27344e984f901cd07c60f2891f0aae24320f2c1e5004a1e2c0eb81d91182232c96a889703e22a7455489ef0e2e046a0f8c0250f16155c2ca853312b90796562855715410486489891f121a048448b419580524de40ca41d9867a1c120ebc4f909e62a820e4c4ed09ce24320cec5570a5e467a0c9c0c5032629943018ab881cf0d1c09081bb01cd048636280250f1610540ce88e3118a1c0448a85f711fa24440fd8120833b1c5c012878b025a23cc08d88fb033a0fdc33489090aae1dca08dc66b0ee9039e38b80250f16104c208833d019e230446592d50f9a034408d80e7060e1bbc99e85550cd219ac27289eb04362ffa0e3c1c7037206ec52241c7920206fc48641a78d2a00920cec21b2801066e208913c832301b494b418193260e1c4ca417b88c619f20b7c4fd03b105ae236837a82cf0cf42b641598dae0fea0a3c4130549050e2368220827f166418f413b88da295a096c78f03ad042e239906e80ab124c02a40f387aa48b2075c03520b10206040924081cb00d494540e188a64af206ac2c5134a264c0f2898e817b084c10a89f6811f05f4830408993be287c1c88c2e80d301a44958381137901a61ca837f1269018e209885880bf18a44d44057882a1044532921d132d00960c7802500be018c0448069011e039406a93cb00ae2b2439c904b098e0bea02bc02500c6063c07280570216017c04780d500d21e441e18a1d15660cac1c280e1123606c405e87cf106620b44018853062a0fb4096919102cd03860128063031e0224072805702162acc0348a1d011e017c015801706a204ec4f88a8302de4c6406180e103c640d202bc05f00c6039404780d500d2015c012818f14aa28149e58739209602f40618901027628fa072c0e500c61b6404786f500be117c2278415002e104c01491cf011a0c2c4d687510e4a04f4075845b1e8a052477840eba086408c0a68ee081cb018c36c808f00be0094230844f002e115c3b5876506c20b6a047c06900c6005c014808e811301a4031801700520224047c0e30276036a044c057011e02245028a5500c6017c012818f082a104c06a90a90766489c36e8a3f0a6a0922047c063004a117c22786d90e3e08dc3b2830b239d0226031802508be113c00b802900d2022409d855101c6023c02f801700d200a403180890276038c227845f0aa2287454180c3209614c4552814706290226044806300d2005c01480db01aa0094047c08f2795035622f844f0826154404ac6dd0995023e0c78739004a0ca486083eb2445022602f8069002e00a406d8057089e246c50e81b1017a0e14821902b07661fd495b89ed062901a6969806380be015c012818f08be00a406a808f027a04fc03180f314660b441de8373012a022456093cb055a07ac39c81fd0de2050c07580bb03661624097898507c24c4c2b58655032e19fc03480e701ca0cd410b82c31819050e0448a3306e600a422f813d08220ecc0f9916b22da487c2b58a9109a645c204ac06300be023c0798a3306e604fc014845f027a063c12a8095236626140978ddb046e060437281a681e7018c09f814301e609e416986e5046d050e031818f0f3604fc06a805701120ab40fe819100c6017c0478a3706e6035402b81eb0052117c09e80251eaa45cc22d83b5076607fc8274063827e00a402f845f011e) (ReplayFast.packedGroup 6 0x2f48c54089818a015c16382c10596275c4fd8a5107a2022408240bd804a1a348c680a3082217748bf40a380c6015c00b801f018a01cc01280f90d2600ac4d38ab90f8601743148a4d155640b416580e90416439a031c057002e007c0628073004a03e403793eb012a1e2c02c86c501a2028c03180cf017a44fa07cc41508221864073c68d0bd5033e19d82150bfe04a411e40bd953a13c454740638146034402b8017003e031403793eb012a0094039899d134213c40d3806322a9028e068809500ae005c00f80c500e6009403780a30d2a26849f5899d09e21a4c20a802b002e104c208868d0bd6269c05e80cf00c6039c42c92030415039e4d0845f089e266c2a4852f2341018e20884150d1a17ac4d389a1133a13c437e86930f16117c22784570bee018c4d287b1240615bc4d8899b0a920672067d0fd2206177487f40bd882210542f589a703ba462c9e180f881470b2c19d80d1012a1b14012878b00ae005c00f80c500de01cc02c80cf017a17d430c86210af2232440b82c70582028c4e68a9d153604849ad81e307a2077407d8a0e814700943c580950d8a02f42fa857911862224464881700ae005c00f80c500e6188430c868f01a2033c19d80590582039c10a823b03ba07ac051829913a1028e0ee80250f621bf404a878b03c6028c4dc829b01fe287a073c095004a046c4fb40bd81a2117c22b8057002e007c062806f27d6009406787b10ade1054208868d0bd602f42ff8a9d157a2a3c2ab84f1231102f62088415004a031434685eb0d26033c19d80d1012a1b143c580590af2232440b80e70476085405e8a9d058e046a073c02500ae005c00f80c500e61a4c3d880d10dfa02543c5806f03ba0c248c580e715360b1c0f180a3141d039e9f5841309e205bc546885903c6282a067c33b01a2015c00b801f018a01bc9f5809500e601645228a41058213c44f380cf059a23245268817042a17fc11d918b148a117c22784130c4229240f18a0510b2152451f852f230d034602b8017003e4fd4062409580ae005c00f80c500e6127c02b8017003e03140378413154a039c08c93eb1526034427884e71582025454140d180ae26bc0688a55021f0b2c89f40e7954a034452a81bf00ae26bc1658025002e007c062806f01ce1eac56090ab27d613c454940e7954a034452a81bf00ae26bc165845f08ae2b2408781af0ade42ba068caa500ae26bc012878b002e007c062806f0f621f0c1a48ac91582043c08b80d101ce10141b6812d01de010450e89151182230c96a882d1b3a0ddc51b81df073a276a096c0d1004a1ec43e18ac1022e2a94564810f08be115c2ba89890356434a073caa5004a1ec4564810f00ae26bc22f845707a20f4c4ff857513120b040498fdc81a32a9401287b11592043c02b8017003e0314037845f089e115c0148401038215d409c81eb12b2153c3b440c5804a03142fa80e7018a17d402b844f08ae07b420884150bea1a342f589a70f82127c4d585fd132d018e4ca89af0bea26ac0ca83370bee1c144d288c32786087441681dd1326018c16f40c580ae034406280170d1a1a540968ebd1cca0a8c1588990825b029404f93731da9048e2aa855703b22672090c9ef0f8e279a08dc78b089e005c1668a4d13a61ec43e18abd15721b142bc88c125aa04b44c0811b1b3a28bc1ce81b6823715542ab81d9151d045e55284f1035e2a4a087c5550ab6155c4c481d91525031608780d10596104434a80c5093e204c51e410f8f8e031207fc36d01fe24c2051c10d139a275c4ef86831182230c96a8889025a2594051836d01fe24aa086c3a7052d03a623393ca81a3009407480d100ae105420885f50d1a17ac15589a681f317dc4d240e981a217d4073d297082210542fa868d0bd6113c22b84a10f820a1c53286091571034634a9144818b1a540f740a387a6005c014833f05ee0bd420286eb0a8e0372044c017003e01bc08b804080c706044d7405d8db6005c00f807300de18942ec405780ba015c0d3841308224a5c036849f12362a940dd80631526138407c81af13124a344ff809303963eba031c05700ba069c208849f154a4a5c036891b0376016420a921d1576117c20980e909e6018c560833d01a21fe44668089018a17dc0518ab321961b9c95584c4818b2a9422f844f0826059c36180e68147117c20a84130bba17dc55992030dce1a1c26292ab21a90226560833d154a2a0c45980698f160092031d29700da246c00b802905d2028c0918a83143a0304824405d80ae069c20a8411243a29b402e8063152613dc27a84e912362b049f48a8280c7005c209801f00c5017602b8a6d082a104490e8abb034e005c209801f00ba10645498063a7d645f4038808880bb29b4208919d056a17f43138ac080af069c20a8411243a005411680170826007c012869300d2127c3e087c70b4616a42ce84dd00ae018c038811b018a017475140c5947a06e485f40638822104c26e8063021a031451e90bf036624f2086ca4d217e06cc4a840c58bfa462a031c22d08222ae45348a51152242fc20c81a91c6646748a6898503260b24161810f025607dc4da4057804a1f1c3e084150822043408d8057157229a45288a9109d2106453f920312aa03140d990ce80af00943e387c10f1610540e48057147a29742758a5b00c6480c2638a07018a)))) (q (q (q (ReplayFast.packedGroup 6 0x28a08ac03f023222f43b68185022905de01e931e811f05dc04740cd819a138a0b9c24d25d905be0c5877e82cf319c6d041599e3e33cc29586a90ba900b604280b1005905463a886c1064e0d7c1db412d85da4de2094c3c705da04648f5412382ca05840a79171262e410a090c28104d6447208dc119214503d607a8776822f1d8c14782ed076e0ee41e7836a8223145491840c381863b12082c6410209043e2ee80c4821b3a1c2e18eaa81ff125407f41058a46032a07fc5230c8a032a07dc27b05ba1cf41cc40c58096031200bc017088903e600b857c81df005c1ac40cd802e0332074c0171049038e00b842681b3005c31e40d5802e44b2069c0172691034600b932e819f005c33b40cb802e11a2016c017005903260a79060818b0a9c31d8110818709a4150863b250d03061378ae4817f455c8d640bd8a2e11aa006c00d088e193c0f440a380720b740b9409587aa1ea4998408d82ca081a044c1a1035a06940cf8ace80db362c89f406980d201b467a84ef19e101b628284f519d901a66738ce509e2338a001c0cb0006032202ec4d10851015e00b872b0c7a1fd2015c017044608a40164029806a116c0454025809e08aa00fc47125c1005e012801f0f76015c00f802900d2063c3da8a5100ae00a4034818f003e005c3a48753148a117c20a841308ae00543d286c10df6260c52080bd011900a60348017003e1054209818f0eb61d4c3a48029002a08dc360802b1c42117c22b89830dea1bec296805d01120e145058a1900da02362788e3681132554498895d128a0cdc365855709e21092036ca1f0aae282a02eca0f070a2522015c1b3037e2522014c01f002e1d243a9875b00ae105420982d30d821bec18986f505f200a40e381d703a237aa014c45f089e46d200bc44f002e023402b801f002e00a402e81c703a201b401586e30eaa1b9496380d911de250449880c1205500ae04a805700ba071c0e88015003e08dc01581af12ba117c22b856f128a155c861402b812a01b402b805d038e074400a801f082a022437d86f906260c8c37a8de91bda21d43ac869520c2173c0154089882a104c3a58088812b01b402b805d038e074400a801f082a104c4a480cf1bd2022605186c080db015c02e81c703a2005400f845f082a104c014818f00da02245228949012a0344360872523ea04f44d090610596290a04ac94900ae074400f801700521b8c36c86e5258e03541b680d88113063c02b805d03a2071c00f8017005202fc04a80dd01121b6437280c302a102263cb805700da005400f80d1046e03144ae8a8505f60222062c461089e1054209845705a6034c11b86c106c213244ae40bf80ae01740e881c7003e0b544808939002e00a406e8a3f0a6202fc81740898a6240ba02ec057003e005c014808906da017437187550db21b940c7815101c603540618939147e2944502853109fa0312061c0170052038c3cf933b14fe255450c89fb0a62030c161903e81ab015c0a8801f148a252453b8aa1141e06cc19b8159105a4cec42989ef05864a1202ec08900ae007c02e8a45129206cc06a80cf80ae29141b6801f082a104c3c58759002a1d2c11b86fb0df21bd45548a89153a2a841e1833707e2215446280cf1536173c2fa86210e1213d452f40cf8d8e17dc381405d8112015c00f845f082a104c22b841100ba033c00a874b046e1bec37c8983017a293434a868d1c6a38f42ee8e3e819f015c00f818f019e10ac00f405d803e017406ac18f0856034602b801f019f0d040a8406d8dea1bdc0a8405d8112007c22f844f082a104c22b8759002a1d2c11b86fb0df20c4c19186f51306128434a85cf0056017403691fe80bb1bd437c805d1bae38546c78e1b029e108a015c36d08be00ac00b8029027a0e8c1d2820d0ab209444dc89d71392080c06a82ce80bb0b2c02e8e2881130224014801f08be4ca2062c0c320a9022600f844f08ae022425092970d2a1a443b540bd9482155c52c405d80ba26c2044c057003e022403680bd02324fac16a8be5128a250449c8949124e139c08740bd811201b402b87791272252449382cb037e429a051c45f00521c943a4813d0ef1025616a801e8113113c22b84a080c70f4c07790f480af01a402b405d8246156c4b04057803e1ef40c7401f812a009402b8017003e0314037807300b2117c227841127d6028c05e80630f821f0c02e862927d240b42ec85490d861a3406780890a5e139c8b0899d05962902044c9a11536283c52282150bf6078c04440cf80ae005c00f80c500de01cc03186290bb21b0c81693e900ba00943e180a30d26025402c899b147e29ec5048215059617ec0748089870e0cb2031c0bd00c6015c00b801f018a01cc012869300de4fac20a8a910112127c3108aa12406139c53f408980c6015c00b801f018a01bc9f58a91135602f40518095004a01640158413155e17ec06781dd041621640448a7f0472139c40a8aa1113a4b543e387af158e294456284d30afd033e051805700c626ac2fd8095042a005c00f80c500de4fac54880bd004a1a4c02c8413019e03440f1819b03c2286426989d710b2043453f8a5109ce0ccc550823d0f5e205456292d50afd034634a90fc819f015c03189ab014617ec04a86cd042a0314012869300b20b1c04489d7143207ac0f1832d06da0a7205ec0250d2a) (ReplayFast.packedGroup 6 0x43bc28c869500b608f2032c04d27f5012643280790091016e2d292ab04c203cc0e64053813e3cca026c20f08821a542d28a5323560c0c029804d007a046494d92ab14f2439417280da80a719a47678ecd1da612ac76b404d841e3d3c22085a50d2200546f3845d060646ac52984730d2a083c334805b049600fc5068a791586472c066804f009a4c6451d854b25563474940806503c2014c9ae8069039a505c11582a719162f8c1658c4480b7169418191ab01464aac09a866925023d6c7a9808f0ee20eac02d40a3853a023e7ad8f530ab2160462540619e9e10e4724400f801e01849af8f5080c3003c74d8f05011e003c6318e9b27f5003e0478061001e028c9728ea5013e3fca051c08f00c23d44007c0f1001e0cbc73f809f1f5d003e239848b14a645a42d2800f023a0bcc8b4804304a6494c3348149013e08d47c68fc1035a4e4c0618fe301463e6a0d6c04304024c3c158814517cd05268b4804324a619a47358e871cbe08c415181ad2726030c0a48e9c835b010c1298201021a0ac45f340f19e0a031652993fa80c3023c8a080151e66429c0418473091619a4529916924a616946f3800f008604740309393042a1a4c0618665226206dc8a5854d13522b740ce406188620994017903b1faa4514748913f21ce4f2c02381030b8608cc03087d5101a22ac88440c3810a147c0d48a80811f03c40d680c3011e3ed486d90cd21a2177421980c52141023e74d8ec31e0e3c3c78484890546012c2ee843309ae218c43288b50fd219cc9bf876f02e2261c9ed808f1e19030e0d680f101864d7c7688f751ece3d7c2ee84330439030e3348e9b0b4a075c34980c31eba366c7b18ecd1eca027c37f8e4b02324a6c8f181e31ec247649dd41e38d2616942398519091a3c444f681a10b0606a2061c1d71d363d5424086931d3617740f18ecf1dae10cc37f80c304223b4c43187710b0222d443d87a1058619ca0f1c5dd1d36027c15182070b4a3a6c08c81cb02e24dfc3f3885f047e4f120ebce9b1e9a3a6c7aa8e9b048106b60d6837d01e106b60788e9b1e6e3cf47638f350866078a078c0f103de075c11c81ad2002027c9728eb0835b12048fc824320263f140d68fce848711f404f824325b23ae2121c5dd230e10cc0629120847303c40f78f5103af075c12182391f62027c9728e80848708e4862848123f2424c0d6909c8187120478880c31d91075e7a68ecb1e0a075c7aa42078486081a0ebc1d7047f10cc7a741d78bba1694151848108f24f144318865116a1fa4339937f0ede05c49ed8f5302fa0a3477881d71eb507be07881ef2302464c11f9015201210cc0038fce847f0a8c2ee91870866077411f41ef81e207bc7a6824f217907be078824d049e431412790c71f5e07bc85f424f88f619a410791690886010c09582530b4a379c18191df0d2e153c3da86e303ea132c9b086bb17b20bca126cf5501e209067ab8f4f03de3b2a11cc479041e494c2d2844306064e12108d3c525a23b4a078d141227a03c4799914523f2083c89f903b21ce0844748422b84563caa078c0f11fb645448af915d229e0774153910c81e309040789145227a45a402193cb1d22107c87340f19e9e39247ab80f11d963d5411c8f4c849308cc2e180610fae1842121c43708663932120c20f04773d3c7ab8f551e9a10cc11d423f818a44a211ec59708e6123428c93db0ade06244398a4e84773b2c7aa8239a55a3c9211bc09b228508b623d8a8084571dc47974229898e34c2110c4b904bd06160c288e2843b0314794421787560a6a0a4c1491d19079e3f781e6842b11e404184910a32032c31f81050b364b040bd898309b203820e3c28b038d00c601980312069084e37f8ca88423040c3e9420d830e427a084c52d02120ce209cc82f09be149c09c4207818a390a0cac3650e5a0652102cf9b02963e32101cff923f23f020ffc2310b8600e491989cf1b0904ce25c81e4815b02b46d087fd026507f639f87e30fc215dc44193a321bd07ee01f915700dd07e632d80ca833716040cd41f78e7e090486f41f58f764f320f9d1c311bd06d63b881b480cf08c403341f1a076053c15c41ef854607720f6cc0f25a647b48ed92e883d718cc07241e98b86492a0f2c1610e72237c07287e1089235d2051c0a31f95078e2ee80c51e4107861ff83f9064d077e1588b3683bb10cc3ef41d9806e09f404541d78eae2a020eac8650fd24dfa0e4c2892715071e01a92a48383027c7f741bf84fe0a1478c4177864a05da000c00110f906ee319890e802f130c26080168373046409641b7a10e1e0439480ca836b0a840d241b390d244220d2c63b034a1bca0d7c17d1de1069645b867081db03b40d24195832a481c04280ca811b11b404640638382018a003c26d000d06b61338276822311b40884049886a012202bc83500ad06ae02280dc835300543a64049806201220d3c4890fc9069656b826318a9047e12382e707fe047c1a941a183963c5c0e8419f995606d4656419da8523bdca158b8a8337108467b8d550f2233d208ec6fb20bd009e02291c70416009c0ea80db023a4b9a0cac72f06c9064e89882dd1f11063e876828122e100b601e802c82270114176811326ed02fe08c803f0a3e02c405a92f7023a02fa0a4ce75014705240514185896e12d4350418188b63e147c540a384ce)) (q (ReplayFast.packedGroup 6 0x33207ac09b01e9028e04d9145129644f2026c1c9014601340c3935f0546027c0cc8087002614b426386691cd639d425c814b03bd07260cc80a3010e004c296804d0cd24d7c0c384c70562051481d806d20e2052c59b4187a6be167c0c38525016a4a520bcc5c3006608cc0bc40a38332028c04d804d03320824051404d83324b940264049891a01220e3c033049106de23681f6836711b40fe41a988da08820d3c03f03d9069623f8a6a831f441c0c74177863205da079c3e701e505f6607817c8213120473740fb88da42e2079c16301f5031e33181a8809b028c04d804c818312342cf803f00a24be421e8429276a3f0c250830309b611d434b8e0d0d6646c2026c0c1009a031c296859f091a110434a84a114f2452c1ef81190b0a01b408440c7891a11046f39140809b005406080a3018e11bc026897f18c64514838913d0a2a052431d9108809b12342cf852d007e19a4263903b00da013402880f2809b45142cf8669227a1774026885d0fba237c13285d31a6616148a586930579067e08c8169036e069a063c0f5228a44f4063910881eb294c8a040a381823ccc9f882a3014614b401f859f091a03d412584410d2a29e48e58ac309424c6408c83df2812131c6448c9b0a0a327a07ac669021e03d435993b4833b1614109410f9eaa3c940638f4c81eb096c0288491007e19a42cf80f3887a10a49da92f91f8623e418184db236211d47068696818f10cc087400b8972040c236873f02c614f443e888110761fb400580c681e3027c85340c1800a1c74007cf05000b003c06080f10136001478c8695054612247a98f5b0ee2069479240f1801e03047998209000a3ccc8a090e70d2a452c2c2846f2286144c3b880f1227a318c348903b0392451a078d1430912134c2b081b311150016078819f01e2026c05182a31e323d547a985130af600147ab81c708524ed426885db0d2622c43b88f5a81e303d4799914521ce45048a180f1033a44f463180f2833b15ec24484d303aa0132078d14321ce03c48a38c6305124e2c81d40c1818206740cf84410d2a1a4404d848d0b3e12841ef82a3014615647ad8585053230920cec0c1001e1a54348914b033a3cca084c4c71936024c5df818702122d920ced14721ce45042ac863301ca1ce401b81f112cd030600780c1033a067e04d93a0833b026c78c819d18c6067c0e3c693015a3d547a68f5b046201342ee81c6833f3d341208f54833b0a8c051848d0b3e5024263819d08ea128421e86930cd23d547a68f5b0bba1614699927b19350676263940905463c640958f5504823d5c7a68aed087a32741ef88f88183003c00a80c101eb082479940c1891a167c79990e72282075c23a84a1087a1a4c079913d023200f406080dd82fa03d406e40c1823200f44bf914b0b0a10c4334931d23d2017c060929b03960ffc1fc81890f060c9c8d68873043615bc29084c50ebe06740cf814f054e41b2060cdab01824512079d03b01e644220ebd0e72282167c33480f118c61a5c9e580371dce44c4200931b0212451441b903a83ab144c430888d0ac21dc42b2400d84fe0912002c231091201f4236827f0b86219c002800c818300dc237804d0bba217443187dd0f9606b404580c122f1059e0b08166838f1bfc30741c1881e1ce41a241ad88de43da0a4c48900fa103c435804c81e709c40f992b281831bfc305400f81820524079852d001e025c09281758b4a11cc01e811908824a6c34a807126ca0c0c97581750a0d0526296800f0e3a0304296800f012e06b409285a50cd200f408c8c6325364d9434981b709ba47640a441b78b4a1464246898303c506b69fc812518c6026c078d14501e2451a0d3c47313da07d434b417da46a26a406f40c18a5a003c04b852d001e0494296800f01821c7423984410cd2294c2d2869511f21284181869114764aac02d91df0ec2482c0a4c09b229604f68a1934322790306296800f018204de04b8124826b11c40e340c18a5a003c9fc80c101e714b438e800e8183294c294809b018211cc2d2866901e2451c3b193b91e22183434992ab1352452c22c8465036e067422d903a81e30a242e1801f114644f442d804c8183026c06040ef85164032003c433000d03368a381dd2279030e04e8e90818344c489e804d10ba20740609108815b3d342198f5480c301847aa40a38b6a004a03cc5970b1d01a601e8429276a014421e92f9026e46ac032d40312e9013621993c48027003c0098ff325ca450404f8ea480273d44007c00f002501262cb810b01de163a009cf051f5e4b94853809f1cfd003e00780490862013423d820f0b4a4d7c630937324a6379c181801323be4aac34a86910dc61dec51d813d075601a2026c00f009201348778f4f1c9210d47a6404d9e9e294c21891ab1ea61694181869508e619a42a5805b12663d6c9a18f4c8093003c02680650d220122034c1cd00f20742024c66900d243bc9ec935f0146397c7ea8fc1045e3e347fa81c11fe2012444840a38146027c05182a30cd201a49299373002643bc2d280ad264608b44b88725074a1b8c34a8766815b3a847518ea71cea36840be81d4814719a4034925304ca4dcc00990ef27b2169474990e7052e028c99183a50459028e8848c0703a6069a047d143207641c456e80ad227901e69508a1723f50196032800e80d3) (ReplayFast.packedGroup 6 0x2c238805300c21a34529847324c6033c00c8085057a008c42e87dd00522b7c08c8169117e27b42b98347020d008e005805314a6018434680cf091e146411e867f0126012c24182bd004619e46f38431002a167c4c192630d16107426887d9031201944e592ff09e227144d489d480cb0a6414d81a7023e038a030c68b00163acc030800b00ca024c219852880cb002c09b8061001602cc69c8065046e014c289857b01261c2c932817122721142032c0b31a7208dc23880931b42217443f868d00da01940b540b380a6169434680b3023200f406e84b3046e14a40498da110c221e4061817e816714a411b847300a616940bf86ff0126368443088790a1a12cc9938adf039e1142049c09b227901b68c2816720a501860058061016604dc049843100a6318c294868d27ca34e404d84c7229640ec03686ff02c22daa049c0530862123c6f340618016018404980b38bc604da049c093026d02b60d6808da3aa0232049c05318c610f4294868d27ca026c263914b00da4eba030c00b0136014c52982088017002c049868b015a014c7ab800b00c23ccc9fd8f571eaa3d442cf868d1eb6161439c86ff017a069c059849b1a2902f67aa8f571e32411c0958231182247b46a540b3834e2a7c6aa80ff0ed61d94371801b281234d2056c68b1e663d5c00580611e4a0a7c0298f55057a1a347ad823d019e1bfc33f89b313f20d5414c406180c2024e34580ac80c33d347a980531b42218443c888d00c23d442bd870b034a3bc40b880930d163d4c7a8857b1e9a134c7aa80b32272231c22185271a1102cea0480c30165024e7a980611ea215ec7a68da110c222340d281710e163bc442e887f00a616a47ad816b281244e49fd40619ea61a2c23980530b4a3d347aa80b31b42218443c8581018612cc99380bd1de1002e02980c50016024c34584310b3e3d440308f5518c61a3426394091eb64f949394093818a4fec7a88f3301261a342c28f5a8017031479980531ea60334005868b1eae06fc7a8857b00c2411c0958c631dc2502405d82450b523d6a005c0cd086201547ab80c526123d4479993fb1ea6144c2bd84871b2e36540298c63085200fc77084d1105e02fc8df8f251cda002c4458f450ac6291c0d740cd818a3d447a9857b1e664fec049c05318c610f42639409019a33f404982c31772071467040c5818a014a05dc0bb097208a2068c47301a1033e2398519019e08f2072c28503c9038e8ab8025064d0336529843d276a131c06640df8b3e0c0c0b7401b8232011408982ed025a4f1c06f815d00364c7437181fb07f2445c90840cd8cf6322204bc27f03a636144e7930a80a7014c07880531cfe4b9404b40c38866112a050c0850a3e032a04bc09700a61c7204bc0531e09007621e801d014102260448acb012e2be2050c42901c64ed2029c0a100a502fe21e9254812f03f40de809681671a347ad409d89ba43849b24099819e15ba04bcad1176e06c457f40918b2e146474c93da811f09b40ff405381864b940294071800a3d62026c4b902ae040428891d125e1001600292e5011d0016038804d000a39fa047c071011e001404d8f04811f001403890a6810305040a9901e80e30284029804d25ca3a42029c0991e650136002809d01e100c6043815b0449007e8de801e801f4d4403b400b835225bc0a14005801e025c0028125001d001603880530a2606640078087000a002c026866900621a4404d800f00e211bc8849145227a18ec0a44065813601b2029c065001f002c00791f900a60202007c08100e2002c0cc800f26be4e4c04f852d098e19a4898806d05620514047903a8103002c04091f91c92020400591f9009a19a40188691021d0206038800b033219a4007935f27260ac40408e8d054e14b42638e9d1cd612e4047c163166d02060cc92e5001d01c60cc8013026e06640098087000a002c026807102320204147811b03720bb4089812902aa0b640598d9f01be17242e68247098a054435681168103026c08c80151c22450405f85a503961a4c50b81a080e3002c0cc8013010e0014348804d00e219a40188081013645148a0913d207610cc2d281cf0c1a41c2040c669009a002c0cc8013010e0014038809b006211d48a29141227a40ec89885a509a610cc0af808f264e0ac40a28933167101c60cc801300cb013411b4031807e096c032400b80e2002c755809f228d002e0cc80cd010e004c296935f08ee01c402684890cd218cc23684c700164944048826505620514018813d097227a404f914321ce44242898870806314b42638ea71d2239ac7438e8d0a2612e44f4808080170664043801326be013407280f50a264f64319848900fa00c409e800b05ad04f604f903a81eb027c8a140e58c663a9c74e8e911cd6144c2bd84b9036d0336066807127f5033609b8071a5ca01c47598f568147110453c4071819a0664002804d00fa18cc03886950882096c53c8119014603942bd809b08da18cc296913d00da07048a540e5a286466c826828501c9028e23686330a5a3d4c7a694091eb60d6c0e040718332001401f804d0cd2028c032c43d00a210a49da92f900ca01c2051c0cd08da013411d82370a26028a066c1990026001402680f5019a1a542208a7921c2026c33491412296169409e830300b503360cc801301ea026c3349145028a))) (q (q (ReplayFast.packedGroup 6 0x166c0e881cd091a017c28c80190096479402d922b0d1619e4217811d0232110a025d14b024e4a6c0b5401388e6166c009804b091a14640658643002a02fa025c48d08e61464009859b0131004e23980570096123428c80cb00f2191c353807100261d9a03cc473091a034c038c47300f1012e239859b091a1464038805721de01f4025809f0152138205fc519091a260c06140b3a796015e05f8f110166054c077828100ae08340ae814d0a324aac3328928817f166c05f40c38216129c07040bf891a11cc28c80c281673c4402b820d091a11cc05980c701da0364082811702360594090815b0f060d5c1ea80be81db02cc78880ed0d0e0592076cf1100ae083405980c70d0e09d408b811b02b60f9c1ab8a2113760f540d1855d24d5031e0598f1100ae0834063868702ca24640ad40c781663c4402b820d0b36146423980d9022e046c0b2812102b60d5c0a680bf25d6505202bc473091a015c0ca83d927b502ce33482b1091a11cc28c80b30b36030e4c180c700f102fe28c859b091a260c05f8c3b18661e740638c40817f11cc246851903f102ce788859b08e6021405980bf04ea03b40618157054226cc92d8078818709d41ab80c3137628a40798a210cca0f8a079c79d24b628d2076c363106a4f6a061c2a107ce278483589e4817f44c408982a10d22064c08786ff13f102ce042817b22f2452c0a682a1125902a618e8782813f12348d5869708760242033c48b26cd0196053811e8073229499085528067029408f400986ae0022009c4730b4a1a5c21f84b122ce10046b3851d039a07449f480648007000c34380f4800b020c08f400380064ea40788003249e19a415891f9011a000c9d48477023a05140a8813b01fe099c117810317a24f445694003800a000c9f9817880070a44002814100664d7c0b3803901de074c14981872262066413280870d2205c400981550972040c0b1823303ce000a002c0330332021c009802f000a1a4c149935f02a21bcc410810d023a03ec41480f280674b941488033016604dc0a04033852600cc0839131015204f2019c08d006608c41178691017d00ce01982a101da02a4061403384ca00cc09a80c307ca05b2019c477006602a407686f3103e203c0a182dd23e605a2017c02f0087023405492e501e100be04b819126e6010c017847700da06b4236813b012602340a88067013e02f434a80fa835f4f540c2825302562c520c8c1ad0cd214b4158935f023a0644263814501fe12e459b41ada5ca021c00980f1035302a40464047811e04340af808d081e12040234137815204da0d2cd55093e34920d0c4dd09c61aa41888710832726a447a92928247043409181b2828709bc74a40098c72050c28a8008800b00141014191800a08120c3c005032506060028180830b0014987417f800a36f20bdc0051f4905e60028e5a82e300147ec416f800a36ea0b5c0051f2505a60028f8682cf00147c44165800a3faa0afc0051f3505760028f9682b700147d14157800a3e620aac0051fbd054e0028fc882a300147e54149800a3ffa0a0c0051f7d04f60028e5c827700147e04137800a395a09ac0051ca904b60028fbc825300147d54125800a3eca08fc0051d9504760028f8c823700147f04117800a406a089c0051fc9043e0028fe8821b00147f14107800a3eb207fc0051fe103ee0028ffc81eb00147fd40f1800a397a077c0051f8d03b60028fa881c7001480140df800a3eda06ec0051fad033e0029004819b00147d840c9800a401a062c0051fa1030e0028e58817f001473240bd800a3fda059c0051f4d028e0028db6813f12140da409b826a1f6c42d87e3116a15dc01a815f051611c4219807b0c6619bc24085dd05d6446c97092d10836259c3368719094a16fc2e083cb1e81022e03d846d011611fc269846d0af6144c3ed87e110da268c44181a50ac218d431b8539027614ec1e681852679025e0028fae812700147fa408f800a3fba046c0051fa901fe0028ff280e3032c0bd80710add01f635b852300e206442b740718a461c9c065406da6de4ada032c7890f9101860b28060803f0a242e1801f0115018604680ee80ab1bcc8e181d8808f01fc28a80fa80631a1c9e5400b810e089401880c8800b002c002809f227d00962f280248017002c0028ea3000a4b947a7400b9cee00160058005008e4b94756809f2291012e35d8647028d011e023800b000a012a029c1190145012e04d9148808f002c03840238046251a005c6870015008e4a984f11285002e9e5800b00964dcc972802f00461a2c023809f1d1a3aa40868231012d008e00592e50046012c346914b0e721a2c23690e71d2244240bc91448047008c00592e500964d7c3458053013e3a32029c639053e011c04f8ea9011e39aa023c09f1d0d008e025800b0d1a123c9af937325ca00bc8a5868b2282014c6f384310046437481b91111d161bfc0238103038d008e8738e91228a011c01181032075012e9ec800a805309fc0f440238b8608cc13991cc8017002c09b800b1d66014c030868d0016008c0148d3901260af402587e30aee05fc39c920d01364422025c483081e014c03e88df15be25fc04d84712296442483886390a2a4c0484b4029802a1a2c346859f091e318c028843d0852131c08e805501be4f9426d91bf03f6409414c80ec8047) (ReplayFast.packedGroup 6 0x4f2c078813b005e08bc07a868b0d1a0614095825301f630442c080fe807f000c9ca811e8077029c06e402d8e1e047a012c02f0091008e3878043023d004681e8150801f0154387811f00860152005c5a50012013c18d8321023222fc0e58219005a065a002c027000a087c02788bf0f65001610f801100ee008c2398011001600140078025093e10f4190877725fa138c35d81470cea17aa012c43d0075008e0088005001e087c187832100ee10f4011800909c600949aa402b805601fa011c07f043e004403b811d00220014011403b861e009638987110d4e039a011c4b9012e161c080804a80230014007821f009e0c3c1909351001200440118073007e009401d85df09c61aa435d80670baa1c4423a807f030a047425c80bb19fe141469d403b885200ec3468713023a33ec25c807e807717ac03f86a70e2233ec015c4b90239009618180052719008e008800b000a0c84035802b004600ec9728025023d008e005806b005600440028321004600ee23980b90a95008e005806b005602ac9a8800901fa008c013d2e5023d008e03f811d012611bc25c80350fe24da2008d351001e16a40e18c0f0022003c00485a525ca047c1908139085202f410f804f093e01cc01f8023170e009608e816100fd008e0958687276100469a892e50b52003c60785a50012002c10f804f093e127424c8073007e02dc0088b8701790046095865702b2032a005c21f009e0044039849f043e0094005935100120c8400892f909c6013c03980850636065c0428083039a286c05b80228017004400540258022087c18d830f062e0c8c01285a526a246b2012c46508aa00142a5400b86360c3c18b832323590016012843d064221cc187800f27de087c111804f06360c8c020803b005a00f40c6806f01aa035c22e845508ca001402d800b276217ac01386bb0d6a33bc34987830122127c2a78979087e1994205919b031e4a7a005c00f004a00ec10f804f007a01bc11180d506420104016843d10e60c3c9f78045093e002a02dc21f06360c8c4838131004e0612005c0050016008a022c46508aa087c24f86870a9e241c9128185026100ee0078025008210f4187821f06360c5c1919351008a46b42f580110076047c24f84c7091e1a342399351061e4fbc18d83210cea19e420580a101a2032c0c6854300b6029c096819b01bd016e09480810111010621e821f0446013c18d8321001222fc263804508e616942f5848f0d0e241c33a80a1032e016c03781cd00820614098802b0172032a02dc06b03950096007804f004a28442638de7091e011452985ea808b1aec35384ca804b009410f831b062e0c8c9769350804b087c03b400f801e013c10f84411d1e088c1138025008a1a545088a0d0d22047c07a93cb0ab203ec0f5811c801f016c10f807f0882003c2208de70b4a477a02dc223044e087c012807f0882179c18d832110e61a5430b80450012169499c80f5001203ec04985810ee2351c68c84f51aad0116220800f86360c5c191832102e6003a020c3210082082c01f804526c101660c991e31352068460788f526ae47b4254805b19d601643ce87971ab9016e24f8077272901666758d510f22354a02bc09300ab002404b401981e2006402380f48097127c5734047805e000c9e540339d36047a00fc00900061ecc08f4013824a029c0b84009811a002423a859f091a004c07f801f01e21a4403386930d0e128405e808f01f603d42ee85850dfe00a46a7825924f63054160819c805302f448581a7095204ec1188c12803f00240018019823e02940464009811a004c004897f0032047c23793cb003e0a1408e80ff026603ea00fc009279603fc00c811f050a25fc2cf80130aaa047446f84b90246100498d401988ee01b2004c15f00124d7c08f80a501fe00249af811f27960a14009814f0a5a03c46318019006602f400f813b00360434023873f01ea1a3407d81a70ed6161437f81a4803f004c2378037003e076407a87e30d1a15dc01480fa80674d7c08f80130d161a5402980f501f604ec3198739006e259a00cc00918c6023c009935f023e053c2378433017a1a2c02980f5027601540a84009a796006408e8009006600bc05e80498d1603d2004c013029601642fa8235014a047c23b81af029600240864019823a004c236852d098e006407f84b901e202f434a844101f63184072811e803303fc009814b08da145425c80190a7a22142bb865102a1006600984b90bea1ce40a8826d01e203ec34682b101ea051401780071846023c060829880130a0c00481508027004c03f8019023e11ec09f80031099006604680ff00324f2c05280f1009617d4024807f002611cc09f8a53033e05bc051810d023a03d404d808e8097004c34a80bc80931a3400940198d26004e03f85190b36004c002811f00064d1423d854f0dc6494c246935f00920eac0e6818b01f2482c2b74013816641048d5848d00260214008802100ae14642cd8983010e06642aa92ab1cc21b8c02f8019042e272c49489d508b6012c0c08767055e1c7c9ed86850312062c93880da80970da44dd892900420db41d489b706621b2c17093ed106604bc44b89630b1a018c9614019a356004c730805f0a324aac39980b3208202142cd8019006a116c4b38947126e254c31c879f018900668d580131cc2)) (q (ReplayFast.packedGroup 5 0x142f8400780021a1c003800b019e1a44000400b801a002c63180188017001c00086910002000c0ed4007800e03d43438000800f023c245800b000e19a42fa80010006047c0068019003e00f400e842900a24ed421e8021001e0014009400f801a00f42f686bb19de177c26f807503564712005c00d0012318c0474009807e0002003c00d000e169400485f50002000c08f8475272a1a4c033800b253603240be814901c6003c04a844c800f19a42fa80010006047c006939500d200ec066400181fe0234000800d0066001c05e8001264a00340ba87b28003000403f400f801a169494d811903960f4c8e98009007a11cc2a68a812556285c0cb845908ca05dc19280af01ee005c94192ca800f003c000800d00fe4f2c04b805726be047c9ca800d0b4a00242fa803d14a60044046809d000e1a3407d817d2545001e04780f5000e0542007c08d00ca00040068e9b00fd0006000811f26be0032000c70f279600049ca80ff001e003401e9041012e046402b817f002a05bc051808d0276023c289857b015a0434011814f02be02140588a470036346c07491ac8047103c01b846f00f607640dd808a8037003408c803d016244e49998a471a36060c1f991ac801f0034631809680031c3c04b80ff0a5a00049ca801b0019000638793cb001a4e546318053001e02f428a8057021a023c2bd8061022210cc000400f8a5a003408a815e801b0034007807e801b003401180f1001206a404b4023801a007c012868d001a0024011402581fe4f2c08e84b9004e0094006855500ae03ec05e858702024bc402686ff110210cc437808f00ba143a012c02b004a00b2015c05500190096001802527950036007800d00fd009e0b08026801b03fc049811d001a03d400c8047023e4e2c34f80930af612142898047023e11bc0b0936910fa21b400885610ee21a4c07d401189a2134c214808e801b047404980ff001e00ac01886490022047c23b93d30d1a04ec07d808d001a1a2c0c2401188da05849c780350021008e07a808d012e4f2c0178064801f00e49e5869100724f2c0118097011a003c04980bd0082294c07f8687011e03d49688863116a04240a84041807200fc9e54039823a008c00780930082047c04b808d008603d402280bd272a18cc23882850b4a11cc52980ff011e103c96880eb10ba057c28f8038808b03d4242808d0b4a11cc9ca84410d2a0c0c07d80390ee222b40a2913a8087008c0078093023a010408f80970d1616940498473017a4e54529868d01fe023c07d85810dfe134c021845b0a3e02d499392751352350a021cb7903422dc2020c0970b4a0234001820f157e) (ReplayFast.packedGroup 2 0x21a4400086930d0e002400384170006047c05e80f501fe023407d85dd0866029402c86ff01e20014690849f0016162c2c08056801302f400380010d0e1a4c07a807f01fe002407d85dd08661bfc2c280050016127c9f28d208017000434380ff000a02343498d130052353a002c007082e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29262 : (runProg 6 (evenMask 217) (s29262,get4 s29262 0) p29262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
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
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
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
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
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
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h34 h71 h78 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R Z7139 u71 71),(R u1 Z3 1)⟩,⟨Z928,Z4418,Z928,Z928⟩,⟨Z1648,Z5381,Z1648,Z1648⟩,⟨Z2657,(R Z6406 u85 85),Z2657,Z2657⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3745,(R (R Z7356 u34 34) u98 98),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1109,Z4614,Z1109,Z1109⟩,⟨(R u37 Z1970 37),Z5537,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2858,Z6784,Z2858,Z2858⟩⟩,⟨⟨Z578,Z4080,(R Z7549 u108 108),Z578⟩,⟨(R u27 Z1364 27),(R Z5067 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2237,Z5756,Z2237,Z2237⟩,⟨Z3073,(R Z6934 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z748,Z4236,(R (R Z7735 u34 34) u98 98),Z748⟩,⟨Z1510,(R Z5180 u78 78),Z1510,Z1510⟩,⟨Z2441,Z6036,Z2441,Z2441⟩,⟨Z3258,Z7031,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,Z7177,(R u65 Z28 65)⟩,⟨(R u91 Z973 91),Z4470,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1799,Z5421,Z1799,Z1799⟩,⟨(R u120 Z2685 120),(R (R Z6496 u34 34) u98 98),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u8 Z361 8),Z3799,(R Z7417 u85 85),(R u8 Z361 8)⟩,⟨Z1152,Z4664,Z1152,Z1152⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5557,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u57 Z2929 57),(R (R Z6839 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z612,(R Z4122 u78 78),(R (R (R Z7591 u34 34) u85 85) u98 98),Z612⟩,⟨(R u91 Z1390 91),(R Z5090 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),Z5780,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3136 121),(R (R Z6959 u85 85) u88 88),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z781,Z4288,(R Z7819 u108 108),Z781⟩,⟨Z1531,Z5212,Z1531,Z1531⟩,⟨Z2471,(R Z6076 u108 108),Z2471,Z2471⟩,⟨(R Z3289 u56 56),(R Z7064 u71 71),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R Z7233 u88 88),(R u65 Z66 65)⟩,⟨Z1018,Z4524,Z1018,Z1018⟩,⟨(R u104 Z1863 104),Z5452,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u101 Z2734 101),Z6715,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z475,Z3858,(R (R Z7447 u34 34) u98 98),Z475⟩,⟨(R u8 Z1207 8),Z4724,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2150,Z5671,Z2150,Z2150⟩,⟨(R u121 Z2945 121),(R Z6885 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z673,(R Z4156 u78 78),(R (R (R Z7646 u34 34) u88 88) u98 98),Z673⟩,⟨(R u91 Z1422 91),(R Z5113 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2358,Z5816,Z2358,Z2358⟩,⟨Z3180,(R Z6980 u88 88),Z3180,Z3180⟩⟩,⟨⟨Z809,Z4328,Z809,Z809⟩,⟨(R u27 Z1559 27),Z5282,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2552,(R (R Z6142 u71 71) u108 108),Z2552,Z2552⟩,⟨(R u120 Z3307 120),(R (R (R Z7085 u34 34) u71 71) u98 98),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨Z165,Z3647,(R (R Z7297 u34 34) u98 98),Z165⟩,⟨Z1066,Z4566,Z1066,Z1066⟩,⟨(R u101 Z1899 101),Z5487,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2792 120),(R (R Z6741 u71 71) u108 108),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z509,Z3882,(R (R (R Z7491 u34 34) u85 85) u98 98),Z509⟩,⟨Z1330,Z5018,Z1330,Z1330⟩,⟨(R Z2220 u108 108),Z5708,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),(R (R Z6907 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z689,Z4192,(R Z7676 u88 88),Z689⟩,⟨Z1483,(R Z5155 u78 78),Z1483,Z1483⟩,⟨Z2403,(R Z5958 u71 71),Z2403,Z2403⟩,⟨Z3203,Z7004,Z3203,Z3203⟩⟩,⟨⟨Z896,Z4374,Z896,Z896⟩,⟨(R u91 Z1598 91),Z5328,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2618,Z6272,Z2618,Z2618⟩,⟨Z3376,(R (R Z7116 u71 71) u88 88),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,(R (R Z7152 u71 71) u108 108),(R u1 Z15 1)⟩,⟨Z932,Z4436,Z932,Z932⟩,⟨(R Z1656 u88 88),Z5387,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2667,(R Z6442 u85 85),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z261 8),Z3750,(R Z7382 u108 108),(R u8 Z261 8)⟩,⟨Z1114,Z4624,Z1114,Z1114⟩,⟨(R u37 Z1974 37),Z5542,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2890 120),Z6800,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z587,Z4092,(R (R (R (R Z7568 u34 34) u85 85) u88 88) u98 98),Z587⟩,⟨(R u27 Z1377 27),(R Z5073 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2242,Z5761,Z2242,Z2242⟩,⟨Z3077,(R Z6939 u108 108),Z3077,Z3077⟩⟩,⟨⟨Z757,Z4248,(R (R (R Z7749 u34 34) u98 98) u108 108),Z757⟩,⟨Z1514,(R Z5185 u78 78),Z1514,Z1514⟩,⟨Z2451,(R Z6050 u85 85),Z2451,Z2451⟩,⟨Z3263,(R (R Z7041 u71 71) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,Z7191,(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z4486,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1813,Z5428,Z1813,Z1813⟩,⟨(R u120 Z2690 120),(R (R Z6552 u34 34) u98 98),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨(R u8 Z370 8),Z3816,(R Z7425 u88 88),(R u8 Z370 8)⟩,⟨Z1169,Z4672,Z1169,Z1169⟩,⟨(R u121 Z2096 121),Z5569,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2933 121),(R (R Z6844 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4130 u78 78),(R Z7620 u85 85),(R Z616 u108 108)⟩,⟨Z1394,(R Z5096 u78 78),Z1394,Z1394⟩,⟨(R u101 Z2322 101),Z5788,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3143 121),(R Z6965 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4302,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1539,Z5219,Z1539,Z1539⟩,⟨(R u104 Z2481 104),Z6090,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3294,(R (R Z7069 u71 71) u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3598,(R (R (R Z7250 u34 34) u98 98) u108 108),(R u1 Z92 1)⟩,⟨Z1030,Z4532,Z1030,Z1030⟩,⟨(R u37 Z1885 37),Z5465,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2753,(R (R Z6721 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨Z482,Z3862,(R (R Z7452 u34 34) u98 98),Z482⟩,⟨(R u8 Z1215 8),Z4732,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z2166 u108 108),Z5677,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2949 57),(R Z6890 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z677,(R Z4164 u78 78),(R (R (R Z7650 u34 34) u88 88) u98 98),Z677⟩,⟨(R u91 Z1426 91),(R Z5131 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2376,Z5837,Z2376,Z2376⟩,⟨Z3187,Z6986,Z3187,Z3187⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4340,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u27 Z1566 27),Z5300,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2574,(R Z6158 u71 71),Z2574,Z2574⟩,⟨Z3313,(R (R Z7096 u71 71) u85 85),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z181,Z3663,(R Z7308 u88 88),Z181⟩,⟨Z1097,Z4580,Z1097,Z1097⟩,⟨(R u101 Z1904 101),Z5496,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2806,Z6748,Z2806,Z2806⟩⟩,⟨⟨(R u27 Z522 27),Z3891,(R (R Z7505 u88 88) u108 108),(R u27 Z522 27)⟩,⟨Z1345,Z5023,Z1345,Z1345⟩,⟨Z2225,Z5716,Z2225,Z2225⟩,⟨(R u121 Z2981 121),Z6918,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z694,Z4200,(R Z7683 u88 88),Z694⟩,⟨(R Z1498 u85 85),(R Z5160 u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2415,Z5986,Z2415,Z2415⟩,⟨Z3207,(R Z7017 u108 108),Z3207,Z3207⟩⟩,⟨⟨Z906,Z4387,Z906,Z906⟩,⟨Z1622,Z5335,Z1622,Z1622⟩,⟨Z2639,Z6308,Z2639,Z2639⟩,⟨Z3390,(R Z7124 u71 71),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z7158 u71 71),(R u65 Z20 65)⟩,⟨Z936,Z4446,Z936,Z936⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5397,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2673 u56 56),(R (R (R Z6456 u34 34) u88 88) u98 98),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3757,(R Z7399 u88 88),(R (R Z297 u72 72) u78 78)⟩,⟨Z1140,Z4640,Z1140,Z1140⟩,⟨(R u101 Z1995 101),Z5546,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R (R (R Z6819 u34 34) u88 88) u98 98),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z591,Z4100,(R (R Z7574 u85 85) u88 88),Z591⟩,⟨(R u91 Z1381 91),(R Z5079 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2249,Z5767,Z2249,Z2249⟩,⟨(R Z3102 u108 108),Z6943,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z773,Z4260,(R (R Z7754 u34 34) u98 98),Z773⟩,⟨Z1518,Z5193,Z1518,Z1518⟩,⟨(R Z2459 u40 40),Z6058,(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3268,(R Z7047 u71 71),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3568,(R Z7203 u88 88),(R u1 Z37 1)⟩,⟨Z1002,Z4502,Z1002,Z1002⟩,⟨Z1818,Z5441,Z1818,Z1818⟩,⟨Z2697,(R (R Z6566 u34 34) u98 98),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z437 65),Z3822,(R Z7430 u88 88),(R u65 Z437 65)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z4686,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨Z2112,Z5574,Z2112,Z2112⟩,⟨(R u121 Z2937 121),Z6850,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z634,(R Z4140 u78 78),(R (R (R Z7633 u34 34) u88 88) u98 98),Z634⟩,⟨(R u27 Z1398 27),(R Z5101 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,Z5796,Z2342,Z2342⟩,⟨Z3155,(R Z6971 u88 88),Z3155,Z3155⟩⟩,⟨⟨Z789,Z4312,Z789,Z789⟩,⟨Z1548,Z5249,Z1548,Z1548⟩,⟨(R u121 Z2519 121),(R (R Z6118 u71 71) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u120 Z3299 120),(R Z7073 u71 71),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7254 u34 34) u98 98),(R u65 Z118 65)⟩,⟨(R Z1037 u88 88),Z4544,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1891 101),Z5472,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2777 u56 56),(R Z6731 u71 71),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z495,Z3868,(R Z7468 u108 108),Z495⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4930,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z5684,Z2170,Z2170⟩,⟨(R u57 Z2953 57),(R Z6895 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z681,(R Z4172 u78 78),(R (R Z7667 u88 88) u108 108),Z681⟩,⟨(R u91 Z1430 91),(R Z5136 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2380 u78 78),Z5845,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3194,(R (R Z6995 u34 34) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4348,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u91 Z1584 91),Z5313,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2589,(R (R Z6196 u34 34) u98 98),Z2589,Z2589⟩,⟨Z3341,(R (R Z7106 u71 71) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3670,(R (R (R Z7333 u34 34) u88 88) u98 98),(R Z189 u72 72)⟩,⟨Z1101,Z4588,Z1101,Z1101⟩,⟨(R u37 Z1915 37),Z5515,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2830 u56 56),(R Z6767 u88 88),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4054,(R (R Z7512 u34 34) u98 98),(R u91 Z546 91)⟩,⟨Z1352,Z5039,Z1352,Z1352⟩,⟨Z2229,Z5729,Z2229,Z2229⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6922 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z724,Z4210,(R (R Z7692 u34 34) u98 98),Z724⟩,⟨Z1502,(R Z5165 u78 78),Z1502,Z1502⟩,⟨Z2430,Z6012,Z2430,Z2430⟩,⟨Z3219,(R Z7021 u108 108),Z3219,Z3219⟩⟩,⟨⟨Z918,Z4398,Z918,Z918⟩,⟨Z1629,Z5354,Z1629,Z1629⟩,⟨Z2645,(R Z6350 u85 85),Z2645,Z2645⟩,⟨Z3420,(R (R (R (R Z7130 u34 34) u71 71) u98 98) u108 108),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3515,(R Z7163 u71 71),(R u65 Z24 65)⟩,⟨(R u91 Z964 91),Z4460,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1773,Z5403,Z1773,Z1773⟩,⟨(R u120 Z2679 120),(R Z6478 u88 88),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R u8 Z355 8),Z3763,Z7407,(R u8 Z355 8)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4650,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5551,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,⟨(R u57 Z2915 57),(R Z6826 u88 88),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z602,Z4114,(R Z7584 u85 85),Z602⟩,⟨(R u91 Z1385 91),(R Z5085 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),Z5773,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3111 57),(R (R Z6949 u34 34) u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z777,Z4278,(R (R Z7759 u34 34) u98 98),Z777⟩,⟨Z1526,Z5201,Z1526,Z1526⟩,⟨Z2464,Z6066,Z2464,Z2464⟩,⟨Z3276,(R (R Z7056 u71 71) u88 88),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R (R (R Z7217 u34 34) u85 85) u98 98),(R u1 Z43 1)⟩,⟨Z1012,Z4512,Z1012,Z1012⟩,⟨Z1838,Z5446,Z1838,Z1838⟩,⟨(R u37 Z2710 37),(R Z6638 u108 108),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z455,Z3830,(R Z7437 u108 108),Z455⟩,⟨Z1202,Z4700,Z1202,Z1202⟩,⟨Z2130,Z5579,Z2130,Z2130⟩,⟨(R u121 Z2941 121),Z6870,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z666 u78 78),(R Z4148 u78 78),(R Z7640 u88 88),(R Z666 u78 78)⟩,⟨(R u27 Z1402 27),(R Z5107 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2351,Z5802,Z2351,Z2351⟩,⟨Z3172,(R Z6976 u88 88),Z3172,Z3172⟩⟩,⟨⟨(R u8 Z794 8),Z4320,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R Z1552 u78 78),Z5268,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u121 Z2532 121),(R (R (R Z6130 u34 34) u71 71) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3303,(R Z7078 u71 71),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7293,Z141⟩,⟨(R Z1041 u88 88),Z4552,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1895 101),Z5479,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2781 120),(R (R Z6735 u71 71) u85 85),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z505,Z3876,Z7474,Z505⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4963,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2207,Z5691,Z2207,Z2207⟩,⟨(R u121 Z2973 121),Z6901,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z685,(R Z4184 u78 78),(R (R Z7671 u88 88) u108 108),Z685⟩,⟨Z1469,(R Z5150 u78 78),Z1469,Z1469⟩,⟨Z2389,Z5852,Z2389,Z2389⟩,⟨Z3199,(R (R Z6999 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z872 65),Z4362,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1591 91),Z5321,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2593 u98 98),Z6252,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3359,(R (R (R Z7111 u71 71) u88 88) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3727,(R Z7339 u88 88),(R Z193 u72 72)⟩,⟨Z1105,Z4598,Z1105,Z1105⟩,⟨(R u101 Z1939 101),Z5527,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2837 120),Z6773,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4066,(R (R Z7525 u34 34) u98 98),(R u91 Z557 91)⟩,⟨Z1356,(R Z5062 u78 78),Z1356,Z1356⟩,⟨Z2233,Z5737,Z2233,Z2233⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6928,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z735,Z4222,(R (R Z7696 u34 34) u98 98),Z735⟩,⟨Z1506,(R Z5175 u78 78),Z1506,Z1506⟩,⟨Z2435,Z6022,Z2435,Z2435⟩,⟨Z3237,Z7026,Z3237,Z3237⟩⟩,⟨⟨Z923,Z4410,Z923,Z923⟩,⟨Z1635,Z5362,Z1635,Z1635⟩,⟨Z2650,Z6390,Z2650,Z2650⟩,⟨Z3439,(R (R (R Z7134 u34 34) u71 71) u98 98),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R Z7140 u71 71),(R u1 Z5 1)⟩,⟨Z929,Z4424,Z929,Z929⟩,⟨Z1651,Z5382,Z1651,Z1651⟩,⟨Z2661,(R Z6432 u85 85),Z2661,Z2661⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3746,(R (R Z7358 u34 34) u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1110,Z4616,Z1110,Z1110⟩,⟨(R u37 Z1971 37),Z5539,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2886 120),Z6787,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z580,Z4084,(R Z7550 u108 108),Z580⟩,⟨(R u27 Z1365 27),(R Z5070 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2239,Z5758,Z2239,Z2239⟩,⟨Z3074,Z6935,Z3074,Z3074⟩⟩,⟨⟨Z751,Z4242,(R (R Z7737 u34 34) u98 98),Z751⟩,⟨Z1511,(R Z5181 u78 78),Z1511,Z1511⟩,⟨Z2442,Z6038,Z2442,Z2442⟩,⟨Z3259,Z7035,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,(R (R Z7178 u34 34) u98 98),(R u65 Z29 65)⟩,⟨(R u91 Z977 91),Z4472,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1800,Z5422,Z1800,Z1800⟩,⟨(R u120 Z2686 120),Z6512,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u8 Z364 8),Z3810,(R Z7419 u85 85),(R u8 Z364 8)⟩,⟨Z1158,Z4666,Z1158,Z1158⟩,⟨(R u57 Z2067 57),Z5563,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2930 121),(R (R (R Z6841 u34 34) u98 98) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4124 u78 78),(R (R (R Z7594 u34 34) u85 85) u98 98),(R Z613 u108 108)⟩,⟨(R u91 Z1391 91),(R Z5092 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2316 101),Z5782,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3137 121),(R Z6960 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4290,(R Z7822 u108 108),(R u8 Z782 8)⟩,⟨Z1533,Z5213,Z1533,Z1533⟩,⟨(R u104 Z2475 104),Z6080,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3291,(R Z7066 u71 71),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3594,(R (R Z7238 u34 34) u98 98),(R u65 Z67 65)⟩,⟨Z1019,Z4526,Z1019,Z1019⟩,⟨(R (R Z1868 u98 98) u108 108),Z5453,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u101 Z2738 101),(R Z6718 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z478,Z3859,(R (R Z7448 u34 34) u98 98),Z478⟩,⟨(R u8 Z1209 8),Z4726,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2162,Z5673,Z2162,Z2162⟩,⟨Z2946,(R Z6886 u71 71),Z2946,Z2946⟩⟩,⟨⟨Z674,(R Z4158 u78 78),(R (R (R Z7647 u34 34) u88 88) u98 98),Z674⟩,⟨(R u91 Z1423 91),(R Z5114 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2361,Z5820,Z2361,Z2361⟩,⟨Z3181,(R Z6981 u88 88),Z3181,Z3181⟩⟩,⟨⟨Z810,Z4332,Z810,Z810⟩,⟨(R u27 Z1560 27),Z5283,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2554,(R Z6146 u71 71),Z2554,Z2554⟩,⟨(R u120 Z3308 120),(R (R Z7088 u71 71) u108 108),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨Z175,Z3649,(R Z7300 u108 108),Z175⟩,⟨Z1067,Z4568,Z1067,Z1067⟩,⟨(R u101 Z1901 101),Z5491,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2793 120),(R Z6742 u71 71),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R Z510 u78 78),Z3883,(R Z7495 u85 85),(R Z510 u78 78)⟩,⟨Z1331,Z5020,Z1331,Z1331⟩,⟨(R Z2221 u108 108),Z5709,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2978 121),(R Z6910 u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z690,Z4194,(R Z7678 u88 88),Z690⟩,⟨(R Z1494 u85 85),(R Z5156 u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2404,Z5968,Z2404,Z2404⟩,⟨Z3204,Z7005,Z3204,Z3204⟩⟩,⟨⟨Z898,Z4376,Z898,Z898⟩,⟨Z1606,Z5330,Z1606,Z1606⟩,⟨Z2626,Z6276,Z2626,Z2626⟩,⟨Z3378,(R (R (R Z7118 u34 34) u71 71) u98 98),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R (R Z7153 u71 71) u108 108),(R u1 Z16 1)⟩,⟨Z933,Z4440,Z933,Z933⟩,⟨(R Z1657 u88 88),Z5388,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2668 u56 56),(R Z6450 u88 88),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z272,Z3752,Z7383,Z272⟩,⟨Z1115,Z4626,Z1115,Z1115⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5543,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R (R Z6806 u85 85) u88 88),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z588,Z4094,(R (R (R Z7571 u85 85) u88 88) u108 108),Z588⟩,⟨(R u91 Z1378 91),(R Z5074 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2243,Z5762,Z2243,Z2243⟩,⟨(R Z3099 u108 108),Z6940,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z760,Z4250,(R (R (R Z7750 u34 34) u98 98) u108 108),Z760⟩,⟨Z1515,(R Z5190 u78 78),Z1515,Z1515⟩,⟨Z2454,(R Z6052 u85 85),Z2454,Z2454⟩,⟨Z3264,(R Z7042 u71 71),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R (R Z7192 u34 34) u98 98),(R u65 Z33 65)⟩,⟨Z985,Z4488,Z985,Z985⟩,⟨Z1814,Z5429,Z1814,Z1814⟩,⟨(R u120 Z2691 120),(R (R Z6554 u34 34) u98 98),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z406,Z3817,(R (R Z7427 u88 88) u108 108),Z406⟩,⟨Z1170,Z4676,Z1170,Z1170⟩,⟨(R u121 Z2100 121),Z5570,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2934 121),(R (R Z6845 u34 34) u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4132 u78 78),(R Z7623 u85 85),(R Z617 u108 108)⟩,⟨(R u27 Z1395 27),(R Z5097 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2325,Z5789,Z2325,Z2325⟩,⟨(R u121 Z3144 121),(R Z6966 u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u8 Z786 8),Z4304,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1541,Z5220,Z1541,Z1541⟩,⟨(R Z2484 u108 108),Z6092,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u120 Z3295 120),(R (R Z7070 u71 71) u88 88),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3601,(R (R Z7251 u34 34) u98 98),(R u1 Z101 1)⟩,⟨Z1031,Z4534,Z1031,Z1031⟩,⟨(R u37 Z1888 37),Z5466,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2771,Z6722,Z2771,Z2771⟩⟩,⟨⟨Z485,Z3863,(R Z7454 u108 108),Z485⟩,⟨(R u8 Z1218 8),(R Z4904 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5678,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2950 57),(R (R (R Z6891 u34 34) u71 71) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z678,(R Z4166 u78 78),(R (R (R Z7651 u34 34) u88 88) u98 98),Z678⟩,⟨(R u91 Z1427 91),(R Z5132 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2377 u78 78),Z5840,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3188,Z6988,Z3188,Z3188⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4342,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u27 Z1571 27),Z5304,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2580,(R Z6162 u71 71),Z2580,Z2580⟩,⟨Z3326,(R (R (R (R Z7097 u34 34) u71 71) u85 85) u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z182,Z3665,Z7309,Z182⟩,⟨Z1098,Z4582,Z1098,Z1098⟩,⟨Z1905,Z5507,Z1905,Z1905⟩,⟨Z2824,(R (R Z6754 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z531 27),Z3951,(R Z7506 u88 88),(R u27 Z531 27)⟩,⟨Z1347,Z5026,Z1347,Z1347⟩,⟨Z2226,Z5720,Z2226,Z2226⟩,⟨(R u121 Z2982 121),(R Z6919 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z695,Z4202,(R (R Z7688 u34 34) u98 98),Z695⟩,⟨(R Z1499 u85 85),(R Z5162 u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2418,Z5988,Z2418,Z2418⟩,⟨Z3208,(R Z7018 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z910,Z4392,Z910,Z910⟩,⟨Z1626,Z5337,Z1626,Z1626⟩,⟨Z2641,(R Z6324 u108 108),Z2641,Z2641⟩,⟨Z3412,(R Z7126 u71 71),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R Z7159 u71 71),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z4448,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5398,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2674 120),(R Z6458 u88 88),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u8 Z308 8),Z3758,(R (R Z7401 u34 34) u98 98),(R u8 Z308 8)⟩,⟨Z1141,Z4644,Z1141,Z1141⟩,⟨(R u101 Z1996 101),Z5548,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R Z6820 u88 88),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z592,Z4104,(R (R Z7575 u85 85) u88 88),Z592⟩,⟨(R u91 Z1382 91),(R Z5081 u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2278 37),Z5769,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3103 u108 108),Z6945,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z774 u71 71),Z4264,(R (R Z7755 u34 34) u98 98),(R Z774 u71 71)⟩,⟨Z1519,Z5194,Z1519,Z1519⟩,⟨(R Z2460 u40 40),Z6060,(R Z2460 u40 40),(R Z2460 u40 40)⟩,⟨Z3270,(R Z7052 u71 71),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3569,Z7204,(R u1 Z38 1)⟩,⟨Z1005,Z4504,Z1005,Z1005⟩,⟨Z1826,Z5443,Z1826,Z1826⟩,⟨(R u37 Z2703 37),(R Z6576 u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R Z7431 u88 88),(R u65 Z441 65)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z4688,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨Z2117,Z5575,Z2117,Z2117⟩,⟨(R u121 Z2938 121),(R Z6863 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z640,(R Z4142 u78 78),(R (R Z7636 u88 88) u108 108),Z640⟩,⟨(R u27 Z1399 27),(R Z5103 u78 78),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,Z5797,Z2345,Z2345⟩,⟨Z3158,(R (R (R Z6972 u34 34) u88 88) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R u8 Z791 8),Z4314,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R Z1549 u78 78),Z5251,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u121 Z2523 121),(R (R Z6122 u71 71) u88 88),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3300,(R (R Z7075 u71 71) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R (R Z7256 u34 34) u98 98),(R u65 Z129 65)⟩,⟨(R Z1038 u88 88),Z4546,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1892 101),Z5473,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2778,(R Z6732 u71 71),Z2778,Z2778⟩⟩,⟨⟨Z499,Z3873,(R Z7469 u108 108),Z499⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4952,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2175,Z5687,Z2175,Z2175⟩,⟨(R u57 Z2954 57),(R Z6896 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z682,(R Z4178 u78 78),(R (R Z7668 u88 88) u108 108),Z682⟩,⟨Z1446,(R Z5137 u78 78),Z1446,Z1446⟩,⟨(R Z2381 u78 78),Z5846,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3196,(R (R Z6996 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z836 1),Z4352,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u91 Z1585 91),Z5315,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2590 u98 98),Z6236,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3351,(R (R Z7107 u71 71) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3708,(R (R Z7336 u88 88) u108 108),(R Z190 u72 72)⟩,⟨Z1102,Z4592,Z1102,Z1102⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5516,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R Z2831 u56 56),Z6768,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4056,Z7516,(R u91 Z548 91)⟩,⟨Z1353,(R Z5057 u78 78),Z1353,Z1353⟩,⟨Z2230,Z5733,Z2230,Z2230⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6925 u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z726,Z4212,(R (R Z7693 u34 34) u98 98),Z726⟩,⟨Z1503,(R Z5171 u78 78),Z1503,Z1503⟩,⟨Z2431,Z6014,Z2431,Z2431⟩,⟨Z3232,Z7022,Z3232,Z3232⟩⟩,⟨⟨Z920,Z4400,Z920,Z920⟩,⟨Z1630,Z5356,Z1630,Z1630⟩,⟨Z2646,(R Z6354 u88 88),Z2646,Z2646⟩,⟨Z3433,(R (R (R Z7131 u34 34) u71 71) u98 98),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R Z7172 u71 71),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z4462,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1786,Z5405,Z1786,Z1786⟩,⟨(R u120 Z2680 120),(R Z6480 u88 88),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u8 Z356 8),Z3780,(R (R Z7411 u85 85) u88 88),(R u8 Z356 8)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4652,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5552,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u57 Z2918 57),(R Z6827 u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z603,Z4116,(R Z7585 u85 85),Z603⟩,⟨(R u91 Z1387 91),(R Z5086 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),Z5774,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3112 57),(R Z6952 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z778,Z4280,(R (R Z7762 u34 34) u98 98),Z778⟩,⟨Z1527,Z5205,Z1527,Z1527⟩,⟨Z2465,Z6068,Z2465,Z2465⟩,⟨Z3277,(R (R (R Z7058 u34 34) u71 71) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R (R (R Z7228 u34 34) u88 88) u98 98),(R u65 Z62 65)⟩,⟨Z1013,Z4514,Z1013,Z1013⟩,⟨(R u104 Z1850 104),Z5447,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u37 Z2716 37),Z6656,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z459,Z3835,Z7438,Z459⟩,⟨Z1203,Z4704,Z1203,Z1203⟩,⟨(R Z2138 u34 34),Z5580,(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R u121 Z2942 121),Z6874,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z668 u78 78),(R Z4150 u78 78),(R Z7641 u88 88),(R Z668 u78 78)⟩,⟨(R u27 Z1403 27),(R Z5108 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2353,Z5804,Z2353,Z2353⟩,⟨Z3173,(R Z6977 u88 88),Z3173,Z3173⟩⟩,⟨⟨(R u8 Z795 8),Z4322,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1553,Z5272,Z1553,Z1553⟩,⟨Z2537,(R (R (R Z6131 u34 34) u71 71) u98 98),Z2537,Z2537⟩,⟨(R u120 Z3304 120),(R Z7079 u71 71),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3642,(R Z7294 u85 85),(R u8 Z158 8)⟩,⟨Z1044,Z4556,Z1044,Z1044⟩,⟨(R u101 Z1896 101),Z5480,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 Z2783 120),(R (R Z6736 u71 71) u88 88),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R Z506 u78 78),Z3879,Z7475,(R Z506 u78 78)⟩,⟨Z1307,Z5005,Z1307,Z1307⟩,⟨Z2214,Z5692,Z2214,Z2214⟩,⟨(R u121 Z2974 121),Z6902,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z686,(R Z4186 u78 78),(R Z7673 u88 88),Z686⟩,⟨Z1470,(R Z5151 u78 78),Z1470,Z1470⟩,⟨Z2392,Z5854,Z2392,Z2392⟩,⟨Z3200,(R (R Z7000 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R Z878 u85 85),Z4364,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1592 91),Z5325,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,(R (R Z6254 u34 34) u98 98),Z2594,Z2594⟩,⟨Z3372,(R (R Z7112 u71 71) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3729,(R Z7342 u88 88),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1106,Z4600,Z1106,Z1106⟩,⟨(R u101 Z1940 101),Z5529,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u120 Z2839 120),(R Z6781 u88 88),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4068,(R (R Z7526 u34 34) u98 98),(R u91 Z558 91)⟩,⟨Z1357,(R Z5064 u78 78),Z1357,Z1357⟩,⟨Z2234,Z5753,Z2234,Z2234⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6929,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z737,Z4226,(R Z7712 u108 108),Z737⟩,⟨Z1507,(R Z5176 u78 78),Z1507,Z1507⟩,⟨Z2436,Z6026,Z2436,Z2436⟩,⟨Z3245,Z7027,Z3245,Z3245⟩⟩,⟨⟨Z924,Z4412,Z924,Z924⟩,⟨Z1636,Z5376,Z1636,Z1636⟩,⟨Z2651,Z6394,Z2651,Z2651⟩,⟨Z3441,(R (R (R Z7135 u34 34) u71 71) u98 98),Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3458,(R Z7141 u71 71),(R u1 Z7 1)⟩,⟨Z930,Z4428,Z930,Z930⟩,⟨(R Z1653 u88 88),Z5383,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2662,(R Z6434 u85 85),Z2662,Z2662⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3747,(R Z7377 u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1111,Z4620,Z1111,Z1111⟩,⟨(R u37 Z1972 37),Z5540,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2887 120),(R Z6794 u88 88),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z583,Z4088,Z7554,Z583⟩,⟨(R u27 Z1371 27),(R Z5071 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2240,Z5759,Z2240,Z2240⟩,⟨Z3075,(R (R Z6936 u34 34) u98 98),Z3075,Z3075⟩⟩,⟨⟨Z753,Z4244,(R (R Z7740 u34 34) u98 98),Z753⟩,⟨Z1512,(R Z5182 u78 78),Z1512,Z1512⟩,⟨Z2447,Z6040,Z2447,Z2447⟩,⟨Z3260,(R Z7037 u71 71),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,Z7182,(R u65 Z30 65)⟩,⟨(R u91 Z979 91),Z4478,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1801,Z5424,Z1801,Z1801⟩,⟨Z2687,(R (R (R Z6542 u34 34) u98 98) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u8 Z365 8),Z3811,(R Z7423 u88 88),(R u8 Z365 8)⟩,⟨Z1160,Z4668,Z1160,Z1160⟩,⟨(R u57 Z2076 57),Z5566,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2931 121),(R (R Z6842 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4126 u78 78),(R (R (R Z7595 u34 34) u85 85) u98 98),(R Z614 u108 108)⟩,⟨(R u91 Z1392 91),(R Z5093 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2317 101),Z5786,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3138 121),(R (R (R Z6961 u34 34) u85 85) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z783,Z4292,(R Z7824 u108 108),Z783⟩,⟨Z1535,Z5214,Z1535,Z1535⟩,⟨(R u104 Z2476 104),Z6084,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R u120 Z3292 120),(R Z7067 u71 71),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,Z7242,(R u65 Z69 65)⟩,⟨Z1025,Z4528,Z1025,Z1025⟩,⟨(R u37 Z1876 37),Z5462,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 Z2740 101),(R Z6719 u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z480,Z3860,(R (R Z7449 u34 34) u98 98),Z480⟩,⟨Z1212,Z4728,Z1212,Z1212⟩,⟨(R (R Z2164 u98 98) u108 108),Z5674,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z6888 u71 71) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z675,(R Z4160 u78 78),(R (R (R Z7648 u34 34) u88 88) u98 98),Z675⟩,⟨(R u91 Z1424 91),(R Z5128 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,Z5821,Z2367,Z2367⟩,⟨Z3183,(R (R Z6982 u34 34) u98 98),Z3183,Z3183⟩⟩,⟨⟨Z813,Z4334,Z813,Z813⟩,⟨(R u27 Z1564 27),Z5292,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2565 u34 34),(R Z6152 u71 71),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3309,(R Z7089 u71 71),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z176,Z3651,Z7301,Z176⟩,⟨Z1095,Z4572,Z1095,Z1095⟩,⟨(R u101 Z1902 101),Z5492,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u120 Z2794 120),(R Z6744 u71 71),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z511 u78 78),Z3885,(R Z7498 u85 85),(R Z511 u78 78)⟩,⟨Z1332,Z5021,Z1332,Z1332⟩,⟨Z2222,Z5710,Z2222,Z2222⟩,⟨(R u121 Z2979 121),Z6911,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z691,Z4196,(R Z7679 u88 88),Z691⟩,⟨(R Z1495 u85 85),(R Z5158 u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2406,Z5974,Z2406,Z2406⟩,⟨Z3205,Z7008,Z3205,Z3205⟩⟩,⟨⟨Z901,Z4378,Z901,Z901⟩,⟨Z1620,Z5333,Z1620,Z1620⟩,⟨Z2627,Z6280,Z2627,Z2627⟩,⟨Z3384,(R (R Z7121 u71 71) u108 108),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R (R Z7155 u71 71) u108 108),(R u1 Z17 1)⟩,⟨Z934,Z4442,Z934,Z934⟩,⟨(R Z1658 u88 88),Z5390,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R Z2670 u56 56),(R Z6452 u88 88),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3754,Z7384,(R (R Z295 u72 72) u78 78)⟩,⟨Z1138,Z4628,Z1138,Z1138⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5544,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 (R u104 Z2893 104) 120),(R (R (R Z6808 u34 34) u85 85) u98 98),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z589,Z4096,(R (R Z7572 u85 85) u88 88),Z589⟩,⟨(R u91 Z1379 91),(R Z5076 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2244,Z5763,Z2244,Z2244⟩,⟨Z3100,Z6941,Z3100,Z3100⟩⟩,⟨⟨(R Z771 u71 71),Z4252,(R (R (R Z7752 u34 34) u98 98) u108 108),(R Z771 u71 71)⟩,⟨Z1516,(R Z5191 u78 78),Z1516,Z1516⟩,⟨(R Z2457 u40 40),(R Z6054 u88 88),(R Z2457 u40 40),(R Z2457 u40 40)⟩,⟨Z3265,(R (R (R Z7043 u34 34) u71 71) u98 98),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R Z7195 u108 108),(R u65 Z34 65)⟩,⟨Z989,Z4490,Z989,Z989⟩,⟨Z1815,Z5431,Z1815,Z1815⟩,⟨(R u120 Z2692 120),(R (R Z6556 u34 34) u98 98),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3820,(R Z7428 u88 88),(R u1 Z411 1)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z4682,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z5571,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),(R (R Z6846 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z618,(R Z4134 u78 78),(R Z7627 u85 85),Z618⟩,⟨(R u27 Z1396 27),(R Z5099 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2329,Z5790,Z2329,Z2329⟩,⟨(R u121 Z3149 121),(R Z6967 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z787,Z4306,Z787,Z787⟩,⟨Z1544,Z5221,Z1544,Z1544⟩,⟨(R u57 Z2490 57),Z6094,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3297,(R Z7071 u71 71),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,(R (R Z7252 u34 34) u98 98),(R u65 Z116 65)⟩,⟨Z1035,Z4536,Z1035,Z1035⟩,⟨(R u101 Z1889 101),Z5467,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2775 u56 56),(R Z6724 u108 108),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z488,Z3864,Z7455,Z488⟩,⟨(R Z1223 u56 56),(R Z4910 u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z2168 u98 98),Z5679,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2951 57),(R Z6892 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z679,(R Z4168 u78 78),(R (R Z7653 u88 88) u108 108),Z679⟩,⟨(R u91 Z1428 91),(R Z5133 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2378 u78 78),Z5841,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3192,(R (R Z6992 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4344,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u27 Z1572 27),Z5310,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2585,(R Z6166 u71 71),Z2585,Z2585⟩,⟨Z3337,(R (R (R Z7100 u71 71) u85 85) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z187,Z3666,(R (R Z7320 u85 85) u88 88),Z187⟩,⟨Z1099,Z4584,Z1099,Z1099⟩,⟨(R u37 Z1913 37),Z5510,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2827 u56 56),(R Z6757 u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4050 u78 78),(R Z7507 u88 88),(R u91 Z541 91)⟩,⟨Z1350,Z5029,Z1350,Z1350⟩,⟨Z2227,Z5725,Z2227,Z2227⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6920 u88 88),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z696,Z4204,(R (R (R Z7690 u34 34) u98 98) u108 108),Z696⟩,⟨Z1500,(R Z5163 u78 78),Z1500,Z1500⟩,⟨Z2427,(R (R Z5990 u34 34) u98 98),Z2427,Z2427⟩,⟨Z3210,(R Z7019 u108 108),Z3210,Z3210⟩⟩,⟨⟨Z911,Z4394,Z911,Z911⟩,⟨Z1627,Z5338,Z1627,Z1627⟩,⟨Z2642,Z6328,Z2642,Z2642⟩,⟨Z3415,(R Z7127 u71 71),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3508,(R Z7160 u71 71),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z4452,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5400,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2676,(R Z6472 u88 88),Z2676,Z2676⟩⟩,⟨⟨Z326,Z3760,(R Z7404 u108 108),Z326⟩,⟨(R (R Z1142 u85 85) u88 88),Z4646,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1998 101),Z5549,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R (R Z6822 u88 88) u108 108),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z593,Z4110,(R (R (R Z7578 u34 34) u85 85) u98 98),Z593⟩,⟨(R u91 Z1383 91),(R Z5082 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z5771,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3105,(R Z6947 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z775 u71 71),Z4272,(R (R Z7756 u34 34) u98 98),(R Z775 u71 71)⟩,⟨Z1520,Z5196,Z1520,Z1520⟩,⟨(R Z2461 u40 40),(R (R Z6062 u34 34) u98 98),(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3271,(R Z7053 u71 71),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3570,(R (R Z7205 u34 34) u98 98),(R u1 Z40 1)⟩,⟨Z1008,Z4506,Z1008,Z1008⟩,⟨Z1827,Z5444,Z1827,Z1827⟩,⟨(R u37 Z2706 37),Z6584,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3824,(R Z7432 u88 88),(R u65 Z443 65)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4690,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2118,Z5576,Z2118,Z2118⟩,⟨(R u121 Z2939 121),(R Z6864 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z643,(R Z4144 u78 78),(R Z7637 u88 88),Z643⟩,⟨(R u27 Z1400 27),(R Z5105 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,Z5799,Z2348,Z2348⟩,⟨Z3160,(R Z6973 u88 88),Z3160,Z3160⟩⟩,⟨⟨(R u8 Z792 8),Z4316,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R Z1550 u78 78),Z5255,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u121 Z2525 121),(R Z6126 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u120 Z3301 120),(R Z7076 u71 71),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R Z7272 u108 108),(R u65 Z130 65)⟩,⟨Z1039,Z4548,Z1039,Z1039⟩,⟨(R u101 Z1893 101),Z5474,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2779 u56 56),(R Z6733 u71 71),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z500,Z3874,(R Z7472 u108 108),Z500⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4957,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2181,Z5688,Z2181,Z2181⟩,⟨(R u57 Z2955 57),(R Z6897 u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z683,(R Z4180 u78 78),(R (R Z7669 u88 88) u108 108),Z683⟩,⟨Z1447,(R Z5141 u78 78),Z1447,Z1447⟩,⟨Z2382,Z5850,Z2382,Z2382⟩,⟨Z3197,(R (R Z6997 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z859 65),Z4358,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),Z5318,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2591 u98 98),(R Z6244 u85 85),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3352,(R (R (R (R Z7108 u34 34) u71 71) u88 88) u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z191,Z3716,(R Z7337 u88 88),Z191⟩,⟨Z1103,Z4594,Z1103,Z1103⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5521,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u120 Z2833 120),(R (R Z6769 u34 34) u98 98),(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4062,Z7519,(R u91 Z554 91)⟩,⟨Z1354,(R Z5058 u78 78),Z1354,Z1354⟩,⟨Z2231,Z5735,Z2231,Z2231⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6926,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z728,Z4214,(R (R Z7694 u34 34) u98 98),Z728⟩,⟨Z1504,(R Z5172 u78 78),Z1504,Z1504⟩,⟨Z2432,Z6016,Z2432,Z2432⟩,⟨Z3233,Z7023,Z3233,Z3233⟩⟩,⟨⟨Z921,Z4402,Z921,Z921⟩,⟨Z1631,Z5360,Z1631,Z1631⟩,⟨Z2647,(R (R Z6362 u34 34) u98 98),Z2647,Z2647⟩,⟨Z3434,(R (R (R Z7132 u34 34) u71 71) u98 98),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,Z7173,(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z4464,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1787,Z5409,Z1787,Z1787⟩,⟨Z2682,(R Z6482 u88 88),Z2682,Z2682⟩⟩,⟨⟨(R u8 Z358 8),Z3784,(R (R (R Z7413 u34 34) u85 85) u98 98),(R u8 Z358 8)⟩,⟨(R Z1147 u88 88),Z4656,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5553,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u57 Z2923 57),(R (R Z6829 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z605,Z4118,(R Z7586 u85 85),Z605⟩,⟨(R u91 Z1388 91),(R Z5087 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),Z5776,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3118 57),Z6953,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u8 Z779 8),Z4284,(R Z7778 u108 108),(R u8 Z779 8)⟩,⟨Z1528,Z5206,Z1528,Z1528⟩,⟨(R u104 Z2469 104),(R Z6073 u108 108),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3280,(R (R Z7061 u71 71) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R (R Z7231 u88 88) u108 108),(R u65 Z63 65)⟩,⟨Z1014,Z4516,Z1014,Z1014⟩,⟨(R u104 Z1851 104),Z5449,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u101 Z2729 101),Z6676,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z471,Z3837,(R (R Z7444 u34 34) u98 98),Z471⟩,⟨(R u8 Z1204 8),Z4708,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2140,Z5616,Z2140,Z2140⟩,⟨(R u121 Z2943 121),Z6879,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4152 u78 78),(R (R (R Z7643 u34 34) u88 88) u98 98),(R Z669 u78 78)⟩,⟨(R u27 Z1404 27),(R Z5109 u78 78),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2354,Z5805,Z2354,Z2354⟩,⟨Z3174,(R Z6978 u88 88),Z3174,Z3174⟩⟩,⟨⟨Z796,Z4324,Z796,Z796⟩,⟨(R u27 Z1554 27),Z5276,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2541,(R (R (R Z6132 u34 34) u71 71) u98 98),Z2541,Z2541⟩,⟨(R u120 Z3305 120),(R Z7081 u71 71),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3644,(R Z7295 u88 88),(R u8 Z159 8)⟩,⟨Z1063,Z4560,Z1063,Z1063⟩,⟨(R u101 Z1897 101),Z5481,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u120 Z2790 120),(R Z6737 u71 71),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z507 u78 78),Z3880,(R (R Z7489 u85 85) u88 88),(R Z507 u78 78)⟩,⟨Z1324,Z5013,Z1324,Z1324⟩,⟨(R Z2217 u108 108),Z5705,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),(R Z6905 u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z687,(R Z4188 u78 78),(R Z7674 u88 88),Z687⟩,⟨Z1476,(R Z5152 u78 78),Z1476,Z1476⟩,⟨Z2401,Z5868,Z2401,Z2401⟩,⟨Z3201,(R Z7002 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z883,Z4366,Z883,Z883⟩,⟨(R u91 Z1596 91),Z5326,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2600,(R (R Z6256 u34 34) u98 98),Z2600,Z2600⟩,⟨Z3373,(R (R Z7113 u71 71) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3742,(R (R Z7343 u34 34) u98 98),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1107,Z4604,Z1107,Z1107⟩,⟨(R u101 Z1941 101),Z5532,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u120 Z2840 120),Z6782,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z565,Z4072,(R (R Z7527 u34 34) u98 98),Z565⟩,⟨Z1358,(R Z5065 u78 78),Z1358,Z1358⟩,⟨Z2235,Z5754,Z2235,Z2235⟩,⟨Z3052,Z6932,Z3052,Z3052⟩⟩,⟨⟨Z739,Z4228,Z7727,Z739⟩,⟨Z1508,(R Z5177 u78 78),Z1508,Z1508⟩,⟨Z2438,(R Z6030 u71 71),Z2438,Z2438⟩,⟨Z3247,Z7028,Z3247,Z3247⟩⟩,⟨⟨Z926,Z4414,Z926,Z926⟩,⟨Z1642,Z5377,Z1642,Z1642⟩,⟨Z2655,Z6398,Z2655,Z2655⟩,⟨Z3445,(R (R (R Z7136 u34 34) u71 71) u98 98),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3460,(R Z7144 u71 71),(R u1 Z10 1)⟩,⟨Z931,Z4432,Z931,Z931⟩,⟨(R Z1654 u88 88),Z5384,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2663,(R Z6438 u85 85),Z2663,Z2663⟩⟩,⟨⟨Z247,Z3749,(R Z7378 u108 108),Z247⟩,⟨Z1112,Z4622,Z1112,Z1112⟩,⟨(R u37 Z1973 37),Z5541,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 (R u104 Z2888 104) 120),(R (R Z6796 u34 34) u98 98),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z586,Z4090,(R (R Z7567 u85 85) u88 88),Z586⟩,⟨(R u27 Z1372 27),(R Z5072 u78 78),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2241,Z5760,Z2241,Z2241⟩,⟨Z3076,Z6937,Z3076,Z3076⟩⟩,⟨⟨Z754,Z4246,(R (R (R Z7748 u34 34) u98 98) u108 108),Z754⟩,⟨Z1513,(R Z5184 u78 78),Z1513,Z1513⟩,⟨Z2448,Z6044,Z2448,Z2448⟩,⟨Z3262,(R Z7038 u71 71),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R Z7190 u88 88),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z4480,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,Z5426,Z1811,Z1811⟩,⟨Z2688,(R (R (R Z6544 u34 34) u98 98) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u8 Z367 8),Z3814,(R (R (R Z7424 u34 34) u88 88) u98 98),(R u8 Z367 8)⟩,⟨Z1164,Z4670,Z1164,Z1164⟩,⟨(R u121 Z2093 121),Z5567,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2932 121),(R (R Z6843 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4128 u78 78),(R (R Z7617 u85 85) u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1393 91),(R Z5095 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),Z5787,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3142 121),(R (R Z6964 u85 85) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z784,Z4296,Z7836,Z784⟩,⟨Z1537,Z5215,Z1537,Z1537⟩,⟨Z2477,Z6086,Z2477,Z2477⟩,⟨Z3293,(R Z7068 u71 71),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R (R Z7248 u34 34) u98 98),(R u1 Z89 1)⟩,⟨Z1029,Z4530,Z1029,Z1029⟩,⟨(R u37 Z1883 37),Z5464,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2748 u85 85),Z6720,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z481,Z3861,(R (R Z7450 u34 34) u98 98),Z481⟩,⟨(R u8 Z1213 8),Z4730,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5675,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2948 57),(R (R Z6889 u71 71) u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z676,(R Z4162 u78 78),(R (R (R Z7649 u34 34) u88 88) u98 98),Z676⟩,⟨(R u91 Z1425 91),(R Z5129 u78 78),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2369,Z5822,Z2369,Z2369⟩,⟨Z3184,(R Z6985 u108 108),Z3184,Z3184⟩⟩,⟨⟨Z822,Z4338,Z822,Z822⟩,⟨(R u27 Z1565 27),Z5296,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2568,(R Z6154 u71 71),Z2568,Z2568⟩,⟨(R u120 Z3310 120),(R (R (R Z7095 u71 71) u85 85) u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z177,Z3661,Z7303,Z177⟩,⟨Z1096,Z4578,Z1096,Z1096⟩,⟨(R u101 Z1903 101),Z5493,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2804,(R Z6747 u71 71),Z2804,Z2804⟩⟩,⟨⟨Z512,Z3886,(R (R (R Z7502 u34 34) u88 88) u98 98),Z512⟩,⟨Z1344,Z5022,Z1344,Z1344⟩,⟨Z2224,Z5714,Z2224,Z2224⟩,⟨(R u121 Z2980 121),Z6917,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z692,Z4198,(R Z7680 u88 88),Z692⟩,⟨Z1496,(R Z5159 u78 78),Z1496,Z1496⟩,⟨Z2414,(R Z5984 u88 88),Z2414,Z2414⟩,⟨Z3206,(R Z7016 u108 108),Z3206,Z3206⟩⟩,⟨⟨Z904,Z4380,Z904,Z904⟩,⟨Z1621,Z5334,Z1621,Z1621⟩,⟨Z2630,(R Z6304 u88 88),Z2630,Z2630⟩,⟨Z3385,(R Z7122 u71 71),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R (R Z7157 u71 71) u108 108),(R u65 Z19 65)⟩,⟨Z935,Z4444,Z935,Z935⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5394,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2672 u56 56),(R (R (R Z6454 u34 34) u88 88) u98 98),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R Z296 u72 72),Z3756,Z7387,(R Z296 u72 72)⟩,⟨Z1139,Z4632,Z1139,Z1139⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5545,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u120 Z2896 120),(R Z6818 u88 88),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z590,Z4098,(R (R Z7573 u85 85) u88 88),Z590⟩,⟨(R u91 Z1380 91),(R Z5078 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2246,Z5765,Z2246,Z2246⟩,⟨(R Z3101 u108 108),Z6942,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z772 u71 71),Z4256,(R (R (R Z7753 u34 34) u98 98) u108 108),(R Z772 u71 71)⟩,⟨Z1517,(R Z5192 u78 78),Z1517,Z1517⟩,⟨Z2458,(R Z6056 u88 88),Z2458,Z2458⟩,⟨Z3267,(R (R Z7046 u71 71) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z7196,Z35⟩,⟨Z1001,Z4496,Z1001,Z1001⟩,⟨Z1817,Z5432,Z1817,Z1817⟩,⟨Z2693,(R (R Z6558 u34 34) u98 98),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z434 65),Z3821,(R Z7429 u88 88),(R u65 Z434 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4684,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2106 121),Z5572,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),(R (R Z6847 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z621,(R Z4136 u78 78),(R Z7629 u85 85),Z621⟩,⟨(R u27 Z1397 27),(R Z5100 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,Z5793,Z2341,Z2341⟩,⟨(R u121 Z3150 121),(R Z6970 u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4308,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R Z1547 u78 78),Z5232,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 Z2516 121),(R Z6114 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3298 120),(R (R (R Z7072 u34 34) u71 71) u98 98),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7253 u34 34) u98 98),(R u65 Z117 65)⟩,⟨(R Z1036 u88 88),Z4542,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1890 101),Z5470,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2776 u56 56),Z6725,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z489,Z3866,Z7457,Z489⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4914 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2169 u98 98) u108 108),Z5680,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2952 57),(R (R Z6894 u71 71) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z680,(R Z4170 u78 78),(R Z7654 u88 88),Z680⟩,⟨(R u91 Z1429 91),(R Z5135 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2379 u78 78),Z5844,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3193,(R (R (R Z6994 u34 34) u98 98) u108 108),Z3193,Z3193⟩⟩,⟨⟨(R Z828 u72 72),Z4346,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1580 91),Z5311,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2588 u98 98),(R (R Z6194 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3339,(R (R Z7101 u71 71) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3668,(R Z7332 u88 88),(R Z188 u72 72)⟩,⟨Z1100,Z4586,Z1100,Z1100⟩,⟨(R u37 Z1914 37),Z5511,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2829 u56 56),Z6759,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4052 u78 78),(R Z7509 u88 88),(R u91 Z544 91)⟩,⟨Z1351,Z5033,Z1351,Z1351⟩,⟨Z2228,Z5727,Z2228,Z2228⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6921,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z697,Z4206,(R (R Z7691 u34 34) u98 98),Z697⟩,⟨Z1501,(R Z5164 u78 78),Z1501,Z1501⟩,⟨Z2429,(R Z6002 u108 108),Z2429,Z2429⟩,⟨Z3211,(R Z7020 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z914,Z4396,Z914,Z914⟩,⟨Z1628,Z5353,Z1628,Z1628⟩,⟨Z2644,Z6348,Z2644,Z2644⟩,⟨Z3417,(R (R (R Z7128 u34 34) u71 71) u98 98),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R Z7162 u71 71),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z4458,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,Z5401,Z1765,Z1765⟩,⟨(R u120 Z2678 120),(R Z6476 u88 88),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u8 Z354 8),Z3762,Z7405,(R u8 Z354 8)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4648,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5550,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z6823 u88 88),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z596,Z4112,(R (R Z7581 u85 85) u108 108),Z596⟩,⟨(R u91 Z1384 91),(R Z5083 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z5772,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),Z6948,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4276,(R (R Z7758 u34 34) u98 98),(R Z776 u71 71)⟩,⟨Z1521,Z5199,Z1521,Z1521⟩,⟨(R u104 Z2463 104),(R (R Z6064 u34 34) u98 98),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3274,(R (R Z7055 u71 71) u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R (R Z7215 u85 85) u88 88),(R u1 Z41 1)⟩,⟨Z1011,Z4508,Z1011,Z1011⟩,⟨Z1828,Z5445,Z1828,Z1828⟩,⟨(R u37 Z2708 37),(R Z6636 u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3825,(R (R Z7434 u34 34) u98 98),(R u65 Z450 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4692,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2129,Z5578,Z2129,Z2129⟩,⟨(R u121 Z2940 121),(R Z6868 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4146 u78 78),(R Z7639 u88 88),(R Z665 u78 78)⟩,⟨(R u27 Z1401 27),(R Z5106 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2350,Z5800,Z2350,Z2350⟩,⟨Z3170,(R (R Z6975 u88 88) u108 108),Z3170,Z3170⟩⟩,⟨⟨Z793,Z4318,Z793,Z793⟩,⟨(R Z1551 u78 78),Z5261,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 Z2529 121),(R (R (R Z6129 u34 34) u71 71) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3302,(R Z7077 u71 71),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3619,(R Z7277 u108 108),(R Z139 u71 71)⟩,⟨(R Z1040 u88 88),Z4550,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1894 101),Z5478,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2780 120),(R Z6734 u71 71),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨Z501,Z3875,(R Z7473 u108 108),Z501⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4959,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2193,Z5690,Z2193,Z2193⟩,⟨(R u57 Z2956 57),(R Z6900 u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z684,(R Z4182 u78 78),(R (R Z7670 u88 88) u108 108),Z684⟩,⟨Z1455,(R Z5148 u78 78),Z1455,Z1455⟩,⟨Z2388,Z5851,Z2388,Z2388⟩,⟨Z3198,(R (R Z6998 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z866 65),Z4360,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),Z5320,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2592 u98 98),(R Z6248 u88 88),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3357,(R (R Z7109 u71 71) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3718,(R Z7338 u88 88),(R Z192 u72 72)⟩,⟨Z1104,Z4596,Z1104,Z1104⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5525,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u120 Z2834 120),(R Z6772 u108 108),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4064,(R (R (R Z7524 u34 34) u98 98) u108 108),(R u91 Z555 91)⟩,⟨Z1355,(R Z5061 u78 78),Z1355,Z1355⟩,⟨Z2232,Z5736,Z2232,Z2232⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6927,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z733,Z4220,(R (R Z7695 u34 34) u98 98),Z733⟩,⟨Z1505,(R Z5173 u78 78),Z1505,Z1505⟩,⟨Z2433,Z6018,Z2433,Z2433⟩,⟨Z3234,Z7024,Z3234,Z3234⟩⟩,⟨⟨Z922,Z4404,Z922,Z922⟩,⟨Z1632,Z5361,Z1632,Z1632⟩,⟨Z2649,(R Z6374 u108 108),Z2649,Z2649⟩,⟨Z3437,(R (R (R Z7133 u34 34) u71 71) u98 98),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7176 u88 88),(R u65 Z27 65)⟩,⟨(R u91 Z971 91),Z4468,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1788,Z5415,Z1788,Z1788⟩,⟨(R u120 Z2684 120),(R Z6486 u88 88),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u8 Z359 8),Z3786,(R (R Z7416 u85 85) u108 108),(R u8 Z359 8)⟩,⟨Z1151,Z4662,Z1151,Z1151⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5556,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u57 Z2926 57),Z6833,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z608,Z4120,(R (R (R Z7588 u34 34) u85 85) u98 98),Z608⟩,⟨(R u91 Z1389 91),(R Z5088 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),Z5778,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3132 121),Z6958,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z780,Z4286,(R Z7818 u108 108),Z780⟩,⟨Z1530,Z5207,Z1530,Z1530⟩,⟨(R u104 Z2470 104),(R Z6075 u108 108),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3283,(R Z7062 u71 71),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R Z7232 u88 88),(R u65 Z64 65)⟩,⟨Z1015,Z4520,Z1015,Z1015⟩,⟨Z1854,Z5451,Z1854,Z1854⟩,⟨(R u101 Z2732 101),Z6684,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z472,Z3854,(R (R (R Z7446 u34 34) u98 98) u108 108),Z472⟩,⟨Z1206,Z4722,Z1206,Z1206⟩,⟨(R Z2141 u34 34),Z5667,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R u121 Z2944 121),(R Z6884 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z672,(R Z4154 u78 78),(R (R (R (R Z7645 u34 34) u88 88) u98 98) u108 108),Z672⟩,⟨(R u91 Z1421 91),(R Z5112 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2355,Z5814,Z2355,Z2355⟩,⟨Z3178,(R Z6979 u88 88),Z3178,Z3178⟩⟩,⟨⟨(R u8 Z797 8),Z4326,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1558 27),Z5278,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2542,(R Z6134 u71 71),Z2542,Z2542⟩,⟨Z3306,(R (R Z7083 u71 71) u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3645,Z7296,(R u8 Z160 8)⟩,⟨Z1065,Z4564,Z1065,Z1065⟩,⟨(R u101 Z1898 101),Z5485,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2791 120),(R (R (R Z6738 u34 34) u71 71) u98 98),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R Z508 u78 78),Z3881,(R Z7490 u85 85),(R Z508 u78 78)⟩,⟨Z1329,Z5014,Z1329,Z1329⟩,⟨(R Z2219 u108 108),Z5706,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),Z6906,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z688,Z4190,(R Z7675 u88 88),Z688⟩,⟨Z1477,(R Z5154 u78 78),Z1477,Z1477⟩,⟨Z2402,Z5956,Z2402,Z2402⟩,⟨Z3202,Z7003,Z3202,Z3202⟩⟩,⟨⟨Z894,Z4368,Z894,Z894⟩,⟨(R u91 Z1597 91),Z5327,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2616,(R Z6268 u108 108),Z2616,Z2616⟩,⟨Z3375,(R (R Z7114 u71 71) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3743,Z7347,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1108,Z4612,Z1108,Z1108⟩,⟨(R u37 Z1969 37),Z5536,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2841 120),(R (R Z6783 u34 34) u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z576,Z4078,(R Z7532 u108 108),Z576⟩,⟨(R u27 Z1363 27),(R Z5066 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2236,Z5755,Z2236,Z2236⟩,⟨Z3069,(R Z6933 u85 85),Z3069,Z3069⟩⟩,⟨⟨Z747,Z4230,(R (R (R Z7734 u34 34) u98 98) u108 108),Z747⟩,⟨Z1509,(R Z5178 u78 78),Z1509,Z1509⟩,⟨Z2439,(R Z6032 u71 71),Z2439,Z2439⟩,⟨Z3257,Z7030,Z3257,Z3257⟩⟩,⟨⟨Z927,Z4416,Z927,Z927⟩,⟨Z1644,Z5379,Z1644,Z1644⟩,⟨Z2656,(R (R Z6402 u85 85) u88 88),Z2656,Z2656⟩,⟨Z3449,(R (R Z7138 u71 71) u108 108),Z3449,Z3449⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29262 ok29262)
