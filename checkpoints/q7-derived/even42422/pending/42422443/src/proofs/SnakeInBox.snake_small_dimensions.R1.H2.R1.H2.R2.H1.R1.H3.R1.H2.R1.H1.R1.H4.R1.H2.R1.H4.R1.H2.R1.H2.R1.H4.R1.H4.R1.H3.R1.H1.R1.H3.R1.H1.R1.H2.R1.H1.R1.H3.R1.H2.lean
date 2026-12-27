import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s38361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224653533) (lf 90165322743844) (lf 57349)) (node (lf 88255274414894044026257412) (lf 878297595318222876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115288670369) (lf 9150422824656682041388) (lf 106115288670369) (lf 106115288670369)) (node (lf 140752589668572) (lf 120957285662756) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 2214715405) (lf 3293453) (lf 8707908146763358076998) (lf 2214715405)) (node (lf 7315234829) (lf 878304193596047406) (lf 7315234829) (lf 7315234829)) (node (lf 5436448837) (lf 9298167929425630068808) (lf 5436448837) (lf 5436448837)) (node (lf 66527500755045) (lf 6493893502061884063756) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 88520954929301) (lf 3473729) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466531) (lf 1035944475614822484) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 17181335680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438324327) (lf 1152998479011446796) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 86441664369572614550798358) (lf 3195245) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1126004372998078618) (lf 9297933718055750565916) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105181121531399715726917660) (lf 122055186694156) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16980582645) (lf 8117306064141126238228) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597575) (lf 140203773386943) (lf 96762392510512) (lf 1597575)) (node (lf 8412526037914533249156) (lf 878296495940796446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630151028807) (lf 9150539918246993887276) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930162520133) (lf 13288128580) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 14161240211) (lf 3162395) (lf 1062970465587003480) (lf 14161240211)) (node (lf 1062946280693858444) (lf 963877534721294388) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465167) (lf 9150593984532266614870) (lf 5436465167) (lf 5436465167)) (node (lf 128108608659625) (lf 8707529812508821061644) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 6862900449933387776138) (lf 3244363) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 466967) (lf 1135030260728823904) (lf 466967) (lf 466967)) (node (lf 66526963769431) (lf 1112479277846396948) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248936173) (lf 693632413846421518) (lf 17248936173) (lf 17248936173))) (node (node (lf 8191075032088930599054) (lf 3539315) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980123805) (lf 9298113862040845713436) (lf 16980123805) (lf 16980123805)) (node (lf 69825498701915) (lf 127552879132686) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089207) (lf 1062930883168305172) (lf 2089207) (lf 2089207)))) (node (node (node (lf 11074183301) (lf 70926620958785) (lf 1071953475720052784) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 1144021518340046878) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874311) (lf 8265096203806836424750) (lf 57729796874311) (lf 57729796874311)) (node (lf 134706081112293) (lf 140750776959046) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 99516071190661) (lf 3457321) (lf 99516071190661) (lf 99516071190661)) (node (lf 855780697969049742) (lf 1116999922454822970) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167571) (lf 10737836064) (lf 5839167571) (lf 5839167571)) (node (lf 893035) (lf 7305649320498383061004) (lf 893035) (lf 893035))) (node (node (lf 10477894764999764770828) (lf 3424599) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1368215) (lf 1135043458626453624) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 135801497747504) (lf 1794139) (lf 1794139)) (node (lf 958563) (lf 78070694838286) (lf 958563) (lf 958563))) (node (node (lf 4362346525) (lf 3506557) (lf 4362346525) (lf 4362346525)) (node (lf 4228341807) (lf 9371720695450234617886) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194702) (lf 130851816718356) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1121531563521933496) (lf 8191246166121964421146) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 3020136461) (lf 141304224555201) (lf 140746078945348) (lf 3020136461)) (node (lf 8560118009301034123428) (lf 878297596391964716) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695949) (lf 9298167925027583557696) (lf 1695949) (lf 1695949)) (node (lf 108203214755541699262988326) (lf 129757136912476) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10268893331) (lf 3522869) (lf 10268893331) (lf 10268893331)) (node (lf 4362477609) (lf 1144021520621748288) (lf 4362477609) (lf 4362477609)) (node (lf 64327135043605) (lf 974928) (lf 64327135043605) (lf 64327135043605)) (node (lf 13429788191944845393964) (lf 76971720081420) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 121506840682645) (lf 3318163) (lf 121506840682645) (lf 121506840682645)) (node (lf 12416622761) (lf 9150548914451132366872) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 108863664291910) (lf 14967070875) (lf 14967070875)) (node (lf 2056371) (lf 693635711039127572) (lf 2056371) (lf 2056371))) (node (node (lf 123708011454617) (lf 878304192119652376) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581121) (lf 8265096200508301541416) (lf 1581121) (lf 1581121)) (node (lf 70925010313305) (lf 96767761055776) (lf 70925010313305) (lf 70925010313305)) (node (lf 9372081034554964132026) (lf 891800693055733792) (lf 9372081034554964132026) (lf 9372081034554964132026))))) (node (node (node (node (lf 286727) (lf 16980549869) (lf 1071946878650187812) (lf 286727)) (node (lf 125906229436579) (lf 900805696709787676) (lf 125906229436579) (lf 125906229436579)) (node (lf 565315) (lf 9298023798844391161900) (lf 565315) (lf 565315)) (node (lf 140752589668512) (lf 130852890460196) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 5436088335) (lf 3326223) (lf 127550328864848) (lf 5436088335)) (node (lf 59926403915789) (lf 963877534318641198) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241755205) (lf 9371972920119112007752) (lf 6241755205) (lf 6241755205)) (node (lf 66527500754985) (lf 8190993956846249820172) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 828750302635278484) (lf 3178821) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363716797751741530148) (lf 1008923977362178134) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 118211661586583) (lf 1112477078286237708) (lf 118211661586583) (lf 118211661586583)) (node (lf 13503584176538450182222) (lf 8707863078881247084556) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 105014166282395) (lf 3342701) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980123835) (lf 7822257242551085383708) (lf 16980123835) (lf 16980123835)) (node (lf 139103322218709) (lf 140746884644876) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549861) (lf 8117360107336654782484) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1335443) (lf 9445881518900173848766) (lf 1044931877553078320) (lf 1335443)) (node (lf 3154452519) (lf 878304192522305566) (lf 3154452519) (lf 3154452519)) (node (lf 98531217785703672605851654) (lf 8412724198492798189612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930430971941) (lf 14898937924) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 29139004497941) (lf 3293467) (lf 9445732885811436437596) (lf 29139004497941)) (node (lf 3288719375) (lf 1035935128759353396) (lf 3288719375) (lf 3288719375)) (node (lf 7449862223) (lf 9372063005305799114848) (lf 7449862223) (lf 7449862223)) (node (lf 136904835915945) (lf 693631313797922828) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 8043618172539877081226) (lf 3178833) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 93696104730989123072213014) (lf 1035953267949748324) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 66526426882073) (lf 98416626008090) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248936113) (lf 8117288046444081840142) (lf 17248936113) (lf 17248936113))) (node (node (lf 8191210140077751713934) (lf 3424633) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16979959965) (lf 9298167905236374257692) (lf 16979959965) (lf 16979959965)) (node (lf 69825364451415) (lf 84672327663636) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926621122665) (lf 8707854076080038838292) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 2617368583) (lf 17249067261) (lf 8707854091473201627184) (lf 2617368583)) (node (lf 89464347826477860678582308) (lf 878304193193394216) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 57730333745221) (lf 8412616116499787612212) (lf 57730333745221) (lf 57730333745221)) (node (lf 1099008067021611234) (lf 15570108496) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 117110136283269) (lf 3244331) (lf 117110136283269) (lf 117110136283269)) (node (lf 8781505959783715618958) (lf 954870336271843392) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 11006271524) (lf 14295916691) (lf 14295916691)) (node (lf 15906726115) (lf 8560027917512914272268) (lf 15906726115) (lf 15906726115))) (node (node (lf 88521223397525) (lf 3211609) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515577) (lf 7822122132363240767512) (lf 1515577) (lf 1515577)) (node (lf 6376087635) (lf 1112519961656279088) (lf 6376087635) (lf 6376087635)) (node (lf 679987) (lf 1071934784022282254) (lf 679987) (lf 679987))) (node (node (lf 6509830169) (lf 3408255) (lf 6509830169) (lf 6509830169)) (node (lf 8523341871) (lf 9150359772062875484200) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 96767358402586) (lf 1843297) (lf 1843297)) (node (lf 8389615723) (lf 738678304382681120) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 918828891447050372) (lf 17248821441) (lf 1044957166320730180) (lf 918828891447050372)) (node (lf 1044936280432255140) (lf 878307491996762156) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1679499) (lf 9372081002112122585152) (lf 1679499) (lf 1679499)) (node (lf 131407277777095) (lf 129757271130206) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10671546515) (lf 3473719) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 1026930675532202056) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762974726246480931749908) (lf 14764703795) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980484331) (lf 1071933684510654476) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537312397) (lf 3514795) (lf 10537312397) (lf 10537312397)) (node (lf 12953526425) (lf 9371657643955939688476) (lf 12953526425) (lf 12953526425)) (node (lf 1810525) (lf 129754385449040) (lf 1810525) (lf 1810525)) (node (lf 9224480056518695862450) (lf 8117261028144852451348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1008911880453062808) (lf 963877532842246168) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11806492703664705568800) (lf 9150611973642008690728) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 70925010313249) (lf 10738139168) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889558109) (lf 1044923081460154400) (lf 70926889558109) (lf 70926889558109))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 999889283538616356) (lf 1106053)) (node (lf 125906229469349) (lf 1008913529384468508) (lf 125906229469349) (lf 125906229469349)) (node (lf 1859779) (lf 8265042159511796252716) (lf 1859779) (lf 1859779)) (node (lf 7181492323) (lf 11811815472) (lf 7181492323) (lf 7181492323))) (node (node (lf 5436219405) (lf 3227925) (lf 1044956066809086032) (lf 5436219405)) (node (lf 130304007577765) (lf 1035935128356700206) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241755149) (lf 9372062992111659581512) (lf 6241755149) (lf 6241755149)) (node (lf 57731139051561) (lf 5903624713299868942348) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1269787) (lf 3293509) (lf 1269787) (lf 1269787)) (node (lf 12416622741) (lf 1117010368419266646) (lf 12416622741) (lf 12416622741)) (node (lf 1108003719927611542) (lf 135799081828364) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114718439) (lf 5682263785514463297550) (lf 17114718439) (lf 17114718439))) (node (node (lf 122606352326799) (lf 3285391) (lf 122606352326799) (lf 122606352326799)) (node (lf 12550774941) (lf 8412616103305648078876) (lf 12550774941) (lf 12550774941)) (node (lf 139103053652125) (lf 90169483231246) (lf 139103053652125) (lf 139103053652125)) (node (lf 16443547829) (lf 990873288056537108) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1089541) (lf 70927023841377) (lf 891809489148756016) (lf 1089541)) (node (lf 11745435815) (lf 963877533244899358) (lf 11745435815) (lf 11745435815)) (node (lf 8486430125394151096454) (lf 9150611975841031946284) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 64328208785445) (lf 17180917828) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 83417800140907063963435012) (lf 3359007) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 61026184060943) (lf 878307492936286266) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040714439) (lf 16577036300) (lf 16040714439) (lf 16040714439)) (node (lf 136904835899561) (lf 6493974566855176880140) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 51129505521691) (lf 3293521) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515671) (lf 1135032459752079460) (lf 1515671) (lf 1515671)) (node (lf 66526426865737) (lf 98417028759584) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248886961) (lf 738668409583337486) (lf 17248886961) (lf 17248886961))) (node (node (lf 35736342749213) (lf 3539321) (lf 35736342749213) (lf 35736342749213)) (node (lf 1135012671697289372) (lf 9298275991627431346204) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 105785658228184424664121374) (lf 9932668948) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 113643749955258445950812216) (lf 7305649328194964455450) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 11208351879) (lf 17249067233) (lf 1044943972181000260) (lf 11208351879)) (node (lf 10920940896786848227364) (lf 963877533915988008) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 15570903238) (lf 7822320312737077985344) (lf 15570903238) (lf 15570903238)) (node (lf 1099008066820260004) (lf 14764703832) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7822230218758660702340) (lf 3457325) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622125) (lf 1026926277485690944) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 16577331248) (lf 1744981) (lf 1744981)) (node (lf 1126030764565946594) (lf 792710504794947596) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 86322065875085) (lf 3195229) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120639541) (lf 7822320290746845429784) (lf 8120639541) (lf 8120639541)) (node (lf 8255135771) (lf 12013142084) (lf 8255135771) (lf 8255135771)) (node (lf 2007267) (lf 1044913185855504398) (lf 2007267) (lf 2007267))) (node (node (lf 106113677910173) (lf 3309953) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 9150449844055423057960) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051105) (lf 10335485978) (lf 53332690051105) (lf 53332690051105)) (node (lf 8255135803) (lf 792721501253402656) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 3154239495) (lf 3326211) (lf 1062958370958999622) (lf 3154239495)) (node (lf 1342130966965370924) (lf 1026915282369413164) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695883) (lf 9298113886230101524552) (lf 1695883) (lf 1695883)) (node (lf 131407143526567) (lf 130857453863016) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7895918115861830975622) (lf 3391803) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686313) (lf 1135017070347386952) (lf 11879686313) (lf 11879686313)) (node (lf 120960574963860) (lf 14899634270) (lf 120960574963860) (lf 120960574963860)) (node (lf 15906676909) (lf 9445624755439914237964) (lf 15906676909) (lf 15906676909))) (node (node (lf 8117288054694580748428) (lf 3457381) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711622809) (lf 8412471988117571960860) (lf 16711622809) (lf 16711622809)) (node (lf 51133398294557) (lf 87970325725196) (lf 51133398294557) (lf 51133398294557)) (node (lf 8121131093) (lf 720657308803399700) (lf 8121131093) (lf 8121131093))) (node (node (lf 15235063971) (lf 1035935126880305176) (lf 15235063971) (lf 15235063971)) (node (lf 12953575601) (lf 7379481350381815316524) (lf 12953575601) (lf 12953575601)) (node (lf 70925010214945) (lf 129753110380576) (lf 70925010214945) (lf 70925010214945)) (node (lf 14020102025499227553884) (lf 8781641058972081029152) (lf 14020102025499227553884) (lf 14020102025499227553884))))) (node (node (node (node (lf 1597573) (lf 115457101795695841518534718) (lf 1153011673150914596) (lf 1597573)) (node (lf 125906229436549) (lf 1116999920441557020) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926090784102505085681668) (lf 9298059827641410191404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8634112179769926238370) (lf 127555160834096) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1812111379) (lf 3408153) (lf 1071978764487606352) (lf 1812111379)) (node (lf 11611185293) (lf 878304193998700596) (lf 11611185293) (lf 11611185293)) (node (lf 15906480269) (lf 8412724220483030745172) (lf 15906480269) (lf 15906480269)) (node (lf 13282196222757367775272) (lf 666609716033650700) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10404368998033204142098) (lf 3227975) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16443154581) (lf 1026943873429831776) (lf 16443154581) (lf 16443154581)) (node (lf 48934106603593) (lf 792711603165724686) (lf 48934106603593) (lf 48934106603593)) (node (lf 131407411994799) (lf 8117234003248553295886) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 122606218076303) (lf 3359091) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953493661) (lf 9371846795140289593372) (lf 12953493661) (lf 12953493661)) (node (lf 9298167940976811278492) (lf 9530114062) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1040503) (lf 8117459186528457113620) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4630683653) (lf 70927023611969) (lf 990888681219424304) (lf 4630683653)) (node (lf 15503515811) (lf 1035935127282958366) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 9372062976718496792620) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076771388835266596) (lf 122059079008326) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 117108525670547) (lf 3326245) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015240155279) (lf 1008913531397734458) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040714383) (lf 16577052686) (lf 16040714383) (lf 16040714383)) (node (lf 136904835670185) (lf 8117288045344570212364) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 18143888187405) (lf 3490133) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466519) (lf 1117019164512288870) (lf 1466519) (lf 1466519)) (node (lf 53332287234073) (lf 135800692441124) (lf 53332287234073) (lf 53332287234073)) (node (lf 140753462198448) (lf 792711605111881742) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 6509830175) (lf 3391869) (lf 6509830175) (lf 6509830175)) (node (lf 4362592315) (lf 7895981169550786134046) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862815) (lf 120956211920916) (lf 140202833862815) (lf 140202833862815)) (node (lf 141303956185273) (lf 8781442897289941483546) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1155211) (lf 141304224751841) (lf 122052099571780) (lf 1155211)) (node (lf 128104984289445) (lf 1035935127954047016) (lf 128104984289445) (lf 128104984289445)) (node (lf 745551) (lf 8486403099391829803072) (lf 745551) (lf 745551)) (node (lf 61029942616135) (lf 15972810840) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1677910035) (lf 3391797) (lf 1677910035) (lf 1677910035)) (node (lf 4362477615) (lf 1116999922857476160) (lf 4362477615) (lf 4362477615)) (node (lf 51133264076821) (lf 13289021510) (lf 51133264076821) (lf 51133264076821)) (node (lf 59930162339885) (lf 8560081960708442816524) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 121506572230797) (lf 3162463) (lf 121506572230797) (lf 121506572230797)) (node (lf 3825541145) (lf 7896161310237346398232) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 135804584968260) (lf 16846135515) (lf 16846135515)) (node (lf 2023635) (lf 999877188910776334) (lf 2023635) (lf 2023635))) (node (node (lf 123708011454623) (lf 878294296514854936) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325179) (lf 8486403086197690269736) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329681) (lf 129752707727386) (lf 70925010329681) (lf 70925010329681)) (node (lf 17114816747) (lf 87966299488288) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 927828394254614662) (lf 3178765) (lf 1044943972181147718) (lf 927828394254614662)) (node (lf 3288702989) (lf 1135014320024813612) (lf 3288702989) (lf 3288702989)) (node (lf 1794187) (lf 9371909869724328706120) (lf 1794187) (lf 1794187)) (node (lf 9076843046387410583718) (lf 140753461313646) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 48932092911641) (lf 3350935) (lf 48932092911641) (lf 48932092911641)) (node (lf 434227) (lf 963886881576763476) (lf 434227) (lf 434227)) (node (lf 134155184283796) (lf 15839158380) (lf 134155184283796) (lf 134155184283796)) (node (lf 139104127590605) (lf 1062926485121794060) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 52229017165851) (lf 3457383) (lf 52229017165851) (lf 52229017165851)) (node (lf 8254873627) (lf 7822194192156302082076) (lf 8254873627) (lf 8254873627)) (node (lf 68725987057693) (lf 108861046964236) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389566517) (lf 9445453623052120358932) (lf 8389566517) (lf 8389566517))) (node (node (lf 29139809902597) (lf 878288799225069596) (lf 29139809902597) (lf 29139809902597)) (node (lf 12953526433) (lf 7379535393577343860780) (lf 12953526433) (lf 12953526433)) (node (lf 141302345490653) (lf 11006410788) (lf 141302345490653) (lf 141302345490653)) (node (lf 139105067180253) (lf 792723700276658212) (lf 139105067180253) (lf 139105067180253)))))) (node (node (node (node (node (lf 155653) (lf 17249050861) (lf 90165859614756) (lf 155653)) (node (lf 99517145063587) (lf 878300893853155356) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197630113) (lf 9297996777246626889772) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709958095008) (lf 122056797306916) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 3288457229) (lf 3326221) (lf 9445777909713082318918) (lf 3288457229)) (node (lf 26941055082509) (lf 878307492130979886) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241787981) (lf 9371954905720602493000) (lf 6241787981) (lf 6241787981)) (node (lf 57731273498697) (lf 639588117464072204) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 101715631349909) (lf 3506497) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466515) (lf 1117009268907638868) (lf 1466515) (lf 1466515)) (node (lf 103367511405016791359471638) (lf 1112467182681440268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 69826438324271) (lf 8191345237617185357836) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86441664369572614550765582) (lf 3244397) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12953542837) (lf 9371720694350722990108) (lf 12953542837) (lf 12953542837)) (node (lf 105181121531399715324264476) (lf 127552744914956) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 16712114405) (lf 792714902841458708) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1204363) (lf 9445881521099734106334) (lf 96762929381424) (lf 1204363)) (node (lf 8412526040113556504708) (lf 878297595452440606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 9298113870836938735660) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930162520101) (lf 655428) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 7748434236364146507923) (lf 3195163) (lf 1153042459476590680) (lf 7748434236364146507923)) (node (lf 1433647) (lf 1008913530995081268) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 9150621006130030886998) (lf 6375989319) (lf 6375989319)) (node (lf 16712016103) (lf 5903651734897633214476) (lf 16712016103) (lf 16712016103))) (node (node (lf 8043492070650799079562) (lf 3260747) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516135) (lf 1135030264486920288) (lf 516135) (lf 516135)) (node (lf 53332287348761) (lf 1112485874916261908) (lf 53332287348761) (lf 53332287348761)) (node (lf 16040960177) (lf 8781343811501069385742) (lf 16040960177) (lf 16040960177))) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12148121757) (lf 8265105201110486532124) (lf 12148121757) (lf 12148121757)) (node (lf 69825498701911) (lf 129751902421006) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023655) (lf 1071938082557263892) (lf 2023655) (lf 2023655)))) (node (node (node (lf 90169886736517) (lf 14167680482238421467232) (lf 990888681219489840) (lf 90169886736517)) (node (lf 1384489) (lf 878296496611885096) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 9298113871936450363438) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307766132901) (lf 720976) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 117108257235077) (lf 3522857) (lf 117108257235077) (lf 117108257235077)) (node (lf 1071961176731410598) (lf 1135014320964337722) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6107603027) (lf 12013797408) (lf 6107603027) (lf 6107603027)) (node (lf 8255299691) (lf 738667310071709708) (lf 8255299691) (lf 8255299691))) (node (node (lf 10478164982626875818004) (lf 3473751) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 2023591) (lf 1144050654123114616) (lf 2023591) (lf 2023591)) (node (lf 6376104027) (lf 98418102501424) (lf 6376104027) (lf 6376104027)) (node (lf 958515) (lf 990869989521653774) (lf 958515) (lf 958515))) (node (node (lf 6509830173) (lf 3539325) (lf 6509830173) (lf 6509830173)) (node (lf 4228341791) (lf 9371846796239801221150) (lf 4228341791) (lf 4228341791)) (node (lf 8265145767599913156766) (lf 140747421515796) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1153058410315186360) (lf 1062934181703188506) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 9887797121271134789636) (lf 17249018081) (lf 129749620555844) (lf 9887797121271134789636)) (node (lf 1044931881915957412) (lf 810742500255236140) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1679555) (lf 9371954901322555981888) (lf 1679555) (lf 1679555)) (node (lf 108203214782563847118569510) (lf 130856648556636) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10671562903) (lf 3359031) (lf 10671562903) (lf 10671562903)) (node (lf 11215908654132681343016) (lf 954873085252239432) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 102762974726248130400632900) (lf 2023504) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110016824868412175078228012) (lf 990868890010025996) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10805813389) (lf 3342687) (lf 10805813389) (lf 10805813389)) (node (lf 12416622745) (lf 9150593950447406153752) (lf 12416622745) (lf 12416622745)) (node (lf 14698569883) (lf 1112516664597741638) (lf 14698569883) (lf 14698569883)) (node (lf 1859795) (lf 7305604288900155785236) (lf 1859795) (lf 1859795))) (node (node (lf 864779649745649816) (lf 878307490654584856) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862469153) (lf 9298113868637915480104) (lf 70922862469153) (lf 70922862469153)) (node (lf 53332555800609) (lf 10737975328) (lf 53332555800609) (lf 53332555800609)) (node (lf 2072701) (lf 8781541979780278698016) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286739) (lf 16980549853) (lf 891802891542118436) (lf 286739)) (node (lf 99517413531813) (lf 900827138327379996) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 9371810775139363586092) (lf 581699) (lf 581699)) (node (lf 140752589652128) (lf 140748495257636) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 5436219407) (lf 3408145) (lf 129749620555856) (lf 5436219407)) (node (lf 11068532859376786243596) (lf 1008913530592428078) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7315497029) (lf 9150620998433449492552) (lf 7315497029) (lf 7315497029)) (node (lf 57731273269289) (lf 8559928838321111941132) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 101165338640532) (lf 3195205) (lf 101165338640532) (lf 101165338640532)) (node (lf 11363716797751741530132) (lf 1026938372113596502) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122609976533143) (lf 806234502648332300) (lf 122609976533143) (lf 122609976533143)) (node (lf 13503516619794991923246) (lf 8707908114877520871436) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 122606352326811) (lf 3162479) (lf 122606352326811) (lf 122606352326811)) (node (lf 12550840493) (lf 7822320292945868685340) (lf 12550840493) (lf 12550840493)) (node (lf 123709890928797) (lf 81373390077966) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549845) (lf 891794094777991188) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1597587) (lf 9408965512754617893054) (lf 1062946276330995760) (lf 1597587)) (node (lf 6912548903) (lf 878307491057238046) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 9150593961442522431532) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139018789) (lf 15570108484) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46731190542357) (lf 3326235) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 1116999922052169780) (lf 7449485359) (lf 7449485359)) (node (lf 6375989263) (lf 9372081019704308629600) (lf 6375989263) (lf 6375989263)) (node (lf 16712016101) (lf 693631314334793740) (lf 16712016101) (lf 16712016101))) (node (node (lf 1286173) (lf 3211601) (lf 1286173) (lf 1286173)) (node (lf 1515699) (lf 1035953271707844708) (lf 1515699) (lf 1515699)) (node (lf 53332287332425) (lf 135800021352474) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248919785) (lf 8560009904213916385294) (lf 17248919785) (lf 17248919785))) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (node (lf 864793395117523100) (lf 9371954881531346681884) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 69825364418591) (lf 87970862596116) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926621024345) (lf 720660608680460314) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 4764852231) (lf 141304359002337) (lf 8781695110963702595632) (lf 4764852231)) (node (lf 10920940892388331929636) (lf 878307491728326696) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57730333810761) (lf 9371846808334429126708) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041039229092) (lf 15838576720) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 6641530511650192507012) (lf 3260715) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1071961176664227982) (lf 963877535526600768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 12013830180) (lf 14698602707) (lf 14698602707)) (node (lf 16846266603) (lf 8707601870102859120652) (lf 16846266603) (lf 16846266603))) (node (node (lf 88521223397517) (lf 3490139) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543157) (lf 7379472332187444281368) (lf 4362543157) (lf 4362543157)) (node (lf 8255168603) (lf 108863664209988) (lf 8255168603) (lf 8255168603)) (node (lf 111830139851395718072385586) (lf 891790796914212878) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 53330676293657) (lf 3441023) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523341855) (lf 7379481348182792060968) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051161) (lf 10335322138) (lf 53332690051161) (lf 53332690051161)) (node (lf 8389615675) (lf 8707601881097975398432) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 918828892453707914) (lf 9482770506747171569856) (lf 1062977062656868420) (lf 918828892453707914)) (node (lf 3959808045) (lf 900827139401121836) (lf 3959808045) (lf 3959808045)) (node (lf 1695939) (lf 8265096218100487585864) (lf 1695939) (lf 1695939)) (node (lf 131407277777063) (lf 130856782774366) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14429642899) (lf 3506487) (lf 14429642899) (lf 14429642899)) (node (lf 11879702697) (lf 1026930679290298440) (lf 11879702697) (lf 11879702697)) (node (lf 121510330785941) (lf 14765416540) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104127639781) (lf 891789697402585100) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 121506572181645) (lf 3375461) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711688377) (lf 7379454319987958022172) (lf 16711688377) (lf 16711688377)) (node (lf 53332555817045) (lf 78074720927756) (lf 53332555817045) (lf 53332555817045)) (node (lf 2007157) (lf 8559982885914686996500) (lf 2007157) (lf 2007157))) (node (node (lf 1335331) (lf 1008913529116033048) (lf 1335331) (lf 1335331)) (node (lf 11806492703664705503264) (lf 9150620980841263448104) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 70925010280529) (lf 120957017227296) (lf 70925010280529) (lf 70925010280529)) (node (lf 70926889492573) (lf 1153009474127659040) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 1138821) (lf 70927023726687) (lf 1044925280483409956) (lf 1138821)) (node (lf 125905424130181) (lf 1026906486276390940) (lf 125905424130181) (lf 125905424130181)) (node (lf 55531042054213) (lf 8412616112101741101100) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 11811881008) (lf 15504023779) (lf 15504023779))) (node (node (lf 5436219425) (lf 3277077) (lf 1062970465587003472) (lf 5436219425)) (node (lf 11879686285) (lf 1116999921649516590) (lf 11879686285) (lf 11879686285)) (node (lf 7315496973) (lf 9372081006510169096264) (lf 7315496973) (lf 7315496973)) (node (lf 66527500509225) (lf 6051198665889813790732) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 32437673631771) (lf 3342661) (lf 32437673631771) (lf 32437673631771)) (node (lf 101716973625493) (lf 1135024766928781398) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553853078) (lf 135799081926668) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16040911023) (lf 5903624714399380570126) (lf 16040911023) (lf 16040911023))) (node (node (lf 122608365609119) (lf 3309935) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980074669) (lf 8486403079600620503068) (lf 16980074669) (lf 16980074669)) (node (lf 9298167940976811344076) (lf 96766553096206) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16443416757) (lf 1044916484390289428) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1409392645) (lf 70927023841345) (lf 8560181059691454447664) (lf 1409392645)) (node (lf 11342766215) (lf 1008913529518686238) (lf 11342766215) (lf 11342766215)) (node (lf 8486466154191170060422) (lf 9298185928430976794668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280644) (lf 13288210502) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 83418980732527781374738436) (lf 3440927) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468943) (lf 900827140340645946) (lf 7449468943) (lf 7449468943)) (node (lf 13893165199) (lf 9529876494) (lf 13893165199) (lf 13893165199)) (node (lf 16712016073) (lf 720652910756888588) (lf 16712016073) (lf 16712016073))) (node (node (lf 15944730714125) (lf 3342673) (lf 15944730714125) (lf 15944730714125)) (node (lf 2023609) (lf 1135032463510175844) (lf 2023609) (lf 2023609)) (node (lf 48933972287513) (lf 135800424103968) (lf 48933972287513) (lf 48933972287513)) (node (lf 140753462198504) (lf 8707601871202370748430) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 35736342749209) (lf 3187075) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135009372759752860) (lf 9372062967922403770396) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 105785658228184424395685918) (lf 108861583835156) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 113643491687329514818043960) (lf 738675006653104154) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13355835527) (lf 17249067201) (lf 1153030364848504900) (lf 13355835527)) (node (lf 97318121824421) (lf 1008913530189774888) (lf 97318121824421) (lf 97318121824421)) (node (lf 15570903238) (lf 7896107289032050409536) (lf 15570903238) (lf 15570903238)) (node (lf 1099008067021611172) (lf 14898937944) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 7822230220957683957892) (lf 3440943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719405) (lf 1026927930309902400) (lf 3288719405) (lf 3288719405)) (node (lf 51133264076883) (lf 1466436) (lf 51133264076883) (lf 51133264076883)) (node (lf 1941613) (lf 7305703363693911605260) (lf 1941613) (lf 1941613))) (node (node (lf 10537361557) (lf 3277149) (lf 10537361557) (lf 10537361557)) (node (lf 4362543145) (lf 8265042148516679974936) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608357357961242) (lf 16576544836) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2007251) (lf 1062927584633421838) (lf 2007251) (lf 2007251))) (node (node (lf 123705863954589) (lf 125353654517827) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 9371810772940340330536) (lf 17114341567) (lf 17114341567)) (node (lf 53332690018385) (lf 120956614574106) (lf 53332690018385) (lf 53332690018385)) (node (lf 17114833147) (lf 8117360113933724549152) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 3154370575) (lf 3514795) (lf 1071965570347958342) (lf 3154370575)) (node (lf 1342130966965354530) (lf 1026927928967725100) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794243) (lf 9371900862525073948744) (lf 1794243) (lf 1794243)) (node (lf 131407143297191) (lf 140753058660456) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1253401) (lf 3440955) (lf 1253401) (lf 1253401)) (node (lf 12953460909) (lf 1144024265844047944) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653364884) (lf 16577708126) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980484301) (lf 990868890010124300) (lf 16980484301) (lf 16980484301))) (node (node (lf 1302559) (lf 3539301) (lf 1302559) (lf 1302559)) (node (lf 9150449853405299277976) (lf 9150341751067296202780) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718605853) (lf 90169349013516) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131061) (lf 720657309608706068) (lf 8121131061) (lf 8121131061))) (node (node (lf 1351717) (lf 1116999920173121560) (lf 1351717) (lf 1351717)) (node (lf 12953575585) (lf 9371729710346070769708) (lf 12953575585) (lf 12953575585)) (node (lf 106390194929471084095537184) (lf 130852622024736) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 14020088513050675347548) (lf 792723698934480932) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138823) (lf 141304358887647) (lf 1062939679261392932) (lf 1138823)) (node (lf 6641602578041397330052) (lf 1135014318951071772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 9371846803936382615596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 129754184122416) (lf 1876069) (lf 1876069))) (node (node (lf 5570256915) (lf 3424537) (lf 1153043558988234832) (lf 5570256915)) (node (lf 15906218149) (lf 878307492533633076) (lf 15906218149) (lf 15906218149)) (node (lf 5436465223) (lf 8486511196778003169364) (lf 5436465223) (lf 5436465223)) (node (lf 15638257893) (lf 666609716570521612) (lf 15638257893) (lf 15638257893))) (node (node (lf 10404369013426366930962) (lf 3293511) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9002839869819446395028) (lf 1035951072684589152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882133) (lf 1112485874513608718) (lf 66526426882133) (lf 66526426882133)) (node (lf 140203773452463) (lf 5903651735997144842254) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 122606218043535) (lf 3391859) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980123829) (lf 8265096193911231774748) (lf 16980123829) (lf 16980123829)) (node (lf 9298154428528259072156) (lf 9530179598) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 974951) (lf 81369766690836) (lf 974951) (lf 974951)))) (node (node (node (lf 4630814725) (lf 70926889590881) (lf 999895880608383024) (lf 4630814725)) (node (lf 11745419399) (lf 1116999920575774750) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964805) (lf 9372080991117006307372) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307766132963) (lf 127556637229126) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 117110136283283) (lf 3375401) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403519221903) (lf 1026922978950807610) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223439) (lf 12013699092) (lf 6510223439) (lf 6510223439)) (node (lf 9150634525732254580904) (lf 8560009903114404757516) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 51129505521685) (lf 3539285) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564839) (lf 1135033563021803622) (lf 1564839) (lf 1564839)) (node (lf 66526963769369) (lf 891811143516471332) (lf 66526963769369) (lf 66526963769369)) (node (lf 140753462165680) (lf 8560081961807954444302) (lf 140753462165680) (lf 140753462165680))) (node (node (lf 53330676293663) (lf 3416479) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592303) (lf 8264916051025648255006) (lf 4362592303) (lf 4362592303)) (node (lf 122610245099679) (lf 122055723565076) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153058410315284712) (lf 84667764604954) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1171595) (lf 141304224751809) (lf 127550328799300) (lf 1171595)) (node (lf 128105521160357) (lf 1116999921246863400) (lf 128105521160357) (lf 128105521160357)) (node (lf 876623) (lf 9150485886046581620800) (lf 876623) (lf 876623)) (node (lf 61029808365639) (lf 17180917848) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 2080579607) (lf 3424565) (lf 2080579607) (lf 2080579607)) (node (lf 35737416605737) (lf 1135012668542779456) (lf 35737416605737) (lf 35737416605737)) (node (lf 48933972254741) (lf 16577511494) (lf 48933972254741) (lf 48933972254741)) (node (lf 13429788191944845590604) (lf 8707655913298387664908) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14832345243) (lf 3211615) (lf 14832345243) (lf 14832345243)) (node (lf 8120639529) (lf 8265096191712208519192) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 127555362160708) (lf 14832853147) (lf 14832853147)) (node (lf 2023603) (lf 1152999578523074574) (lf 2023603) (lf 2023603))) (node (node (lf 106113677893785) (lf 878296495538143256) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819226783) (lf 9150485872852442087464) (lf 12819226783) (lf 12819226783)) (node (lf 53332689952801) (lf 130852219371546) (lf 53332689952801) (lf 53332689952801)) (node (lf 17114816731) (lf 990879885126303776) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 927837190347636870) (lf 3195149) (lf 1071965570348023878) (lf 927837190347636870)) (node (lf 7315267629) (lf 1144008871808360492) (lf 7315267629) (lf 7315267629)) (node (lf 1925259) (lf 8412724213885960978504) (lf 1925259) (lf 1925259)) (node (lf 9076870068535266164902) (lf 5460875833932270125068) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10330428900450345598996) (lf 3375425) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 483379) (lf 1008922877850550356) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 16577822828) (lf 1761367) (lf 1761367)) (node (lf 139104127590573) (lf 1152998479011381260) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 52229017165839) (lf 3539303) (lf 52229017165839) (lf 52229017165839)) (node (lf 11585104751532957909018) (lf 8264916049926136627228) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718556701) (lf 9395896332) (lf 68725718556701) (lf 68725718556701)) (node (lf 7852564565) (lf 6493992585651732906004) (lf 7852564565) (lf 7852564565))) (node (node (lf 55528894308389) (lf 878294296783290396) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953460897) (lf 7822257251347178405932) (lf 12953460897) (lf 12953460897)) (node (lf 123710025212065) (lf 108862657576996) (lf 123710025212065) (lf 123710025212065)) (node (lf 16980599021) (lf 8117360116132747804708) (lf 16980599021) (lf 16980599021)))))) (node (node (node (node (node (lf 286725) (lf 17249050845) (lf 990882084149559332) (lf 286725)) (node (lf 125905424130211) (lf 878304192388087836) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602264933327044768) (lf 7379562415175108132908) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564941984) (lf 127554355527716) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5435940877) (lf 3162383) (lf 120952453791824) (lf 5435940877)) (node (lf 59926672416805) (lf 900827139535339566) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315529805) (lf 8486529204579442917448) (lf 7315529805) (lf 7315529805)) (node (lf 57731273498665) (lf 7305550241306580729868) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 828750302635278484) (lf 3522881) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482805) (lf 1135023667417153620) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 806225706555179020) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826438291503) (lf 8707854071681992327180) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88521357615255) (lf 3260781) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953542829) (lf 7822203199355556839452) (lf 12953542829) (lf 12953542829)) (node (lf 139103053766813) (lf 129751768203276) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712114389) (lf 792714903646765076) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 1335435) (lf 9445881521099734106302) (lf 990888681219326000) (lf 1335435)) (node (lf 8412526040113757855876) (lf 878300893987373086) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768226848834) (lf 8265105209906579554348) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 55531981545509) (lf 720964) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1220629) (lf 3244315) (lf 1153043558988234840) (lf 1220629)) (node (lf 3288719399) (lf 1026919680415924276) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 9298185957018279116896) (lf 7449731143) (lf 7449731143)) (node (lf 15638257865) (lf 6493947545257412608012) (lf 15638257865) (lf 15638257865))) (node (node (lf 8043618172539944263818) (lf 3293515) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 516119) (lf 1144037459983581280) (lf 516119) (lf 516119)) (node (lf 66526426882121) (lf 98416223354900) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248936169) (lf 6493974567954688507918) (lf 17248936169) (lf 17248936169))) (node (node (lf 8191210140627843104910) (lf 3375481) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980025517) (lf 9371909845535072895004) (lf 16980025517) (lf 16980025517)) (node (lf 53332690001951) (lf 130851414065166) (lf 53332690001951) (lf 53332690001951)) (node (lf 2023639) (lf 990873288056700948) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1105927) (lf 14167680482238152835136) (lf 1062946276331159600) (lf 1105927)) (node (lf 57727649128485) (lf 878297596123529256) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933703852101) (lf 9298167915131978907694) (lf 48933703852101) (lf 48933703852101)) (node (lf 134705812644005) (lf 14764703824) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 117110136316053) (lf 3162411) (lf 117110136316053) (lf 117110136316053)) (node (lf 1071953480082833550) (lf 1144021520219095098) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430150867) (lf 10738393120) (lf 14430150867) (lf 14430150867)) (node (lf 909419) (lf 738667310608580620) (lf 909419) (lf 909419))) (node (node (lf 10478164982626875817996) (lf 3490135) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2023575) (lf 1144050657881211000) (lf 2023575) (lf 2023575)) (node (lf 8255152219) (lf 135801497845808) (lf 8255152219) (lf 8255152219)) (node (lf 1007715) (lf 1044913185855406094) (lf 1007715) (lf 1007715))) (node (node (lf 53330676293661) (lf 3359103) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341883) (lf 8265096195010743402526) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918371161129118) (lf 87971265249306) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2056315) (lf 999883785980543002) (lf 2056315) (lf 2056315)))) (node (node (node (lf 774704907278172292) (lf 17249018049) (lf 140746079010884) (lf 774704907278172292)) (node (lf 1044936279962468516) (lf 878300894926897196) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1794253) (lf 9298276011418640646208) (lf 1794253) (lf 1794253)) (node (lf 131407277777123) (lf 140752253354076) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10268893319) (lf 3408183) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783085) (lf 963880284506996808) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762974726248130400632852) (lf 1466456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13429788191944442740780) (lf 1044912086343778316) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 121506840682637) (lf 3440993) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622837) (lf 7895918118056491204636) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 127555362160720) (lf 16846119067) (lf 16846119067)) (node (lf 1859763) (lf 693635711844433940) (lf 1859763) (lf 1859763))) (node (node (lf 1008911880453079196) (lf 900827138058944536) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11806208975238511067168) (lf 9298167911833444024360) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 70925010313297) (lf 108862389141536) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889607277) (lf 87966836457504) (lf 70926889607277) (lf 70926889607277))))) (node (node (node (node (lf 548883) (lf 16980484317) (lf 90165859713060) (lf 548883)) (node (lf 125905692598437) (lf 954870333855924252) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 7822320301741961707564) (lf 1630403) (lf 1630403)) (node (lf 6913040483) (lf 11811717168) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288604685) (lf 3490065) (lf 140746079010896) (lf 3288604685)) (node (lf 11879686309) (lf 1026916381881040942) (lf 11879686309) (lf 11879686309)) (node (lf 5167947789) (lf 9298194951023394340936) (lf 5167947789) (lf 5167947789)) (node (lf 66527500738633) (lf 8707502790911056789516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 101165808427158) (lf 3227973) (lf 101165808427158) (lf 101165808427158)) (node (lf 93091568007182266614972436) (lf 1026938375871692886) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108007568553951430) (lf 1112479277309526028) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13503584176538449985582) (lf 8781695091172493295628) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 88521357582479) (lf 3211631) (lf 88521357582479) (lf 88521357582479)) (node (lf 12550840477) (lf 7896107269240841109532) (lf 12550840477) (lf 12550840477)) (node (lf 139103322218653) (lf 84671925010446) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549813) (lf 81369229721620) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597603) (lf 2105473) (lf 1071953475719954480) (lf 1597603)) (node (lf 6912598055) (lf 900827138461597726) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489772093634) (lf 9298167914032467279916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 64328745918533) (lf 15838576708) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 46732801155093) (lf 3391773) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941189316623) (lf 1135014320561684532) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449731087) (lf 9150621013826612281444) (lf 7449731087) (lf 7449731087)) (node (lf 15638241481) (lf 8117261023746805940236) (lf 15638241481) (lf 15638241481))) (node (node (lf 18143888236565) (lf 3244369) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564857) (lf 1117018061242564708) (lf 1564857) (lf 1564857)) (node (lf 66526963769429) (lf 1112485875721568288) (lf 66526963769429) (lf 66526963769429)) (node (lf 15906709681) (lf 6493992582353198022670) (lf 15906709681) (lf 15906709681))) (node (node (lf 18144022470681) (lf 3473785) (lf 18144022470681) (lf 18144022470681)) (node (lf 1135012671697354924) (lf 9150611967044938924060) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 105785658228184424664186958) (lf 90169885884436) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 113643749955258445950943320) (lf 8117288053041151606810) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 4764917767) (lf 141304359002305) (lf 108857020432452) (lf 4764917767)) (node (lf 10920940896786378440740) (lf 900827139132686376) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15570903238) (lf 9371846811632964010042) (lf 15570903238) (lf 15570903238)) (node (lf 1062977070778040484) (lf 15972810832) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 7822122132367603810436) (lf 3309867) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 1008911878976176192) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 11006828580) (lf 14430134419) (lf 14430134419)) (node (lf 16040943843) (lf 8781388846397831544844) (lf 16040943843) (lf 16040943843))) (node (node (lf 10805813403) (lf 3539291) (lf 10805813403) (lf 10805813403)) (node (lf 3825639465) (lf 7822194189957278826520) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 135802974158916) (lf 6376087579) (lf 6376087579)) (node (lf 2023669) (lf 891790797451083790) (lf 2023669) (lf 2023669))) (node (node (lf 6510092321) (lf 3506559) (lf 6510092321) (lf 6510092321)) (node (lf 12953575611) (lf 7379562412976084877352) (lf 12953575611) (lf 12953575611)) (node (lf 53332690051153) (lf 108861986488346) (lf 53332690051153) (lf 53332690051153)) (node (lf 8523833435) (lf 792721499911225376) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 7527046286980775231620) (lf 3227907) (lf 999907975236288582) (lf 7527046286980775231620)) (node (lf 7181033517) (lf 954870334929666092) (lf 7181033517) (lf 7181033517)) (node (lf 1794255) (lf 8412670170690432434248) (lf 1794255) (lf 1794255)) (node (lf 128108608413863) (lf 140752387571806) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10671546503) (lf 3522871) (lf 10671546503) (lf 10671546503)) (node (lf 12953460911) (lf 1035937878545055816) (lf 12953460911) (lf 12953460911)) (node (lf 134705007206549) (lf 14764925020) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980484325) (lf 8117459182130410602508) (lf 16980484325) (lf 16980484325))) (node (node (lf 14832345237) (lf 3391845) (lf 14832345237) (lf 14832345237)) (node (lf 12416524441) (lf 7822176177757792567324) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057755) (lf 81373255860236) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389599349) (lf 6051252713483388846100) (lf 8389599349) (lf 8389599349))) (node (node (lf 303139) (lf 1026904287253135384) (lf 303139) (lf 303139)) (node (lf 96718788228421268019740704) (lf 9298275998224501112872) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 53332287299617) (lf 122056528871456) (lf 53332287299617) (lf 53332287299617)) (node (lf 14020102025499227619436) (lf 999887084515426336) (lf 14020102025499227619436) (lf 14020102025499227619436))))) (node (node (node (node (lf 1204357) (lf 115457138711704186634747966) (lf 1062939679261327396) (lf 1204357)) (node (lf 99517413499013) (lf 1026927927893983260) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042086981) (lf 8486403088396713525292) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772475619) (lf 120958090969136) (lf 15772475619) (lf 15772475619))) (node (node (lf 1225005489071439884) (lf 3326229) (lf 1071977664975962192) (lf 1225005489071439884)) (node (lf 15906250925) (lf 1135014320159031342) (lf 15906250925) (lf 15906250925)) (node (lf 15906611405) (lf 8265105231896812109908) (lf 15906611405) (lf 15906611405)) (node (lf 13282196222757368004680) (lf 6493920523659648335884) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 50031738724379) (lf 3162439) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148056213) (lf 1144031966183538774) (lf 12148056213) (lf 12148056213)) (node (lf 9076798001593970114710) (lf 135799081992204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114718383) (lf 666610814739972110) (lf 17114718383) (lf 17114718383))) (node (node (lf 87421577519247) (lf 3342703) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980074653) (lf 9150485866255372320796) (lf 16980074653) (lf 16980074653)) (node (lf 8265136760400524181660) (lf 9530015758) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9298276040562678857908) (lf 1062930883168206868) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 2483134469) (lf 70927023808609) (lf 8707755012281399296048) (lf 2483134469)) (node (lf 15503532199) (lf 1026907585788018718) (lf 15503532199) (lf 15503532199)) (node (lf 8486466157489704943750) (lf 9150620983040286703660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598678076773038304280612) (lf 13288276038) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 99516071190675) (lf 3490079) (lf 99516071190675) (lf 99516071190675)) (node (lf 91277957943850287122137102) (lf 954870335869190202) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040845519) (lf 12013649934) (lf 16040845519) (lf 16040845519)) (node (lf 16712016041) (lf 720652911562194956) (lf 16712016041) (lf 16712016041))) (node (node (lf 51129237069845) (lf 3375445) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564851) (lf 1144039659006836836) (lf 1564851) (lf 1564851)) (node (lf 66526426865689) (lf 1112518861070893088) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153052362330144944) (lf 792711604306575374) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 53328528793625) (lf 3219847) (lf 53328528793625) (lf 53328528793625)) (node (lf 1135012671294636188) (lf 7379472335485979164702) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 140202833862871) (lf 9932767252) (lf 140202833862871) (lf 140202833862871)) (node (lf 113643749955258445145505848) (lf 792718201376342042) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 13355901063) (lf 141304358772929) (lf 5906235460) (lf 13355901063)) (node (lf 128104447402149) (lf 1026913083346157608) (lf 128104447402149) (lf 128104447402149)) (node (lf 1900745) (lf 8265042170506912530496) (lf 1900745) (lf 1900745)) (node (lf 1892455) (lf 15570108504) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309060) (lf 3178801) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416622121) (lf 1035935129564659776) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995625029) (lf 2023492) (lf 51132995625029) (lf 51132995625029)) (node (lf 68726792478821) (lf 792710505600253964) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 121506572230805) (lf 3293533) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362543129) (lf 8412616101106624823320) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 12013207620) (lf 14967087323) (lf 14967087323)) (node (lf 2007219) (lf 1071934784022380558) (lf 2007219) (lf 2007219))) (node (node (lf 106113677910169) (lf 878287699444989976) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325103) (lf 7896107275837910876200) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329689) (lf 122056126218266) (lf 70925010329689) (lf 70925010329689)) (node (lf 16980599019) (lf 8560081971703559094304) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9961593105864873598982) (lf 3547567) (lf 1153030364848586822) (lf 9961593105864873598982)) (node (lf 1417261) (lf 1035935128222482476) (lf 1417261) (lf 1417261)) (node (lf 1925315) (lf 8265105225299742343240) (lf 1925315) (lf 1925315)) (node (lf 9076870068535266394310) (lf 130857722298476) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 48930482233367) (lf 3506491) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953460905) (lf 1144024264971190339) (lf 12953460905) (lf 12953460905)) (node (lf 134154714497172) (lf 15570722920) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980484269) (lf 999876089399083020) (lf 16980484269) (lf 16980484269))) (node (node (lf 18144022454295) (lf 3359079) (lf 18144022454295) (lf 18144022454295)) (node (lf 1531963) (lf 9297915703657241051164) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 96766418878476) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566565) (lf 8117288049742616723476) (lf 8389566565) (lf 8389566565))) (node (node (lf 29140078370853) (lf 1135014318682636312) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691323553) (lf 7379508371979579588652) (lf 106115691323553) (lf 106115691323553)) (node (lf 106390194929471083827036192) (lf 140748226822176) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 14020102025498824900700) (lf 7305703376888051138596) (lf 14020102025498824900700) (lf 14020102025498824900700))))) (node (node (node (node (lf 1204359) (lf 141304358756543) (lf 8707854084876131860516) (lf 1204359)) (node (lf 8412526040113757855906) (lf 1144021518205829148) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 8265096202707324796972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 59930430972003) (lf 130853695766576) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 10403094675) (lf 3473689) (lf 1062977062656868432) (lf 10403094675)) (node (lf 130303739076749) (lf 900827139937992756) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 9150593983432754987092) (lf 6376005711) (lf 6376005711)) (node (lf 136904835916005) (lf 8117234002149041668108) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 87421711769747) (lf 3162443) (lf 87421711769747) (lf 87421711769747)) (node (lf 516153) (lf 1117015862219309152) (lf 516153) (lf 516153)) (node (lf 48934106603545) (lf 135799216144398) (lf 48934106603545) (lf 48934106603545)) (node (lf 9372022478413690945710) (lf 6493947546356924235790) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 122608365592719) (lf 3424627) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953428125) (lf 8412670146501176623132) (lf 12953428125) (lf 12953428125)) (node (lf 9298167940976408625308) (lf 120955809267726) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 974935) (lf 990873288056635412) (lf 974935) (lf 974935)))) (node (node (node (lf 10000375941) (lf 70926889590849) (lf 1044931877553176624) (lf 10000375941)) (node (lf 15503581351) (lf 1135014319085289502) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 9150422825756193669166) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474425509) (lf 129755660517446) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 99516339658901) (lf 3408169) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403384938639) (lf 1026927929907249210) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 12013748250) (lf 6510223433) (lf 6510223433)) (node (lf 1925227) (lf 6493992581253686394892) (lf 1925227) (lf 1925227))) (node (node (lf 51129505521677) (lf 3359063) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564823) (lf 1144040762276560998) (lf 1564823) (lf 1564823)) (node (lf 66526426767385) (lf 98417297195044) (lf 66526426767385) (lf 66526426767385)) (node (lf 140753327947952) (lf 8707655914397899292686) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 2214830105) (lf 3441021) (lf 2214830105) (lf 2214830105)) (node (lf 4362592287) (lf 9150359766565317345310) (lf 4362592287) (lf 4362592287)) (node (lf 122609976598687) (lf 127553281785876) (lf 122609976598687) (lf 122609976598687)) (node (lf 9445854497302812360888) (lf 990876586591420442) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1269899) (lf 17249050849) (lf 129749620490308) (lf 1269899)) (node (lf 128105521225897) (lf 1135014319756378152) (lf 128105521225897) (lf 128105521225897)) (node (lf 876635) (lf 9371846814931498893376) (lf 876635) (lf 876635)) (node (lf 108203214782563847118798918) (lf 122060555403356) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5838675991) (lf 3473717) (lf 5838675991) (lf 5838675991)) (node (lf 3288703017) (lf 1135014321366990912) (lf 3288703017) (lf 3288703017)) (node (lf 64327672045637) (lf 655411) (lf 64327672045637) (lf 64327672045637)) (node (lf 13429788191944845590572) (lf 891789696731480076) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88521223348365) (lf 3277151) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120639513) (lf 9150539907251877609496) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 135805256138820) (lf 14967070931) (lf 14967070931)) (node (lf 2056419) (lf 5903651739295679725588) (lf 2056419) (lf 2056419))) (node (node (lf 123705863938201) (lf 878297595049787416) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325167) (lf 9298059825442386935848) (lf 17114325167) (lf 17114325167)) (node (lf 70925010329633) (lf 140747824168986) (lf 70925010329633) (lf 70925010329633)) (node (lf 17114816699) (lf 1044923081460056096) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 927837191354310794) (lf 3244301) (lf 1153030364848652358) (lf 927837191354310794)) (node (lf 3020201997) (lf 1144021519279570988) (lf 3020201997) (lf 3020201997)) (node (lf 8634058124478226382986) (lf 8486511190180933402696) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9076870067985174806694) (lf 5682236762817187397644) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84628054252200188107210772) (lf 3408193) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1482931) (lf 1026937272601968724) (lf 1482931) (lf 1482931)) (node (lf 52232775721031) (lf 15973376110) (lf 52232775721031) (lf 52232775721031)) (node (lf 9298226494919463764140) (lf 990868890010189836) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 52228882915343) (lf 3309929) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325083) (lf 8412490002516081475612) (lf 12819325083) (lf 12819325083)) (node (lf 105181121531399715726983244) (lf 9395961868) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 7852564533) (lf 738671707312914452) (lf 7852564533) (lf 7852564533))) (node (node (lf 55528894341157) (lf 774704902311346204) (lf 55528894341157) (lf 55528894341157)) (node (lf 17248559281) (lf 8264979109117012951084) (lf 17248559281) (lf 17248559281)) (node (lf 141302345490593) (lf 11006509092) (lf 141302345490593) (lf 141302345490593)) (node (lf 16980599005) (lf 8707655926492527198244) (lf 16980599005) (lf 16980599005)))))) (node (node (node (node (node (lf 155655) (lf 139104664527069) (lf 1062939679261229092) (lf 155655)) (node (lf 99517413499043) (lf 878307490923020316) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 9150449846254446313516) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 129753378816036) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 3288604687) (lf 3211535) (lf 122052099637328) (lf 3288604687)) (node (lf 59926672416781) (lf 954870335063883822) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448781) (lf 9150611991234194735176) (lf 5436448781) (lf 5436448781)) (node (lf 66527500755017) (lf 8117206980551277395980) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 87971199107220) (lf 3547567) (lf 87971199107220) (lf 87971199107220)) (node (lf 11363446580124630417428) (lf 1144030866671910996) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976631495) (lf 1112470481216372748) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438094895) (lf 9445723834631716569100) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 88521357615247) (lf 3309933) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953542813) (lf 9297942725255005323292) (lf 12953542813) (lf 12953542813)) (node (lf 123709890928845) (lf 130851279847436) (lf 123709890928845) (lf 123709890928845)) (node (lf 16712114357) (lf 792714904183635988) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1597579) (lf 9445881521099733975230) (lf 999895880608284720) (lf 1597579)) (node (lf 1368103) (lf 837756401438113822) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 9371909854331165917228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930430971973) (lf 14764703812) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 29138736029715) (lf 3277083) (lf 1062977062656868440) (lf 29138736029715)) (node (lf 4228259887) (lf 1026927929504596020) (lf 4228259887) (lf 4228259887)) (node (lf 5302181903) (lf 9298276029010826690656) (lf 5302181903) (lf 5302181903)) (node (lf 15638257833) (lf 693631312992616460) (lf 15638257833) (lf 15638257833))) (node (node (lf 8043618171440365453450) (lf 3342667) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 319511) (lf 1144037463741677664) (lf 319511) (lf 319511)) (node (lf 48934106505241) (lf 135799618699284) (lf 48934106505241) (lf 48934106505241)) (node (lf 16040927409) (lf 720654011610693646) (lf 16040927409) (lf 16040927409))) (node (node (lf 8191210140627843072142) (lf 3408249) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980025501) (lf 8412724189696705167388) (lf 16980025501) (lf 16980025501)) (node (lf 69825498701855) (lf 140747018862606) (lf 69825498701855) (lf 69825498701855)) (node (lf 2039929) (lf 8560280123490093989908) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1543626759) (lf 141304359002361) (lf 8191345257408394657840) (lf 1543626759)) (node (lf 10920724719606218145828) (lf 878300894658461736) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 57729796874309) (lf 8265042163909842763828) (lf 57729796874309) (lf 57729796874309)) (node (lf 134706081079461) (lf 14898937936) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 117110136348821) (lf 3195179) (lf 117110136348821) (lf 117110136348821)) (node (lf 1071961176731410574) (lf 900827140743299136) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698586323) (lf 16577200160) (lf 14698586323) (lf 14698586323)) (node (lf 16040960235) (lf 8117306059743079727116) (lf 16040960235) (lf 16040960235))) (node (node (lf 10478164982626875768844) (lf 3539287) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9076653869361316282518) (lf 1144052856904466556) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 1112510066051481648) (lf 6241869851) (lf 6241869851)) (node (lf 1007699) (lf 1062927584633323534) (lf 1007699) (lf 1007699))) (node (node (lf 4362346521) (lf 3383707) (lf 4362346521) (lf 4362346521)) (node (lf 4228243487) (lf 7379472340983537303592) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 90170288537626) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 8523849851) (lf 6493992592248802672672) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 918820095354028164) (lf 141303956119745) (lf 1044956066809086020) (lf 918820095354028164)) (node (lf 1044936280432255142) (lf 878304193461829676) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1925325) (lf 9372062987713613070400) (lf 1925325) (lf 1925325)) (node (lf 128108608643239) (lf 127558247841886) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14429659287) (lf 3424567) (lf 14429659287) (lf 14429659287)) (node (lf 11879702701) (lf 1008916280780783688) (lf 11879702701) (lf 11879702701)) (node (lf 102762974708232082422267924) (lf 2023512) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 15906726117) (lf 1062926485121695756) (lf 15906726117) (lf 15906726117))) (node (node (lf 14832378013) (lf 3490145) (lf 14832378013) (lf 14832378013)) (node (lf 12953526441) (lf 8264852999531353325596) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029675162) (lf 135805256138832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1728691) (lf 693635712381304852) (lf 1728691) (lf 1728691))) (node (node (lf 1008911880453079192) (lf 954870333587488792) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11806492703664705568816) (lf 8486529186987256873000) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 53332555735073) (lf 10738073632) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889558125) (lf 990879885126402080) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 9518817198302440767492) (lf 9445872513900345131228) (lf 990882084149657636) (lf 9518817198302440767492)) (node (lf 99517145063557) (lf 963877533110681628) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 7896107278036934131756) (lf 1728707) (lf 1728707)) (node (lf 7181475939) (lf 108863462883376) (lf 7181475939) (lf 7181475939))) (node (node (lf 5436088333) (lf 3178773) (lf 999920069864292432) (lf 5436088333)) (node (lf 97318390243469) (lf 1026927929101942830) (lf 97318390243469) (lf 97318390243469)) (node (lf 7315628109) (lf 9371981927318366765128) (lf 7315628109) (lf 7315628109)) (node (lf 66527500738601) (lf 5682263784414951669772) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 101165808427156) (lf 3260741) (lf 101165808427156) (lf 101165808427156)) (node (lf 12416622757) (lf 1035945575126450262) (lf 12416622757) (lf 12416622757)) (node (lf 1108007568553951382) (lf 1112485874379390988) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13503584176538181550126) (lf 9445795892225754628108) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 105014166282383) (lf 3260783) (lf 105014166282383) (lf 105014166282383)) (node (lf 16980074677) (lf 8265042150715703230492) (lf 16980074677) (lf 16980074677)) (node (lf 139103053717661) (lf 87970459942926) (lf 139103053717661) (lf 139103053717661)) (node (lf 16443547861) (lf 81369766592532) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 7158066364012550996100) (lf 70927023841401) (lf 891809488611885104) (lf 7158066364012550996100)) (node (lf 11342766243) (lf 954870333990141982) (lf 11342766243) (lf 11342766243)) (node (lf 7896134315035445444742) (lf 9371954890327439704108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 59930162274341) (lf 15972810820) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 46732801187861) (lf 3490077) (lf 46732801187861) (lf 46732801187861)) (node (lf 61026184060967) (lf 1144021519816441908) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966972615) (lf 12013633548) (lf 14966972615) (lf 14966972615)) (node (lf 15638241449) (lf 6051252709085342334988) (lf 15638241449) (lf 15638241449))) (node (node (lf 18143888236557) (lf 3260753) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515687) (lf 1117018065000661092) (lf 1515687) (lf 1515687)) (node (lf 53332287332377) (lf 135800424005664) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248919729) (lf 738668408778031118) (lf 17248919729) (lf 17248919729))) (node (node (lf 2214846493) (lf 3506553) (lf 2214846493) (lf 2214846493)) (node (lf 1135012671697354908) (lf 9298185919634883772444) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 105784551419033653416149022) (lf 96766955749396) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 113643749955258445950943288) (lf 738675005847797786) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 10134610055) (lf 17249067257) (lf 108857557303364) (lf 10134610055)) (node (lf 10920940896786848227366) (lf 954870334661230632) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1646790) (lf 8265096210403906191418) (lf 1646790) (lf 1646790)) (node (lf 1099005867797004452) (lf 17180917840) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 7822230220957885309074) (lf 3326251) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941189365801) (lf 1008913531800387648) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 12013928496) (lf 14698569875) (lf 14698569875)) (node (lf 16846282987) (lf 9445471633052583362572) (lf 16846282987) (lf 16846282987))) (node (node (lf 121506840682651) (lf 3178845) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825639449) (lf 8412490000317058220056) (lf 3825639449) (lf 3825639449)) (node (lf 6107586587) (lf 5369266227) (lf 6107586587) (lf 6107586587)) (node (lf 2056437) (lf 78071231807502) (lf 2056437) (lf 2056437))) (node (node (lf 88521357631641) (lf 3211649) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575599) (lf 8265006128515753967656) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329693) (lf 10335420442) (lf 70925010329693) (lf 70925010329693)) (node (lf 8523833403) (lf 792721500716531744) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1171471) (lf 3318163) (lf 1044943972181082182) (lf 1171471)) (node (lf 1342130966160048162) (lf 1008913530458210348) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925327) (lf 9150539933640156676168) (lf 1925327) (lf 1925327)) (node (lf 131407143526599) (lf 129757942218856) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14429708439) (lf 3359035) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 1117002671837872200) (lf 106114751766697) (lf 106114751766697)) (node (lf 134155184283858) (lf 16577691740) (lf 134155184283858) (lf 134155184283858)) (node (lf 15906676941) (lf 8560181039900245147660) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832345229) (lf 3424613) (lf 14832345229) (lf 14832345229)) (node (lf 16711622825) (lf 8264898035527627112476) (lf 16711622825) (lf 16711622825)) (node (lf 53332555816989) (lf 84671790792716) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121131109) (lf 6493974571253223391252) (lf 8121131109) (lf 8121131109))) (node (node (lf 11208532131) (lf 1026927927625547800) (lf 11208532131) (lf 11208532131)) (node (lf 11806492703664302850080) (lf 9372080988917983051816) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 70925010280481) (lf 127554087092256) (lf 70925010280481) (lf 70925010280481)) (node (lf 14020102025499227619420) (lf 1153009474127724576) (lf 14020102025499227619420) (lf 14020102025499227619420))))) (node (node (node (node (lf 1335429) (lf 115457138711704186634616894) (lf 1071946878650286116) (lf 1335429)) (node (lf 125906229502117) (lf 1035935127148740636) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 9150485875051465343020) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15504007331) (lf 122057602613296) (lf 15504007331) (lf 15504007331))) (node (node (lf 10035389090458612383756) (lf 3375385) (lf 1153042459476590672) (lf 10035389090458612383756)) (node (lf 130304007577741) (lf 1144021519413788718) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738445) (lf 9150548947436481200212) (lf 14832738445) (lf 14832738445)) (node (lf 13282128667113555558440) (lf 666609715228344332) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10404224882845128286226) (lf 3211591) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16443154597) (lf 1026943869671735392) (lf 16443154597) (lf 16443154597)) (node (lf 53332287348821) (lf 1112518859728715788) (lf 53332287348821) (lf 53332287348821)) (node (lf 16040714415) (lf 666610815545278478) (lf 16040714415) (lf 16040714415))) (node (node (lf 105014032031887) (lf 3482023) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953493677) (lf 9298059818845317169180) (lf 12953493677) (lf 12953493677)) (node (lf 9298167940976811344028) (lf 108861181181966) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 991351) (lf 891794095449096212) (lf 991351) (lf 991351)))) (node (node (node (lf 4630618117) (lf 70927023808577) (lf 96762929479728) (lf 4630618117)) (node (lf 11745419427) (lf 1026927928028200990) (lf 11745419427) (lf 11745419427)) (node (lf 1646665) (lf 9298276000423524368428) (lf 1646665) (lf 1646665)) (node (lf 107598678058756990325784612) (lf 120959567364166) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 117108257235091) (lf 3309861) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318524477583) (lf 963877535123947578) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966972559) (lf 9530433550) (lf 14966972559) (lf 14966972559)) (node (lf 15638012073) (lf 720652912099065868) (lf 15638012073) (lf 15638012073))) (node (node (lf 51129237069837) (lf 3391829) (lf 51129237069837) (lf 51129237069837)) (node (lf 1466535) (lf 1144039662764933220) (lf 1466535) (lf 1466535)) (node (lf 66526963769417) (lf 1153057305031344160) (lf 66526963769417) (lf 66526963769417)) (node (lf 130857723297968) (lf 7305703364793423233038) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 4362346527) (lf 3375485) (lf 4362346527) (lf 4362346527)) (node (lf 1564735) (lf 7822194193255813709854) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 9932832788) (lf 123710025162911) (lf 123710025162911)) (node (lf 136905641238713) (lf 792718202181648410) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 13356032135) (lf 17249050873) (lf 120952453726276) (lf 13356032135)) (node (lf 101716705222821) (lf 1026927928699289640) (lf 101716705222821) (lf 101716705222821)) (node (lf 876621) (lf 8412616123096857378880) (lf 876621) (lf 876621)) (node (lf 57731273482279) (lf 15838576728) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1237015) (lf 3375413) (lf 1237015) (lf 1237015)) (node (lf 3288719401) (lf 1116998270033264704) (lf 3288719401) (lf 3288719401)) (node (lf 51133264076869) (lf 13288128563) (lf 51133264076869) (lf 51133264076869)) (node (lf 68726792429613) (lf 8117360102938608271372) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10537361549) (lf 3342685) (lf 10537361549) (lf 10537361549)) (node (lf 8120705081) (lf 9371846792941266337816) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 16576610372) (lf 14832853203) (lf 14832853203)) (node (lf 2056439) (lf 1152999578523009038) (lf 2056439) (lf 2056439))) (node (node (lf 123705863954585) (lf 878288798956634136) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325087) (lf 8412616109902717845544) (lf 12819325087) (lf 12819325087)) (node (lf 53332690018337) (lf 127553684439066) (lf 53332690018337) (lf 53332690018337)) (node (lf 16980598971) (lf 8707655924293503942688) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 783713206178758790) (lf 3383707) (lf 990900775847395398) (lf 783713206178758790)) (node (lf 3288703013) (lf 1116999921515298860) (lf 3288703013) (lf 3288703013)) (node (lf 1925339) (lf 8412679177889687191624) (lf 1925339) (lf 1925339)) (node (lf 9076870068535266394278) (lf 140753327095916) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 48930482233365) (lf 3522875) (lf 48930482233365) (lf 48930482233365)) (node (lf 864788446912544936) (lf 1144024269602144328) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1098999269653364884) (lf 16577790056) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 15906480301) (lf 1044912086343876620) (lf 15906480301) (lf 15906480301))) (node (node (lf 18144022454287) (lf 3408231) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341787) (lf 7379472334386467536924) (lf 4228341787) (lf 4228341787)) (node (lf 53332555767837) (lf 9395798028) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389566549) (lf 8707583860102396117012) (lf 8389566549) (lf 8389566549))) (node (node (lf 55528357437477) (lf 1144021517937393688) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953526449) (lf 8412526040109193527340) (lf 12953526449) (lf 12953526449)) (node (lf 106390194929469984315408416) (lf 96768029491236) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 17249050875) (lf 792723699739787300) (lf 17249050875) (lf 17249050875))))) (node (node (node (node (lf 1335431) (lf 140204578824415) (lf 891809487940780080) (lf 1335431)) (node (lf 8412490009117514285188) (lf 878294296917508126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 8412670155297269645356) (lf 1630279) (lf 1630279)) (node (lf 57731139264581) (lf 140749300564016) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 10403111059) (lf 3490073) (lf 999920069864292440) (lf 10403111059)) (node (lf 15906218125) (lf 954870335466537012) (lf 15906218125) (lf 15906218125)) (node (lf 7449747535) (lf 9298185950421209350228) (lf 7449747535) (lf 7449747535)) (node (lf 128108608659657) (lf 8559955859918876213260) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 102815008792731) (lf 3195211) (lf 102815008792731) (lf 102815008792731)) (node (lf 466983) (lf 1117015865977405536) (lf 466983) (lf 466983)) (node (lf 53332287348809) (lf 806234503185203220) (lf 53332287348809) (lf 53332287348809)) (node (lf 16040960233) (lf 693632412504244238) (lf 16040960233) (lf 16040960233))) (node (node (lf 7010483411371519295630) (lf 3506547) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980123821) (lf 9150539909450900865052) (lf 16980123821) (lf 16980123821)) (node (lf 1826911) (lf 122055320911886) (lf 1826911) (lf 1826911)) (node (lf 2040055) (lf 999880487445594132) (lf 2040055) (lf 2040055)))) (node (node (node (lf 11074117765) (lf 70926889394241) (lf 1062946276331094064) (lf 11074117765)) (node (lf 15503515783) (lf 1144001176099864606) (lf 15503515783) (lf 15503515783)) (node (lf 48933703852103) (lf 9371846805035894243374) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307497681061) (lf 130855172161606) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 117108525703317) (lf 3424553) (lf 117108525703317) (lf 117108525703317)) (node (lf 131404458745999) (lf 1035935129162006586) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396644407632502292552) (lf 16577151002) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7449976939) (lf 738667309266403340) (lf 7449976939) (lf 7449976939))) (node (node (lf 51129237020685) (lf 3408215) (lf 51129237020685) (lf 51129237020685)) (node (lf 2023615) (lf 1135043454868357240) (lf 2023615) (lf 2023615)) (node (lf 103971162662587912732344344) (lf 98418102403120) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007733) (lf 891790796243107854) (lf 1007733) (lf 1007733))) (node (node (lf 35736342732825) (lf 3473789) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523358271) (lf 9297933719155262193694) (lf 8523358271) (lf 8523358271)) (node (lf 140202699579551) (lf 129752305074196) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153058410315284664) (lf 1044919782925172762) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1155085) (lf 17249050817) (lf 130849266335812) (lf 1155085)) (node (lf 828759099802173604) (lf 1144021519011135528) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12175328519692063703106) (lf 9150593972437638709312) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 108203214782563847118798886) (lf 127558113624156) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5838725143) (lf 3506485) (lf 5838725143) (lf 5838725143)) (node (lf 4362477613) (lf 1144019867797536832) (lf 4362477613) (lf 4362477613)) (node (lf 51132995510293) (lf 1466448) (lf 51132995510293) (lf 51132995510293)) (node (lf 13429720636300764741676) (lf 76971183210508) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10805813397) (lf 3293535) (lf 10805813397) (lf 10805813397)) (node (lf 12953526453) (lf 8265105198911463276568) (lf 12953526453) (lf 12953526453)) (node (lf 16846151899) (lf 135805658841156) (lf 16846151899) (lf 16846151899)) (node (lf 2056403) (lf 6493947549655459119124) (lf 2056403) (lf 2056403))) (node (node (lf 123708011454621) (lf 878300893584719896) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325151) (lf 9371846801737359360040) (lf 17114325151) (lf 17114325151)) (node (lf 53332555800657) (lf 90170691190816) (lf 53332555800657) (lf 53332555800657)) (node (lf 16846119099) (lf 1153009474127560736) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 7600842271574514024582) (lf 3260685) (lf 8781650087062056714310) (lf 7600842271574514024582)) (node (lf 7315234853) (lf 878300895061114926) (lf 7315234853) (lf 7315234853)) (node (lf 1679437) (lf 9150593976835685220424) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 6051171644292049518604) (lf 1908841) (lf 1908841))) (node (node (lf 10330573028833030774806) (lf 3440961) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1532083) (lf 1026937276360065108) (lf 1532083) (lf 1532083)) (node (lf 52232641470535) (lf 16577839214) (lf 52232641470535) (lf 52232641470535)) (node (lf 1957999) (lf 1062926485121859596) (lf 1957999) (lf 1957999))) (node (node (lf 86440483642843358226989070) (lf 3178861) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16845856923) (lf 9150359765465805717532) (lf 16845856923) (lf 16845856923)) (node (lf 105180088500219139439820828) (lf 120955675049996) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 7852433461) (lf 738671708118220820) (lf 7852433461) (lf 7852433461))) (node (node (lf 88255274378863047984037892) (lf 878296495806578716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559265) (lf 8412553061706957799468) (lf 17248559265) (lf 17248559265)) (node (lf 141302345474209) (lf 11006574628) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050869) (lf 891802890871013412) (lf 17249050869) (lf 17249050869)))))))
set_option maxRecDepth 524288 in
private def p38361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25844c351d186da04328e7c46f08ee170a8a8c0eb0a1d2cfe3d083d922a1209e3d08826963b0dbc1334adb82ce057c2794ad795ae2b6c59f8b1ca39b3ac409b8fd2a3971d7c3a784f4a39317ec2cc4927924e117a8e3c90b12551efe3cf87bea38b016c8c34b438f3e2d0a792c79f0d6625223e1c79f0f853a06740805b1e4a016475880851f9d470e4da8980a1af1e7c86b51c1a2a60c2a8dfc37121ad46f602e805b07a203bc0cf51bb8d6a46d28dcc3d310a610121bdc2fb02260dea8dbc2fb06f528fe02e805b06620cb40cf4a2787720efc51388e1147d27164e389c49d03016402d91b71d02023c79c51b78102022476a4ad795b62b5a8dac79f06de1ef28d9c54d02fa04628d8c33d080946be04c8118921726d448551ad8232431443c4b438d722d0a8d5c4c50a2146a644188f91225469e4ac89b31251241648289071385236e4d588daa34b02b418548ef938e23ba8d1c23105820cb413051a19aee02146ca519f826e3d828b0c6af22c14676772919b9e8a021482d51998d4e46428cbc1371b89465681e9033087240a28c9c36104cd464611a8678a31f23f41f25187879e461a8c6cf711d2e04bc7b0518b96420c2a8a5c79f06de452a8c4c0a913332664185518784620ba416051858f3e1ac43de51838f3e452a8c0c7890dda203a8b1c79706a2458a8bfc3dd0e2a08c416551778f3e0dbc3c086b50f792b3635a915689f32b3427c51738f2e1dc485f87b3127b45dc49e50c987760f9256fc329219222ea566cacd15bd23861ec917290eb21d4470430b85f20c2a8bec7a10fa6208a8bdc9bb126d4566052805d00b2456402e8059027204b409d8eaca2f301cc0c15177938e26928b4c35b0f2e45a2460c997118145d602e805b0b7206828b9c05d164b0bfc3ee838095bf2b7c4208b24a2e323fc4d4c9ab135145be43989aea2db02b46d64acd906a20dc566516b8e2a0b128b4c24f0f66459e4608997135945961ad879705f21dcc0fa91638f660c24590c8d9134d2b6e56d8b21107a2b3256dc83b10822b6a0d2c08f228106860d0833d034945668ac813f1d4704d475151618f121bb4324915f8eba203a89bc3df226d457643a8904a2b702146da515980ba016475c8f7502663eb244dc9ab113544de02e805b01de44da4bcc99712f1455e3cf878706ca1ef24ccd15501f922664dd889890ef21dc4cc874aa2ab236444c4bd186522f441f2515391fa23664dd88d8a2a31f7441348e390ee238c194514f91fe22fe4d588be92eb271c4ba50d1a1a242fa8a6c23d0e2619ea8a5c7810f79452609e8f5ca28f1d841a3514586b2093c07f88c1132e22728a1c791063545060428d8ea27f10e466c513d80b601646f38d99010235ea89dce111c1e10e4706489f826e04bc7ba487390e6227a89ccdfd087237e289bc5bf03513fc617f87a10fba1da2531ca6303ee07d45524a6394e207ec531431b85fa0c6a794c05b1e520acc7f85135a0561fac812513180b244c4899c27d04fe3b6a898c0591ffb3ff41408ebc967f20fc59f512f854244ae1cb8220a24f016c02c9127225e0244895512f80b601646c9912d810a35d2895c08b1ad544a62118e20a24f016c02c8d99224b35ec0418e10a247271c49e511f8fa62092163c2c7223e09fc6c24f4780b6016488e91231e8e0a047254f4780b6016404284391e8d448e7199121810a365a88fc27d058d44766bd8d77087235e2163c0591ae60a0470342c5858a0cec163511ba22e02ca88cc1ef0481445e48788939322224a88ac4c509e9444e2ad8122a1f31e9407384c50a1d2d7e3cf878316bd2f4e1dd83ed06522f4686488fa8ca71e7c87c46178f4608e430b86768c9b1d3c3af84f2821f19343a88652820f043c1988106979f2f4c5e7883517a14446196833b04c9443e3c786489e8f3d1c1408e8290ab21541e98826a21b0434085910b82ba442602c803d00cd25f61b481d5021921be437897ca20f016414e8499007e01a2882c983121b268c48645058f3a1412881c497007a05ac033494986d61f0a469c90b136a252215ac2b50652234c4d588e68863103421851018f3e2d0e1b787c289f32d0c58e883915ad13c6278875309f143fe3a7875f09dd2d8e147806896c3039c0864269846a19ea131c263065e09a25afc36f0f812d765af8b5d16c2145c5b150fd818a13d287dc3710f8543e61b887c096bf2d645af851b16b52d66290852d16b143de02d807aa1eb08f43098676a1e71e0c3dd50f193662312877c48b0c4e1b7a876c58121d721fc874c99112a5439e204862f08354396204848b0c5e00ec20d48cd90de2332871c6c708f9438601d84090836080486fc911116f258445b50dd900e1da2463c9b5118d221e44388c6a1b7158423e50d98d8a0aac13750d78f021efa86ac03b048a18ac0ff50d38a0243463a5893f219f26ec4cd491593662452866c6c10dbd432e19488d72193271c47150c7918a26cc43c50bd87be1f4c85e488593662212862c9b31141221e4da8886a187261c4b08880a18318a436f432186420c941f4496792d2259a85fc4c10a0142f63d085b91096209a85dc7a3046a0d1a85cc36d216f039c085471b8f421c6c85ac23d0cf942ce11a8676a1630d2c17c81fd061142be073850e99471e6c3ce8ca2987b0ee41dd8c3ca15b0d2c1f350ab8c1a197a3d6c7970f59) (ReplayFast.packedGroup 6 0x484c913525583da09ba929c9090a8e23a2928c5cb0afd436e25a90daa49f123c3f586e0801f1b040f6800f124d4936474897e9397272c137524b91d249264a7857e9397233c4934923902e248c4e5466583e21992923c149217d49163af8510a4870acc137524183de00ba91dc13f0066018a913c4df08394846309864aa3eb010491d51d993261c2a006d0c50a8e003408c51ad89a215fa006c00d11d145ce04c811aa2c7196421450fd88521c2c48dc993123542fe04e8122a15b0aec87b50ab8202040c1a3507f896210ba332c63d0cca1862836c2bb097201f25b1c4b300a601fa5acc66908612746259805300f1271e3ab9226937700cc8d649b98ee6458a4dac51b22e526ce25c907e904312d441049ab8f3647624d1c2772265227e099889e93431e4c87e499f80b22d8a4cec53b16b1266e3cd90aa8cc31e6c33046638f36198a32ec79b0cb9197e3cd865e8833102420c441d8812107220bc409082d106e204841a8a031e7428049978f3a42fa3d8c7970f611ed63cb87b48f5f1e5c3d747b38f2e1eca281c79d0a05205e3cc881690331e6440c48158f322052212c40b084910a62058428860f0be4183430985f20c22186c2f90619109e205842692df0ee48564969829247d2483c90720d924de25b9210920f126c49b48f7920e23da461c9071185248e4d5892291cb26ac47248f9935625ba007c8f9001d233e47c88ce917323e445c48ab91f222aa44ac8f91129222647c8888923b26d448e492192d224824a2c969128924e64b48938915f25a4457488d92d222324b8c99712e123464cb88d0931726ec4cd496d937626e24b0c9bb12d923c64dd88f0915b26ec45648b1938e22c24acc96113a121b64d1886c9233268c48c48e9936623a24a6c9b31315252e4d989588e9726843a54925933e1d2a491c99d0e95154e4a685529243252c2a9445f9246117a48fc92108bd247648f845e91d7249422f48e9923a117a194c8eb0651239e474832891cb239c194487191ca0ca2007c871001d21b6436800ea47f017402d81a0a19f122c86751e98296019c2328122a37f1e7c8df4f2590ca3c928c8c7a3232146663d19198a2a313348a8511f8f42447a8c2c36f230945363d1914c90ab1e8442a511380ba444a879c79f21e525263cf8948a1eb1e8c87a42698f4609a2092c05d0249048602e8120824f0174093412980ba04a221ac40d086910b6206842c80ef016c03b407f80b601fa411c7a110450e0617f838090571e8441548258f422092091c05d024501ae02c806a80db0164036406580b201923e0c79f0f811ef63cf87bc8f771e7c3dd48298f4220a2051c303014519e63d18678a16b1e8c85a467d8f4619f233ac7a30ce942c63be90b0a1671e8c85946778f4619da33dc7a30cf510be206842e8c33104430c407980b601e2034c05900d1019e02c8066a15f1e94857450d8f4a143228ac7a50a29143e3d2850e8a271e94289407b897201ea3adc75b23d145de42b9176944f0ef45134b5f8d622d7a651c7971945264638685b1131e25764c8895ca35b04cc04c91ad00c548f636090eea4770d1c0818313019548e6258847ca133156484c51f580b647d291bc2b722310fd602d81872226079400e809f07ea100403b9235856e0d1a4c9c9611325475e360828123ad48ce409870c8b8712dc2aa85fb0b8547be02c849723dd48c635f870ca19f106c15ed1050dbd0896194874b219e239210ec25b068d005e1128017043901ee02d8051057a01ea917c35f06d2032a916c195068d42662ab8768a0db41b425184a5213122a646688a891db0ca448388ec914726d4451521180b615840cc921090f726d443d522b841a098a914c40f08f947ce02e91f2a4372b3c570883515b1254e4a98991121d484690d8122a3eb061c8fa4bef8fb6209a5f6cbed17ca20d45f748c5a422231287dc79f21f5489e3ae86cf0cf21c728f1c5e90b0122863b491e3082211f2447c8a1016626cc44745118f4a1442912c5fb03c9488e26287689337266c3a55221854609c290fc03d02a20274069521d803e087a90dc01d00f122d64b488b4a207016488152198bc615fa4c0c981136a24aa4bec0e312f9430e8618062a42f08c416152158f4a03bc2884891934622424b2c9a912c9484e450921193662422907c32f058525064d58940a39315548e4520da3c611f28d5c7a52355478e36786cd0ed141fe0c891e280fb016c03e507386260d1a836c93720e612a48364937893e127483f4899913224da905c5e10af9482677580831e95481e015847ca3c717f48f14821904217122c2c58508f948162088768a407173c2c0520187ba0b0a8ffd0f112fd220e47c8882a3fb23144d988d492a326d44a851fb80b647c40088078a3f315542e251f780ba47d604e9112a3e702742b08122a3e3125c02d91ef82ca019a8f6c7a50f42171a8f5c7a50f4217028f4c3370eca19da8f3c6f70de60ed28f2c16703d1229e4c888a6a3c7206c2e247f78fee1ffc3b451e1851a0bda8efd1d312a947761818301005d426e86186e0930f25844c386e0a11f177c72945c38322170a2eac5d5211e174c2ef90a8a11f175484b85cb213517562ea85eb0bc2423a219c40d21760d1c2188433045e11c4257802f099a143a8edc18d031e0d1a8ecc22b2155475e249803323ab018c86186dea3a7)) (q (ReplayFast.packedGroup 6 0x41e215ac22d0569038607280e1005d1b7636e84570dc9340e68e8d030116344a68ec083012234729d4ccf5088e334a9d3cb5d1c454e960b388050b2d4e8e2458627088e106a9a7cedf01163a0a896c8b71102018a892d34f225a44929d0c66f08694e7e3d187a10e393d4e3c9831a9e7b3cf476d8e8d01163be279ecf53207e021479e4f538122020c7a94ec99d9218bc785539d9b2a022c706539b90ea1d2a5e9c2d504522f4a9ccc493137544b6045912c9e83020c7a05397893a174c25f52d580724dca650c77325a932562208c94993b01040654c97887e395264ac4431c852d76220844b1c6926765ae899d192a148c28e8c9c992b325c2978ca0933b14d44ce852919294e5635f849f11d14e4e0b984fb0b654e4614386e0a71f04dc2a38118a71b151c2c0459d8a86127448e45978b2e11942ce4583a1d2160a9c5c16f052601aa84dc4932136018a9c4c14f22254e1e27e93858096109a9c1c1632535497e2a3925ea4a3136492853819156255a9bfc87900c51006081840103d14df620c89530afd4dee4098baaa6f312fc9bbd2e112554dd6197810aa6e7120420c53718622032a9b7c6c104e54db61498064a6ab0d4c9aa536ba5ca253a963c499258d4da6115868504994d9e10d821f26cb1aac8ab53639052208c196874f0f7d4d863b787aca6bf10e4721535d8e264d6e11e8676a6b31a4c29e916890ab1f4c2da8854a6af15840924237805e477411b8346a6ab093c8a7d14f07d94d4e1e48814a6a31a044cd534f9ad6364c0488d98a69b004400f8222a6970afc0c7807ca6930aac1385347892e05942ca484b8fa6212c40753458ee61eca9a1c7cf236d49de0299276a6831f1c40a533f8eee0d548d2533d90920f7438a911ea6771dc429a80fd22de1ec299cc833077e0fa299bc74f0ea616d4287833d104d4cd63888828a6670ef41f453318a36265a997c7710a6a20dc98a87b0990f14b43d84c8581b614d45edc0ad01f92f666428bdb17b21a045eb4c85990e1a3c3448c84990f322c3428c86a65b0ef4995c83d06ae1ec48b883e8a6531f4c41352038a86480a993c555096a11f2992c5cd097d4c8e2f284bea64315b436d531f92ea197a98ec5950b3a15043f1931b91d225fc370499f807e267a8e7c46f239e17041ef8824a633230446e48bd849222f431a47498e9214021fac14f07e922f64b088bca62f11dc2ca5315a2e20f9a989c03d02d601b285fc151217d4c460b2929aa61f156c093530d88be43a42be530b8292062c85f486d84fa07b4031886d10f94b0e21392c30a4602ca984c4b7032201e2983d2510a864b12982c19103c922264448932a60723a449448b984fe121436086290dbe07fc45c898883ff07b40ff5301923224b297fd0ad00a24be297ec19120d94bee49684bea5f341b415d91db0802095c17b520d881a483297bc4af0861433e20490cea5eb15840d350e78916439a979c98d0e1547ce0cc91f2a3b3476447552f1a50a16ba977c2850d7e4934960400b8d82249c45588cf0015437e86f81fea5db09ec91e5283894a4a0a975d2350337066c03c400b80160462974c4b700f14b9e01d862f08394b9636088e8a5c700f40a88066a5c31b0448e520d8962483296fc6c104f609ba96ec6c104dd002e005826ea5b7125c0ac8066a5b3122426f926f12a6499296bc7eb0bd2160a96ac3510f5d433e31390cea5a7231420d52d1891610623eac5990b2a1e2c3ea8768a59f026495852cd8fba4b2e1ec8824a4df00e493752c992da1fb2963c29700d14b16874845ea58714ac28b8426a433135c90c52c18c5e234a95fc0ef0a25234e35f86de8a8b15148db453f8832234c29f52bd8a8e4ac42e890c524914aee3c4864aa5731534951c4a911d148d603c923521ed445e26d92a3222e1062948d29100c54ade275928ea56b066c0ce8346a46b0f6c91a52658ba24992959c155013a049a958c1790a9a0462957c6c504dd4ab625c8078a557013c0288346a2c712948b1522d832e48b28bdc4c10a0213948bd893ea553238c45d824ea53b103494e52a389b64a8a953c057068d4a9604c80b2a54703dc05950db8d8e017486d52a186c604325acc4b116b14a7e24c829d007e01b294ec6c724714a6e24c829700d549fe3c3927ea53313f4949529781961e4c06652958bfe1662856c4b921594a4e252865908494a468d4841aa51f1b2c3648768a367026409991b2a51b13f4213528b84fa490e36281ed2485437624a847d0b321b2c86e5289a1321da4365847c96e71a345b952878c36106a942c91d12b54a0e362891ca50319dc3b1850e88531294214527f86ca1efa93ec029043d035627d8426819f035400a80cea453158c3b447f9900e1fe484c92290ed149ee0c39246a4f31b1447451af826646ba937c48924dd49de25990f6a4eb136c20c5273887a49c6315841aa4df137c20c482b87b21f74415526d80f2013c1a3526b898a143a934c72d0c9d499e453845ea4cb150c2bf52518a864942931d263083110a6315843d0851498e48a89088853106c32c8909122a10a292bd25724bd498601f828f00c9132626480a2a4bf026409a8118840318bc04c848b08121b040f6845f124e247c45388b9121a046410080af083903b61a380e901da00ba92ec4f50b35221e03a888704dd496e0b2849700d5496601e8064a4af) (q (ReplayFast.packedGroup 6 0x2c2c2968afd01ce4fd423ccaa50ee60d4416681ab07f62b4442083ef11fe236c184830b14c6029485c8a548857449c166944f0e062c5c0d583fb15a211e459685370a761484296835710822ba44f68b0b15fa0fbc07384c50a2223fc9fa842b13522a945948ca10d120bc452a4479962e513c89383fb0f6e0dc423c852b8f821e1457e84550a562ba23dbcb1713da07a4291852f16162bf4262878515b511e689383fb15a22c5c23c846906e21cc486b87bf0f6e2cc43c2883f15fa15d473253d58a764cbe3b993d4a2f30164761827f1df11c0e38183fb224d1c0e38181ab15a251b454683bb05b251bc52a912706a6513c8bc882d0e62218c42e885107da2cb45988b3511fe23ec3b687c7135227143d788170d261a245748b2908a610ac58585ab0a5228d40eb89eca2f301648bc932f1c9e02146c4532f80b6369a8bccad114aa0d4c16c83bb03564cbc598883d10662cb459a927f11c20f941d7816711f607740e98601116227b451a859f01b645e2997c39315764cbc1d48a12a65f08a41a982d9077606ac1f288ff117e4cbc51a90bd166a20dc1278b2d0cfe1e043dd532f80ba016c039932ea8df0bc4893546d85ce449a997c1131b191c0e8938703058d42de787827f1d9d3a363e591b69d130f744144703a8da29c423c8059004a004c238805b05d62a3438181d703ba0db451a8a1300e60184746827f04d639fc55d8223062a238485b8b351616171c2d58e888e072b441dd91c5035627b41aa8703146a0f9447d89c528de4cbc5989471166a2384a39c26b157551c61dd805d10664d0413586ff0e0a2aec59483d7070208d4353875d0ced4cbe1aa885d22ee42f43008b2d166a16249978afca8df167c2dc85fd0b6e2cd45859353166245dc59688370a523c029a9c83324971f1c40b470395a227b41aa83bb238a06ac0b980db00e6078c095870302ce18042cf8183116a1c1e48183e48e07036c1aa83bb0b92274c416886310ba21441f68b2d16622cd447d88fd0eda1f1c4e288b112da4cbc9a9881702fe1fbc3f687070e061534247924aa8db0bd453891c5004a004c10f83fb22610b1e5388059004a004c10f82c6a8d70f541c054698a4214b429d8b0b15fa27b406290b8a2a70f948a98308a8cf016489882a114e1193632693b8a38b0b4c16f82dd151a2b448e28a54a8cb45c49ea4815938a2052a31c27f1d8951864b689a6a8bf09f4140901aa6571db4995545d900a16627e2c7cf102d05ee0bd8fc4a8b71e4c88a545986c21e44108831aa8af1f3c2d3881680931e1ca2a4047808e0124472514f86a6453c124545586ca1f027f6c3a50b353d663af88249e4f3fb479381791eb13fb60be81771fd93f961408f5b8926018a75bc05900b63c9c75b80851fc93c0602c805b211a3c040428f5a9d5704d475554538d82426aa28c90d123d513e02c805b1afa390ca26c0851b35512e206840f278d211e42390d6a3d3061c0a591e900ce00742308078a8931e14329481d903a064c2e25447846a0982a22c3410585510e0b78598a88305bca1953c5a78a1ebaa1fc1ed21b1202e4058768a87b014c017543b900a5012a1cc30f04b6086aa19c03f286550de01f829900d150d623a871ca8670a6403653498d8a4d22a18c4fb0b5d50be1a0825ea85b12dc0c891faa8571314068426f8d8a07b413e870b132a09ba387c05312621c3c4c9845d0e111676241859ca853012c8b154278d5a043aa12c475005d508e15d9276a6074c0c25f542181aa171aa0fc09d248e158c889941da52e13bc0664c5b9072316a90ec0112439506e4c9870ca833007c30b8430a82f1c2c4cac8cf132950563098674a827204c3d58c90a82303cc2e481e6a3cb0fec8f2540f919a09ca9b6c16326d9061604f8185024550360b18064a8170c5410d540980a62d62a03c15323e550160af83ff07694f4e36293d2a807191c31f87688d331e9c8ab86990d2a090c30d8016932301e487b817305462642387c4b3126224a44c9894b0b6216b40b984fb00fe10d415186550e1d50060e989d0a7ff0d4418653fd893e12049fdd26f238e4c8a9fcc0891b45091e1ac8246a7ef0bec1e188eca7eb0d8c062810aa7e708ac90353f180820c541108029060207be0f791f4a40f183433050e780ba15941bf92068f6f1e143db90d70b25438601d90e7122223348e9862f091607b413f86c121c24dbc371830506ea1f8c1d953ef89320a7c03553ed8a8e04c408c53eb93021b7a9f4c48d006e1062374c49508ee1ba42cd53e78fc61b6a9f2c3cf05854f8e077850ea7c31d4427b53df8d3643d29eec18713a14f6e0c889d0a7b3243420b53d78b6e2d4a5edc34f17b5265e06f8996a7ab0d443d852a780aa4a9a9e9c8130e114f464d887b298df1eac2248c6ea79f129421353cd8492459c3d953c989821392845d3190619418e8318e4b088a38b2831d08b2792418a91cc40d247108963068224a797014c259842ea793111472b53c781ce14429e2c961134d481e9038126a787010406893c1805208829dfc6b704c54e162539384a77b20344058648a77714d43b887b0a77316243c5880ea76f16e41ef8828a5ef144497b850ea76b1e5c1ae80db11c94ece35b8452a763143c4ce53af82ce0ec29d6c5a522f54eae06f89b4a733038c0d44f53818a3d4a68ecdb51c964e646e746e58846) (ReplayFast.packedGroup 6 0xe6c00b5387926212fa9b8c495101a059c8e45233895248ca9afc4db25a94d4e0719234a697038c0845345862a005a284c0eb0a112a3601d8a8c808f20cc02353438292507a5e9c35317a5495e01c9256a22f00e488b4905a2fa24120b8c83d02e14cee25493d2a673124c9c8532d890a4e52989c35d267532161a78c84a6171db499652e7893e4c8a214c03b08514af609892bc9e37122c78d4a3f86a228fa40ec5fd1039129e2539386992f110464b52d988764d7a643c771190d49ce01d9272a1bf122c86f52278072489a4dcc2f913713ca624c8f28908f145c42342c786a20b1a967c3bf26a53f161e28fc4a5831a149f952a58ee64ffa946c4b1274149062ff93a4a47f125c9c5523b89164b9a90cc351268948161e29342a3ef12e49a551f3892248ea4d5c68513550af624582bd0835475e24b9312a357125ca20485990b246fa7a9c3631ea51b3607391aa8ccb1b3433251518f4a45428c2c783230947463628272a38b10f48b151bd8ab6053c2cc51af8a8616ba8bcc91722c545d613e89ca8a13039c284941ca2b3135c21d93e8a27b1e4432446a18c261a848595137a1564dc2898c5fb0b2944ae020940aa22305548fb50df850a4b02839c55b02b6166a7ebc481093e49cc7e5d1c7097d3dbe09d92d89e8f05341be818902413cce0c58561029a048a794c29f00d122968d784db114a24349f44f1b89b64b9a780c3db05853ade321821e9d630dc43df4eaf925612fa740c489243139fe26c857e966b10e48724b31824611b403c4b2d89524762594c04513d92c865099072962f103c9024b0b825a4b3a14ec29d0df92bf60a891f295d304b49524adb8f0a1eea568c40b0a86128c4744abb8b72209a552c56126152a3686f841a94e300f40364a63898a143252ac543254528fe1638b21194128d624c806c944f02740904a13881a015c92049ed89464a324e9c0e7021124164148b3f07a60ec2023c7c7008e4ce2470c7cb0fdd21b63be830a8e071dd438148478b4a265a3e0c76f0d1e1ede1ad87ae8e071b5c3e587ec8a570d749dd4523878a515a23cc1b7266511c63b687b088d3037407e442b8ee65192177c22904910b963bc830a82e30d5c3b687cb07d2011e48287ec80471ad4880401ba24e006c23d8469004a004c166802314aa011c37e821f0e5e1cb440688090f762cb41ad817115a20bdc99e8b35077e20dc78083e711fe23ec46d89c505ca0e3c55d8fc50b3e18042ea8b1685cb0d6c5528a63058f1dcc184417194e201641fd839b0742182c5318a13162e01840e18eae81b3216c1b590d68047006c14a846908f6006c17a8ad10dfa45dc596835705d62a341dd872d0e5e29c439180d900460b340128013101a1fec1f288fb138a05c458b86010b3e0b1c111911100ba447c1c08b35157620dc7e242c7871e51ca0b8c8411e02148429d8b0b13da51a423c40d98046006c23d8469008e1bf4391872f05d63adc546880d1e52182c58b85df2279011e14a801a8047006c14a81ab003611ec23486fd0e5e0bd456881cd03822c5c509858d0c15006e00d802301b22b4402381b7038e28d44f680e323a1011e16381710036008c02382f100b2009400982231d5e00940098a71044610aa163c01b004603645688e8105b22a34023946d004a004c5388223238a44c20b8c01b00460364568805903e605c4150946705be29c20dec0731b1d05c6011817105e229c206cc047004a004c06c8a71044611c40b8c27d04fe01646c240d985de449a023c04715a20e0c55d805b230e2a341cb826b14e1011e02c804714e2082c053c2f10541011e0538a1306c2011c02c80611ae1029e1b08047289e0e8c1c68a71157647140538319017a031c4f68afd0a6a14cc5968ae90d725152053c12b00b209ac54682eb1d623f5c8eb8f6e808f06dc0e381c1146a27b450980e3017a0422011c01b14aa0b1c0de8ad105c20d4c0238a35144e06dc01183a516620e2c1d183e51576284c47d87cb022623bc8db402380360b1c0de8ad1008e28d40db8a2714aa0d4c1708aa500460f9447f88fb11fa236c477896d014e2cd406c830b0ee61de45968b3106e2211a06cc0a5020d029e0538abb00ba01643e793430226284c1d48b310ef220cc18587ef014a15a40b840a791c20e4c1c88b351662284c3bc87c710660c2c3f7856922b1011e00d82c7037a2b4402e805b05ca011c55d88e107ae2cd40cf83bf01c6008a023c01b058e06f456882e5147e0ee401180e30219008e02c82c7004a004c1108aa505f229540de8ad106a60b844e9802300b627b40e38d7107ca377c6628df11b1e124c01a88ff008e226c05380fb1b560364065812b10d9029e01a80a9014e21b2172d23f0b3e29541a982e100ba016ca2783a507160e8c5988abb14260ee40e083e511f627149a98b3522ea44dc1ef8b171616067c29180e313d906f652a8025002644ac02e805900b60a841728397070a0fc41ce8a8d154a2aec5098229078206f451a8073035e044c78d41bd869a0be402e805b237a067c58580d701c61e7447189ed112e06f405480fa88e3016402d84711d5e39fc044917888e3016c215808105023cca215c2811f95006e21587b7165a006c1b782c680371edc596842b289e1c0c58b852b14e2006c23886b30d462ba42188f468f6f1c0c58b91270856513c29d89ed0a42)))) (q (q (ReplayFast.packedGroup 6 0x4c46da8afd1b9d52ee87294bb1bf9206e24595171bce206c723848b081200fc36094bb121223a4a348543298e373a40dc48b1036545ea6f8dfc903712e4721848b08121b0413d94bb122224248e988e90a8246ac72285e30a8e493c6e78e4f03322bf440d8db52a6a171aa5dc48b08364b4430d84d12a3a4522a37ce471b9e52eca3754439fda35ea85fc3d31051065602081949fdb3f84a8b951f2a6242fc7f651d78d7e18bc13f82bc924b17342a19378924324844924fed890210246f08e1d093e1afca218e1729a624ac49488c7121651a46e48e1326be36bc7f68a551c293fb68eb8fed1f5a09d4268837525a200148e85443aa7a385424f86bf0aaa510c8d58df6a887125c24090e50c5e244448691d3125a1b6c25f87e30b92510aa9ec49f090210242f384bf125624a4485950b24de372457e8daeaa6f05ac5b050bfaa62547c85f95371bee439448888cd2a7353d493b553780a6378425c84811c2654bc2f684fb2a6d42fea8f8de12a62383c24d90bf2a7237daa9dc4fd29f154e6872890d125a1204a9c50bf9bc2383c24d8481217e54e670985ed097d54dea7c94fb1b5d54d627d94f8aa6749bc26f813b0b07160c48750bf8d8200fc707849b09021024495890b25c254cc70b8e1326be42fc6d75533925224ac2ce94691c2a4b6c6e450bf8a8246ac70a8547217e3722a98d51f1c3554be21784350cd21152a96c673086954ae22a843096c3454406980cd06c62d82a94c1f10c31549e360827b0dc14f0e26893c2aa3f12040498df12a3e537c6ef551f9be2120420491ab1bd6549c6f9951f24de54a2a8fc6bf093e2444484890d132624b425f85c90b9a37b425b950b1b8a15840cc807d2a3e1712a93cdf10d8209eca9395299b5653ee01f94faaa4f37ac01c926f219e24446f791d3249e1c946fa55258b9a37b2a91c6690869548635f86e0aa3f2044151870c8dab11744858951082e1b542be551d807e0a640b4831501a600a411150bf833242faa8bd5171ae9546e4bc89acaa3316dc3045517812635c2a8ac98b12ee26aa80bc48b29be405aa89c40d0899534631794d0aa2306644e854b98a9a4a14a5c54f981ee53e288bc099025a445aa87c3a30441543600190c527d9542e2a3932caa1305cc90955078bbe151ca62d4c5097d541635f94fea88b0cf4a2255039222474c36e54c98d82532415e897f000a43c496f55018c5e536aa7fc03b0c5e0a1415e54fd8f5e459c12654fb853253daa7cc03909b614fa850d35f24de4282938c03b24e153de0b48064a1a3013486854f58546538aa79c153024d53c613d94c921b2186c0f58315044153be0718346a9db51b449454eb922a458aa74c2a329ad539e87294e592222334a71c6c104fe4952a6bc6270d8209eca6b8005057953868e390e4a9bf439431794dda9a22442a6dc6bf057953669cb91c726bd535e97691ff25bd53562688416a9a712742ed84be96430f5416141978052086a0cac05b02aa444404e80d3032a065c590548f8966523aa68d1d32991533e6fe90df1c99532613d90cca943151ca644fe1a9423f8498dd2d91c65487e35f931a9fdb487c0a884970ab63fb48eb54cd86ea532e14c831502d20ecaa64c1310afd531e96d8e44a977153493352ef8a9a2b42924c2850d8252ea568c40925dd174656885430ba204ec26f9248a98b4cb449454c3861e086a10ec255043952eea5d94aca983024c70754bf82b252f62ad859a9fc310e422294a12062024c7f0466b8cd64462a5dd1ff24a952e60bc854d0b5d52de2a69267161552d625486bf091610246fe8dcf21be51a44bf526582764992a59c09d02a63272a58c299274952ae2a1813b08be43a4932c4df24c94bc62a185d125e15286a5594a0a95f12cc02984310cda3c02a56c62f050a1b7aa55c4b3086e014c218866d28123c064e88f0124ed52a61519276a94b5294a53ce49087a38ca775cef7087a3baaa52c447087238eaa50d467088e52840498e18a94725344bf54a19bce4ace2238deea29336d426d8e429f5b156c959489f913e452409c813f1f59452644f91491ed149f600a927ca93f16ec21a549d891a00dc09b949b21d6018a0cdc04f0335526e2a381370b0152663d087a50322171aa4bc31502be52561fd83b4a927014491a549180a627440c69234a91f1e8c3d28053086952360c381248dd3125437486fca917127ca44c5eb097d46a603191a90831521e15c818f00ed52162a385431ba9484e937921324bd520e24f849b1c7d52062e685e51cd951fe24d849d1c7151f66d58deb28f749bc8d491f2a8f337d42f28dea9fc7127c24d8fe2a8ef10e46f254758c562a360f68a8ca8e71e8c21a52af83da4aba944c495251151c624f84bea8df36d46e78b0b1c8d51b624e94698a9a23a2a33ce4308923922a32c017269a0bac87b52a38a861b14951545784ae4e92a2ac30305fe049aa27c0e901c63272854c5db0be242a2a20c4b7033201e2896c14f030e444c00e8078a1ab123401b8283225a4352a0fc09d02a6010418a80d2a4531594914541d88ca502e23b86fc9427062450991f4a7ff1254406859a9267233c49953f3896e064403e53d3803200b410d53bb8a22171a9d2c30f002d11be230846f0df94e863a7875d0c9d49b68ed926ca72b1e940778346823f0eb408f83b4a723057c85581e2a717) (ReplayFast.packedGroup 6 0x497a9bbc6bf0e154c9621c8447088a10dc72a94091c694bb69ed8e3496c3153435f8b60a5c31b045b052dfa3ee01ec93690ab06220fe406783af21fe0e0295ed26f12a616ba886c17313a12cc60088015030e052c59850a18d820af257ec2772039249603c801d01960d7c0f145af8a8e137c09a857e83cf03d42138481081216bc49294c703ce38747098afd002200fc9848df72142385a57ed1e923e23724a838e1483cf16bc492848103ce004401f803d2612510c57e93971256242c872935f1b592bf672c95051bfd079e49285af090210248f491f103ce2bf49f688eb15d224a46e8950b1cb12bf68f494c7096e06449ed930927e6011402882a30902102416183dd25da15042a3881d1bb637446e68ddd257a522a0f3d1f123d224942d784810812398c7288dd30d7e079c57e8e5c83cf47c449285af298e120420484b703224f6c984819b27e638dc022805105860cb41ee83cf257a12fc2e481e70b8a119488652bd925624a497089150a825082492c5af090239d4a638e57124a004401e93091b7e53647344925890210248f491f11bb239842a389249d5f471c9b949258bbe1b1498145af897216bc70d8925002200fc87b8df70546539a492ce1323d247c46e48e150a8e177c49280531c1e126c240840926f124969848ae91c2d16be25c84810b5e2494008803f261201e487b818705463abc96f50a1a9c24e5a757c48108121b049248dff1b8e2bf6a769396924b120420491f115fa011402992bd1d5e24947288e37272e4c044f64eaf95fa013c8f484812142120420493251ca652147575325a7e60a8c24086c104f64bb42a08547136637446ee85df249e260425f52ed84f61b04240840925c223a44e5892b12fe242400284bf2712549a95ec45b093653fca5d50a1a3e201ec8fb84b919d633bc72e926d27e60a8c99292ed043a09eca64861b29612bf68f891e90902102498492bd093a2bf4a4290a095fb394457e8dd2a57b12e487b82a300f206340b9930923e247a403d91f71baa33cc6788e5d257a4b7c13d921324da0874a648dbb0c3605748fa8313278142869bb88ea9d5f4b842ef8eae8b5f12e472b90a1002200f498480791b7e39a40b9818726be12742e98dd9121215344a594cd0b5d42868fb807b097233e467d926d0662395c8f491f11bb239842a394cb1cd253a400e804500a6428471e891713d953a6a658e691cae47c473091e91bb2151c8fb807b097233e467d926d0662120403c817329d24e5aa66c4fb299953a6734849d1cae39842ef892b125242844a59151235e5336a9784fd1c79532e72b91f11cc2177c8f48dd90a8e47dc03d84b919f233ec936833109024f6c9848e3d003a126c75790a19cae398426b85df19f633e42408951121615fc8509373025636fc01d91f51c0d531e24f849d29064f6c73553eda7da127c73554bb9bf6503614c940ca887380ca828e6aa7db12042048e6b1baa397435f82ab0a8e542c13d89cb121224a490f8005097e4e262ba9372a64b492470052ed9cba397ca7493f2a5bf492470152bda9ae399a8edc2ab0d8a434e0f689ca9fdb1204546c62b04ee2a32213c4271fc311146be4c9b923a2632213c4271ae92d86a2890e48dab25c431a442781ea36146be86d51afe109c6b986c129fd1b5624084090bbe135c5748d812612014c6bc849b097e24ac494890b0daa4d7c6b68aa511d2151c6b74ae989ae177c2408409272e24ac36a859c884f35f46578cb109022ba400e8045009e01440298d790936109c48b8919121624b49af9397097e35b46c085eb02c212dc2aa8d89103a47d2213c9ed084e360427d85c295d335f4240840915d235b44b48d6f2612360457ec49d272e15349bb4ae989024d7c486892d272e4c246c048eb893a4c92426c84d223d206e0c393888dc724b49cb46039f9649ba284c05b081a12cc93b89d1031e476c11b823d22a210d226ec23104c103d67f08fed01ea510a26ac157126d1166245841b220a1b8a153c6bf094a23a2152c6bf094a24720f5c4db15d103e626e84d521a503d62048e4b1bce38442458e4301ea393435f94ff1bfa0a9472384a90bae03e47228f6f0a86135c6da82a7000a29549868909082e1b5c0f542a78916102496892a3121103e670880f501f23932152c0f51c9a1afc721848b1bce10241528003007236d457e8dcf2206391409885471d02253c86288e927da12940b989d11c650a9607a8e4d1c86379c07c8e4509ae4b4448790e9298e151c6e7815715fa36d408384f101ee04ec5a440f98d7e53fc8d58dfc81eb390c2458de7081212e407a8005000600c401c803b1b6a37f413d80f91c8e175c8818e450a86135c95e8dcf02a207ac2518e3300a654bc5b0850924d507ae36088eb261a23343f194cd04e503e613d86c115fa373c8d58e450bc6151ca63813112aa474c466924f04e6393c1ba829902d20c54a6583ab10c22dea07ac4b91c86122c6f3881b08b252ec72384a30bae38cc029952f09f653e46da951725a214fc48880f501f2474c46684b91c66014ca97951722a2103402d803d005e07ac7218de71c8e175c37f8cdd19c24bb496f8e4905460a94153866916c6239c07789790a1e198c2628c9b2a6e180aa8bc03d1c86134426b95371c8952ee721848b2976244448790e9298e39148d594d1a9a237f2a63ce810276)) (q (ReplayFast.packedGroup 6 0x3d41898f85088a123401b805f1bee18bc87294db122224244898e1d119a24544418063025654e46688ccf23ee01ec85584b924da383c22785090022011449289ed18ed14267078cd100f6333c25c91f724da0cc49848e170a260a8427e8c0e86270014140804101ea111406a8005091a00dc2048bd519a2333c36090cf1c3214fc02993db13a2385c0c7818d030e08742848dc90626040ca36890918a514fe06a8bd5000a00dc07a84450d82433c70c8ccf19a2010424684091c1e126c29f84b900f647dc93690ab0626096c6298909122623a4441854100c649ec0958dc9124a51b463bc1911c2d314e246803708364fa430d93c28a7f03d406a8bd51c1e126c3608ccf19a21114002848d006e102462989111212244c48691d311d2220c49686e100c64e5c2b98e171c2a12dc0c8930903364fcc00e80510a7d314e07a844501aa2f540028e0f27d245642688e1524821ce25eac0f5000a03547c24b298d82433a4d9d4f527e514fe0b085fb23ea0f3c0f240f59c22035607a8e4b214e03d400280d51c8614fc8a48dfd278248ea29fcb291bfa26cc780853e936737f4317848d006e533c4c1890d083a135c72293db12d226ca594d31b27d914fe9e090e481ab03d472180f501aa001414390a70a7e2f54594805309723472594cf01097212347238db51c6649d44848915165234725eac0410a7e035425c90a701ea337c671807b23ee49b4855833106262f54029952f22a250ac2874bd581aa001407a90a70a7e01ec66f8ce3097247dc93683311c8e3c04143844f1c66144c27e8c0f212a31dc1068bd505c2495c62950958662338c30d86271c92096c0af93f08a7f03d406a8f010972001414390a7091a00dc984819b00f647dc66f8ce3003a14fc6da927528f6244c7228883225a018c0998dce8a7f057c8fa40d581ea390c0028287214e03d424680370812035429f931b1c9a12cc35f88d312fe260c486841d09ae39149ed912d1c8e4ae46e7453f850e123401b841b1222425472640d5800a0a1c85380f50a7e393406a931b00a612cc68e40d5850e1afc06a848d006e10246da8e4724ea51ec96f89111c8a373c466855b029e52341ba934881ab4f6c143848d261238cc6da8045094a49d4a3d89091c8a245406a85c28a7f03d429f8437263652bca33453f81ea393400290a701ea477491289d10082123401b8409120e391c71984fd21b2373c4b493431c8a03cc26b85cb0a7d436635f82870a9a0a944938917119e27b400490d8a44b001485380f527b62a9425b8287091a00dc984819b19be338c6e78e33003a01449778063025604dc8fa8e4507e64892977caa51b9e1afc2468409110221e443e91d3054e243499c854727d21f8c72284d10bf647c28eec62701ea3924853818d0322063c020805b25de1034029948f23ba49dc9078508a5df429c0c8800501ea123420489071c8e061c0c6818f0d7e010466f8ce31b9e08742a692b9124e25fc46794f0a5bf04cc95c937ea14f03d480980049e0310dc780501ba14e18ac80d52b18d7e43ba92bc07b097247dc1fc926ca43f04ac09981251b9d47c60b08596a3d3053c2ad948ca08304fc3f5909a9a3b4c2403c8e4702e6061c68e854d1b9d405e2519468a02702346f346c38c5e189c809454b8d86152c474500d825e4ac2805c7890ca13ede24f93769f4719543854f85811e37827bfc1670b2d226607e88992791079e1af834681eb0244002c40901ea079c0028437243e002c7bf906326363934245805309664f6c21892770d7e19541518e47165a373a7bfc005086e079c780d31b00a62d64a334d438a8e495a596c54d16592d8602984b308622cc693b823d1e0126ce72694b51c8d001600281e701ea487c0058fc31f6e122c2be94df1f6515f601f940c80172cc48f4400583ce03d490f8005002200fc01e930925de002c5b0848b0812405c6da900d0d7e49d4a7f890925724042005d2ef0916487c0028011007a00fc0f384b921ee36d4151800b206e3fdca7292748017122c80693c124e9001607a921f03ce47c4977800b13a24c942be8fa30a8e41042458409202e403435f84d729fe402c25282a704f60aac4e58909000915f68f88e450a8e122c2049389122224248e988cd097201f415189d102c60194033827508ca1b04a7188e9249e402c251901913664042005d2ef01ea487c8f881e702e60644992857d16c23e8c2a392131efe05740328275001515f699280f5032205cc977848b243e47c408881e7097250846a18d45206e40e47fb903b0a8e484c26b90e50b963e14487815d21d215f43f192dea843079c977932527db4e249e0c911091653429c4d0e51bf9403624594df20194c9607a940d243d4bbe0f38e4aa4eb00e493a521f83ce35ea84ad1d311a5410624584091fee410481790e5054e24227d1d00f212a541481c4b618916102481d8ff7208212a45b0400b8a8e122c20490170d7e53fc80884a914aa0aac90f89090016272c2bd8005800a10627bfc48b1f3e3dfc7d184a915a14bb62448547081249bc93cd2791211109e25b819100fd079e07a842703ce11147098439088a120499292ed271200fc59890631ba2531c72c8e5325de37fa9c4c44508724bb49928437090210248f490631c6a3744a638e591ca6014c25992770862153435f82a30caa47629c0c5af2702) (q (ReplayFast.packedGroup 6 0x260c140884500121b0c01b8b2900f6359c6b2828d25f11b0e01b86c2908b063c42249838012063c2c1828108aa211415d927727e651fc4c18009031e00dc146807b0d82433c67a8cf725f1260e01b848d0da6043c97d841b1826244448682f323a624b462b86dd107e12fa422c82d0da61cca2c1c447088a39522a9c54d139515261469456860f0d6c9e6418f860e063c00485490aa6188421b94090fa1152631093db0a950c1e393818f05020c1c2c1844f0a9215a441688450c0239ac2e7828d182121160c782810a921fac004803718a6186c4f645838fd600249ed89d124ee061c15d8e6b0b9e52746ed4307831e0a04a3d854904b21fac0048037091a102437f86bf29b6548430d830712fe314c52a91dd1f3d15260c780090a92160c393884488b318bc22c48458fd647c470445838fd600dc24684090d7e536ca90862f213625fc8e9812b026e29544988e0325ce24dc7d94549831e0a246ff87eb006e12342f084d725a201842c1418f831e10dc00485490b6750243104549831e10dc4168009091a10242a4854b0c421f4440984b313a249dc029853f08621afc2548173030e0a8c27d865524662cb44c78dcf12ba17642d947d19c9a111472c4621a5b24c6c2228e348a97391c2228e528a934f6c3e88512831f1c9c1408037031e4282183c6bf0012186c6298259091a127c1838dbb089e204c47b927712620a8ca0d418f8012260c30d8c5304b20a040c7844f1e620c4e1fd91e0860f1afc310862d0c3609640f9882d006e12342048dbb102623dc2ec892b126224a443d890b123a264c4ac854b00c64b442a483130e12195435d87a724fe4d8c4228c4b17be0d4c17c80af27360c1a6ddce53291624ac485927523ba36ea798c82d05ce0ae417680171052301493f8c1b106e305a0c7c0090966523c4e89277031e0b9c15b801705fa515c9364c5384b24c249f982e72439260e39389829367522c8e3927493070a04004848d130626cc4168009006e1afca6d862f18a63cc44838e031bfa123420485d9097e37fc700892b1252242c95c92751b8e25a46d64c5380120b9c93b49838502002424689831367382431790e5122224348e988cd125a26cc7358e4d0bb2491a4c1c281105a002401b94db0c3618bc62989831e631f447004983889e20b470189831026306c9b1882310521aec3ae8d1d867619f2629c03729b618bc35f882d001212349ed89d124ee063c15188291c06204c9198c1b131a0bb435991c3181630e441e9520930720b417a8023180a305c41b883d183645f460c48f78bb212fa3e8c5fb2612170c0c88555096e4fcc02785110b8a0ae47ac470b91b2463a2b8cdff087637ea2a9c4a9268509c63f5952080134d140048c530e4e519a004d3451c9a4d1462994671e964d147278d99095a1afc1408037091a1024004861b0dbe25fc4c1898921e22534474890d1106107403184c30ae20acc138923324621f4408a855311ee4812004c00918a64d1435f82811e96123401b8d99095a0acc12c843708120fec14691dd05ee005c93f92d91c6636d435d86550cda1c2c8ec82cb131a15041ea83db10f6487c0314009a68a3934204848d006e3d2c14093452692002435f8281091a366436f88859a3a25fa004c6bf1e62406425682b30dbe25fc4c4888521e22534474888325ba09c4919806300120dd408a9011025601d47d9817326ad4d269a2862f1bf94d16629844528994d0e3f586bf091a10242e7854314aa4c344bf84130db543363af880e98a7314c1408037091a189c20d891123a64332629d34318a64c829a1cc531b41494e929926ea67333dc67a8346a64b14d43d95321810a392236dc6bf0db54bee31786271c094bbe2f2949aa48f1b7c22d84bea44b37fc26b8e00a3eb02748fa51f18c5e540c8724f55810a37f2629c28118a600dc7aa80850e4e37f4a808e4c9eab314c7a5803723e23cc431794db0e4e3d528f8c037091a369c6c88d9b0c5e43942f582bd121a116c97d4c53a442314c04291f0a443096401b86c1057a186c8ee51f184b200dc24686c1229236d4968947b122239148e988cd0dc21f8c1fd828d275e0bdc1ba9220a3c70a8c17b4a138ab606145094c5398a636628eec28d2689284e0b0804100ba156c923809d1425429e3f18f4e98a7314c0428f4b0e4e366c8ee90a723ba135c246840923c6075c6d38da51b3a1afc24f948b0bf644444958d9f1b1a153448e51dd806e12348ee92d0a3c7123426884d71b4e36746d291f129161f8c49591c32a41429e26d8d8a98a7021412c8f4b091a1c9c6cd8c53214e47766d38da5121a4366496948a98a712346d38da5291624ac485831518a5429e24692751b151b0e36190a09e973d2c3989467006e392431386c105020af284ac1e901c607927a7c28d292d3d2e0428f4a9e9b1afca38932126593d2e39882811e9624448e9923d1b413d2e01b93a31b413c0624d8445091a177c7e591589a3b43c49454c77888a366a5eacbd51e9e10ec7a54bd5888a10e47a649ed8d821162492c6450f1a005a29fc053085d144e728843b1c6d14263f591e286271e643cd870882ab0c54a5940f582aa52f206ad1c728e1001606a8e1b01aa384c002828101ea001406a8313088a123401b8daf26be244c4868883125a018c9cb812b0266385c49b8dc886270014140800501aa) (ReplayFast.packedGroup 6 0x35624085e701aa49ba9a4c92b12164d7c6be5345897e4d0e2f68d7c930715249168982a5d712dc9754c8d9bde196421c8481094a107c37f861b282a106c488890d0e5e1bb44c9892d1bea3234384883128e14cb6148880d1e9611bc36494650cea455c6458c8d17b220f417a8c58a5eb08fc3968df09617023c6f1498193022d2c2fcd32d16164bd420f8107089e10e42408d6d1afa17b407b953b1366136c5a98d811b122d442fc84f0a65b35c4585c08f25ea10e411f84811be236ac6f489b30e5e37d24c0cdfd1bbe023c6b948a389064b9a138c48525ce2604138417982f22c2c2a688a2a637129420586c525064a8c38485410a8e36044088d6f096e06642e34b8390262e0a97cc08f1be14bd67118de324cf023c6bb4b4b9696388c97a84a50816379c7258499052e1b140348011007a36d491f8e450912174472384b7288201e46e7817324cd4bd67118b4b083e1bfc7258d7b052a09f496c872d08a2392431586591826505460a52f3813a53ca5a5ce231696154420f8621047e35ea138c48f04e1154601e8550a4cf151c933925e96972d2c6f351d186b609225a5d2f31696390c6da841f089e4b7408380f709b62d44278923f1af52d2e82a92f325ba041c20f8f8d089e3b7c07b91d105262d2a979d2dd047e388a96ed2dd25b2389296ec43b1c454b4e9478f4aa55f09fc95750eb827e47cc8759250a55f1b0431493eb097d4a660c38079248f11b4094523d8926121476f51758d8a07b48ba5221890a534a4b1c8ab12c5487e006894e8dc7110437184432531199e1518667118e1b1497949198d8a505c95746e392321b8a8fac27f05023afa8f0c6291825476653281fb14e5474613f9000926724cc25f509d83da4742491c46121ed154614994f68a9f016c15c823686ef0264096849f12222424487890d132643149968893125a48c47db81170aa2153c05880b3097e196c1bb877f0be2248a840d081213a10f483850818872111c840419b896e066a8ebc03b2a01256e01d91d69147228c4ad85b0a38f00ec96992aea32f243420e4eeb9dd610e42238eee915322a492a462d830e18b28c7c1fb0d1e26e28becc49172202bc636516387ae0e02405c5b70a1d1ff63fe880aa29f0e2409350a98bce42a28a3c757228d44460af8315075539b6736813d025e374a4bec12b027204f40978db51c8a373c18a880d222225f40aa51318ec6193a509c1611425446697a8126a2270e8c068431385460c4c129c25704a60d1a374d26f121e43a444984df242602642d78173282202ca20cc41b0832186c26886e89ee702140408f72847708dc11d83469ce302140408fe89b4339c49908da0a1e3520472e85d91cc942862f585e51ca136867388da0a13715540b09130a033057c1fd81e89ce31cb472cc23f1ce239624bec97d0769404613e901c9f6720141da4f9f8c8647727acc5f11cc93d2e40684950df93cc60428de69ce302147254e6da32e37aa72cc23f1b45382640686e89b7749fc3df87830441369e3aa87be9acf0bf4180821a9acb4d4c03c4cf5808a458a629c5e92a652fc612b83f705ed2ca686b87bf0f0a166a0f3c2fd03cd08fe01b848d047e2ca47248627083624448e9828124792ca611f8281001200dc594808f1bdd260e146815b24fa444a11fc23f0012379c1408037091a2fc411f80091bce0a044c192211bf92fc66da813900c621f4486914925a1260e01b848d21ca244448988cd1106018c097813d0272373c7228db51f5a0dd433dc1ed26dd199e15192ae847f023c39380090cf60a0401b848d081237cc35f94db0c3618bc6ef8c5317e251f46d582591986331c1468549130649f400b921d05ee0d0419d91190cce0c5c1c1839900ee08fc84c812703452fc60048df3006e0a04a6d861b0c5e2fc46ef423f896e4ad411f90f698a7002433d80370502536c30d862f1bbe096435f848d08120adc5f8947d1b56260e663828d0a9249f490e898300f211b425b8ded25be37140ad812297e309648ee4983998648b495a8dc525be37b233dc9830cf52cb60478df493db02146d349838012069233dc009080736640408de6831f02146c840098012063c93b86210805063e0c784030b07160ca33418f8e620024201818f091a1b0415d82a31c9e10dc20484391c8239e425993db13a2014c2188e6d030e19545968ddc8c5b05340f1440388061ca4316818f05021b04629462d8e4e100e01b8281080618b436090cf1ce118b6201818f0e6239e2201c983001219ec93b80370502231435f818f03560b3467a8451080627b41468313180a2fc413483bb07d6305415e88ff0e0a18b44d48c1b109e305c1ab87ae930719ec4c182590625260e140818f0d7e00dc39882bd0c5e382a462c6bf219d19ee0c78281118a33d4201800913da07cc15b86bf03560b3401b82e705d60af430d8627243a4c244c1867b08a230545e38c050456453c1dc83bf17f220ac60d4983801227b435f898299eb1afc629c037057a189c73949ed8d7e00dc97d82bc918b2314140873104b21afc0c78009006e0b9c15e861b243a49f498491dd006e12342048e6d1b8651ec96f8e65103637724c1c037291e12cc14682bd0c365194a2b82fd2921231615182811306439446292ae9307063c3988e0a908b0efc8a746c3829247d20c7c6c31306063ca3346c3831e))))) (q (q (q (ReplayFast.packedGroup 6 0x37c405880f908a20a5401b8def088219646618cc70dfe010418a82690d8a1cbc6468df50a924d3499692eb28f2181c63e41539bbe3f5c939862b1222242443789150d2a4a4c2908de881f300046b88de7083e03e46f1411b8bbe37a207cd47725e90136a3b823e800f05449304001854a0ddc0008c97130100061bb8001000e023c6bb8d831afe120432c85e728e224ac49889291326245494984fb2635001e20f837708a2000405884a508161bfc6bd8ce119ba39143848e231c92124409e8041047e00dc32c8e4b052209a43628b9302a6373c2a3928311d2249c48b890911564714949915927d2106c003804d0c3e403408d837901f10dde20f8377223a023c20f83770c42388a1bbc377011e00041bb80b109c235cc34c827f0bf11a6600083770162138436f85f98e5a3612270d267094a102c047848104b235fc2f3872d1b0a12fc49589291216542c6b791dd283e186ca6a4377816235ec3848e23047e09647cf8e4a80030ddc2708c970002499c64b808f1ae6360c01d93431fad000605884e106ee023c020841f08a215a405286ff1aee360c24086590bf209d413487330e5e36242f89471125624c4494890b132621bc48a933b0d3247149498c8b000201343d587a922f64dca399c2750e6605b418a83fd1f6517e66c18659083e1bfc2fc8d85052209a460a45f9918a4ac400094eb12fd138605883770e5a13840478d8489c3129420f85f909c224f649e895b047e0a246fc495b890a35dc6b990e5121a24b49a2493d811e1b7e6bb91d71ae517e635f84a5083e07cc020825902da0a3418a912b23ba09c401484d10196113c36681b90c3612142fc82810c0735dc6be84170bda3f2a2fcc61b090a19fc36f8bf5181e474c3558931182e12fc29089b88ba310e411f44e1811e44721bbc0b1083e1bfc6bd87091c46010486894a708a2392411f86591c960a44134816d12fa2e4a134c269282a185c10f42a58aa202c2138c041051a096418a80d3005244aa08bc2591f3d03561da83f725d502c6252840b0ba217e405880d51be236ac3628499052e01ac6f18481087248fc0ab8deb24a6371206ac0b101aa17e46ef827f1bc610e48eb40b181aa17e42e88271022e0a940588e2b08820dda214c4830b3a24ac4754377894a102c71686c509320a5c0348011247e389c2f3848328e224ac2ce891d1c52151ca208dca816310e401d80b11b7e36f47eb85f10e5e370a058c03b087212041bb8659085218ac9398fd70392001c02689111212243c2f885ed0bb6070c437891511261a5494980b101664cbc49e933086ef12041498e6f093201a4008923f1cbe179c7b792bd1cce51046eb42a5894a38146668cc91b5a381c6fc844109c2120425f85f10e5e382a08bc5d10bf2035413882a5022e17442fc80d504e20a941bb84a5083e09fc3698451021e38ac8f084850da611440878e2b0c524abc0e682f318ad0dde6fc82a5a47e0dda138c271054a153e3968e2c8a13055c9f742a584e20a943968dbe854b17e421c8481094a180c5a582710e5a3982138c0d5169617e41bb82a50bf203545a583771bf2389c13f827108ff1cc4718437788720ddc4ad8dac86ef10e424284a50c06256c70042a5887e38920dcc43f0872389206ac5f90ba2441c4cf847f092e03540dc8dab054a10e46f142a59be2102c6f58def1bc63314660862709c249bc488890923a63d320dcc0d50ba2267c24b847f220e17e420581b91ee23ddc7ba843918a63d74a85873112524b9c7bc41b98ba203544cf84970bf237ac6f1843927fa1cc46fa40d58ba2267c24b847f24c2441c2fc80d5094a102c6d88dbf1b7210e42f384bf1252542c0ab8da881ab17444cf849708fe498488385f9054a325c06a4117888238aa06ac1171c5a03547304117825612942058157022e179c25f892b1252242c9379236822f1afc252840b1c4e397c6748ced1ba600e446284e1013252dc9d19471121207240dc90c506ee09ac08b42a58ba2267c24b847f24c204ac88385f908160a9421c8e271c5a055c6e592370e62151c4a785091c610a962e885f9220e267c24b82a51c5a39849fe87311ced0a962e885f9051e267c23f8497007e09642318461094a102c6298731215212fc4958929121648dc2a7819b054948de713950b1b95153e01c92870a9d42a62f885e71cc9153e90e927d0a9243dc03c854f02e633bc9098cbe854b1afc252840b215212fc49582a5290a3974a5b8dd298a7055c93046038bce180a2fcc5f90e112d2e91f85d08e132d2c6fe45f98ba2441c930899f08fe125c2fc89810e1236d24c0c41f294e388a384ce231c96102c722926f12120a9c0ab85471b9d17e66da8de70e624b742e8899f092e11fc8838e4b1c46391472787eb18a517462fc85d11af51b9e12c921d13061a9491b45d18bf22604252840b083e1bfc02d870919c6337c6f38db51c9204e432c8e2308a21234a53823f1c961b142e8849525b2191c31f941521322bb45c9815b28de12dc373847ca5b31cbc72486ff265a393a2e8c48d1b6a12942058e450ba249bc7238909122a23a48e28547008a51046e747098bf243443845197a32e21f2868d2d9047e1cb472547098bf2388a270c6c50cb200e421c8481094a102c49589311252242c9418993122a4dcc20d935f09861c248e2929309c2187c3e685a921a1) (ReplayFast.packedGroup 6 0x4a9c219470f89521c3a3eac4770fa93e7e3ec847c9f0f05dc7bfc5e309ae12242a38e8126fa54344a74e7f8906177c73f4f798aaa4d1a337c4b9054f01ec8fb926c83e3102c153411d83e219bc08e4f7782ba49827aec15d24b12a36122848915193d363b193e09e371c4c9ef4ec98dda4aea733c5b724d51ba601c86e89cbf0ed472ac7d70701382e09f90ed23e536f60418f149acf49fc065400380064e3a67cc23124da0b02676d50f043d33ae38a83dd104933a61a6891699cb1e248af865099c3020c7c44cdd89ae178460e4ccd85060a1c80e4ccb8dce0b0a664ccc71dc6136474b4cc789b6135c74e4cc3a5f6406a65dc2eb242d32361ed82c899170f6c9ca4c7d9062317a630c82f106a318262cd0232086137c7c34c539dba012c7414c0f806e303a5fbcbf71d91303e8cb806297ef189c3158eca89bb0bac26e4bf58912499238cc719047a17e231ec5650c792e4e98084a6969f200494a4b4b82d2442252ac491293528d60ab9432930709dc8ed498181b614f49fb93d092fb0c2c0a188af11bd256e43286ab0f7908e611c802e92af20f451f493d83664cca48bc30926320932455c34f015a0c32447c79b0c1a545243ec48129b11d6e020831504451bee0418d8c81cb038c07280788c33186485185cd211918662e785d9210913262ea90a5210e179484f411d8d921862074c34126e902e6074811d01721322373d0f707b601e2266c4b3292103ae26680eb01451b7e3c287be8603223c0428cb5111e02441808cce8cdb11ac87b4301911e0a3c67c8301199609f433686fb19750c0667c8cd3051e0bf443e93a90eb61144029830113a21b7c0208173197a32ec90986e719d51d6e391875b19fa0cac19c8335066e4ce43b087551122336432c872f1a021ef441283fb1916323c41b8c589123014c2598430911f32bc147830319f11bee0af888e8cdb0a3c373828f19d647cc43f90e90cda1bec65e466d890e0a3c17f82fd02220fec14a83ad0cda1f8c6758cbd25de3402447c2ff05fa0fec14a83aa8dcf0a54373487d85220964321801690df20347bf47b9848a2a323d4c49922151d9e14d86e68607058c9f7430180b60c04181840d287903560a780d48e671b1c24a93268e130bfc17e82930e1119b617f82fd052a19b2165c2cb05ed1c261fd83aa8df70bfc1818187029a0482373c2ff05fa20340b383b28dbf0bfc18192988d3325e446e46978cf21c7234ac49502da20342aa859a8b3b1bec328428f9986024c1478cb50112330a147cccf0d2a0a3c67c92c709320a5c008803d00d642b46698cbb19fa1024240849f0d8a48fc0ab8ceb197a167492946959986023c657428f8da6333c34a8ccb0eca1d5418082fd051e00fc301864904451a5666786d30eca1d540f9827f19a61944317923f0526154417e8bf70eaa0cac3b38339020a32ec27b8b4f015a307a301c28f007e180a33bc4391cb119b640183ac8c0709646b345d7a27e334a2ceccd3088a339229fc49525390a96222911683d71de44704195853e28d206ac55b28a902c605881eb009a0de2058c1eb016203540ca82a51b0635dc313844700a612cc2068485093e1afc37f805b08aa35f43018431283217b432a9471125624c48e1890b132621bc87793a31f6e1a5c34a827512b600c415182430a6a086c0178b63016a19b2152c08f03d509be1378445089638aa137ce25088e39520cac0d503d602c4047948f090a1afc6bb8caf1b02360c2048627088e4884495892912164ae487284171ade35cc26881950b3a35fa06ac1eb090a127c058808f04de35dc6be84090bda111425f892901aa35fca03950b1add03566be8445093e12142f684bf1256242c8728d73195e0352137c0b103d6023c6bb8d81081209bc6bf82a5086e2ba46be42a58966121424f86bf0a7e13ec2eb426f9b0235dc2048caf090a127c35f8d7d088a4d1449e892925720a946b741eb809a38cc0588d7b04de388ca038dcf025e00dc72181eb1c8a151c740895711063f920f5c1eb006e124c66f86bf01aa37f4144862f23a909be723849309661afc711823f086e14fc27d86771c8a09bca334677881212a42ebd10d25e109be02984b31c4608fc21b84310caa14fc27d84091c8e12a42498cdf0d7e390c2eb94b91b9e0a946fe94a904dd18f604e837f29e503560b68053291e09648ee828d062a09c431e84eb0ffa0352152d48f02aa507c87c82a48cdb12cc9eb853e8c8b223c92f4615a4d6166a2fcc6150ced142e3c8876889c31ee41b9415387be2d8a058c0b124ce054c0478d6c86f3023c6bc4153893e054c0478fe126924d121bbc13b1dc502c60588d7b1c4607aea33823e816302c46da8d7b1c4637f41bc887d121a3c6c72140b182a61afc0268db51af638cc6718cdf1c4600cc2598053081208fc21b853f086219b41bc887910fa224448683771c8a29549138e470c36142c2a48e43016203dc0f58dce86ef36d40268e3306f221f444880530966388c11f8437086219b429f81390066337c67181072292390c07b81eb06ee373a1bcc13900663f921bbc25902b6260c5a4864522290a9602984b3051a14fc21a869f0dcd09a698c830882a7122c91e40b1a45a0d1c15c807e809b02c42a8804c81f3177c25f404d8002379c07c8def088219646b884871bc600dc0a98001083e379c6b88de3009a)) (q (ReplayFast.packedGroup 6 0x23825cfcbaf20492dfe341868d0d222dfc6108c2b186a2f2420981c321760fcc7ed4b6b87e2100c0cf839707320e0c1cd8bbb173a01845cb8b8908262e845cf82f516d52e7e1668061172e2e7471686d717522ec429b8b9e974301845c4841317792e7e7ea82f505da4a0c5b64b8997362e845c48b9f0a6e3fa4346870328c24d825dec2812056024482e4bbb8b2e067c5dd81f317792eee2cb819f17ca2eec1438e6097c73e148098e1096df2f8c70a43f18f0e0d8c1f8440386c62dbc3c383f1a5de1efa05ac3fb06c6041405a83f107320e0c17e8ef7080632c40f3440386862fa45fe923c834b06942014bfda50e068c25b92dc97cb0fec1b18105062a165c7004be3812239125f0cbe1188a15dc6214be18af615e46204bc19aa602446884bbf800a18bc892857d1bed2e066a09021273a19bc39c4b6f8b2e0e5c1cc839b06c62dbc5c08ba5021a2dd41fd8e1497032dbc5c04bbd851240425ddc28120912e061b18b8102192ede0408f2e973b32645ce4b81872e0e641b18b81257a01925c0c19f16f70fec1b1810b062a2f025b7d2f10b2e067c1cb839907060e6c1b182cd254207840ea810b01820c54513806516de2f8416e93bf16d92dbe5ba8b7b16de2eec5db8bbf21462ef25bdcc0317fa2fec8518c0096eb48845ba92e718592dd62bd857918392dbe6e9811316f22dfc5bd90a317012db65ba8b6f0af215d45b64b7597c62f942bb8b7497c333345f052f186c64bbe1ff810c97c33c141428ec696df2f845b752e78aee308a96bd2d71dae3ae40498ef2a5af4b5c7e980911fcd4a56046808f1a8911ee23d94249dff517ca318efe9dd709ec5e04d139dd63b92679cfdd02723e4a5dcc2791781165e5d5839907364fd42cb45a586c6031408442379a12343c0498d12833f08dc0cf839b072e0e6495081e103aa0fcc181929503ce1e9467985a517720184658423786c608dc1fd810ca5bb0d0ca49423787360e5c96c846f07320e0c1b193ef0216030405a92dd250e014411b52dd88de4b248924eab9d3a3e740488f88846f0cec1a182369d373a6c7558efca5af023496b52d988c611d437e423780b608dc87b52d7811e40e2964c05100f14a5623792952816171295ec0c102152ebe0489056974f07844348404973b2ebc5ce8575174d0dee1e1837aa577169c1e5924a8037285400d802e94132824505802ea56311aca1a51679ae2404c7c28fce9fd32e6c41d8b9e9fab1dbc3bd8b9e9e77082c35382609e57459c5d6c35b045209325b9c2cf24c92dc61ad8c8696d72dac5b8869116e52dc65d6869316e132966528f2b010e022c7f44f2b9ea2024c7954ca59faa3cec044903c96d72dac5c84c9f807e019264ccc990aee15e464f4c99993215ec6524e879d0e3bca956ce15253336740458e4497c32f842bd8be4a14714b441d90a2a52b118423285c4a5270b0495682c28c330f440d144c98c321322943c1d502414a0e5d88b81170e07dc9324e7180ae12c4a96499f892e267a5b2cebb1ce22d9275dcf2b1ce23aea935c46308e61652932c229060d44660268de49def35ac6bd80891ae12fa6513812703aa2fa409049978b56265a656cbf71dc92e5e5c58b970aea2e3a5f5d16723a12fa6236949282430f440904be78b36182a5ecc6ed0c912eae0f092a0833f1e841e981e6824304840cf4ba583c204325b5cb6b0d1e2e525b4cb6917b12e8e1b1810a96d32da434186910d1a2faa5b4cb690d0e1a2c5f44b6997ce1a4c6564121a23204825b3c57b0af22bea5b2c0891ded16965b285a5174616ac5d545a58b4e16945d24b6596ce2d942d18b68a47b014415b80769d0f3b5c0458e8699c3338478c5237a46e3d069a780911e8148de7689021010a3cd2913c48f09263b8a910cb7b170215d45bc423386c60412117c233045d480e24294c4a38b150c2e691c4a3c3123c96b51dd8e2a0b0a8edc6cf08f947563f59202a38b04fc24380330872137c9be51c389121ba2234c52908d108be117802e8fb31f644114e0982da38228cbc8c909a2243491d518b8d82503a871c40909124a8a7d5c23105913c9e02d84b921c51ba609a86e89e43119c98b417b9e4e3eac0bd8f20a2f70dac594515f8ee632848a4d2c9134d44fe2db92be8ebb1d8c3ae856688b300ec22c50ef8e9e43ba899c7630ea213ba88bc0e3221316e40d150ef8eba1942876d4a51c5543ae34890d183f63812538c16914e142a619d832d04bd258e92f8963235d129e21d84a694e3126414f8a709ffb1a3c0fd8956991708a416b824e8fe308c4645473f8fe21cfc3fa43ef8d464d721f5c2fd06c20d1a18ec3ef063a0faa617c84f19d5309e29b932a984b1dcc8c58ca08c33167c2ea8618978344cc7fe4bb9977230945dd85ab185d2ee66138bb90b462f02613c5a50b4e309a852c4892701318641b8c60981f12346074b4f892a2d3a49ec35512790a9624082a4800306ac000509f892243aa43ec44510f9405e20590168b5f12242d7508d890a5482843c4892579404e04890129f0b02447c2466b84aa19aa475c48311d51336a4784cc82e30ee40b8501d88164a0a6a1c4891a853de62fd8f78a03709dca1f411d8c7e04724adc36b12b51c260b1870891571dfc455500d896e52627d9c489244d399e0778e669a630a3c6984d69860235a24c8c4a91321080601c82008867) (q (ReplayFast.packedGroup 6 0x6061e191b7030222d447a4c3584520b541244c339036061c00e80768f93150c254930c8c1f1dd43e4860f0e9530c617390f6985b158409149218f960dea48cc3670462097a464cbe31ae91f361b38b7e8ce71b9c0d146318552535a02bc0570ce610c22d0c2ab123115ae12284471fd9130e21c8481093e00ec20482ab20361b1448c8983238e232446688c70cb618c44868931131a4dcc25f870d098615ac2d087cd124130ae01b81370a8e4df2614c4552795308e17c83bd21962fea44cc51d01ba182430081ab0ad22262610c357183f06c49994c1d8a5206fc9954c198f9646dc92f88e0982b0d5c3b881b3190a304e8aa91a4981b06fc0558535107a4cac192931298070dac3de4c0187a62fba5ffc7710982262a076c3db01d92ff61ed94ee97f71de418444e7898202b42734bed8f0a3ac25f4c8ab22aa2f6a5f2c527139b037407f49978b560f2c4cb924b128a27325e7c78706ca0c6a5dac76f0a7a1eca380c77d03f6422c12644e58eee0c2c46f88751272270c27287470fdd115e0b793ee884b13f422e845708b610fc2e98bb512ba16b43809397260210925dac43f08ae24bc9cb4baf851e334a5d0c3011aa10ce62c484ee851f0a3c19c47658d8a129449347098d7e12b4493428f99be0a3c6678709199e2fb41474761891a09f4a3a46d18caa3eda301c1d900f10cd65d086d10c060cd46b48765175e1d823b2c6031ad20cd43b282811a151d9619a827f1ad11d8613f8d3c8c071b443018d688da31b4c19c4335866a0ce22ebc053096654aa2c8c3011ac1161625b85fb032247e219acbe517422ed45e783350b0a334c02685910872337a2c8c00923ae1c2468545859ac2352c69d85d723ad0cd65d08bb517d21cc4369805b066a1d943b0875505fe0bf420684b324ee0bb417386d1075a0eac40785910b092fe6259805327961a9421a4be59742180e5f48603179e2ed45f28cd317db00246574be99742337c5d793a919a608fc6574be5816234c25f0c68521a12ed666f8ba1175e2ed25e7c33519f92f265e78bed106620f441f8ca8978b08ac48b4bbf8a9a260a5dec6f5105e2b725d0ccdf199e2e840458cb49743337c18086d317412eee47e831c976347f41714bab8af21fba5d4c687165d2dd62e69302866b0cd4394872117510ce61808cde866b337c5d587650ec20cdc19a832b06720a3c18084850da61cf45d88bb525fa12e4856906d0576209c02981870cf21c7435e8d01267233c466c947f197a1764205844116e92ed665a8085195d2ec65d583010da61cf45d7c709051d2eae393871f1753333c66f808b196a2e860028cd296eb15349814b6d999e337c0488cae8b7f10fc25f45978b7e0f7c07788270ebe145211bc3c701b6238a060c5e50bd23f6205ac363021a02d41cb839906c608dc2be80650182450a11bc3fb016a0d8c0858315046e1abc1314237a7ea0fec2cb8bab072e0e641cd8ba11afe2dd411b8b6c97430e6c1cc83971756165c1fd93f506c6042c18a8b6f16ea2db416e827d1bed08de16e8d74846708cc11b4b9f84f60a047684b9d881e118c2cc84f6972f2e5c7488f731e252e5e5cb8e7b01123a625cbcf73011e3c5a5c4c7e1162d2e1e9348650970b1cec3218738970329c40874b7f879e0bb42024b7d86b614c434987b293831a4c8b4489f834a3bda1bbc9c11d660ddc74b47ad913e1eb47568e9d025a3ae25bdc06122392dde7538ee3026a3a5a5b8c005224902d69fa80b488074c2416243f181223622119d2951a5a0244699419fa1da52949d340b5846603041f8819f072e0e6403284031aee3bdc05a8004880708cc0608397073201945b8831507e2067c1cd81e107f62dd45ce8b7b224a2ddc20180050dae3b9a5bbcd171a1a18bc6884b71846603041f88597072e0e640328d7e95fb3c14771862f1d8d08ce1b1823302111eb63d68ea31d211eb609d81311d1d100e16e82d316da100c1e7823103cd100e5f08b86846708cc0cf839707320e6c1b181e107f60ffc2018b9d16ea0bf413d8bbf1701100e1fd823307e2165c20187ad0afa2dc23d6c27b1dad100e1ff81d507f607841f884030b2e0e5c1cc838307361eb47718f0724fe3bf46638c6f181a2e8460f47ad80ca01ac008846100f24ab2119c3f10806165c0cf839707320e6c1b1823303c207543d68b751cc11eb61f983fb072e0e641c1839b16ee15f4032806b06360054008846108ca1e1c0938079170a2bf45ce8b7d0f5a2dfc5c4857b0aee32025c4cc710af231aa5bfc41316fd2e1681f827720292dfe25e8c4f178a044c6ec4b7da73a41725bbcd171e0a3b9c7508edb03ce137c16e82d316da08c45f08b8495fb2bf48244b7184f609fc7fd4b6b8846407a4e0c9c11f2204e47ed49c1827a04fc7b847ad972e104c5c443f197560fc22fbc9a70f650fc61cc839707362dac5ba83f108060e0c3d68c131866307c5ff8c3118522df441d87770a62070c25e88e10bee259c4e047ad87320e5c1cd8b6b16ea0fc4201838306c60bf45bf8c1116ee2fe46068c19182e1f2c3bd883b0a5a1fbc4de89b7135223bc3d68b7106f61a045e38bb5182a0f4485d4b7f87320e5c1cd8b6b16ea0fc42cb838306c60bf45bf8ba108262e7c1fd8fdb011e415a5cfc597173d25969b089650bed2e865ba8c1d18462fec610853710761dd49b089a9137a) (ReplayFast.packedGroup 6 0x399c63993251def19fc39e4717861602a41d48b988d4f31741708bdf05b230fc16f8c1b07aa039411882cd0d4e269c46c871704c207cc106820b1912312c4bec77d06111c5e35a86af1922322441e876f19260e94625830903e6097a353cc5d05c22f7c16c8c3f05be306c1ea80e51772320c41682cd0e2e1ad435786a71922323c41e8c93072631344be83a5189525f633f8c890dea18344be8eeb98e6162487f93b892fb1dbc3d981ab264a2d5c0ee81d717322f0c08986f9015e25f446e88df09ae25c44578637028207cc02f82a08e2f31741708bdf05b230fc16f8c1b07aa039441682cd0046324441e8c930dea1cf21eac34907a9039607288ff1352236c62e82d9187e0b845ef823105be306c166871716ae3bac198832d06c20dbc6258c9127aa14ac9978c8318e614a463c8e67098a14440f1940105813bae763823104c2082c7754ec78cfe1ad43578c9119121dbc3d7471785b230fc1708bdf04620b7c60d82cd06da1c5c7634eeb98961c5e38b8c9122ee1ad4649826103e62fea76dc3a3074a2e644908c929d8f312c105825e8e2f3284163867f03e60982072cc5d05b230fc1708bdf05be306c0d58ec706da0f5475c80e518990f561a583571896324410586b509b903961708bdf06da0b6461f823105be306c16683d507160e4416182c118962e6438b834b183e03945e19147030e0e02763cc5d05b230fc1708bdf04620b7c60d82cd03562d5c1aa8eb9189a0f541c982c30582324c389889107160e443168c4b1732078c1c080a9032206343af8d690a2a451c46f8c7906de21cc2348c909d730ee41f449d385b20eec1f6464d8d6a0122279c3e511fe236c18586f9014a31cc2c4864c847314a427984c518f1030e1358c4c816f0d4457b8af3265e321c29d852118e62d5c63c89d30d9a1e9407384c5018602dc953834704724bda759c3bb07cd3ab66488c4b1ffa324c0fd876f06b60c2446c88fd1d5a306c1c983a9189a2e641dc82e103820f92756cc910d1e312c0fd835b0ede0c2446e88c105b60942753c6a307de1d443294bfd844e08a45fe8c3e9d470d2c0248c4a9d370e4c62642ef859e0bba4adc78312b526ae1a9860d045607ec3be830911ae23744ba8971118226ac33086370c6a092461a86bf094a122c16d923129461b8274cc22b0d160932748ce8d028622bc47a4e7b8f3a0ca44a285049bab3da409c8eac828b050c09c8144986f3a6c09c8c368303044c0c04da9a55601fa5e2c1fb178935a61a782e49ac315ec7b44d51815e02ac4ef4d4b93f6280c0fd8a14825b463409c812d1d6534f63be8d3b83f6245a096c12d1d4d34ce3cd822d046d32f63b991889953036c9fb4c0ba43245bc07e423d8f4608f41a34c078d5a11325dcc83f10820b846498c9122ee2f7a450c3bb04520d4c95444eb89d613b44504a7b80761b0413f90ce83ff00ec0ff49599dd62ee44d18eca92671c1482546eb980e302a139c2731b9d18ee401831505365012225c23117f9106e14d92d284e709cc0478dc484e734ec13982951a6509ce09581391b52112c6e98d3b1a9618ec139841b01221cb46e4441b9b9600dc30d84871bae111c20d86eb12660c64a4a8d329267256432746eb9222233431f8dc7012237241fd87230762376c34fc37504fa427231dcdcb006e09cc30d8487197e32f440487fb1006377434f87690c76375c223841b121a02444968dc9114634f234fccbf197a31c402d89331b9a12cc02986eb099610bc21a869f08a924ce4018ddd0bca372c30d849b08723f2c20d42739b9609cc01b8d33197a3d3c3978723292a1cb46e38ddd1bb60c446eb85e5099a111c7eb8dcc84e7121c65e88031bba179413980911b920fec3918ddb093e1b146e584091266078c067819106225214266930308723732499ccbd020613346e88f011b9909ce69988030ff61f8c1fd872304e6371c18a934d2222521c1c042739bb61b146ee849f07f613442f2848703e609f40f6827303d2078c9db8191290a3754986881314f509ce1fd8cbd1ea6040c1d584cd1ba20dd46e68273087e24ca4accf4f1a65112e09c8da9025635440488dc9195202446e4844b0e5e3772225cdd7012237246e8844b090e25642688dcb006e4dcc391890d21b2376a4accdd7012237246e885eb08961254243909b1baa4e5c4958931121625646b08dcb006e49c420c82911b8d35866eb8dd10f561f8c42188131a7b1c8c6ed4139827204cc6e28dcf1a7a3546699872d1951352e0428d8c9a7b04cc68581391b8a04ac69e880d26e237546a583fb052a0ed49d7872f0e46455c59f8ddd1bb6204c0308c0a9a9734cc6e74d3d9b9e34ee6548d3381223722654cca91bb1345e2ff945c9a1704fc0998dd2995726349194ca98012372a631c7a50f4610b261dcca9195620f46314c398ebe1d3c3ef925c986f3e9409b8f6698130cc419681a68df302bc18546eb8dd61be423e4c07986e30244178c06986f20dc4198c36981730ec605883d1871340688980cc99fb112c2ef947099e30a4c0344cdf86be0d9c1104cd9853e331a666cc71053e4b62663c463003201a265acc7105364b62657c351184932663c584ee990b11d423987e115c22c5c417878715b131c63fd8809162d31be4a692308b4309dc2d04c4f89324b8a622c33b065a099a621c5bb27c5310611687051335)))) (q (q (ReplayFast.packedGroup 6 0x32840f98c730cfe1a243c786f109e5080e1b8879f01c2312c0b88c1b190631740618bdf06a603945d781ab040e0c7447f88db117e08243c086530cfe0ea40f28bfd04060922104cc5d06a6324c5fd820383f6080c6444207905a20fc5dc42038f061aac32940e182e2306c6418c5d01862f7c1a980e503562bdc5798203063a23fc47e89a9117e25b41078c9101c231cc10380bd173215dc1d2838b0412324a103cbcf074607cc84a87870f3e0d8c62e80c317be0d4c0728baf0ca6042c33f80bd04922ff40f240e186c63d4c0628215040e0382107cc870f8231cc64482171ea50826626877711c105c66418c5d02e2080e416883f1082324c8df8c9082e331740618bdf06a603940d5831d11fe236c45f8171189607d485882c706123224648876b0ca619fc34e82490456323a0b8c0e518ba06ac18e88fd115a320c0b880a5017a03145cc8c7300c215dc0a34171818631745ef8353190603940d5831d11fe26a40b88c910f0e22fc5e781f30ca619fc61a8249187e08ac7538c8e82e30d8c5ef8af715e6321c3e08c7319123d4c06280ed8412086407040c381ca31740d58af715e60f5460d870319220d5c0618c83108205c462580ed03d20c7447f89a9190e31cc7a980c50406083c766417190820d5c3b9831d11fe236c4d490b10616321c3d88c89014a31cc290878f222a31e2076c703192231741ea8c1b035603b41d380bd1926516464486d7071a05c462640ed8e06324462e80c3190621041ab80e503562d5c29d831d11fe0e9c4d484711925030e3818c9107aa306c0728c5d035609b464480c303ba074c5ab8bc301b60ef41ab83e511fe236c44d90b1189603b411c930b074e324a11cc53518e61e4c2c5823881db029406380fd0a6a31ca061c52b04da31743818c9106ae0f5460d80e5175e06ac5cc8c9f00c2030c18e83e5107a0edc19283bb077a0ee46498c3f1786313417581d71a1e2d5c1c78c4b197a02a43d58e951db2513c10e40c383e632241ab8af715e623fc47d890111fa236c4d488ef11a222b4858828b18961b4c36b83610406083c649885d01864ee43ab87c50fae3134135837b187e2f0c11880ec8187322436b8c930ede31cc06186270f66135c26d814681873b44175838f018630fa295c703192209b4644876f07aa306c0728c5d03563af46258ec70f261e346398c93107a1b5c18e88ff11fa26a44b6852b0fea2d5c2bd86a69d8f3af462583610e0632441ea8c1b01ca31740d5831b014a057c5cc80611d8e31341c78c93107a0c7447f88fd113622b476581470af631ca763c3d518363af462583610636057c5cc8061014a1c0c648826d19121dbc62e835701ca06ac1dc83e511fe23f44d4889b115a3b2c0a08c7302262f0c0eb8b57264a19fc3408c8f046a099275ec26d191231743818c9106ae0f5460d80e5035642c40fe88d911fa0f941dd83bd187e2f0c17581d303ae2e645ab806101523af492c8f7a84db31743818c9106ae03940d58f0511fe236c789826d18961dcc18580a50d5e3b1c0ee81d316ae2f0c8d28c730f1e162c7a6823926163b246494ec798ba09b4625870319221dcc1ab80e507aa306c78288ff11b60c2c5cc80af18e6029447e88ad03560ed476384f09d9b0db4070c0e1021509b63818c9118ba0f5460d80e51e0a23fc46d8f1311fa22b444d89a906ae06aca2c80a502be2e64030814702823b2c63987710af6324c1c78c4d02262f0c0eb8b57264a19fc376826c9d9731741ab81ab1ea62d5c0f184691703399c63c426d983606ac78288fd115a5164052836111fe236c789815f173201840a381410a8e2e0460d85c91e0a23fc46d8f131d962bd426e8c3f1dfe09fc78587ab04da3c3c2fe8f0908523be2765caf51d8a3b2c75e8e050f5642dc3948ecd1d863c5e24f92029e2707cc10882c718953b1e2b4858d0b122e6463980610ee2051c37c8ec69e0b0d5c0d5831d07ca20b441e83bb192630fc35786ed05d61cf2763cc4b1d470294a2c47038e06218c0114e9b8fae3132381c3d501ca06ac8bb8c8318363174649883f063a23fc47e88db12da1c0c5af8c888e0720fc85887030dae312c626873f0af20e345cc4bb9a1ae324a38bc77906964cfc38b44f3a422323a1eac0e518ba06ac17883d5190613cc64883571082387c43583a51896193447f88db13523b1c9978c870a4231cc63c878b098a0bc413181f3254a029427a464d9d723a6a279c3d519060bc40728c5d035645dc35a8c93107e3a8c3268c4b063a23fc46d8bfb03e6098a1eacc5d07aa0d2c1ab8c4b09e632421eac2f101ca31740d583d51896082c1d28c9309e6324441e8e1f0bfe2ee46398f0516ae07740eb8b991e0f2f0c61088fb071623bc4908c4c9e0b20f429585351362410c8ae857b1d722e6460ec39118992ee662e8f5316ae0e2c1d18c4d1732078c1dc8e67183a31e2279c86315990f561ea87790ee6324c8bb8c9087ab0bc40728c5d03560f5464984f3105a218c2ff831d192223fc46d89a9061602945dc8f0189e231ca5dcc52b0e2f1be45ab86a783ba2e62279ce1f107a008c64843d590ba1bd41d48393173231341dc84f281cb317416f8c1b05c22f7c16c8c3f07aa03944168bb919061a9c1b08c4b06da2d5c1b78c910ee620f464986f50e2e23644d388df10e60b340d583a91732078c054846918f2) (q (ReplayFast.packedGroup 6 0x50c63c850f0a22167c20f92c1191e03b45e180e5190614bc2ba883f0be503b63c38c4b0f0a31cc3c08c93267e236447e834f0ea20ef41f282d507de30fa064c0bb18ba2d5c06481c5178606cc07641c58f0e312c3c28c730f02324c99f88df1272235c89180ad0ed61d4c0e281cb1906081e0728c790a3a130406e85012792167c2b48604838b1e1c625878518e61e04649933f11be21cc3a9814318f20394641852f040e3fba0a1c51d01ba2f6a072c0ef101503263c38c4b0f0a31cc5ab8781192602ec62e933f11b223f43a781ab01da2f0c06481d301ca320c103831c819306ac6258c7316ae324c62e933f11b223f446f88af069e02b45cc857b028604448b18c4d07720322076c78718961e14639878119264cfc46f8873069e02b406d80fa819303941f240bb8f0e312c5ab834f0f0a31cc056878319121e0464989491ad2237446080230d462f7c64781fb26d1026e05d809b0752324a04dc09b0192312c05d8c9118ba03b460e411988f22f0a076c83d194226c48ae89a712da2694477895706ae30943b9827507721f2c4b783e922be1b040db82d91152306204dcc910192312c3b980bb016e31741ab83910752313464987cb107a026c7568c89045e23fc47e88db12da0c240e287ec813731741d48c93107a0e4462687cb077219fc3b982f9025617241ab879717be03b446b88d910ea23bc47e89a713863a3475c932f03d61fb42a3848f0da6083c644861d10ee134c04d857f129e43140db8118841f083408741c58da619fc0f98629021e3222076c391189a0ea46498bdf01da31743b9835706160294780877318ba0d5c18580a517be1c5c8d28b5706da317410c934b18f22f0c28d81b7261503b662e883d0ee60d5c2b4816d0b1607ac63989bd11b626a48d2932f16ae146c10140c9874602ee05b8c9118ba032464980ed189620f43b68b9906ae07143d787b101762d5c606852918e631e47338f06817719fc3b68363042a32243c882170de2083c3258f53136e0e2c3b18c7311de313405d8edb178508563e0868117be323c17882351e75071641e876d17320d5c4d389b112da457460f8bc3042a2d5c0eb80e30b4a071210ac83d06ae26c48ae81bf07d20ee41c58c4c841f085c7a981c598e60e2c2bd88e1189903b66488c5d0192324c41e876d173202dc1ab81c50f5e30944d880a5015245745ab8c1f01da2f0a0e2cc9117320324649833518ba20f43b683570cfe083c5e182151912071446c88fd045e2f7c178922a845f0d5c3448c8f1e3630fc16a8eb2838b0c240f981c4842b0c146488c5d107a1db405b83571d5a1a045ef8c8f0f4608d4117932f134e236410a830a845f20f43b68357042a0c2c46c88fd045e2d5c6068529170231ca117c0e306da0d1c22583b7187e0b641f34215814a02a45ab81d706da4d2a107c67f19222e640648c93060a317441e876d06ae308447f88db06120c2c0f980a916ae07146448ead0d022f7c64782f106da511a0e2c67f0de2043a076c1d7020d032605b885d0dea3bac6488c5d016e0e94625877317320d5c37c88d911fa269c1c98c4d077203b465080c90f6503b637a885d06ae19fc0e083e5059a1cf2064cc4d07720e94625877317320d5c37c88d911fa237c45788dd12e2235c47780af0dea21743d580c9178606c41bd811307ca1d143e2814302820b342b484d700be203c150878903e618dc64440c98a3631e429a8b5703ae546205dc5350a362d5c63c85b7215d02de0648c1b016e312c1d280c91836324405b8c4b0176269c4b68c5d19062104649876d07160e8c6268b990af22382064cc91016e312c05d89b122ba269c4b688ad18ba320c42083570192324c3b680ed17320e3462683b90f960f9c13d87ec81db07142bc831d0e7e0b6c14386d717be051c7518c8881930e9c5cc81c505be0c7205dcc5d190621041ab8af715e6321c63980ed16ae14ec0e587b10f6a1dbc33f8c89041e2f7ca2c8361042202ec064822f04c9083e1ab87b10ede32243b68c930f6a19fc3a1879305fa1e5c3448c8f0f463c6c3098c3f1d922f4c10b80dd183631e4262826b1d361da2076cc5d06ae320c4208c8718e62bdc57983631ea603141078bdf0f8203b4644420f98ba0d5c4208c8718e60314a2c8c890ede1ec42908203843231e205bcc9118ba320c4208357041e02dc6438c72816f32446418c5d1082083c997852118f2080c5ab877306ae02dc10a8bdf0432029405f830b173223640e28bba84330db407380c3021108566488ca10cfe1dcc18283571d5a1a246448c8f0f1e184c78d8c3f1d6623fc46d830903e6193a05bcc9118ba320c1018b571082083c997852118f232843b98357042a236447e81cd016d0856184830b048a029485c8bde816f3174420835707d231741dc8c4d05fe0edc1018b571082039417080b706da2f7a107cc9118ba320c1018b5710820d5c4d8915d041e2e640e28c1f063a0fa45e183b707760ee40718c3f189a0bfc07282e105be2f7c60d864d04620db44358d37068d083e4d8915d1922210410781cd0639083e64883571362457442081cd07d20ee4626839105be306a101c84106ae14ec9ea81cb135e26c4439915d064203fa0b8d15d13a503866418c5d01862f7c1a980e5035605c460d80e11896080c6488ead10821dcc644831d11fe236c4d48309190e) (ReplayFast.packedGroup 6 0x1bb43788121004211ac88387ed0e2a3834274802108d61fd45a08a77168a3d0416f883100f22b6458f81d90f991fd633f84e9081a1a1c3f7c4510ea9047e33f84110c9e1e449d081210e8e1bb43788655023e1c540908019004211ac79487eda1ee48da08fc67f08ea0084235871d234608c426e82bf06ce0eb41c0811f25251d5e79492368eab2bbc578882f15ed1d1e33f81210e751d161078a828e87193452e473f882200b400c93670f06193a38bc45115d91c0e345844d15d51c062268a4c8d4f1a04577461d805a00648ab8613a30a086a123c26b1525048639684e9048e357409087231abd04862068d4d0f421e7c1a287a308e611ac015865916722cf4417883710262cec56a8d5907f60e241d091ed009a0482123c2950e5a13a423a846308220064010846b081a0cd43918c710cea1bf4309864f0f06187417582f500d243dc353864b233a103412387010cb241340428f3e8e03417c0428f488c97192c59d4247881a3b7477482471d051a9e231801900d2103420886750e061a9c3808a770d0e29d2381c463003201a4206919b1a251876206819f0c391c0613e8edd08823b7a353c40d200211047ff461d852a11d4231833518e21bf4208864f0f061e4420687230cea113430e469d94ee29d43448a42848f314c36282b30cb2091a30eca6b149a2bbc54e8aed0d1207d47024613852a11d4231872d066a31c437e8723005a006430993670c39194e206819e8c3b103420886750c391936525883d14b5192e59c883d15a918762068451033e29345778aed0d1238aa309c4e9081a461417a860f88a2067c2f8cac715de20f457840c18182415c2f88fda8b8f3884712843f1c4516f62318411081e1ff4839450188e611aca2585c689d31404274853b1c9d16c63c682208b4b00842358c308a772cb46c4450188c6006403482930a0233642748feb0a76387c00280871ead161e2c580bf09e114ee83085018a02387c231801919e1140627482cd01263f7c66c85008a571e8c19f83430f420b0438e450388c60064034839d00cd1406002808b1b1d13ce3218cb489d338c42748e1f00324db46c484f31c9e14042818e73081a104433a845115da390432c8e788a07393c2748e1f004242b44f644f389e619fc2748e1f1c9e14042818da11b11145e3c984f48a0719fc727850109d2387c0d58463082200b400c802108d6103498486e721ee42b441482a3056e19f428182e705d60bb40348517043e1ab457b8a4d15da2b1c11583bf26a9145e73b800929ce3b3a281c4e90e5a387a274c4e91b1213ce231801909e51406206850120a610fc83245018872111483e44f382c6019a274c0911c9d139e57d8b0309cb103c206853b0a42279c9e38af889a712dc02d855f23b5128e19891b088f32e4c9cb447180ba156c29f444b8a8e04d473f4431829a24da20ac14d07df062c9ab43e78b26031c2cc43d5a30a4d9a1c6c49d11ed0d667318d9d215a3852192cd0b233e3e42190c85b18050c362ef8c6a85ff1574a0142ef89b63e72174c5831c4509b681682a91e9109a632782910c9109967608ec3087e3b12123c4a521f908f61b6844a84731db43e38baa846b0d643bc81f504d2091a117c0ad1ad108661b382f52371085642b9364841f2a5441e8a928413212488f4207a7b2247a101c3350f1e301c27785872419039e07380e30b8d07ae1a7877d03f61a44186870111be0c9c0e7c87301f5072e16b8de0838b0f441e7807c8377470418e41198ee24c92086c3cf05d21012076c77903ea0c2498c82ee81930d3c0548779133102ee43280bb06d61efa061c865237502ee3c387831896322405d80c917be030c87d867f0d46323c070c22b069a34f2064c0230187030c4328c5c818702ec3c18c890f0e312c3c08c9307c20d2c064886d17f602940fd8bdf0186041a064c0bb019243ec07086b517bd038646b897501c22f0c05d80c921f61e04649878718960d2c3c18c890ea607ec3518c8f0f364b04115841f18464f1c06f8c7881c302ec1f0837101c604340eb80e0819302ec1b8878718961e1463980c9014a02bc5cc80ed1786073c9a540ed8192029441687810f0e312c1a583e101761e1463983bd01da320c0dd83e911fe236c4a08209108e080c5ef40ed8f0a31cc3c38c4b019202bc5cc80a50176077408340c9905a1e1c625834b0ed60c2c46c88fd02321dac3c08c930f0e312c1a5830b10ea270c46f893911ba230441680bb06e21e0c644878518e61d543a9879f01c60324272873f03d61fbc626874707ae13a443186270c5e320c28b8c79215e4f1c2de92a7086242ec11e8bdf186a30fa064c78518e61e04649857510c6320a05dc78718960be43c18c890f0a31cc3c08c930ed61d4c57a8b57015a02ec41680ed18ba4cfc06488d711be21d40e581b3224624e46418bc301ca31e43ce851d0982037427385010a064f2430784150946150c94285b081db02ec416878718962d5c1a7878518e602b43c08c9310ce320c297857509c903261a780ad267e237c46c887311fa050c49e832118f22f0c07e80e50a5e320a05dc78718961e146398b57015a1e04649876b0ea602ec62e933f11ae237c8918939038a03b406441c58356072c0d98c83040e2f0a076c36f17be0cc43c38c4b0f0a31cc3c08c93267e237c4b3887311ae25d43c18c890ea6))) (q (ReplayFast.packedGroup 6 0x20fc4198b2697870f645924bb1907e21045a04b8197022d044208b2297330b8408a49bf8a362c22130ca5310724cf452f411584c204543cf8b9921ad045613089bf267a13a4369811f0fde04545d882610dea10444df840d0e3e42d45e18a5b0d6e2bbc59c833518e210343d28d4d08462c425e9c06f03052f0e2078357106e297c59b8a7d167a1adc3b7860d15ee18cc4b9896110ea269c8588ba10f662abc4fb853113422c1a5d8c6ed04c1045613081150fde047c52586b515b21b4c208840f081a1bb435b919915a62b1c56a876f0c1a18cc4b089a71742278c9e38acb084614948274ba186ba2ed219cc78b067109864df81150fde047c36984e9082210345d88bbb0d6a1c7c35786b7233217c4325826115b22ee45698add11aa3a243ba860d107628ac2cf8633159e25ac2da91231596108c06f85250a09098627487ef17621ad45dd826117422f065a288331681098609089bf17621fbc38f8260976326fc08a87ef023e1b4c2748411081a292c52e874313e220fc38d8a5314b21c7c3598ceb0d564edc7448a4d0e9e295c50f859f0b6a3ac43ba860d14a22764319842301be149c4b591230a0926fe08a87ef024213a4010846b137e292c5228bb114ba27c441f8a530e3e4edc5de4bb189d204843f78115137e2f043cf8bb097832914525802108d61d0c52d8841106e294c52f90bd0e3e2ef603f826c97732b645de8ae0974320f441b86f5168d26fe08a87ef09d226fc5418ba10d6a1d125d0c4e917422a5c3d08bb1866a31c25d0c8370d6a2a4a4dfc1150fde048427489bf17421ad4208840d17622b8419a871f233231c456a87051abd2e8636987a117412ec65dc8837066a1bd46388bb114ed2ee619a86f518e229f45d8c2d11a812a061ef911e937f04543f7812109d20084235871f0d6a09b403f88d512322d04420883716464edc5a3491989d22e0441e8833276e2d1246ac4e915ba2b64417883b15c24edc567426d84da0acc1558f34910f40941548f4285c701cc79a41158fde26fc5dc8bbb04ea0f840908473080e00ac206829b053e0e741c28127110e3fcc7ff8faf1d7e246438f900905561b1425282e31502280446a81152002121c474488780561fbc4df8bb917760e14239839d024e0a6c13a8121081a2ec480f8fb503da246438f902d110e19b479a4887894a1b1402582b3110e2a040898a0097631fbc4df8bb917760a7c13a836707c20484010846b1782101408683d100fe1c7c5d84bc18e3e0fcc5dd829f04ea0f8490b866d17632ec477480831e912ec680d82ab17612eee35792d89773048400c83a1032a0cd46388bc11a812e865d08c709757118c00c8069224926fe0168019137e0cd437a86ed1486295c10f839b148e07f45d4cd3918e12e661958c70937f1fbc08f812109d210442068a5d0e3e26fc52d882f1076297c52983d3104a20a49db87c50fba167c2da8a1f1492294417d80df17320cbc1a4836906be19f44ec8a4714b214a490c89a51a660b0c5224b99a37206ac0ef818113f526fe3f78a5d023e1b4c23a84630d461aac52c86fd14ae18343ba863312e226fc1b5839d070a27ec52487cb0fe615ec36f8a4e972720ec5674b81907a20fc58f4a1793e620f44f147ef823e38aa336c0210cd91fb60cf8ac684c30f7490b411f824219fc08f87ed04c21bd437687ef082200b400c840d16722cbc53b867523221c4c52d821f152607dc1678ff28fdf098419a811f0cfe048450b868f0fde1e846384b578e2219d23f7c6ed0dea0cd42748b2d106e2bcc3f78a5909ba4ac439d44dd86ce00b400c839b04461372596c411081a2cf48c88a5e95e710442068ad52322292a50bc6ed066a2cac3f7c7a318e109863f6811f0cfe13a4208840d04c2285c33a871115e61fbc3488693165d2bce206867f0822048408f87ed04c2285c33a87130de22bcc5498a77059e407c81084412a262bba579c40d0cfe104408f87ed04c2285c33a871109d21a4c3f74a17881a2ce434786931656301c57642618fda047c33f812109d22bcc59c864b167629643d5882f10760d9c59e8b1b2372077c50b826127de1bc453a80611dc10986274867f0fda2bcc08f8b39167620bc59e87a114b2192c19a8121196a098439d4af388221034579867495eb10442068b2b2322295a579c411081a46443888a5b14ba20bc52f47ed8cfe104420687ed0cf20cbc3e14a15803200ac0698aff154e285419280af1d2d27c652e883314bd1fb63cf833518e219fc08f84e916761fb459e883312922b523f6c11f16761e7c19a867f0242008423589f115aa256c6018ccd0e9e30bc3f649f1a2ae2aa43bc84e90032103c015840d069620fc58d90fb15b627c40688b01234a02b446f8f8310e60f8c0a18b0f133316d4286493d8f4224e63e98b1690172b643408ad2823f047c33f840d10161134353491f953a23de1a58bfa91532ccc3418af08eaf29dc3408a7284c3048400c836704c201ec3ab486788ea11ac42dc21906ce2dfc38e46a78d4e2ea457546a78d061a9a405c0231015211e571868315fd202e08f867f081a202c3428702901719fc52b86832a26293208fc67f024213a42318019004211ac37886ed023e1cfc034880b14ba296c4178a5f0e7648dc38a90f6901719fc20687f5889a1d1a3e6c0ad1ef91d1e344868b15dd047e08f8747230a) (q (ReplayFast.packedGroup 6 0x1e04358822306961df4716895114ce45dc5218c0d200a0c2424786c111ae1b844778985240a43a49c6495188c60064421c0690b791ac620886490ca21ac49e946d98f02030440787d3060a0e9c55783a914fa00b43d384e90822006442189cf1c5a45dc4a8936714be47d432881f502ae2cdc7d790050db24e324aac7810182203c01683a90fa613a42318019107229f4716917726ce01a48fa4305822a03042748a07173a2ee450c8305107e20e450d8a1d0f021f4c407430597722864182927f14050c165088bb914322e7408a80c108ea118c00c840f08d600ac1828bbd13aa032c60d8a1b0f0213dc4078a0d21ce1f5c05683ab1f2a3e447b08275091e151c2c089550d82261a60dc305177228645ce8115140e03042748411081e1f8c4198a1d075e38b47f887eb0f0a3e440568a0c977b2ee450c8b9d018213a4016801921f621647588a1b0f0638b435a87eb0442352c8024bb9973a045450380c109d211cc0168019004211ac0158357107a210441b8a1b14222874425933d217a1f4c71691810f161e3403f8a01024627e400d80d314062ee40dec1b703792ee61dd8463003206ac033922705b201cc1f28e831e3e3d0c78a88ff0a8e236c8588e0a973b045450384e90822103c5ab8b9d143220dc50e8ba98f422dda5cec115140e2d5c5ccc411081e1e7c5bbc3350ff92d5e274847308c60064207802b1436166c41e8a1917da49fc3c28a15819613d24adc4730f0a2e723c3cd250ff916c601680190f1216c22ded1f50b7919ae12c93d28993118c00c8066822b140c2648115018213a42398019005619ac3c38b7f06d20d7c4ad839d070a0e7c09380cb025a286c50c882f12d628724adc1150f0e2dfc1af836906660304264866b066a13a43f78a7712b629e44178a7d12d71c5439c495b88220064207802b12b51e1e010846b21ee1e1a4adc3a10ffa27fc06583768f0f045491b866b804211ac176863da1ee227a264c115004211ac1b58b7f04a343dc281889e822b140c26480c104a20bcc01681150d56006435a912e89930fec6638e0d099235da128c0c11c5a0cd4274866b198e09441fd87ef0c7a1e1a3f7cb9f1c591e1e1f98cc7018213a42088019081e00ac53b8a6f13fe20d441d8a7d14f21e8499487d307361ff4799880f02421e2c069466b85e6030408a84e90e7219ac3018503246d19ae015839d08e60e14093839f072e0fcc179833508c6006401086430b3219b43d087150a06048415080cb0cd642aa08ac0c1022a0fec39e466d9436286441d8a1084a30fec1ce83a103be2e7c53b8a79107629ba08ac0c11292045439e839d073238b4281802108d60bb417a90f704a24f4c8fa8a77148629cc347919c822b030471689490a0600b400c866d05e60bd41288115043e47d453b8a430d1e29ca336c0c10e7904568358ee5022a0a044ff46418b722cfa08ac1151dc918f630192368b7b3b9c13e9006871710442068b56864b29745788b3321d62ab2128c411005a00640878649062e086a090c32516ed04567ee8d5b1aba33cc097813d1f7e419c31e85bd09da2c5a060c7ef01820e2c12885031e81030608a80c10e3e0e2c09086410cda0f3c9078b7e859f2a2c1678a6e8c8313a432086030c87190c3c38b27105e2c8a3c3c83510762d1a321cb41168a20c458f4603804211ac301464180424c2485f44c98122388a08ac3350716045412186f50dda190c1cd8c0d1751047e1e7929281830cd43cf8c710716256c3cf833509d211d42398463003200ac37e8641162e1e143c3811f073a0e1414f812722f6034c30580c10f5a284208fc02b0716256c23a84630dfa0e14239839d024e0a7c19a879f0c822c5c3c3878522f628541f9836b022a094408f802108d63d0403c930924da076426482271646307455146418716256c23a84630dfa0dac38f8251024211cc0108385053e1f848dc90bf26123d02319c78b09ed0e2e08a8b9907162b641ad879709d2306c5dc87ef023e048436986f50de21c7c56e8ad311aa20ec3b68a2b159e25ac18f8ceb1d122b543ee85b5045618345588acb0c660bec320496b804211ac5de8a8287171fbc60d8b99022a047c36984e9081a1e7c19a86f50de21acc3518add15a62b1c56a822b0c1a30743ba8633153625ac1c583a3190a25d44778ab1140e4b0449084231456165c5654c1d869a1de469d4c1b84a22e6408a8c1985ba29a2321c02d00323ada320c3c312e2037c4734553889e1aea18fc411081a1c4c85a42519732045408f81212052190432192d90e3e40b4810825118322b4c0fd8a9b04ea350469f8473005633342a9838b07463b447e6831f140d30661288121023e40a4320864320421c7c81692d904ea350469f8115048611cc0158ccd0aa60e5c1ce83851da23f346a5831f824e04bc7da42518242190432192d905363fca125c251063e092a606d1d903ea07dc5534643824234fc6a08c708c8304846a08d3f18e219040908c0c8c83048408f90290c863fcc320811509d22ff460c86f114d607d454e835f063609f45388ed09833048408f86ad20513036810840d17f6407a5fec6ad0d5617c22a9c40d203e12946a08d3f199a32d47688ff30d8a121c0f68407004211ac0428f3500f243dc98481870546409c2a98fb497f710fc8114b9982422e647064bdb97b62d1c41c8b2297b7) (ReplayFast.packedGroup 6 0x294c41c8a5e90971e7c0b48411081e1ff419590d68c47104420787fc89c71f3430d82e309c62ab41a5877d15522bc40118a5d064a07ec34886a3177a2cea271c7cd05c605a418284e908e6118c41f84e31096164c55186230cfe2b6a425c7cd1552212c54e81fb1bf1212e27487cd05c620cc0b483050d22188c4a88aae8c4707ec47b816711ba3f2446083e30495138e3e6877505c613a441f81690ad20c140608e2d0fca008c5238a5313e20be42c58aa90b02293c5268a510a321e7426084e3126a24ec43b88750c4623da3e6c2e302d20c1408a80c109d2104400c802b081a2e644258c150db22ccc5538a57107e20cc58c8b3723321ad42c58aa90b022cac87d8aff15d62c344f780d10f9930563a18bb1166620f45974bb18d5e043a5ccc4110b1a2e648058a5596322104597484b85c605a418284e910962ccc41e883f10662cbc58c8b370b1616045548a5515d52aa620686b3089929565868aff0a323892425c2e302d20c1406084e908e6118c20886510db21e3c2c9884b1782254635c816702de227a425c4e90182043c08a82e30db22ff433f84110ca21e3c1218305107a2ab43588b0514f214c48b242e3822a0304274841105c6212c32890ef021e1b643c487910f1e19fc5fe8ad915ba2a6c5648531105e1abc1a8921915c2292c4d68ceb1182322c541484b82d20c1408a84e90822103c569833512a22b742c68acf1096292c8bb8ad9106a2b843d087fc90970454569895115ba0304716833505c605a41828411081e0ea442587fd181a34e24a8c0c11c5a0b8c0b48305022a1b5c5348a5512a2292a52ac2e302d20c1406082f102de0a824a8ce2d0dae29a40b3816f14aa3f2475f80811e5e16940468ff285c70c1401682e3003233b408a8ad3018238b44258a9b0efa1f9c56c89852201212e1d383a315ba1b5c53447e795a607cc208802d0032103454d8221058e466446e8ad512e21a04335c60d0c6d0b8e0f98169060a045406084e905c60ea41d1828d041a2b7454d8a4b0ef20d3418488d9134e1cf456e8bfd130a2b6441d8b7d159e162c56442e3860a05a40b7815b022a0304274841114d20b8c56e866b062e08443248a4b17fa1fbc166867f03e638b44c2869b0fce2b6456a883b04562b3c183858b0a622b22335cadd09d200b400c83ad0436461456c882f17862b82171c16f08224ef41d3866b0fdd05a61828115005a00640b482e315ba0e9c1d489511096086a4a8c11505c62b7406083a912a229a2550c5811595295636b81fb14d20e8c54d4985805a006435586b519d905a617181688b03103c20689988a8b103c2068aa3155e2aa454e842313322a82171c4e9018238b43f58e2682d30c14016801902d20b8c1d383a90a8a1604425d1610445160606083a9074e13a4010846b0b0216f453b8a65108220dc5378a7d217a212c99e8a2100fe1e2c5308a6d182a276c0ee81bc8b030ea4663454585c60c1406083a9005a0e9c0b484e90032086c6728545005a006410d89508a8b29dc5328a4314e60d5c41b8773181a1a3c53e8309267a237453088c118690b8e0b48305022a03042748bb1168238b4171860f18360a3452e827503e600b400c83a307220a646768aad1586489c30d82c707721b7446b898511de43a417090251da2160452a8544983707cc5a0835708221034105820d23322ab4599864b0ee61a045dec60d0c6e2ee64b98b9d90ea0c22307c4e9168220dc5a380c1022a29e44e78acd041e183c3f7826b1586055c5e1460f881a09643074acd87ba1c5465d49cf94f207cc2748b41106e2d1c3d083570f2e045419a8bb116460304208802d0032103c52e821f04360b6c3c88649162e3fc433f869b0f8a2b0c32582fb077208ac12488bb117e23bc47188ff236e09ac1f2874502ea1c549db8a3c85c70304231801905c6210e4218a788f7f10440fa81f7155a2ccc302c7910ca10b8e2748b41106e2d1c5d88b23004211ac35882f105c60f7438a8231276e01e416442e389d21ac41788b41106e2d1c5d88b23004211ac107860503a643dc51e82d905c5181635c81bd147a16e430246b189d22d0441b8b4717622c8c06086b113ea077435c86e1041e06f451e83df01c616e40d346e185ce25aa35cc02108d601e487b8715276d1ac627481150d62071c6f146b194ba2ec4591802108d6074c51e807905c236540398e0d05ce1d120b4c30502d21ac41d186e1155a273c1b786b90f7d1f3605684231f151ae606086d9166600640158785160a1aa44fa87cd1a0202b47ca86291f261ae47c7853315e11aa63c28b0506de103c20687c3278e2d0c3548b1315e22cec28c8423209d273e55680c10db22ccc207840d14ba07ec4e7837117da2c143e193c720062c4c28c86b315e1273e20787cd130f1e1427747cd93ea00640158b051a021f3236cc4110db11b8606084110dc225563c186ab0c911b860168019005649fc556822106de1b7c5a18b0515e21b844fa80d1015a14cc7c746e18d6a43ea358c02d00321ac43708223159a087a370c02d00320f5236cc7830ca11ac60b48a79018225420b4c305018200b400c840f0f02203c3eb83a70752255435882230db21b845538b1914e645dc42c85bd14ae27bc0b481f509ee3df40568afe8dc30e9c1d4802d00321e04358822308c61b844218a648dc30e9c1d4802d0032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b4c1718a688b2b24ec90d4133822a13a4208840f1fe22cfc099859517022b645c98adc8b2b056c095847308c60064015838f0f16034c2ca839300da0484799837684db01b4090413382b604ac5cc8bc2814f056c095811509d204cc0538ad915ba20bc41d8ae1159e2e645e1815b0256045405384e902662b7456c883b159e20bc5708b99018238b43f587e508e6118c1078a2b11aa1c9c38a8a830dc2166c13683b08dc3008423590f7110d09b60ad812b022a04cc1d780a715ba13a456c882f15c2030471687e50fd620ec5678b99041e28ac46a83df0b72209c3a7815b025603042318019081e13d418a8067173d083e558812b08e6118c207811306f63ef447a83af0b3622bc0a281ad1342278a053c15b0256118c00c806702b604ac2748133170222645cc8bc3014e04cc0ad812b022a0eba053c15b025613a40998b8111322e6408a80c10a2e0c641d88315173e4edc3708b9f0cfe0084235820f00fe0eec13680a7059a1d0c1a98229113e06ac1f288ff117e093a5cfc72705410c66208840f06323fc25ccc4730056049c320812291332f0441e8837168d145e095847308c6103c09082718a2e166a099c67f02b604ac2748473005609c448b82fd0f1a0e3c093893d1272226441b893b16ee0484099858913ee2c1c29a80ab1f1d2dde09584c89133056c0958463003204b41d2806c825b045427482fd0f1a24f45708835159e00ac0ad812b08e60e3c093840f081a048409681330b1217ec4f18ac90a1a0d743b880ab11322b2a49cc0c102b604ac08a84e908c600641d28315127201b42de883714d1273e360924d2a4d24e617e878d127a118c00c83a5062a01b42de8a7c922f056c095811509d20064015840d122e034c065878b0d9a25842c48939127625ce3d087d3066a2c5a49ccacb159e148441a8d551aae24e4570496182b604ac00c802b01a625563c5840f09dd245e0ad8115081e19ac54d83510ee61e1c48b89a711b21be43198ac8922f0d4490c84f11592046428d89e328962b2a3c3c4e9022a056c19a878715c220d45678589159202bc30747878f42188a335c4e9081e20dc335878b09e919ae0ad812b08c6006433587870c9a210c03383769087056c095847300561b7409387f59e662cfa3c3c15b0256118c00c820d01823e540ad812b08e6118c00c802b024e0df41c9806d06ee3a5c7998281265229f236ec12b08c60064106466b8cd6056a358ca25015e28ba335c411081e183c5d4864d960e02bc557460f8822103c307427182b604ac08a84e908220064207802b15b205d413885891606163455580d3015e183e69387868b1b13a40ad811515b205d42c48b03025603042398411081e00ac17e838f024e163409989f30156349c3fe41338f1a0bf409584630822103c1b1831b0ffa50cc6958d27026634422c6c12b09c7118c00c84e284e3103c64c827089c70e9418a806d0c9909c6060815b025611d4231801908d638b418287d721ce09241d2806d14ee04845cf82710b79092609580190056034c1244305960603040ad812b005a0064015880f23021e345978aab01a602bc1248393044629dc171c1fd1ef90926095847308c600640158127041b019c0904175825611cc2318019005624ec58f87a10fa60cd458b878b0f1a16540698b03155615dc0b4c0af1f21056e2748115060a05a417184e30d6205d40ad858d0cfe07cc01680191702162c106874304420d4c5fe869b0c9608ac124883d160a2ab429889b884932aac5818b410eee245a106c67f0822103435786b7233217c4325820d12e6258443a89a704922aac47b8b40849320f45828aad0a624862106c20d107a2c14599860d0ee218da106cb2f16821dd4335415b82ea1ac427181f305c605a41828115018213a420882490c921d3c3c4860f15562d045e0834b11ee0e2c67588dd0c96083c46086dd0e86083453b826b15820f640ad83808dbb10343fa8c348c1f030427486b1022a092420886490f1238b41718b810e9e1dac887861b09c607cc182840d107a20dc3078b05168e09d4106838b19d61b743a186b90c96083c4bf82e10d12499448a90511e8a14c428d93848493138c00c8175005a088411180c105e21cf20bac4e3060a03040168019049205d46768317882244f20bac24909c60c5c0ba4249818213a4358830505c60e9c71684e30422082c307883d165e1b5c53b41758cfe030427486b1022a0c1417183a71c5a138c0f98411081e1d0c1a987cd042e1a6c4e7864b107a1f943cd822b178229dc7f882db1582092417d83b9117622fc47788e311fe09ac8db83e50e8a05d438a891914751f36016801919d91e5620889548d63008c18284e301821044016801919da1e0c4c286488c2700b400c86130445138e0b4830509c61ac40b68bce8d63138c1718305018213a423180190d6220f41d383a310851ac62718169060a03040b783a30c9b16f453b44e385c605a41828115018213a43e684e316ee2e0471686b116822aac5e086d714ee1ae40b3816f014e19340fd8fc9176e3afa358c4e30f9a186c5bb830502d213a41718b810b161e5408a80c10822103c41e8837168e3fc40b783ad014e1ac25bbc4e905c6138c18281690b1b163449d89518f4210442078b76927724ec5938837163d24ee42088391689212e529884114b5138e42584e2926b) (ReplayFast.packedGroup 6 0x237c43984e9107a2e0444c840f037e13d499b8b1101ba03ea0b4c12b09d22e0444c8b990f420cd441e80a708e6118c2cd8b030af6132474e87ad02d23e042798fa900123e2404186b91e3105a674e84e9107a05a47d4872d1d5505a60f984e911320f8405386d3001218bc7c48b2f182a0b548778ceb0e89056e08a815b02d219fc93f812b02ea13c427486a30d6a1aac10587eb0fd215ec54f8b01149e2bfc1a582e50c1a07ec36a88dc8417118c00c80671d3906560538afb0d56104c58c416982b6045493f812b02ea13c405384e900321034a89820b02d23e9c74f87eb032a42020b4c43d088e3e5a0adc11524fe04ac0ba84f1014e10340ad81691f323e9c21e9513041713a441f8ae7153a2b8c57b90fb06960b942c089e511be2b940df8873028505a609580a7081a2d9c2bd8137160e2aa45cc8ae31ec610f47b5415b822a04ac0ba84f1081a056c5b3857b026e2c1c35186b3173216045808ae31ec6108c57c415b825605d46dc4115822a49fc09584e9107a0f84053840d170222645cc8139025a056c58184df0156285c0b48791165e104c22785f082d30d8c44c812b07c2118c208840f1fe20c6c1d8943304160a343a182e11dad056e20781418f2613da096c12b08e6118c2078270822b04ac274883d07c2029c23984630822103c20681150ad216642cd817511322aac5cc82f906961de40548a170d9a2c4427a879d0e9e1e3c6758b2f0e8a0eec090874323320db4325822d0212238c47688d7136e25ec47b862f0c561fcc4cd87cb0dfe4b2c560410981ae037c08481d7147504861dd879d06960be40fd822905aa23dc46b88d911c623f406b80df07ca28ec0d583df2211045609584e9107e00b400c840d0282045427880c106e204b45cc858115523ac487d81210f06008c6dd86a30af604d457c8aff153e2b8c5278b0103f6108c7d8412d954602bc57d41218182029c2068aa921f61a8c09084db015e151483b4121881a144c5714115907a2aac05784f1160503066a88a9f0152279a053c4e90182056c09580a7025a04840b4820d02ea38b408a8b470fd63e440a0c4f10c99045606080a709d2083408a879502b604ac0b48175024211cc0158833077e2ab4599834b049227d40df80a91ee221b446f88d9115e23f436e83e50222048c0c38dbd0281092606080a709d204b410681150f2a2ccc0908aad02d2056c016801906e22fb47588b050d5236ec05789f103f63df208ac15b0256029c106816902ea048408a80c109d22b7454d8e2d0fd63e4405480af13c62fb4564420f97b62b8456e8831159d083610680a70f3e056c095847308c610442078b2906561ff2106c0a70f0205a40ad812b018211d4231801908d6203c873820c82d30484053815b025600640158132825b0484053815b02560064015812d0267034c5f680ca825b0454099812d15362b74053815b025610442078175075e3fc43c28ac90af605a2099c0a702b604ac060847308c61e043e9893d101e0cac594412d814e056c09580c108e6118c00c802b024204b45f6859b01a604cc0ad812b0032048401580a7025a2fb4069846308e6166c5568b05015e3e442bb8b2317321b72096c12d02b604ac0538121003200ac0658175018204ce0998e2c82eb11cc231840f0b361e1427a413389d21fac0ad8121025604540608843076a0ddc7ed829307c644d2096c15b0256048400c802b0196045423189f5155a06fc0548f71075e2cfc79991c90db9048693f80a782b604ac08a80c109d211cc01580a70266049c090820f025a2b0417d83b902ea2e045a08e2d07160c143f5864b0f36092428b80a50d720704748811314760f7c9db85b9273206a438a8a1701ae1d141aa822d05b22f42124c12b075d05d6107815b026604b45608121005604ac239812709d205d485e8a3b022634a449e82e30f1a0922096c20f024209b4096866b05fa1e3449e426d841e13a441e8121014e0454206838b0c9609b434086871666301c2f8426d841e029c2748b81060a048477286b92335083e090802b02b604ac2398133024e029c08a80c109d210442068ad915621e5c17d826d15ba38b41c5876d0fca1fac41d864b159e083c51588d507be165c2dc86ff0e2a2b2c41387450e9e08b43248ad3101618344cd905120d225dc27f898a84db045456c8121014e0cd449e87890f1a2b4c48b868f0d022bca096c12102b604ac2748019005624e448b80d30f561e2c6aa893c824300ac0ad812b08e604cc093811509d209b456c8ae1105e2b74182812d071e2584090438f822a09b40968a9b15b213a4570882f15ba16540ad812b003200ac2c480d30f0d04b6274811504da0c1456c8ae1105e2b7449c812c860b2ddc0ad426d89d2029c44c826d106e0cd41828411081e1ff49de87a31aba2cdc3408b3c860b0c144b0866a860b00ac0ad812b08e604cc0938b7712720482136c4e9113204542ca802b02b604ac2398133024e03042318019066a0b8c12483a509c609b2124c40f19320922171c15b0256104400c840f005616342c487fd1556034c58180af1a4d04ce0ad812b022a03042748019005604cc2ca82e311321f5c1c793b901a619ac5818aab015e183c18242e389d20454099859502b604ac060801900562b64570882f15ba1f5c1c793b91536034c56487730f0e02bc8c083930fce)) (q (ReplayFast.packedGroup 6 0x27d41aa819524fe2ab20cac685024308ac69e40e38f0a08348ab40c589d21044206883f018a038c090820b14222f6c38d8ceb03062c6c3a78b192376294c0d9835304561a143598ae7032a34f4551820d86ca031c4c2831a8417048406280e3014e09b40c18aa9063e09242c083dd0e2a33ac9db88290e9e1f143ee859f1d6246ec10581b1077a08945278b0113ce2be455a835304560374293820c844b104c52b8b2b13de2c3455e83530456037428e820d88460bec73d420b949a2b8c57589e515ca2acc576835304561ddc06e879d09820bec1dc82248243031407180a70242082c1368271041a2aa40c18248841b029c2c08641276e04543a787c51d622aa40c186ff041a29345718aeb15ca2acc388877709820bec4478aec841b1c441568413151e295c59589ef161a2af416a879b0d160832156ca87149e2c044f3884715f22ad416a879b041b03741064271814e46145a18249022a1d3c8dd424995ee2cdc2098b06841713a441f840d17b62a2c2cb8b09004613a45ed8a5303660d4c11482d50cfe1a8c35586b316362c645738423240e25ec461824e8243031407184e9107e04845ed8a8b1466008c5298249036706cc58c81838416060a124c2d509d22f6c208840f0cfe1a8c3598b1b15ce1e6c0ca8bed0f0a27ac7f880db1572083617d88a08367186c529802d0032455c1c5822115462f8458d4121818a038c01180c501c609b4090827503062aa405381b30cfe1a8c1068a8f14ae0d4c076927f154d08363ba86d7041a104c124426d881e1e140df8b5709dd08365268a85041a2bb2124ca87149e2c04106c2d106a608a40fb860d117906ce062812104ea038c0c18aa9014e103487d915715b606cca528af7149a2a1454e838b06a603b43428aec83672bfc51b8aeb13de295c55381b301b614cc0fa8be883074614355873e8243031407180a7005a0064207802100562aa40908b5713fe282c105801b0826261c5064121818a038c55481210305082e3788794837f103c2c589868307029c2068621030506f65478413150d06c651b8413145d060e010846b00fe2a140de8a2c82430314071802108d601fc1f081dd03060484510802305b201cc17b8d9283072aa40d58a97150a2774511858100460d541de8a8917ca291443982e10e0d048606280e3155200840ee81ab08d601fc053840d077604845208a2d13ae1604011835505b228c45f28a1f0f3a037429388970452238c8a2843d19ad048606280e31552077405384e9081a0b64039812113ee2bdc06d8cb71b2632cc6cb82f1087a22844f8412180e60b641dd8aa903ba06ac053840d0b020e4409082fb030627a4572835501b60f946cb88ff0876226c07f418383562aa4206879d01be060c4f294a505b219fc35a88a113b1060e06f879d05b20eec1aa83e511fe23ec44d88e51a6608a45f2812d8822103457691991499048655989e1156e149c6cd40e389d220f4010846b143222640718a3b02422b043ee8ceb00fe0f843a2889907b21f741c0814d0379048607184e911320f8441e8121142e04b41a9834b0e862aac1d18a77159a05d61358744825b13a40c182fb147605d40968a7705ce008423581a780f20b12096c4e911322e0474485b51622037c1f0840d08221c6c325812d077a2b343a1822b05b6239447f81b707c905d65c081dd14760f84010846b02e9060e5c081dd147622641f0802108d61c540bac74500fe06f2090c2fb07c213a441e8b81113204b40718a3b077a0d5406d812111ca05a60ad87110e2a192c116874482b7089c2748411081a19f4325822d04561d143a183dd197504b62748411081a1e6c3ce864b16221c4433e85b5067620a2090c4e9107a038c51d80db03660d541de8899116623fc1f282cd02421c5474482c50b3e2f4a090c3e105b21d12071c4e911322e041f0883d081a0f7c0e989190c8216e42cb93350e2a2b04588864b19461d1461e82fb045a038c4f9835501ba23944798e8d0222042635c81a081c713a45c088990b720f7c07186b9034d0316274883d07c20064015812b021202940b48b811132031406589f3252e033418c81bf15820ee40968a3b07be16e499a8120825b103c0898e910ad213ba062c12b09d205a45c0889917320f84052883d081a04b451d81b102ea0ef406286cd1556056c58882f906960b94560879d01be235c46c87dd167e238c45888fd19d6167c0c183e5055a1d120bac1b1014a04ac00c802b01a62c0c18c857b15820ee40898e9082d304ac00c802b02d22fb493f80d282d304ac00c802b1acd048632581210f3604ac2748b8111322e641f080a5107a1044207856909da3fc456082fb0772056c06289f306aa06fc748811314762464733871516221d1406e822d039e0ca20adc0a5025600640158aab01960d2c17288d711de248451d812d87be075c88b41218f3613a444c8b8107c220f420784ef21fe1e4c99b8ceb15562c443a282f906960b941dd822d11ae238c06f8a3b022b0f7c55d4109825613a441e83e1014e11cc231840d022a056c084859b160605a42bd8f991f4e10f422685f0821313a441e84f1021204b45554109825613a45c0889917320f8441e8411081e103417c834b05ca235c0ba8a170d9a2c4427a879d0e9e1e3c6758b2f0e8a0eec090874323320db43258109045a238a0bac34b05ca) (q (ReplayFast.packedGroup 6 0xbe43cc82cd05e60bb417a8a771526296c1e48229069a07d411a830913e6235c1b488e301ae2e92036c3cd15561de4231802d003200ac2028385070e0d9c1b48a7700da286452d821b13e6032c10681f5015221d47bd8f6d1d26270c09e82870fe50606274882f15561f1c3cc847308220084235802b081a2b041e2818106320e7450c8127046e296c1b3919910ce2dfc2028b3915260f443828a3b00fe044c7dc82a91e4508de251877905f210341a68391152608a411b840507a228ec1bd811311e6371446d88e5035a1be406f89f316061b34588423785f20cb41b489f301520b9446b823706ee238a1c8c34d05f20f3c18f8b7f16720da411589f301520b9446b88ef11c60dec1bbc0dd14762c442db81a2863313a44178ac10302128c55583c50ef20be43e38799081e103453b831915260f3c18f8b7f16720cbc1a4836706d208341618a5b13e6235c37f822b138a2064471859f01ba1454588431989d220bc123ca7704d62b02106c34906ce0c240fa8a5a83030bcc176824714ed03f610780c509d2039c4178ad91022190c1af80fd16fe0e0c274882f15822a4c1cb826b14ed03f6274882f035607640f081df147627cc50c80db01fa0e0c56040fd8f8e103c20681810b3e16ac2868b1081cf13a410788110c86031456e8b41041a0c6458280e713ea0d7429a8377035607640ef8a3d1436036c05580fd0706225c56188ef0f9e0dea1bbc0c515ba08341cc8376871f09ac53c437789d2083c4088643063211cc2318be681cf11cc23581e1016a039c304431990220cd40628add041a1e4c1cc8a1b08ea11cc2318019072e0e0c53c80690fc201846588b16861711d4239833f079a2e2216acb1707061f82112c40f134108361078b41018a2b7427488110c8610442068aad06a21dcc1128b0506320d9c17a919916760b5433f86af0d6e2ccc3aa820d134a269c4ba88d918822a541e7810d174e077c4fa830b0152286a16ac4e9041e204420680a72a260b5218cc20f09d2204405383192a261d541b2c40d29490c661128b05041e2ab42748811081a0c642278a5d166619fc5a083510eaa1aec106831f135a2a54192c8c119150c661128b05041e2d040628add09d2204432184750032103c235802b081a1a6c356878f16761d5427a84ef0b16032c1b481e10d9a2dfc5898a950e3a1494211870520f508961078b4109d22044053840d044a0c64603869b05a90c66208840d23322974556802d00322ccc11084130d1e07ec57886a51c090896053840d044a0c64599841327662bc218cc20f09d22044053840d180e1abc16ad4a50ea9089659d8aad09d2083c408840d14ba08946038755041e2d043b98b7d134e23644d688c106a23a640fa8a790616031456e80af073a286a112cb3b081a154c112420f841e3c940c182d51666083c1b580a715e2104c36f8b0485ab060c107836b102213a423a846b081a20c416a8b19037e2aa493f8aff15d60c640f090fb16fe512c3518a8f0e3a2c3459587050a32108c83d431983062a9c5548aeb037e2bfc00c802b13de034429980ad1b6d0b561078f2509d220c4107836b05aa0c6419286df15f50c96107927f037e0dac54f8023814e00b400c840d004636ec52781fb0ae10c6657381bf15c50b562748831041e1e64053840f081a104c57389490d461ad45768a4d045649fc54e82f9069a07ec16a8ae50a22512c89f80d713ca28b445583cb21950b560fd834d014e104c3ba87c709822e7430687990e960be417d8a9d07062aca107c811018a029c274820f037e2b240cac18315522b4c08cc413158d031605384e907c203144088833041e226455481bf03062bc45828413166503160628b4709d206545c083e116820d5c08c8b3305aa17c4182c40d089d0b8e2748411081a089c108867d0e86192c35b822d0e760bac3a242d59682029c274840f081a1a342098b05041a26944d8897522460ab49db8a3d259a2b0c16a899916250b563cb852501be4fdc168c4e908221034113867d0c9608b421187450a0a167c74442ad8dfe1c5438887450c9608b44cd420d8d1a1dbc2068bb50f6627d429286cd1625046615684e907c206540628b4704da192c5c08b4106ae083408c8743042217c41ee871519d620a49db87dd0b3e16d451e8ac316260ef417d85250846037c73d42ad89d20f840ca80c5168e09b43258b8116820d5c10681190e8608442f88693014e0084235874505aa093c16886ff276e28f403f82ac85a3230c4d888bb12ea197c331874108761eca156c0a7081a09c60398bd484db1a6c1c54211845608a4325831f0e8904662748411081a46643258119045a2b343a24119968213a42f88411081a466432586870d5e04641368b050d9a08442928b1284db1a1c298840d289609c208ccb4109d217c4208840d2332192c34386af0f2e27d429e8211160a04644d8826d04e31b94589426d881a16d42cb8b3f147a32a456142118d5e10443c7864f03e608444dc8aac841b10346034195830606520dfc019081e00ac5f687850dbe06fc1b28a14832b03145a3820b16762ccc053820d0d6a1acc52e8af108260654582420d818a2d1c1058b3b22ae08345788b43044b2ab4599802d003229741108be0841b455c59980a7005a006421b8413160a1e148dd82210649082e351838a83671acc56d419597da) (ReplayFast.packedGroup 6 0x3c6474e8413010636847c440e7940e2b2400c802b13c60334055851d1f49032606e847308c60064015836b01ce06fc0ef81e10c06166c06683fb01e2369c06440f188c6006403381bf08e6166c036927f160e2874557857b015e047a064c3fb07e6077c01581bf03c211cc0ec81230c060dac3cf80210b0203c41a38227164a032493f80fa819306fc0d5927f1452278454c8ab5140a2adc06d851d019103ee0158019019a11cc09180fb144a277c5018a9f022602ac6b040fb85f600ac00c80cd08c6019c07f80c1023e15ec4f38a2f15f20d3c06d8d69078603ea08fcce11d3903fe17d8a0d13f2275450783c3069e036c11780fb8f3a432a073c0dd01f6006401580e7073a0e5c0998503073a03744ad802b070a11cc093818301f60fec053802d0032008407f811f003628342098f251411047e20685791baa3c94755813901823bcc77681d508721ac40898ab281ff256c0c180a716322bec2098f2515cd03ee239846302ce1662073c0dd07f6331c0c192d9014e008423580e70256076c0e8839902be01e4309895914de299453989db14421de406d80fb14da02b429785750826103457e848d006e018c43c8915275a3c649c28f9881f7103c3c284f681cf01b406e83fb03064b64073927f0765039e663802b0706184c4ac8a7d0fea03ea06ec0dd07f6037427480e710761e5c03680c5082200845708acf023e278c1ae816915620bec07f88d503a60f7c2dc81150dfe1c5438887270e4642b45cc81a90e9e1d14325864901ae0f041168ad311ce056e4bc935081ff031407384e910762b3c08f89e302d22ac417d835d00da2b8406e82cd0f2e06ac51580db078605fc0ad83c301b60bec1ae82cd0f2e239c19488c110e603fc52582f105d605d453440ff86ba093c3d580fe82ff1bfc38a87110e8a192c03982b482d301b40628ae109d206ac3ee8b3f259a1904675859f0b6a1c4451587451596192c06d83c7045a05a208fc4e901ce20ec0628acf00da2b840d581d703ba2e645e1814481bb13a4073883b035601b4062811f15c22b3c06e83d90fba2cfc966864119d6167c2da871114561d14565864b078e037c116816913c607745cc838082d31e5c1ae852901fe225c891874911c5037627480e71076031408f8acf00da2b843cb81ab081a2ac417d816911aa165c0eb87150e222b2c4f187450c960374294835d078208b4194887301fd05a6062811f156213a4073883b159e06ac515814503ba278c06d835d07861f2c274883b018a2b3c0368ae10f2e05a447989bd236e05fc44b89a5030208342f8853d01fd08361ae84e910762b3c3b680a7086e16048438acb0fe614a43698ef70f6506061ae8469154105fe06d83c305f601b40628ae109d2238c0ad87150e221d14699864a828b00ac2398129018a28ac55887cb140e0dec08988f311ea236c45781450ad215ec564816913c6089454d84f106a20294172416987860bec03680c515c213a40b493b4823f13a4073883b004211ac08f818102fe190c50881d100f245ac55c8a8b04d60e74537417f88c600640ef817e830301b4239802b030207640ef812301f628720c0c3871421047e27480e7107611cc015812b023e0e0c0c08643154608dc09180fa830304ac00c846302ff019c0bf411f88c60064095806709d2039c41d811f157205fe3019124823f00ac0958473024e060417d80e70f2e06ac03684e90042083432181d903c229044fb83c3022624841ae80db11ea23c443888b5044e05fc039811f152d083627480e7107600842358397041a2a8c11b8079046a45ac545423786a206ac20681d50b2e27ac58480dd0a5232f211ac463003204ac0338a33022601cc78e86fb1cf9083623180190256019c0d5840f005610340ec81e10c06032c8b5820d041e28944eb8351015235a446f887308d22664518420f822601cc73e81391e21083609580190056032c51189dd14fe044c0548e8f1e22020c7af418185f613a4073883b0f2e06ac0368021030229bc53e81d903c20f4c51089db0786044c490835d01b623cc47a88e5116a089c0bf929300e629820c0c02b025611cc09384e900da08341358643152e076430191871482060452f420d88c60064095806700c209ac27480e71076083c16e82350c0608340898e7d01163aa211aca8b159a294a107c463003204ac03384e901ce20ec2398ea5022608342cc8a8b1dae33ac87f8b66841b0764301916b1445060608982dd1b91039e03680c515b22d140738181072e29dc1c18ac1039f00841358a930e2a100c7444181818a0fec56c40e7818a2b641fd80e681fb08a411a40e7818a2b6455581810ef2039c07e89f3069e35a48d28309014a02a458181f3143211d4231840f0a060e740b38a7709ee25643c786fc81fb2c7c0628ad900da2d140d5847308c6006401581d503b628ec0918a190b32019c2bc80fb15820f0c0898dd5014a3a4207dc3d31649039e0628ad900da2d141e984730056235c47780e713e607540ed8a3b024628644908b251581039e0368b45081a039c06d80dd1476165c58840e791be21cc555834f035603ec05280ad01522c0c50c816709e101b606284e91022083c32180e7105e2b6407e8aab00da06060d581d903c2077c51d89f31432036c1a780a905ca073c46f406d89d220bc555820d0f8e01b40c0420d8ef2)))) (q (q (ReplayFast.packedGroup 6 0x11cc231801900560bcc1ce8397237219b42cc850306d20e1406581270f5902a618280a881a30bb412840c3804211ac1b48d648153008c01380c900da13a4239840f004211ac015840d01520d9c17a8219021a128c2028b450eaa0f441e68a4100fe04a49dd8515162a14940bd40a9804e032406180a8816b103431040a981a2008c01380c900da13a45a2875514be1db41ad8693016a2abc0718a9716fe0da44fb853d0f6645944d38a7d11b20e746b480a91439038e03680d109d2008c3aa8a5f016a2abc5a2869306b61db419a8027019208a4071836901ce101417980ed14f9039e1ad8797081e0f441e6830b14821404562878f215e2c1c58a8b7d01be4fdc4d840e394be08a44fb82d726b102d60368023168a1db419a8027019211d4239835f07061e445bf87e106162a5c58b840504520d1416680b526b227da068c3350046009c064806d014e13a40688b4504922cdc3aa8a5f0eda038c5bf8a970452039c5578793044a0c2c4fb8405059a4d62073c68d081a07ec07389f70d9a2c5429289b881cf1a347958ba081c72cdc5a2868d14be00b400c836906be337c4fb8aaf174243ac0fd89ad0d76230418f8bad152d034601380c90187140c35c889e817b303452b8a4703fa290a05dc26b1515008e01380c900da008c05e8f25017502f61b58b7f08c60064010846b01a1008e013836b01922dfc2318019004211ac21b802301a2060c19a879f004e01b4053847508e60924557878505a9008e21b802706d603245bf818300da029c01184d10826092454791b90432082c1798a57165629cc1a6868b01d9008e21b802706d603245bf818300da029c0118bed04922bfc54391b90432082c1798a4f160229b41a6868501d9008e013836b01922dfc03680231806030c05e867f13ee27744ec91b9069a03b417989da8047060c1b5878500462bfa05ec34f004e0dac0648b7f030601b460180c30cfe1a8c07180bd166e2a3c8dc80ed05e629ca071c463003200842358a5f01a346e417980690c7902f61a78d3d045208ac548402780da03140538ae1017a2a6c0138183041603ec5698ad513c60d3c06884130d062b243c291bb0242292a068c0c5004e038c56780fb13c602f42398463158e06cc2c981c901a1038e01380c5018f06fc5648195014d009e27480c501922b6441d8acf0c1203142748ad910762b3c05e8a9b06a21de417c806d15c203242cf85b50b722b2c51580df01ce2ac43e580c701c6278c29480f10be2009c9988ac90b16182a013c0c515b20d443cb806d15c21e840538473081e009c49f8947128a23649fb89af058e469417192190c562b241018ad281e3031456c852905f20d440738ab101be1e5c27480f1128e25149fb89af0422486433f868715e503c60628ad90a52037c3cb806d15c2029c2828423087a2b544c0871105a1039e06f80c515b21e5c274806d15c2104420787dd1fe24b3467586ff0e221d1432583c7045a239c1948979128a4d449988ad30f1e2b22071c0c500da2b842748ad910762b3c2da8acb0b7228ac06f859f017a2a6c1a8879705f2031c2c38ac9266226d449f89470cfe2ffc9fb838b0cae192a063c375018a28ac56c80e7140d02f603680c515c21e8406484e90822103c17e927f15b21db441d8acf017a281c0638b171fe21f1455880e3159603c42cf85b9145605141bd80df035a23cc4f18941044a4cc456440f1818a01b457080c924fe2b643b684e910762b3c05e8b9901e2042451540f1881e104403680c515c2031c7f880c924fe2b643b684e910762b3c05e8a0702e6039e0d7814481c7103c208806d018a2b840638ff1019249fc56c876d09d220ec56780bd140e10342da8597215e28ac0a281ad13c5031e06280c924fe2b643b684e910762b3c05e847308c61e4c5f340bd818a13a40368ae1081a031c56480bd0be2160456580e30e9e1e4408a8ad31456037c22680c515b2146c274806d15c219fc35b874306b61ecc4da89a50b3e25d4156882281c72b642f885811596146c3cb82fd0f4210442078b171fe21f1455882fb2a2619fc5fe86b70d4a2b4c3a1864b0c1a0d6c5ff85f6817b03140638ac9014e02f41b240c7881e031c2c58140817b19fc0628ad909d20bf40368ae10f42029c208840f082614c456987910d5e2c5c7f88743156208445be89ad1182038c4f180bd06c60e8c18d8a6903e62dcc1838a83059a1c54a22810481c713a435787430422031456c835b0cfe1e5c4c0824d145607cc46a871f21dd03768ab80a703061acc07180ff15a50326062847308c606ac06e80c901ce2b3c07d80f10b3249fc06840f1818a032406e818315a6029c078915701c61acc07fc119159103c606280dd0192039c56780fb03562a6c07880d081f7060c56980a706e22fb45648413158e1acc3e140d19536006401589e301f62b2406885750a5e02b47d240fb83062b4c2078785036613dc8dd8ac7014a07ac52540f1818a032406e80e703062b4c3ba806d15c2082c56a847308c6164c5f687850366278c8dd8ac7069e292c3458bc481cf01b406280c915c203742c08acb01ce06fc56481dd13c61ddc0d5927f15360d3c609814281cf032406280dd037e2b240368ae10b022b2c053847308c60064010846b0056281c2cd857b01ce49fc75890fb03ae2a6c06987830cfe01e403380af15a6) (q (ReplayFast.packedGroup 6 0x8a406287250e5620b435a867f082210348cc802704da2cec59c820b06ae1ebc4d8915d05160b14548428b96720d5c062882d1d6509b6013826d0846031441686af0d6a19fc14583bb055a01cc1348a3b055e0ad61ab83ed11fe26a43d7876d0ede2cca157c1b7038e512c4eb42ad877620b45888b13161a1db41ab87af134a26c44ba915d18820fb458a81cd10a22c22145c0c50e4a20b435a867f004e0a2c5888b1315121db41ab823105921ebc1db9314851708a40628725105a1ad433f802704d242a47d58a93152a288c3b68357077a06dc3d78287a2e20fb2120c229018a1c9439586af0d6e10442069199004e2b4c56a8ac704820954145828715060a7611890a905910a2e206901f0c5e40d2143c423159609a4515807304db3cd421c8f3884d3103c206921484ab1034002901f17f64082120c6b7158e1044206919915aa03143958027081e00842358241000a01e41278423242a2b2a127c40d1c4109063578ad3082210348cc8ad50c1a1adc56386b515b20314392882d0cfe009c1208acb0a4a108c9b089a512ea448c32e8661055e089c1938a830a0a45fc16483db15c216ac51542418d6e2b1c208840d23322b5435a8ad90d5e2b4c56e8229018a1c94395882d0cfe009c854944b13c62e844d289751f562a0c1168c41240e2b842108851159e14f425e81c912ca15b47118e4b0212393211bc229018a1cac35b8027048208dc563824f1bfa022c6c84241800a37e211bc23704520314392872b105a1ad435b802704822bbc12782d904a30b14549424f881a3fdc7fa84391fe5090635a820b0cfe0d5c3d789b122ba26b44b889570d5e1adc208840d2332118c11782c514fe2a445478a8506c2183431b8413150e1e4c18d8b4b224908de11480c50e4a1cac41686af0d6a19fc208840d2332009c59d8b41166618341ab876f0f5e26b44d8897122ba18dc002822f058a2a52117c2d913a63fdc0448f2c84530314392802704aa08a41178299224908d6a1b9124845f009c010846b199643da114c25b03e6031439586af0d6a1adc33f8411081a466419a802708c60064010846b00d2449400290f700f238b43f8822f16562bac5398ad304522c32117c0c5105a08bc53a8a7714f229a4306876d06ae4f1431b422f881a1b5c56e8b3b15e22c4c114c2df16d5009e01382f5018a1cc401382f5018a1cbc416801908c60bc4034846b00420bac87b8243059a103411481f308a2067c44f812d14d62b1c57881ab063a23fc48088f911b6234447b8a9d062e2bac3ba86d70c1a18e472c828a8453009c17a80c50e5e006423182f100d20bac235802121ee2ec4112c40d08a2067c5358aeb0b7a39645fb40c5818a008c56e4219804601b45a3421187f6227a106cb651d763d440478e8a841710443b587750eda194459740d7804620b45778caf1539009e01380230e62035a101c6210b8d035e06b8201881a067c38040d7804e008c397820101ae07cc0878027004610342d2819f08a22bac024829301531034228810f033e2bac0548cad25f6466a100c0d703e6043c0edc40d033e114457581f714d5035e06b802700461cbc0ed8317051a4f4a054c40d1c5a420405441db81ae00b410040d7804e008c208840d1c0a0124394872f0cea043c3818b2a80931a143488411081a1ca433a8716804f10442068a5d03b62ccc101820b009238143428b3b0cea1ca401340498416076c59980d7168229740fd80491559082e0ed8b3301ae2d0452e820b03f62ab4398927e8417035c5a086b30406103457891391bf5080e01681db04030064146821e83b7035c5a084110f06076c10082690c921cbc30e420181ae1aac5a041db81ae2d043c18411170d035e52e81db01ae080454a8229105a0b34208840d0e521cbc39894150c92043c59d876b03e61a245f587b68403035c0ed802d00321cbc1738731062e086c08741eb889e2bc206bc0c515ba0bb406b41e783e61efa06bc0c515ba01b45a383d30f42076c52e835b0f2e0b34208802d00422a540138229259a2094561874f05f60f045c382f304da07cc9e982411676079c34480d715be47420edc1db152a07ac062802700da2b745a392cd15860bcc1c741eb94ba076c54a8b330d1e0d6c41687c1064a26b20edca5d03b608ac0eec31f1675076e5998a5d0d1e076c41687c1135a23041ad82cd049d076e06282ed15b9075e23b91ce83a30f748ee41cb90a21ae20dfc52d09c906ce0b38d16835f120c67e41ad888e29ea0d4c77f0df1065620587648303126414e417f891e4752076c44501d905ee41892ba82eb1dc45be41698916489a0a2c7810641050e2658c4280af12c402b414187a62132011c7e3004504ce2449252825300cc96f412184fe080208fc485255d0466244937c821b00cc820410989162b4207fc4670fa903f60988f8681e304c47bf40b1835602c206ac0d5142503b624089b281cf122ca5640d189164922064c44515d1030e06a83f4804f008c01340a99cb23612013c40d0e4e067c2288af0804713a40648027004602a432187a1066a03441b491b90a06030c44f40e3957202ee05d8a6e81a3009c064802108d6034401380c909d2008c054864323720d7c19780e304320f4c8ee80e7107627cc52d8a930392072a073ca53154627ac5378a8b059e03f2071c02709d2008c05486430192) (ReplayFast.packedGroup 6 0x7cc0f381f914ae509c12a41f9804e386c13682b483cf0ad40138e1b04da009c11a8e190516386c0f3882d056a07cc16494270db208a434d8a9d1c1a2bb457781f5194207e411582bd134a184435f931e85930a2c206844f15d50a7632c8e1c84db18bc70641e7856a07cc0368027081a029c01180c514ba079c53c8397155a07ec599942715e209b47074255949a0954310829c846b19fc0138463081a386c14584511c1a00143138aeb046a043a15ac02708c6383400282351bed026e04d8de0842f085c11442af87fe2dc405342ad963e4994545429da73a4082145c40d227509b621c8e1084a300dc94842419c9608f60458da2845f299451f8a7684170084235820a84531044302422785660aac79c41a1860a2b1a04dc0891b2501b60d0809b00da10442069199004e2bc411382291626149c292851913ea2d04a248b048453103c0108228844f026c5788411081a466459d806d004e103c010822708462c4c114c1d125ed089e578840d20f222a43438b5f16810746198834104cd06fe27381bf0a6a14bc58f41bf93d606fc4f941c988e6103c235840d0a1a144407785c4836f103c20680ef0a29069e3bc876d1555026e036840d089a026c408806d004e069c19981b6834f01b404d81c9004e069c0e8840d21d90746208840d23322044121812d158e07441188263036e2c740f9836115de255c54e41d1902211d4235871d150a0b6449941a7866a01b404d81c90486009c010846b03a204b456382270dfe1c1439b8a850da608c4114823d034d08a64f28b1d038e0d54577876d008d089e04d81c9004e01b40e88ac7077e2044011882d2682272446c8263036e07cc1b0891e83a3325420694a5081a2d7482641c9804e01b404d881106ce06da0e1c6a715ea2bb43468b38836f1044206919908ea0084235826304ce08c487b871d224a441c39b409b804601b4121840d013621944348853168a2c9c596844d03a22bda04dc1c3004601b4208840d2332090c01381b703560724427885122fe035ca89809b15e62b6456386871949026e0e68b1b163e026c57341c98356090c2068ae1165a07346528b2710c62d14343845115ed06de0e1806d081a072422681b6839301b4206844d22fe008c427882d0391074634384bd0a6e422204dc40d0d0e465416c8a8b2896026c54441c980da090c0138463003210340cf9125025a2b1c5428aef00d20b641dd922b0d4e0ad20e1c06d004e008423590f7046206840e881b7881a067c57b41a180da544a06bc0d7038e072456740d793c607344f5409b8d0e12f4211906e80db026c06b802700da0e145d5406d80da008c3958027036d01b604d80d70d6e1abc35a867f082210348cc802716762bc45a08b3300da20b4392886910a62c8c5a3853726c226944ba8c41152a08c4590406d8136009c053806d0e3e068206bc09b004e035c392871f014e06862818b7081af089c35b809b06ce1abc35a867f082210348cc833500da20b443488530452035c59d8af116822ccc5618b230a6e4d844d28975138a31047e28523152a168c51e87f11625035e04d806d07fe19fc35b86b50d5e026c113886910a608a4395882d004e11cc231802b0a060e5c1ce8599024e08dc06b801b03422b0454c822f1409006e0168019004200ac5978aa7045e006a06bc02b08e6049c01680190042035c0e18a08846f2c7c5518a11045f32bc0e1c0a50f59068635a84bd034228640e185791fcd06861e287c70cfe14dc9b089a5134e27144b6881702f608e42cf89f9036e0682114c82d168e2d1457b8ac5166e2c9c3b6853726c2269c4b6839d11c215e450e406d81360d9c0138021004601b439c8b4723720f4c4148303242e109c8924227804e2eec5d581b7804211ac87b86e7242e1c9400280a681371abc35a867f004e118c00c802108d60314416872b0e4a08a404d806912b229cc53b8a690ede0d5c3d789b122ba06dc118820b99960b120dbc01908c601a4010846b21ee298491b8f3d0c5e08ba04dc0c50e4a009c010846b013643dc37392168137026c11b824104520314392882d0d6a009c207840d05b209b40db834b06ae0d545558b41152627cc7a9823122fe0b24156850116062d1419e8a3b0a2a2c4428c8996836f026c11b824105b2031439286b5004e094404d823704820b6411480c50e4a009c0db829d152906de0138229046e090404d82d904da0314392872b105a1abc35a867f082210348cc84630032082c3d789a512ea27140db8269055a2a445478a89051618342118811259e1984435859f044e449412f806703a63022156c23119190a2e395840d15222a3c54b8a8910a2108c545824f097a18bc83841b78cfe031441682290d6a1cac10587af134a271401382370482026c16c826d0e4a0a2c156917f10a2288c54583bd036e309a156c2c5152d0a2e04d823704820b6411480c50e4a009c207840d259e167c1628a230b562a2428a8331285d09b606287250d6e0b14542409b846e090411480c50e4a1cac41686af0d6a1adc33f8243004e09b40968af115de2bac3cd820b06ae18343d789a51362457414581cd036e07040e38ae7145a282c4f288510b0e0ab4134809b15c6022457287c70982346443b42ada04218bc81f428b86ae0ad44e983b71f562a12136c027081a09b480f902f088a40c2136c2370482))) (q (ReplayFast.packedGroup 6 0x45b44ea41df848600b400c821b018236b20eec243005a006410d8411039f02f43c4817b8dda19420a2c5350289056e0f98411155607ec0fa8b2f14ee1e242ce414593ee146ca258b148283281413589fe81bf091c54940db81b605ec41680a700361044206833523320bd48bb80df167205140a0815b168a2cbc2098aef0d6e1cd437a8a7709ba2a4c38282d31a9231c20a2c01b22ee0bd4208840d23320cd41b384d1003211ac01588670736140c1d08389073e0fcc5558a1901a62b0453b80af039e01849588d07046249b48c340df8036036c8bb82f5082210348cc833506ce05ec41684d108e60064207802108d600ac06f893d028a219c958839b0a060e841c4839f07e608c40698127230e4a4c9848603031a49b40ea93b124d630dc68a8c5904f227fa0a2c01b02f6036c17a8367105a00b400c815b028a0e6c1cf83430446097a0adc6af0dda1cd20a2c17b01b620b400d839b02b5037e00d882d0e9a1e243c680df028a056e17a8335014e006c01680190a060e7c63882230e6a256435b8a73082629aa0a2c2f5082210348cc833506ce11ac43392b107e633e206fc01b0f1a1e243a6917705ea10442069199066a00b400c8141267a1bfc28183a1073e31c4111895914ea299453089ff14e61d5c1a8822d03521a644cd40db8036104420780db14be1e843e9814101be294c19a8711028a1da452c89750f121e043c689a514ae296c52386810a5a48620a2c6ff0fa61e84208840f066a4cf43888769148a29643c48781045a295c9a88a5a81bf006c06d8a5f07a605ec41693290b3e050437f87d30f42104420790bd10aa287c52880df066a06dc99e87110ed2296c5228a590f124cc41168a5702b6250a06dc20102f620b400d814514a606dc52d867f03ba06ac0f081d903be276450f89fb0a6a0d7405580db0736302c52341dd8a06227c0e4c503066a029c00d802108d643dc176823318e200120dbc0a703062aa40db8a56828b20b4053883514b6060c0a28a570d6606de2098a4c834f2db43fb417b8036217c27440c59a06346c68780851a8901b617081cd1fa5009e59786891655008e81190450c5e3fe200dc06d004e079c062801b0046086452e82d712d62a5200dc1e700da103400d867f040211440cf82e105ae2b1c5428865063e1d1c576401b80da006c0bd8a5900da079c18f8a4505b2292c235802121ee009c281912482f701b400d81e7004e05ec89282010e4a01b4013850314960b1416c8a4482f711ac0108079004e01b40f380c5003629740bd85c90402001439281c9034e292c4298a5f036e38a498482291c4506de2cf85a3036e29420d3ca5d105a07340d381dc839301b442786b303922934127842314a107760e68a5d14b609a43b6835714a21ebc29089af12ce17d42f980910af235dc6f1816313f5069e2cf81b714a2168c52f884f1056296c524852107724caa0bdc82d080e103c2068a5310c621a44288a5b1496297c3b682d906ae1f1c1df87af148a26944e292cf2682167c37f82c5288a145452885a9000a05ec10b91291e2d05ee3cd840d209a353c32d84ff10ed006e0f382e105ae069c00d817b063e2b544348b1a82f72a2c4348a828037079c16b81a703ba0b74170882d03f22a0c429886500362a5c549835b0eda1edc4d289ad138a23040bd8a23046a167c2d181b7151108d6416924b064609320fcc82d063e2b5453a885310ca2cf459c876d0f6e26944e2817b147207e47e28385157d07e62cf85a3036e2c3a0eec1dd1529069e0f382e1034e2b74429886910ca2d040fc8b230a42072458941f9834e079c1708add10a62d1c4348b23046a21945a0835b05ba20b43da89a5138a07e211ac59f0b4e168c51e81b7162507e653c8add1f8a0e1456141a783ce0b8441680c5004e069c4288853109e2b3c56c835b0eda1edc4d688c105ae0b8454187151022103410b81f9089e2b1a0fcc22b05ae103425e824d1c4638cc72690df084231bc4bf41a783ce0b84239846b034e2b840f581f910d62b3c35981c9158e1704565851f0b46394a0fcc40d089e069c0f382e110c62b643b6882d0f6e26b4460835b03d60314115865500da104435d8ac7049a07cc328878f159214c420686211c4907ae20684510fd9069e1158865003607ac0d381f88453024c6f141f990ca20b46748aab06b653f20f5c86510d2079c16e882d03f207ac11b42179c5a001412041f983ce0b74062802708c6006418b82170d5a01a411a8a6e8037219443481e705ba20b406281f303f2006c1148237872e29ca00dc82d10d221940fc81e703e60b74062802708c6006400d806914de3034a13823594d6449425e80051c45006e0f9886510d220b4062802708e6118c208802b0a060ffc1c2839d0b32049c96b801b046e15e42ba86510f1e28320fcc1e705ba01b430d81fb03d602f45578aa315561f044d3896d073a08e450141eb872e29bc53b8a7d0f82269c4b68399047227fa062c1e700da103436980c5105a1cac1008451033e0b8416e8af1158e29ac42988650de22bdc5778aeb0f8e1db48a487c0818b1b4c0368023018a297416e82d714f22a541cb86f1063e2ab45998b3b069a07ec3be86850c1a2ee431a41e7804e103414581e7004607aa0f3c1e7004e0a2c208840d0e561c84228867515da383c14e8e1883cf01b4013840d056a) (q (ReplayFast.packedGroup 6 0x5ea057c0bf015e05ee99787b10ee22a7a0a0c3950035049e0d5801b072a033416f82d914ee29f45338a610f9e08c41ab83e9041623ec37f881481c70e9c00d40dd86ae0a1c07140cd877e0ee456240c5803602ac1d3808d0036104401680190436073c036808d09d2006c42b8335005a006410d84e90822103c40187f712b21e8c34e822e818310440bd408d80360ea40554073803602ac1d480ad00da13a400d84110182023437686490d5e1ab4039828b158d02360568a6900da13a4055801b005a00641d3880304462562036c0ab015a006c0168019105a01b42ca87d3074e0cd41d49181127a088c062808d14d1031600d80ad0b2a0cd449e80c51082023453b40c5803629bc046c80912b101b600d9177003602ac03680cd075201ca036c82d030601b2039c0ad1832292a036c01b015a036401180ab105a029c0938ccf02be0ea41d38c7101b602f44ac8ffb1ef6137c5364023815602b400d802300e620b419a893d0b2a01b48df80d680db006c41680ad066a24f42ca812722ee023449a818301ba0334062806c81bb006c58c80cd01b9049e0c191770f9903767e381fb074e2a8a066c2d905c20984522408d8306006c8bb80ad005a006406e8a9b01f6292c569822101ae07ec6ef407380e602ac274801b066a215c046812680e7008c055801b019a13a40398d31024f04ac3f18411081e200c3fb8d2d1a5e342469a8279006e514a066c7a701bd01ce00d80ab015a035c05f87a7015e0e9c4168073039a2a6c99789a711b202b400d83a910060b1c4d18a6880e7006c05680d7017e1e9c05783a7159e2a8c99789b1072a457455c896f05be0ea4537402380361e04039808d0ffe008a046c0ad15b2073458f402389d201cc00d878b0f0202b406b80af0156008c2f49043011a3bf2011c01b0f1a1e24056802d00322b3c58c83e307522024111802280e7006c3c0878b018203340398113837e02be273944b015d01ce00d87810182033405684e90b2a01cc567933d15160b647e8407389d2006c3c68789015a0084235884115a62a6c99e90f71506363c0398a2b15021bfc3888ad50d0208b490c951b26a1033605684e90b2a006c56c8b1f267a2a4c16c8fd3018b17847e840c18ffe006a057c52d137d02ae05580ad0182035c0f48d31003608cc208840f0fed02ae05680c101ae07a4698801b08e61044207802b09d203640558acf142202bc06f87690fae45dc0938a531b8a0b848e640af80361e2c3c0878d022502ae27480ad018207a406b801b003200ac0558141019a03143c0878d015e1652062c839015a0364698801b127a069c50e8b070c9a03120d3c47508c61044207846b05fa24f43b490e70f5a2872055c0ad018207a406b801b12aa278c503801900560334564857701563dd2062c5771ee90306056801b003200ac062878b0ffe1e043c684e90b2a034c08980af140e2b2456c8a9b0aee14b406040af803200ac0698841267a2c0c50c8aab152615dc05782d91f11044e056859500362b3c5088afb163e2a8c0e083570352236499e88fd15160b6486440e38ede1a043d740c58036031427491bf01bf02b400d89730b2903663cf87a10b29031600d8411081e200c5b687f7018a001466a40c1815e3e92056c0ad03ce008423586e701b2038a056c0d908c600640f38067003611cc208840f00560e241cf8127015a030420283330656072406f87fd0f5a27fa060c0ad01b2118c00c81e700ce006c208840f0466069a056c01b073e0e241cd80d908c600640f38067015a103c010846b0182075403c81f9193200ac23981270032283451780d3156a29b4107811300c22a1c752918705ba293a0fcc3ff014e006c0f380d908c60064033880d16e1030600d80ad03ce118c00c806701b20e6c1cf80c10f1600ac065840f09ee203415740c1805600640658a0d14da03040308d071d2a341413d8c711d41038e231801901c5072600c802b245d038e033912481bf0e7c1cd833306ce31c49e9895881b30ff4166801b014e0a3c0e4878b127a0bcc176838901b229f454b826b15890366071801b09d220d406c80de83bb227c6b980091c0d037e00d82f305da0e2406f40e380360bcc176838903ba038a0f0c01b03bf103c19c41dd8036103c19c81c980360bcc1768389015a2ad4536826b150d05064aa801a817f02fc06dc78b081e163c27b40ad80360e6c0f084d1003611cc23180190056079c033926b01a6036c0e480ad229e1eb2056c85f140602b44ea836916fe28041c4839f0281072606d801909a200ac0f380d308c6019c00d885f03922e5a06dc01b10be029c26881e103ce49ac06d81df09be07e4121802d00320e7c1fd821b03ba27fc16e8ffa83f3006c42f80a703be137c00c84d10056079c0f0926b08c6019c239802108d603040ea8079024604e41fd8e8683bf0064268802b03ce034c231806701b6006c010846b03f201e40ea839f03bd07e6121802d00324494179821b03ba36b20fac0851b15079e1d0801a83c3006c1d0801b073607820efc1dd03bd078600c84d10056034c23180670036218406d824308e61044016840f07120e7c093821b03ba077c0f081e70f5a07d409c83351a1a1ff20fac411081e347c69087fc83cf036c00d81dd03be0da450289ff16fe09ac50041df848600b400c821b09a200ac06981df1406) (ReplayFast.packedGroup 6 0x2d4057923f1bd502be05a80a9215a004483681730526154439380651b56378c0cf8157015d02d605a8de11bca378c24080050872441c6ef87b90e3e37ba05ac0b50da600146f140ab8156260a05ec48301f102ee26b85df023102d67f18de1198a37cc6608de51be2378c20591070902377c4c182770986151c22b8dea815f484c6e240ad84a6530a055c5471b8902a688c8df2814f0524513408d8fd6273a039c78f244501b622284be80cf125440680f4809300645f78f9f104d00b6019813900c500ae24988d2804f021479b402380a649dc25982a30da210d2010d3f91be1006e91d910501cd0066208840f081a006c0108023014e0cd4024802700321e7c554878110b245dc0c190d70ed224f4055833106921f143eb8249036e01b4288879905c2071c0158ae515d61474039402b804602d40534019804e012401180a709d20c140158019049220dc0548b028033006c4a8801880570c1419a8023014e006c3c4893d016a023200cc3050046029c00c80b515dd006601383050092008c05384e9106e00641248b07028a00b200cc04906ae009c18283350046008400d87d3217a4cf40e5893d266e460400c867f0c02167c03380270046029c20681b104e2009c01181bd014d006600c824300560c14011801b0fa6460419a893d00424cdc85e81c30c02009c02483570b3e194c033cae315ca4eac51640198056008c00d87d323020cd449e83050b621aec5b480191c0900ae00d8411081a1c4468e82088033008c053802700361f4c8c080ab066a24f42d880190f1a00840e58463005602f41d486f500ce2e640698d4b054230dc05a8da1199102ae0138023014e02d4571408d8092008c04684e8805b0cd400d8789127a008c0c1802c81532bbc2098b2e805b00b457b408d95de20dc57b402d80361e24016869b0d5e0cd449e8049168a297c59e877105c208ac4e0407388261dec5598ae505f613044e68897113a21dc460861f0c4a092a036c9e5082627ba024c0ad003601243c58ac90046029c3c48ad308260682024c40d089e01cc05680230042029c00d8ac70092292c357806c809302b40398ac7011a2b540118021018e2b6400d824306b61aec06081f31d32230c4d881750091023605680230042029c00d869b00db01b45694073aa2602b40168ad30046029c010801b158e01b6209804983be2b22016c01b08222f62013c1e10041008e00d885d00430cd400d8021015a008c06c86228047008400d880509d1008600d84630032008403383a900d10086011801b082210340368021005a1dac3c587890f021e3402484e90e521cc442480268093090c16680ad0036165499e82f7072601240e68353108230f4555815b22a5012656c8ad31536044c8c7402d8042090c0368335004602b400d802d003224f402484e90b2a060c039808d0cfe1a8c35980a9074e0e94057821f107202ac5e740af881a2bdc50e8b7b14f902ae00d83350822103c05680230042012427480d90ed21f5c239806d127a16540c1808d25e601cc33f86a30d6602a41d3840d01f62b1c50390191cda4472054c0ad015220e456a80e1153502a6056801b0fc62b8459e89ab155d023605684e90f761652039cad310722cda024c335003624f4208840d0e521cbc39888570c92009e33a80730092009a039c40d08221ca43988675011a01cc1158451033e2bb2046c243005a00642d2821f03b63812039c7310e5e20b416680ad081a08340d581eb08a2067c0548af703e62112010c335004602b400d8073127a008452589350119008619a801b127a02b4208802108d610341759177233243dc2ca84e90e5e1cc432492b1081a11440cf81c315ee04b4542919d1b421c14786407380da008c056801b082210343c587890f021e340398ad915922b4c5258a9b0a5a0bc48cc8a6915aa07f440589b880e7006c3c687810f161dac0368023039a01cc54f8aab148e21041ab852d0f620bac4d8817114fd01ce00d8781004601cc425808d89d21cc41004073869601b40e6801b0f021e2401182cd05e20bac03984e91082295453b8a9321620eec3854073805a008c17882eb08d6008487b801b0f121e3400c82230e5e1cc4112406d804602b400d8acf00da035c0e08a11072a0e9c05f8ab9154601cc52982f105d602ea039c2cd003601cc0468857237d02360568acf163e037c089842b12dd01ce57d877f0f121e0458c8b1f03f6044c055406d815a2b3c011801b011a2a8c039876b0f161e243c08b19163e044c0368a5303f602aa036c2f105d629bc54583bb00d902ae58f82cd0d1e459415682e714dd01ce0568acf06960cd4166801b127a2c9c1df83e511fe236c055807309d216548bb818314a62c640fd897c81571bd43768a6f21622c62046c335004602b400d878d127a0234397872d09d2455c2ca408d866a006c3c6893d015a2b3c011802d0032103403984e90b2a0e9c1d2821522ee455c5088a6f1632294c10f86b300c207dc1328ae680e70cd449e8b27077e0b34208840d105a1ca439888570c9219d458f8b1901ba2c6a036c34b059a10441f288ff11b642c41848b1903e61e245c3402380da13a401180ab00361044207833510ae2124039808d018a038c0938141019a02bc53b815f10061fdc06d87ef1a8e348c26f8b02815f06ac1ab83ed11fe26a40578955037e))))) (q (q (q (ReplayFast.packedGroup 6 0x38a122ca71062a0ed40af81da8477441c8924239802600941ea8ad6846f455c8da8016845717942ec82791e0506a6375822b179208d40d482db18c220ec6344231988a074413390bb04621c72100c7230932080211ac2350b9e179481d4235a08e176481c423384de0ba2117ce1f07e2393a0a9c71502a62fba051c05b00a6028c0734197802a065a100c201224903ae0098025043d00be075802e845b00dc8d442018962014c10090f683df00a40f7422b98763184653883318bd08963d29472844712c4a47852a844301ec93641b79de606dc77a42198a0e500a02bc45500ae42aa10bc9ed1b1107fea11889e83ab176c6f540e383aa115c07141eb87660ec41af914281c71c7c0718e2301c607545388db51c9239146fe862b1f66244445b87230342384413b81fe81c7075422b80e2834f202437e40e383aa12640238a710e42069c071871f03d638dc6d98e411b9a1794107c19f210e38820f5c1d5034e12643638059096a0364181872303d60312105c5e728f1069e0ea80470606069c05787232981069e0ea93ef02ae3ca4008829f0606126402c86c709624a74391871f034e1bf43fd8567099610d43899277018b026c04980c484031c4c2eb41eb80a612c493b89d10e26527a0f3c5e72a4907560ea8dfd03ce07540238e3283cf1c7c0f381d51c45079e0f584b10e46449489381e683d707546bd81d51c9239143918e11224a404c4e881870402373a0eac04703aa35e4391820c83cf014c0f341d58e3e072c0ea805300b612c40f3d27703ce27420eac04703aa37ec6b981eb1ae6508c0c741d58416083c0ea86ff012202141ac80531b3907560e5820f006a121c10584b10da60c04029948f042e17342a194230122232403d89d10dce49b40b981871b9209f409b89bb00c6075443f810302be0c4487491ad019d085e107820b2846085c04893db1191085e0488e16842b13ec2d6420f841e1c7c6c1420f8416072c02990ad1aea15ac6bb420b84161c8c023820d8122383a105c0471af108268908d78840304dc0f690d483f319cc03c41e78a7e050c946935d0869060e2448182839b022405740bb888a02ea0c1cfb312a602d2013c027241240ba013c0271d0a022c76940278122009a023c0470306441c39181da8307011c38f81cd0e46076c22b841f033e060a0e6c0470e3e107c24d80af01261c8c0ed8df71c321104706848124e6243449681cd08ae38520e6c48126461c8470f415b83863662023c6c7008e441c0f3872316da07dc0fc81e70972011c883872316da01ec8fb81f724da0cc40ad871f083e082414d83f9061e067c1008e231c8a36d40e68e108413011c8838d7b02b7011c88386c70da60c040f3872303ee07e438f815b0e46024470c84410936385470680fb1c25056e0f386d30602011c883872303ee1b1c0ad81f9892a039c2ac8557280605c20adc71f008e441c0f3872309721b4c180807b23ee07dc93683310936107c0cf815b1aee0a6c1fc830f0e4207e40ea820182be44443618e5e83f335fc9fd8d8883cf011c0e7d10703971c8c892404783561c7c20f86d3039e12e48fb807b0e460c0c131819f08a22db40fb926d06920fe40e581a1179a079c16f82d9178e2f2c37886f50e2a2f5c5ee8bdf0eea011a0f3d0211daa3fdc3b0903c83971c7c20f819f0606072c0488d831ae607e46bb41cb8e460c0c20f871f039e12e48fb807b04c62db40fb926d040207540cf81cb1c1a079c6fb420187f2057c8558311019e0dcc3908ada83cf35d409c8e1904fa079a0e5c3f90396061c0a681e5126e07ee390860083f312043dc41f799c633440488cb083d702446fb41cf8e46073a0f3c62b091a09420f0c0911aed077e14d93a483b72f8c8b388c9012635ea0eacdaf012235b20e7c3032249073613c947a839712542ad80e6839301bc44f41c39c22021c6f341c18f1e44c427a41bf830e029a0dec193104106de2e78efa836309e437541a7a742069a0d4c6eb05b6319463e8c66834f1d742b387530c9d06867248e11048a37f20c1ce491c22388c0c18e44814700bc26780a283072a346fe415581ce006417f4101857630ca07ac13704e502760208d9519aa372c02d818724f602740aa846d1e8e040408180f51b5105ee18a815f193905d627692b682e30a6c7a5416b903e271a0adc48109063b8a093c6cb024d0526531850d0aae164a0a2c14b24c105062f380ae825b1ba42f283ff1c3d047e2fd811e824f157c06c411f896a15548f5849700b20374367816b09d63c8208ccd8b009a36ba089cda3009a39d207dc037019902be0578de481f31b0407c40c78512031a07cc281090e00d408f80c712fe262447488830ade3d6a00cc01909a503d600c823a81cf006479340e38032436a070c0190e65037e00c928881bb006499340db8032437206cc01908f900be00c802e81af1b04a7191ff018d02be05780d91bc617440488de0815f37c405780d90e46035a057c0af22cd03660578d7081af02a48a040cd89ae3abc05e40af815e3792063c485218102be05780cd018d034692191ff211903366f1923f0872102c2508deb019a37c42a88dab05261b040998dc502ae49848708dde819b15446d58deb27de055c6e280bf0e5e51e2057c0af1b1d031e05780c59b1e022c6f040c18552034205fc439210d02d626f857e815f) (ReplayFast.packedGroup 6 0x332122c5470a863f0211dc4090912260a11cc0350506018a11bc43f084a102c21442358812150ca2891588463242491d422f9c1a111470941b388c211b40d9422da206362c43e8d9a842318bc108422b8d7e006a111c48909ae129c21d9262844310dc475421f89f6008a10ac4b12a45032e33480cb0869082e151820a842718bc26b8211a9ba48ea106c6c12619075649588ea831317340ea40d38ba6173472840cba2a2032c069412583120df4092420b8d82434a065d0f90195082607b8e42840b02446c04201841a35e20c0c1811c3907ee6c380851b49073e0e78d8683ef055c03541df8fb2208c3ed80d883a737cc0448da483a312cc0298813093a176449481b70e1e252c151865516c64e4c21a41cf811e37ca0e5c2ab02e1071625486c50556326c91941bba21a42920dbc4b300a617642548813126224a4387899312961954919843508ba08520d8d01d125506a64b48dc8830302446c341718d8a406c4ca870c82d703346be41559962021465c4133888e360a092c14d024904762b4820a816b122405a40fb896a05aa075c43f08f1039e22280fa80db120403640d184fe0342066c4450199038e87980ea81af123411640738f4a01ca051c27f01ad011e19b804680ff0d2c0dd4079881204ca02ac485291101262488c2a808f0d0496e40198c423882009c71f0da6011c00985910092200c00c4027841238ca00cc0e3220e038c369804700261644024802700fe1bb402a872309721b1c37a86f300f2039c00c818103a2311408e88090aba05c203fc0130da6011c2c88049004e1bb407180550e4612e436386f301ce300405180798dea4e2a013c0470026009c108805581c6441c3918055096a01e436980470026164402480e30d8e009c02d807f1c761bd4379812701b215740aa81d1188a060440487692a5219c48a683eb269a43da0c0c3330686099a0b8c7692a5219c48a683eb269a109a0aac45116d248740ed914d084d01fe8c1914b03bd0156071910700aa011c00986d30b222034024405581c60a6c369804700261644024872302e201fc8a58c4526521804228819f02aa015405bcc7f18aa20dc05b407f81c6441c0e5807900fd05560cf84511822305c4208c0480ff038c25c86d3008e004c2c880490dea005c8ab921d08a238ec5b4914d21ed015602a823480f31b4c02380130b221bb4024c72101c61b1c03c804905361bf2024c079009205540d4407981c6004c22981811292012402384990dde06c439186f703b61c8c0c8807900fd06c624c81ca82ab004c071804702a90606390801308a6038c36381c503021c8c0ed81b1038a06a40e9804903221c8c62284b50d8e507480681cf036e0d8438a8da8839f038c9a69308836301240d481c503a61c8c07186c7030212d40098047002e48748ab90f7229a1c545b48eef210606c481941c581c601240d48013008e1bbc0aaccdb02a906a60e780e280931c840244171a0ea3bc40488e1e8093004c22980e302e21c8c024829b01c61b1c0c08013008e07dc0134049809206a407186c702e206040098723008e009c14d807f8d8e11bc03f836706be005a03fc1c50462101411087a316d2358a03cc3d30f4212e438a807f1b520d9c90e404981c61b1c0b881810e4601e4892805b097207dc0ed91f70dee01220fbc07b09721c5487b934d2326487203cc07903a70a6c07140798e4605c40d4846f0d8e1bf407181810026067c0238079036e0c3c90e802703ee076c373822080f311bc9a691e7004e076c03c81d3034e08ba0dbc361046106a60718171053603aa0b8c0e3220e05c20d3c0b7034e318462d41718e4605c40098047004e07dc92b81da82e31bc4377804700261c8c07186470c7e1b1c01381f703b612e407391f7245208840b8830f0759069e6418c81105e31fa0b8c4b9167e1f7c1c0833b057e1a5a009c71f0025054e2c983e728b504762518c4506ce42ec42d401381c61c8c009910716d9004e3918013092a038c08e84b10d8e06a40db80e300261c8c0a986c702e206040ed417181c606a40d3415381c6054c00986c702e106de89387f883530cfc25886c70686523c9cf87230581069e323811d2132449c29f415381c6004c39191ab0ece069c0a99124834f038c009876702ce203414d864708e2125408e93af076a0c540d3833d067e0f5c84c859b27ea078a0d3c167101a125461c838081d7455c880801680ab08ac13c81b68027038c14d811d0d8e004c39181a704021bf419a88090ff601540fd85070aba39c491c826701d5015636380e305361bf43fd8809066a047419987690aba01520d3c7230026038c37781a9034d07ee11187688353441c07141a796da4494a478154804b00e401b8d6c8027038c883872316da080401280130e4212c40e5805302a6128c0fc4153a91e12c41fc82a681470d9c118401383f6038c88382010e4600940098721045d0156363912724710096071829b023a1b1c02e8a35253a088c2b1856516da48a4a0181a680271c8c071829b04021c8436380a30dfa0cd440487fb046e004c94e85670eb2132c22a907f00224d3402a921d061e311421940138026009427c821f188a4ca2051c6ed01c61c8c14d82450402038c14d872104724a7432387230476054c12381a9042608140e880a2848f455c3de83ad065a1f7c1c0423b8476)) (q (ReplayFast.packedGroup 6 0x54e0a481530606026a0a9c14909aa37241178e15029200347948011007a4ba4a848dae8293076c0068b71045e004c0a9912500a2385c70e800d0902052470f838d125207447078e13001a120407684251b5e405c0d441498026054c8928051092a20042ff81971c1e385c709844f0ba613f40a48c74832f004c0a9912500a2385c24a85ff100246f46e4854d1aea27440b984950bfe20048de8dc9001a384c4528daf02c22d3c395814318510146984858527e6014490041539c2a004c70e849f001a35d40738e12825310d4352842e81ff066422a81a301de4f2a00bc013291e1cb400b40df836e0e32061d2770a923c6c44886ad0bad00a622a84f118d900360068e0c8033141c07f400d801a389c91f800d1c4e2ebc6bb848702a63884205849b011e02146f18d950032067c014801325fa04047168e291b961b042a693030ba63892014ce21003238ac0428d95011e378c2438e2f0d8a030c71486e31c4900660428d95011e378c205848719aa1c9c71780190e5a38b435f8281018638a406f8db10252372c0a7881b030e30cc2ad8185002a00a491e82b9068e0a34a1c40df85021afc24389691b9651b44bf90a72119030e24d85850b864fcc98481b9102213ec15180450e1a246c9e740198a9e023c6f180851b2a37e407c8e2919aa1afc14480df1b96061c61980c300320a8c2ff88c7195638c206fc6bf0816121ca36892901be38920a9cbaf02a6508c8d041539aee054c8d081971615005e2eb84550c2e005c9e54197a7b606620a9c54f1c5e4684259805301621afc6f1873127ba4f6c7188dcb1c521534075c5d904d5037e2e9825081b735ac6be80eb1b01034e6f580891b3902e66b581971b0d01ce0698e5c802f1254259805300b61554283812701b21b2438c928f21662d8c40385b701be054c06d80b902ea01cc23d8043052a005a0ccc455099a22449e58331065e4a0207cc16707f617ec98240df8aaa141c2db80df100e164a03fc77f00fd0276415890510060ec2006c00d1c19018e24e819880071c9c15d84b900fa061c97e948502e6004c2058003051a027497f86bd04d233da001c49b0816120c07c813700c64b94360887908be3f94453800280c7120c7378e07088200d413e81d500c503e624d840b1b8e375c6ec844101f105fe11b85cd0816395c6e8950b1e2e04dc4a78c9702fe1cc472d417b829a24dc6c38d81046e35f2063c0131c7a336c24190ad20da4bf4393866f003a05cc0c382451c76373409b82810d8226ec0638db31bf6040c0bd41979b0a02c46b841459b02023c6f6411b9b1a362c2258d9a818f00d414490c3018d04462f3811a821b173484740d19b4602146c24077a34e003a038c3ab06c607a200cc6c524aa4274151837500ee01f400e9246801f12742e691ae801b120c00c800f093e003403886c5021a002c6e580d105464db414981630022248c03540718032003c0068d95093e120c36282b300e2372c068810da70638b2068c547052615f40b185511bf236c40f6827f026a0432038cd95056605140a58df9253638b406880a30fd611fc715400d822201c40268e2113a205cc241849f0d8a372c6f18131001a253c2a88db108963892038c111009a388493b82a300a6378ca208e29032e01c471641978a861b1424f84830526055c2a892611b6237e409d8196833317344e8817324be258c45384fb125e08849e5419783da09fc086c9fd139501c614b849903ed003e00c8483021a38bc6ca8013094238b408881971b96151c9b682930afa058c2a880311bf236c409a80990d8207b413f89fd001e01c44e54197803204347178111028a37e40098e2d07f64db41498727006238ac45c80a30486478a088cd950112378a050cc2d26ae02840cb927d06fe142a086ce2f2846004c71690ad00223884205849b26da0504360906d09061c9c0cf8429021a4c0a04ed2ff05764e7a00ccd77013a2ebc04780851bc637e46ca80191c5a1cb40888e2f006a120c71581af04fa0fec66a819880330444717803507f633542418289003206668f980631b6204dc6e58187037e18b491e811786fa42aa00cc49f090621ec4958e250bbe02f412884370032224493b86550ccd044600994230e4e4bf47168e211c56067ca3f840b01f1043671485470332372a04ecbaf021a35dc14684830ad2023c0428de319aa02746ca8f4f07f64bfc0888547222238bc3eb81b528d6127c3628e2127e6045c2058e29033e2dd208bc28d04b2045c4928731101d06d69ee946b24ed04369338d77051a2ebc0428de31b6233546ca92ff1c5e1b140da872d0e6238b47188281021906d65d7828d19aa365497f8e2f0d8a38ac0da8e2d0e5e38c42f2826d1c42067c20588a3085224a4714891519ea4c22136d3db27ba014c2598e29290a09ae4098990836b00cc09f8fe5035f21ec49581af1c49060e04c80390a8e04c40c18fb31a8606d488d41f183e221e2134c4410851099e140909e83ab21ec0ea4075894201d444484be84cb09d48eb4261888a135c186425fa18e47ca0e5c8130395095639e80130e7502ce05985ae84a3126c2df424f890a126c21c8fcb1669092e12582ef21090936319878b219900be2179419005d084626d8210816714e4059424b8496136426f905484973e6c26b8f8c8493062c0a681e483e3151c0f842478072) (q (ReplayFast.packedGroup 6 0x9420c890d125a00dc036c5c9097d00de0b383fb23ca42545d14027901a0a540b384811e9e009c2e484bf1256242c20c80370291009e0b38295101a52548f28f5310dd000e310848100da000c0a6807f004e0a3c33b80da80ff000c0a6806d28fe0fec240862d030e41b491e81e50c021cbc0a981af00fe021404f817b1af1027e0048dbf238a38f2042c117014d01fe66d8cff1962339c67d86bf0469000e03680730c420fec2408003013e0a2c0128271010a02dc6ce400380da01cc227862107f61204001807f004a09c405b8e5d1ca221f46dc40b78c42046ca4284d701760124139400380da054c0d79485034e00240018e7502fe38f2001c003018d01fe0af83fb00260a5404e872d0e5e180480c8b8f182243ec03080b71b1101b631083fb00da0534552818b0ac224dc0c28125004a078c01380e902160db424d807f02a639640b5407f80260a54165406d8c4201b403f809f9cb205f46be407f80da009c310848100261cb40fd812104da24a448a94291b3a04b46b5406d8c420fec240930925fa0114a41807f004a09c40048251013e039c7288db91ba638dc04c813900d9039e073811b9c6a36dc05f8dd0813f1cbc04f407fa7e60ae415b819107f6057c9c89305196233bc6738cbf0b92015e26b804880ab026c5d7800d00aa4db400880150afa154491f938300ae10dc222858320c637fc7288db716b218bc3e882311f663ccc0df890880af026c5d7800d00aa4db4018857d0aa248fc9c183fb0902015c03f80730206043472b80cd1cc104367e580ec820712841344073821a01ca03fcbaf001a026c1fd8055270648fc2a8857d26da00c402b801509023ccc128807f013e03b4487890d21d224b425f84a102363672076d0e5244a4b4206ace651bba1ba46e1409f8976428473280cd1cb501fe006809b07f62ebc02a8551247e4e0c9b680151e660944278857d02c606ac41685fd03d2425408583630e62115408792fb18ae31248be807f0051015e24093db0016508c93b819904a209641518731093e09dc06694e71bfd015602a8fe10b060024396906280ab040c04f820d02aa39646c28d7d00aa06bc2e9805701aa21f40ac40d59f5a03541ba81dd04fe43940f6918b1221015e0d78e591ade15340cb4055813e040c1068e591ad612846be8d8502aa059c1fd85fb23ca07940208d8700ae056426d92d5121a24b402a8729042d015e0c9872700ad01060b383fb0bf607940c9909523ca092472c8d6b094235f46c2804102b2042c0768363042e201492083af23960e02020c16707f617ec0f28193212a0554122821700aa24ac48590e503ba0a3418a804104a607bc10d424582ce0fec84a91e5100a49047a793f503ba0994a1d420d89024f6ca119277033206bc1518731048a00246c380df1b11065e72c8d850812127424093788207027c0a98481032e06bc0818e59034f36140648d7c82070fec9ee9423099a06640818251001209c2081c25d07f6057c188840102061384300419782a64f6c72c8d6b1afa12840be8aa5004a03320bec1530bbe135c72c8d6b094236141fd8481081209c46b7854702fa07747a787e3041905f601d80cc813f0a54009809f02ce0fec9b8809d101a52543978481050e1cb493f81fb042e065c22a81a70b9251c4495890b24e210640be8f4f0049027e14a801304de05349ee809f051f0a5400983fb013a1cb422a872f042e180487880b721f607a204fd3dd029a0fec20a8f33154a062c1be809f03c603a4085836d059509de72e80df1cc909be137801307f6120414381fb04ee0a2e14a801307f6057c04e872d08aa1cbc10b860121e210043e180b6850f004c396819884df004c9ed81fb07f61204137827784e202140968d9c84e335fc6b786e91ad909be00993db095e0a54240872d02421154a0c826d1256242c938817d1e9e1bb43ad426d802607ec135872f042d09aea4588a31ca108c6222840920c61f446e88e511b6e08c46ff4269893a367a12ccddb1cc6470c6e042519bb239848e18dbe848b39d406f8e768463137ca85823084870224117cd8b054a366a0fbce751cae39dc0768dbe83eb02c46f441d59b8201346d94113822638f20e8c94f17e906fe871854a837337ac0478d7e836f37140448d8c835f36040048e68835321f46be41978e5a0482036c48124ea2424487890d122a224c49692c300d9063e396858282fb063c6b9415983ea35b20a9cd7f001239820a4c03b1ae504b624f80e71b3504866d08d82813700340a4812d092e026c6e48159235637dc0f681211c3609fc96d806b002a4c3c1ba839326de465ca5f41218292115c096409b845e026c70b854d093a052409691ab1bee003488184571b5e001470d8d9302fa048204dc00d032e378404d8149001a29c40a94197825a00340a491ab1bee05bc24b93712392386c3f191f104ea496a0a9cdaf054a384a04dc005013504b6006812d1c2e054c70d8e150192384a096c22f0259052ea85894f0b5d04b60068153000a026c70d8e15029204b46e4856102962a940c583ef1b5e048c1ba926f002a244403288cd04ea15f433d8df6825b00340a980050136385424081971b5e04b484341979c2a151c0a4800d02a600146c984a11c36120420494fb25c237da0a9c22f032e36bc0a98e17001a052470a83031ede37820cbca710291) (ReplayFast.packedGroup 6 0x1bfc2408409009a24dc87b80510546009c01b80af1c6e0754a558e38806f10dc24f93cb112213ec32a8fb7131a263c463895d006e46bca718e00806f538c7014027803a000404d923f0046055c49b8051009a00841498065002a01ac232812302e6498424f8481097e009c0208037126201dc4c9821e804300040118157013648fc2a8801d004a12042048df1004236fc73089371cd24a8c0e840238002026c91f8551003a127c37f80250812008c03780890042034c0db80431b561afc09a854700f2253c25e80b48047000404d923f0aa2007424f86ff0902102403a86bf00e6013402a8051004602bc6e681d5296e38e2011c49f13a212cc02981f901de008c9e58993086e4e1a039c0750002026c91f8551003a102406981b71b1e362c2f3814a80ab01d404d80010aa2007402a81b7045e363a02ac001013648fc2a88baf0dfe009402a8231012a188202ac09b003a013435f8001247e15445d7849f0dfe12040398055097e24ac48590e500fe025471b8dcd00f2075204ad27713a2523c06182b7256901fe7008dc700f236b203ac001013648fc2a8801d0dfe00946f88da3022636fc7308dd90bce06ea028c18903ce3972000c02500062dc400082cd002d000e0128003005f0b345b8402580260094028802f08ae398a017c013005e00940288e3f087201d40a08a7127de37040ab90871bb501d60098025060601460c082cd003a073a012c02508ae009403a802f0026000400182cd012244944b480511ada06a46c04075804a115c0128013005e520c0008003059a0244892820100a244746b78d810a9a35f424084090ba601fa012c0250a1200940178075015e0224049809b14e202540268439023236740db8141210d02560178e371b9a36cc0a0872d041d01d61818025802600bca418001000601d41668091040235fc6be8003019a009411b8aa50409000605781db113e00041bc4075800602446bf8d6f0a8e35f401780030122447416682010026520c24081b1017900be0098075005e3694045801d03a500be03a802f002601bc0298a71060637046f9809308ae27449f7835902e6055c2f390a51bb501d60178457005e01d404a8093060637aa04ac09500ea00bc538808b01260c0c9f78ded1b56363c0ab80631b8901de03b88ea812b01d404a809f012a01d4166849f005e120420480c50126441c26a80ab1bbd027e0498dea812b00bc9ed8075093e12640459299221602166cd82471b1501d604d818f00ea00bc538801d01361b4c18093ef02ae01cc0428243036d0216963801127de055c00984b313a21b9c39680fe80eb026c01792c7006200449f78157025629c400e849900b21b4c1808075036e034c1218547017637a203ac4af044a004c97589d1065e1cb422a85d70bf24f2c2dd80d880e737ac6d58dc50222421a02ac5ed02223942017c017059a00bc0ed404ba8f204747ac402f802e0b340098181002e0b34009802f092a44944e880510966014c0c6880d02ce2cc421a81430c2900be00b80911fc2005c1668091224a4f6c6c08d7f08121b142144019892a0164257855501b21b2409381650bf62d3c0eb91eb0031005e00e809b001a005c02a802f113e01540479423009637c2036d4090b05015644f801300aa361c6c0848124ee1cbc151853b01be1cb40994055913e004c240808f028a073c93b82a30e5e37d406f872d256500be44f806f284602e200bc01d013600345d7802f113e005ca11889f00de02e497c804b847e11140fa87d0802f005c44f40439be63714a858df0805f00740068043175e003404d801d005e07fc02a804b2a22227a02acd7f047e3982025c89f00de274405c8173047e37c472b80f11bb100be0178043888a3f840478de8805f004c257804b113e016ca478053033648d4a2080c300861cb422a802e809706e4088889f052a004c257948f00a649dc4e8819b246a030c188872d08aa175c21790f526b6141c0729133182231ec623826103fa37fa00ec09b001a015400e8002808343847014037a1c237ea013d0e11c0100769b68031002215f42a8923f27060fec013801d00e651fc31080370082368c7308e690446395a020c481021900de71b8e351c72032471e401d8c420a4c0b1806b08ca4db401880150afa154491f938307f612047998251003a03b424d8911121a474c496803704b201b41fd81e9212a06f4085836300e23954a4a403787f6120435f826b097e03542e481e9212a042c1b18731292a4bec9f340278c421204005930904a251fc039810c803b38dc6e691c31b65000e02a809b001a12045d78621000600740aa802701a2396401b80db1cb235ac0258d7d02ce0fec24085fb0082079484a8d8702e6064c3948d890bd601d4127831303b9009e31080132906009a00ecbaf001a026c02a800302ce113c31080f928fe009c0d78037003a02540048085225a04040d981f6812b35f443e8d6c810b00246df8e570272136c27e8b8d14c62e2a00ec00d013601543108baf000603e4a3f8027006e06bc03781670ad2113c0d58409014a25a400e8d851afa35bc04a85d309fa15344458f17115a361c0a3906d257e2e3200ec96902ce00246ec8cfb1cae021473a90ad00f647dc337801d002244da042c5d30a9a1204204807f884a4c0a01bcd79001238f2013c16709020a544069495004e)))) (q (q (ReplayFast.packedGroup 6 0x540402a40b5816a4dc404f40b5892e05948e487e30d7e059424b925b2866010c13a845900a90006000824a815f000410440ad8002056a055c0010385029e0008ce2814b000477c40a380023ad204bc001012d027e0008e4a813700047d040958002425a049c0011c8d0246000905c811f000482c408b8002416a044c0011f1902160008d5280ff00046da407b8002417a03bc0011c9901d60008fba80e700047b2406b80023f0a034c0011b9d01960008e4e80c7000472140598002400202ac0011bf901460008ec2807f00046cc400f800200fc0289299210a3bcc8488fe720721ea47bb8f5d20ae424c80782750892003a01fc00100aa0b3494c803b02b6000416686ff23de115401f82630342010c2c182c5044e2f2a02ac05500023bcc7f383030002415c84290910892092c8498627005215f40874055800200ec02a923f1f9d015622b925b04ea47bc018923f000240f48109037207e112446240518002440c6bd404f800238ca025c0011c91010e0008e22807700046bd403780023912017c0011c21009e0008de6804b000477940238002415a010c00120c1007e0008ede802f137c0c1400f80762312006c72f0c01000e3ad86a1225500060008003001a1214166800f1c42102c24d8091273a08a46bb800b1b96005c71784b9003e389c8f7942d24b6004401f8e2904ea43dc6fc854d0415007e0008003001a12140078e210816126c166939d045202446bb80171c5e007c714800b1b96151c36089cf08521fac0cf87251c61007e0058dcb0a8e4fcc151827b0d82272c0f6857d1bf1005e000800d059a003c710939d012235dc114800b1b96126c2058003090a005c71391ef285a00fc7148bbf1bf1005e00186bf00020034166800f1c424e740488d770452002c6e5849b081612142a38927119e15f480d8df8801f000400682cd273a000400681e100a6007c258800f0002003400180171c521274114912d13a249dc92d91ef1b9605cc1518275007e15343608df924aa232c712802112ba174ca18401f80020034166939d0002007c71480031c5e1afc007800d059a1b4c02984b3012208a46bb912d1b96153407584b300a638c42ff8737025212cc8fd818d0286143c2629346803f000400682cd002e4e72007c001001a0b349ce80011c4e007c0068017001e07840008e290966014c6698cd50006002c3378dcb24ee018c1518db1007a05742be83111bf2032c0518e2a801f000c0008e2f0d7e38a424e800d059a1b4c4e8927702e60a8c39b8bf909f6003c03b895f086e264c7d18890803f0004114800c803b131c06c4003800600047164003803a00040068093015e0c0c001401d803a000400682cd273900760008e2d0006115c00191070002389c00b8e29001a004c717849f1bf2406c2d088cd0caa24c41108890802f000400693db0451000e00081e100190006000808b000200740e6809b000648fc00b4003800201bc00f80d30006111400f80370001000e000808b0002022400f809b000615446d5926f121a24b42508481022212fa00fc00101160072001c00100de000c44f4001804a007c1668005004e36740118001045a367a000c02300b2007c01282cd000a368c0008da5004e367424b80dd0d7a00bc6c88c7729fd00be0118025003e0b34002802723563672013c01f059a009400280c50046368c63b857d1b2200eca7f845b00a9008e012802f003f026c00f923f004e008c00f801d01360094240840900a2010c6d18d8f1b3a040c6cf85430aa2362c9b58bf480870a4ca1190ad20da1c9c05785510022013c0cf845100ca055c0d18619065a0414394860718aa071c5a940278046007c00e809b0002009424084091cd637cc73a849d0aa248fc6e08e630d8252aa011c09b003e0a4c5d7801d004a154491f80230086012c6d18d971b3a362c21c8141004d012e25a923f0aa20a4c01284d5057642b4836872700f600440ce819f08a203ec034838108ce4e7c39492b500960fdc17b825717620d841b6836f075a093440787510cf21c742cb8115133a330c63d40438046026c00f923f0aa20a4c00e80252846368c6c78d9d18ee362c2f38027a10e36340ab9261004d008e04d801f247e154400e80011b4a008c6e08e6309aa107c0a080bf1bb5008e71f8da50fa2014c26a92e90aa248fc6ed81731b82484c731401f975e007404d8001004a12042048017015e073c00f947f113e0514047807b09720aec2ed8d85196235e488e807d0d82093c9818d730a9a0a346b78bf12459007e00e809b0002005c0e780af175e009425a889f011e42b403d819b057636146588011003e01f40ce92b50e4e360c0d68d73051a02b2010d07f042a1152000c0210116010c0128021059a00140008d9f004608b494c4023804a008416680050086367c01180c91b35010e0128021059a001406280210116008401186bf0002010c7bc84d10036059424b8025059a0014a198d9080870084045802500420b34002849f1b3a010c6c68aa5010901560668d9a8087009401082cd000a36740118001093e151c084857d1b21008e0108025059a001411e40218002127c04d801d052648fc011815700ca00c401080d3019a366c01bc0891bd1009e8708d908043008435f80230002055c04d829300ca00540358465024605cc230801124c248fc2a8801d093e) (q (ReplayFast.packedGroup 6 0x57c1fd801f030e2a94006c00d03c9007e0af83fb059a2ebc0248085003e01d409b802500f60a54397809d0c02023c2ea937b00410126023815f07f6135c01d8069009217242e593050125011e3968232804b12dc9f98191008e0ae49c84007800e00da00cc0190c162d6a00ac40b260d001e03180150056009c003800109e2178c08380af16b6008c395860a804708cc22a8b50800f29c40ed40018002001a00ac01516de009418180050045005600a802b800a010a00ac303007601dc031802b005e016414d84f100fe010c26c813f04f2035c5bc820304665004395801480b318ec248806500861784204805900d2501c93d80930a82071202cc4d7009210dc5b08202805700bc02c805500fe0a0c01591f280b3124402a805901ea061c93d85412036233c0ca89d1009d016602a823900572204466901a8007018c00180770026027c0158059008601bc02a848b066a01840338079023e084c01b40798086122c108807e80df00ac02c804300ce01848d5803709ae122c0408aa500d2151c03c86c104f61c94032924f23be01ba03cc07900b1020601581632866119414c8043006e135c19a80a709e201fc03c8665010201a409a827b16f102060c58185024a087405040798086012c119863080b300ac033802f247e1c9c014c57d021e15440148059004500a6119800125f600a2030c0790086024c01b80610812122c25585430e4e00bc392808d00c901860218093006e08cc025848b0956135c2a1806080f3019c021923f005e46ac060805480df1fac905406780de449401d8009005700ac013405d8ab6017406c817500cd00ae043802f005648fc0e4402b805e0204015804280c3189c36080b6805700dc001803b00ee154426b85e3020e13c40578b5b0e52182a001c003005501462448409258a3a02001c087000600ba020c569092205a405240038006020401540198bde178c04a400f9e9605d4704400789b20222001c019008600ec020802b0006001c6278069031e03f2003c0030056178c24484d7095a027c35f800f000e01a2001c02b0ad2000c278807f020e02bc883813b09ae2d2401c809f00f2055c0344041807600644cf80368033006400dc5510075006600d8043000600642b484d709e200ac2f18107015e2d6c398860a8057000c013401b8086000c02a803b004e012c1198455016a18ac00c84d7091203f420b80691222313c0a891d3013e043c5c886db0ae6028a00cc06f003600da007c13102ee487ca5040038056014402081ab00de00ac02f800f0032124400180430126102426b85cb0d8a429c3e44041895a000c00c802b0922024c021840909ae01fc09f86c5260d00ae01580410076441c00c80030126150c01784ad00aa08ec021402b80824e0c01d4019805601bc0d5801900be4492015c037010601040d5806f0032017c007829102c21cb4397802b04661154030804a810700dc0418043035601bc00c805f001e0104396845500de063c6d08291091a01fc93a8909218a46cc034814f0e5e038c030c0650f56305c0308b948107000c0494041817615f403781ab0176017c00c804309ae000c02080930a86020c1208e1a808302ec021809f00de06ac02f801909ae000c0b182930082150c041c0a300a901062a580408063002401d401599ba0192001c003060601bc0d5800300be006402184d7002a027c115857d00a90056021806f0356000c02f80190062386c83183fb26da154400a809b1e66470c0354031808601bc0d5800300be0064017936d0aa20054018807f1e6601e403440598ad2024408780590466022c2a886290112136401440038076020c03780bb00061cb4892400380de44940d5806f0466010c01d8baf001e02cc26b93e91212245422a80bb0dfe368414880ad009e12bca0c8c63017a3d3c001875b0ff6086421640bd89ae15a425684f100fe02f409f814d171502f603492ed00fd02ee037803b00124492038c3f900e1028e24580a2805743ec0154047865e011a05bc409040d02ce0218233224a39649b8803680f31afc26b8489081212b42a38079026a026405b88e9112a253c05940b980fe099c04940b7891e1c22051c409095a1afc05c400f801e3cc40514051810600ba007c051007602dc0078491095a010c20482b322ea151c2a18069154a024a05cd451247501467aa8050816f00ec8ad803b1eaa02dc007c00f006d02de13e825f251502ae0308bb28057455c56d80ce801f44940158569001e06943968009813e0024021402ba24a15a40079321005615a400781a50dfe08cc22a8167101a0fec14a93710e5e24141da809300ca49fca09402b815615a400793210056027a055c5691eaa003a015c2890c522214015401b8032006c0d5923f015502be057807e816b11540d58107009601fc02180f709b6160c3158b5103822d52056c4432851006e00c81ab113d006601b800f801e028c91f80ac801f003c05a803b003600fc10184ad02ca4a7c98886ff066a00bc02a872b00320ac403280b90125006e831803f02ca125c021801b2866015200dd23f005e0ac42458409095a1afc0b28497050a006c86f84d112fe3de498e894d012617fc9198064816b003c01d803f095a059405a8093016e4c4494f872b005e015403282b10173204c0b840b7813e059424b91ef24b650cc021803104ea) (ReplayFast.packedGroup 5 0xc00980210966001424a805b015e041c011878f002e007427a40238e5a012c2c184550c562d5200bc6c90f1e49a2003c0070e5e0192003c005092a20348398069003e0154001801303560084259829500ee016c41680070aa205b434a803b0126077c13e812f1705001e0028495101a41cc03481ab0086007c02a8013052a01dc03f80070126005c0b78063015e041c01d84db04fa2d3200fc0050e5a004c0d58335014e0034001802124ee4d6c2eb401b847e10dc03686208007000c01f40178aaa4ffa005c4a90395001e40984a90bba05e2000c003000100160018019013e00fc0218005006e006c03f84df003e008c7d9890f21d2001c013813b002e2fd48f0806901260194a8887290041001e001803909be00fc00580690b5e17240034023800600fc0218019000a027c31380230095007e001804309be027c01f8005007600c409f8281004e303c00a86270e4e012a00dc0030032027c01f8043000a006c00f803b006208fc01384370b66005200fc019003d008e3938000803f000c01f80430aa2001200dc003013e00fc0218005046608fc00d40198006004c000401184b64e92006c7630ea218fc20d4007826a02640b183fb03ca07a40b980f30c89000601f803700c6001c0068551003200440d580af020e13c4000844f04062d42008c063000e00342a880190152017c16684f10002113c1018097111a240c1fd936d18a2004418e9309105a17843008c6a8033007c0d58551020e02bc278800100321cc4011401f8aa2009c4e8817300a6007c005930909e20004012803313a205cc0058025031a0b345d784cd00a64c24259812b00520a4c3988601025201c4287875f036900ce01481630e6217543008b9a804b024403590632426026a00fd2c7007a13c4000801f089e080c1818107004e02bc5a8401fa58e00f400084f1003e06ac057810700461cac00c401f803e4f74013401f93a205cc963803d00fe01a40218047242500360038063001a007c00ac09f016201da006c00d002a008200fc00d004d005601d801f001a014ca208027027a01dc04985430029007e00f803a804301dc026804e803f003401380690bc61cb4021823300ad005625486c500a2010a006c01f001a00840a6893700290086020801527b600ec010807f013e01dc034804f006607c47f24015807602e404f400d87f600540c3814d0862003200ac01f0076124400a93db2612011403b8069009e1b1439685470816129448e819f22f2012a00ac015004304fc09b8072802b1244010817313a2241c03f80770126013c26c86c500290086248807f00ee01a404992510d8a12a490f401f8062))) (q (ReplayFast.packedGroup 4 0x4c03b800f00760004032890510260044017872d07f6012c07186eb0f5602aa008c2cd0016015414d8001002600140b3890500ca12544068077001e00ec0018255170a0044237941d16521664155827917e61bac9f281d92591002e00b8013000e01dc013800101260064017872b0016019200cc72d002f004c03b8007004e000404984a9001e00ec02580050006010c204848d0c56005c4b4858300d249c42a69278802f003c01d848d0812001c0138001012600144068167002601dc01a849503e601fc00b841d1222242448988cd218a220c00c8069027200b42a692b922e609d435e837503d61bf200cc01300ee001c013800f00760014001869f23d1003e007802f247e001200ac007004d003e0018015059a00aa000c00327b60064000801d0b86006c00c84b703364914007401d80321614000401b803a12dc00c80010aaa207400c8191096e4b2400d401d803203e4000401b85864fca00cc00525fa016c070802a801f20940ce800e802f136c031401588ae0062007c3dd00f9001e0028003001e48fc01d8007013e005400d8042801f000c015800783560014003845703b5001e00284950026029c001833503560a5401084b3003e0154021800709a2005c2a8800f00ba00ec30d806904fa04bc6074017800e06ac021801f00aa) (q (ReplayFast.packedGroup 1 0x3c01d80070012009a000c0150002024c0058005014e0cd402a880d02ce0a6c0068011169e490484c878f28390046002800b00aa018c14d8167101a) (ReplayFast.packedGroup 0 0x5000200ac00140058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38361 : (runProg 6 (evenMask 217) (s38361,get4 s38361 0) p38361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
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
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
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
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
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
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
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
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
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
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h68 h85 h94 h98 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s38361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3198,(R (R Z7523 u98 98) u104 104),(R u1 Z3 1)⟩,⟨Z908,Z4136,Z908,Z908⟩,⟨Z1649,Z5451,Z1649,Z1649⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6800 u4 4) u68 68),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z355 8),Z3378,Z7791,(R u8 Z355 8)⟩,⟨(R u21 Z1105 21),Z4376,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1906 37),Z5772,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2649,Z6889,Z2649,Z2649⟩⟩,⟨⟨Z592,Z3617,Z592,Z592⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4604,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2193,(R (R Z6026 u4 4) u68 68),Z2193,Z2193⟩,⟨Z2817,(R Z7021 u108 108),Z2817,Z2817⟩⟩,⟨⟨Z747,Z3811,Z747,Z747⟩,⟨(R Z1499 u85 85),Z5100,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2353,(R (R Z6726 u4 4) u68 68),Z2353,Z2353⟩,⟨(R u121 Z2973 121),Z7209,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3257,(R (R Z7644 u98 98) u104 104),(R u65 Z27 65)⟩,⟨Z933,Z4196,Z933,Z933⟩,⟨Z1771,Z5478,Z1771,Z1771⟩,⟨Z2547,(R (R (R Z6839 u4 4) u68 68) u98 98),Z2547,Z2547⟩⟩,⟨⟨(R u65 Z450 65),Z3441,(R Z7820 u108 108),(R u65 Z450 65)⟩,⟨(R Z1144 u85 85),Z4440,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1962 37),Z5820,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2677,Z6914,Z2677,Z2677⟩⟩,⟨⟨Z665,Z3665,Z665,Z665⟩,⟨(R u27 Z1365 27),Z4666,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2229,Z6180,Z2229,Z2229⟩,⟨(R u120 Z2887 120),(R Z7061 u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z772,Z3841,Z772,Z772⟩,⟨(R u94 Z1542 94),Z5163,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2385,(R (R Z6744 u4 4) u68 68),Z2385,Z2385⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7269 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3283,(R Z7665 u104 104),(R u65 Z69 65)⟩,⟨Z985,Z4252,Z985,Z985⟩,⟨Z1824,Z5552,Z1824,Z1824⟩,⟨Z2578,(R (R Z6855 u4 4) u68 68),Z2578,Z2578⟩⟩,⟨⟨Z499,Z3512,Z499,Z499⟩,⟨(R Z1195 u85 85),Z4504,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2067 57),(R (R Z5969 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6950,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z692 u30 30),Z3719,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u91 Z1390 91),Z4724,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,(R Z6456 u98 98),Z2276,Z2276⟩,⟨(R u57 Z2916 57),(R (R Z7129 u98 98) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u8 Z791 8),Z3878,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1564 27),Z5221,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2429,(R (R Z6762 u4 4) u68 68),Z2429,Z2429⟩,⟨(R Z3102 u108 108),Z7365,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3306,(R (R Z7747 u98 98) u104 104),(R u8 Z261 8)⟩,⟨Z1037,Z4316,Z1037,Z1037⟩,⟨(R u101 Z1889 101),Z5736,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2618,(R (R Z6871 u4 4) u68 68),Z2618,Z2618⟩⟩,⟨⟨(R u91 Z541 91),Z3570,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u8 Z1218 8),Z4552,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2137,(R (R (R Z5999 u4 4) u68 68) u104 104),Z2137,Z2137⟩,⟨(R Z2777 u56 56),(R (R Z6994 u98 98) u108 108),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z710,Z3756,Z710,Z710⟩,⟨(R u91 Z1422 91),Z5033,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2317 101),(R Z6570 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2941 121),(R Z7178 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z822,Z4076,Z822,Z822⟩,⟨Z1606,Z5383,Z1606,Z1606⟩,⟨Z2447,(R (R Z6781 u4 4) u68 68),Z2447,Z2447⟩,⟨Z3155,(R Z7454 u108 108),Z3155,Z3155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u94 Z3202 94),(R Z7529 u98 98),(R u1 Z10 1)⟩,⟨Z918,Z4150,Z918,Z918⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5462,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6804 u4 4) u68 68),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z362 8),Z3390,(R (R Z7799 u104 104) u108 108),(R u8 Z362 8)⟩,⟨Z1114,Z4392,Z1114,Z1114⟩,⟨(R u37 Z1910 37),Z5778,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2656,Z6896,Z2656,Z2656⟩⟩,⟨⟨(R Z614 u108 108),Z3632,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1329 u30 30),Z4624,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2211,Z6044,Z2211,Z2211⟩,⟨(R Z2827 u56 56),Z7028,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z753,Z3817,Z753,Z753⟩,⟨(R u94 Z1530 94),Z5129,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2367,(R (R Z6730 u4 4) u68 68),Z2367,Z2367⟩,⟨(R u121 Z2977 121),Z7232,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3262,(R Z7648 u98 98),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z4208,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1788,Z5488,Z1788,Z1788⟩,⟨Z2554,(R (R (R Z6843 u4 4) u68 68) u98 98),Z2554,Z2554⟩⟩,⟨⟨Z471,Z3447,Z7836,Z471⟩,⟨(R u21 Z1151 21),Z4452,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1972 37),Z5851,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2682,(R Z6924 u104 104),Z2682,Z2682⟩⟩,⟨⟨Z670,Z3689,Z670,Z670⟩,⟨(R u27 Z1377 27),Z4674,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2233,(R Z6254 u98 98),Z2233,Z2233⟩,⟨(R u120 Z2894 120),Z7076,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z776,Z3860,Z776,Z776⟩,⟨(R u94 Z1546 94),Z5176,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2394,(R (R Z6748 u4 4) u68 68),Z2394,Z2394⟩,⟨Z3063,Z7280,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u120 Z3292 120),Z7675,(R u1 Z100 1)⟩,⟨Z1011,Z4268,Z1011,Z1011⟩,⟨Z1832,Z5611,Z1832,Z1832⟩,⟨(R Z2588 u98 98),(R (R (R Z6859 u4 4) u68 68) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩⟩,⟨⟨Z505,Z3521,Z505,Z505⟩,⟨Z1199,Z4520,Z1199,Z1199⟩,⟨(R u121 Z2100 121),(R (R Z5973 u4 4) u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u101 Z2732 101),Z6955,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z698,Z3726,Z698,Z698⟩,⟨Z1394,Z4912,Z1394,Z1394⟩,⟨(R u37 Z2287 37),Z6488,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2928 57),(R Z7135 u98 98),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u8 Z795 8),Z3882,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1571 27),Z5324,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,(R (R Z6767 u4 4) u68 68),Z2435,Z2435⟩,⟨(R u57 Z3110 57),(R Z7401 u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),(R u120 Z3310 120),(R Z7759 u98 98),(R Z296 u72 72)⟩,⟨(R Z1041 u68 68),Z4328,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1893 101),Z5752,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2626,(R (R Z6875 u4 4) u68 68),Z2626,Z2626⟩⟩,⟨⟨(R u91 Z550 91),Z3577,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,Z4566,Z1232,Z1232⟩,⟨Z2142,(R (R Z6005 u4 4) u68 68),Z2142,Z2142⟩,⟨(R u120 Z2781 120),(R Z6999 u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u94 Z714 94),Z3763,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1426 91),Z5072,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2329,(R Z6618 u104 104),Z2329,Z2329⟩,⟨(R u121 Z2945 121),Z7182,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z829 u72 72),Z4092,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1629 u30 30),Z5405,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2451,(R (R (R Z6786 u4 4) u68 68) u108 108),Z2451,Z2451⟩,⟨Z3170,(R Z7464 u104 104),Z3170,Z3170⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,(R Z7541 u104 104),(R u65 Z19 65)⟩,⟨Z924,Z4164,Z924,Z924⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5466,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2499 57),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R u8 Z369 8),Z3415,(R Z7804 u104 104),(R u8 Z369 8)⟩,⟨Z1134,Z4404,Z1134,Z1134⟩,⟨(R u37 Z1914 37),Z5787,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2663,Z6902,Z2663,Z2663⟩⟩,⟨⟨Z618,Z3639,Z618,Z618⟩,⟨(R u94 Z1345 94),Z4640,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R Z2220 u108 108),(R Z6064 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u120 Z2837 120),Z7037,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨Z759,Z3823,Z759,Z759⟩,⟨(R u94 Z1534 94),Z5151,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2375,(R (R Z6734 u4 4) u68 68),Z2375,Z2375⟩,⟨(R u121 Z2981 121),(R Z7251 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨Z35,Z3267,(R Z7653 u108 108),Z35⟩,⟨(R u91 Z967 91),Z4224,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1814,Z5496,Z1814,Z1814⟩,⟨Z2561,(R (R (R Z6847 u4 4) u68 68) u98 98),Z2561,Z2561⟩⟩,⟨⟨Z480,Z3460,Z480,Z480⟩,⟨Z1158,Z4472,Z1158,Z1158⟩,⟨(R u101 Z1996 101),(R (R Z5956 u4 4) u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2688,Z6934,Z2688,Z2688⟩⟩,⟨⟨Z675,Z3694,Z675,Z675⟩,⟨(R u91 Z1381 91),Z4686,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2237,(R Z6318 u104 104),Z2237,Z2237⟩,⟨(R u120 Z2903 120),(R Z7087 u104 104),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z780,Z3864,Z780,Z780⟩,⟨(R u94 Z1550 94),Z5190,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2406,(R (R (R Z6754 u4 4) u68 68) u98 98),Z2406,Z2406⟩,⟨Z3075,Z7311,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u120 Z3298 120),(R Z7737 u98 98),(R u65 Z126 65)⟩,⟨(R Z1015 u4 4),Z4284,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5708,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R Z2592 u98 98),(R (R (R Z6863 u4 4) u68 68) u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z509,Z3531,Z509,Z509⟩,⟨Z1203,Z4530,Z1203,Z1203⟩,⟨Z2117,(R (R Z5984 u4 4) u68 68),Z2117,Z2117⟩,⟨(R Z2748 u85 85),(R Z6972 u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z702,Z3743,Z702,Z702⟩,⟨(R u27 Z1398 27),Z5012,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2296 37),(R (R Z6538 u98 98) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2932 121),(R Z7148 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z806,Z3891,Z806,Z806⟩,⟨(R u91 Z1585 91),Z5370,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2439,(R (R (R Z6772 u4 4) u68 68) u108 108),Z2439,Z2439⟩,⟨(R u57 Z3124 57),(R Z7427 u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3327,(R Z7773 u104 104),(R u8 Z306 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4346,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1897 101),Z5759,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2633,(R (R Z6879 u4 4) u68 68),Z2633,Z2633⟩⟩,⟨⟨Z560,Z3591,Z560,Z560⟩,⟨(R u120 Z1240 120),Z4584,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6010 u4 4) u68 68),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u120 Z2792 120),Z7008,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z719,Z3780,Z719,Z719⟩,⟨(R u91 Z1430 91),Z5082,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2336,(R (R Z6716 u4 4) u68 68),Z2336,Z2336⟩,⟨(R u57 Z2949 57),(R Z7192 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4104,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1634 94),Z5421,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2455,(R (R Z6790 u4 4) u68 68),Z2455,Z2455⟩,⟨(R Z3182 u30 30),Z7477,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3237,(R Z7545 u104 104),(R u65 Z23 65)⟩,⟨Z929,Z4180,Z929,Z929⟩,⟨Z1734,Z5471,Z1734,Z1734⟩,⟨Z2537,(R (R Z6825 u4 4) u68 68),Z2537,Z2537⟩⟩,⟨⟨(R u1 Z411 1),Z3433,(R Z7810 u104 104),(R u1 Z411 1)⟩,⟨(R u94 Z1138 94),Z4424,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u101 Z1941 101),Z5796,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2672 u56 56),(R Z6909 u104 104),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R Z640 u5 5),Z3645,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u94 Z1352 94),Z4652,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2225,Z6121,Z2225,Z2225⟩,⟨Z2845,Z7047,Z2845,Z2845⟩⟩,⟨⟨Z765,Z3833,Z765,Z765⟩,⟨(R u94 Z1538 94),Z5156,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2379,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2379,Z2379⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7259,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3274,(R Z7661 u104 104),(R u1 Z44 1)⟩,⟨(R u91 Z977 91),Z4236,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1819,Z5507,Z1819,Z1819⟩,⟨Z2566,(R (R Z6851 u4 4) u68 68),Z2566,Z2566⟩⟩,⟨⟨Z492,Z3496,Z492,Z492⟩,⟨Z1182,Z4488,Z1182,Z1182⟩,⟨(R u101 Z2000 101),(R (R Z5960 u4 4) u68 68),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2693,Z6940,Z2693,Z2693⟩⟩,⟨⟨Z682,Z3713,Z682,Z682⟩,⟨(R u91 Z1385 91),Z4700,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2241,(R Z6364 u98 98),Z2241,Z2241⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z7110 u104 104),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩⟩,⟨⟨(R u8 Z786 8),Z3874,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1554 27),Z5214,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2418,(R (R Z6758 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3096,Z7341,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3302,(R (R Z7743 u98 98) u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1028,Z4296,Z1028,Z1028⟩,⟨(R u37 Z1879 37),Z5712,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2600,(R (R (R Z6867 u4 4) u68 68) u108 108),Z2600,Z2600⟩⟩,⟨⟨(R u27 Z515 27),Z3564,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u8 Z1209 8),Z4544,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2130,(R (R Z5994 u4 4) u68 68),Z2130,Z2130⟩,⟨Z2772,Z6978,Z2772,Z2772⟩⟩,⟨⟨Z706,Z3750,Z706,Z706⟩,⟨(R u27 Z1402 27),Z5021,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),(R Z6552 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2937 121),(R Z7153 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z813,Z4060,Z813,Z813⟩,⟨(R u91 Z1592 91),Z5377,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2443,(R (R Z6776 u4 4) u68 68),Z2443,Z2443⟩,⟨(R u121 Z3142 121),(R (R Z7445 u98 98) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),Z3372,(R Z7778 u108 108),(R Z348 u72 72)⟩,⟨(R u21 Z1098 21),Z4364,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1902 101),Z5767,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2644,(R (R Z6883 u4 4) u68 68),Z2644,Z2644⟩⟩,⟨⟨Z584,Z3613,Z584,Z584⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4592,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6018 u4 4) u68 68),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2796,(R Z7013 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z728,Z3789,Z728,Z728⟩,⟨(R u21 Z1467 21),Z5093,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2345,(R (R Z6722 u4 4) u68 68),Z2345,Z2345⟩,⟨(R u57 Z2953 57),Z7201,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z897,Z4124,Z897,Z897⟩,⟨(R u94 Z1644 94),Z5444,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2464,(R (R (R Z6796 u4 4) u68 68) u98 98),Z2464,Z2464⟩,⟨Z3192,(R Z7505 u108 108),Z3192,Z3192⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u94 Z3199 94),(R (R Z7524 u98 98) u108 108),(R u1 Z5 1)⟩,⟨Z911,Z4140,Z911,Z911⟩,⟨Z1652,Z5452,Z1652,Z1652⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6801 u4 4) u68 68),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z356 8),Z3380,Z7793,(R u8 Z356 8)⟩,⟨Z1107,Z4380,Z1107,Z1107⟩,⟨(R u37 Z1907 37),Z5773,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2650,(R Z6891 u98 98),Z2650,Z2650⟩⟩,⟨⟨Z603,Z3618,Z603,Z603⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4612,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2194,Z6032,Z2194,Z2194⟩,⟨Z2821,Z7022,Z2821,Z2821⟩⟩,⟨⟨Z749,Z3813,Z749,Z749⟩,⟨(R u94 Z1527 94),Z5101,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2355,(R (R Z6727 u4 4) u68 68),Z2355,Z2355⟩,⟨(R u121 Z2974 121),(R Z7228 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3258,(R (R Z7645 u98 98) u108 108),(R u65 Z28 65)⟩,⟨Z934,Z4200,Z934,Z934⟩,⟨Z1773,Z5479,Z1773,Z1773⟩,⟨Z2548,(R (R (R (R Z6840 u4 4) u68 68) u98 98) u104 104),Z2548,Z2548⟩⟩,⟨⟨Z455,Z3443,(R Z7822 u108 108),Z455⟩,⟨Z1148,Z4444,Z1148,Z1148⟩,⟨(R u37 Z1969 37),Z5829,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2678 120),Z6917,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨Z666,Z3666,Z666,Z666⟩,⟨(R u27 Z1371 27),Z4668,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2230,Z6188,Z2230,Z2230⟩,⟨(R u120 Z2889 120),Z7066,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z773,Z3854,Z773,Z773⟩,⟨(R u94 Z1543 94),Z5165,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2388,(R (R Z6745 u4 4) u68 68),Z2388,Z2388⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7270 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z3285 u56 56),(R Z7667 u108 108),(R (R Z87 u68 68) u98 98)⟩,⟨Z989,Z4256,Z989,Z989⟩,⟨Z1826,Z5557,Z1826,Z1826⟩,⟨Z2580,(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),Z2580,Z2580⟩⟩,⟨⟨Z500,Z3515,Z500,Z500⟩,⟨(R Z1196 u85 85),Z4508,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u57 Z2070 57),(R (R Z5970 u4 4) u68 68),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u37 Z2714 37),(R Z6951 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z694 u30 30),Z3721,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1391 91),Z4726,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2278 37),(R Z6462 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2918 57),(R Z7131 u98 98),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u8 Z792 8),Z3879,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1565 27),Z5276,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2430,(R (R Z6763 u4 4) u68 68),Z2430,Z2430⟩,⟨(R Z3103 u108 108),(R Z7374 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),(R u120 Z3307 120),(R (R Z7751 u98 98) u108 108),(R Z272 u5 5)⟩,⟨(R Z1038 u68 68),Z4318,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1890 101),Z5737,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2619,(R (R Z6872 u4 4) u68 68),Z2619,Z2619⟩⟩,⟨⟨(R u91 Z544 91),Z3572,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1223 u56 56),Z4556,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2138,(R (R (R Z6000 u4 4) u68 68) u104 104),Z2138,Z2138⟩,⟨Z2778,(R Z6995 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u94 Z711 94),Z3757,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1423 91),Z5039,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2320 101),Z6588,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2942 121),Z7179,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z824 u72 72),Z4080,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1626,Z5388,Z1626,Z1626⟩,⟨Z2448,(R (R (R Z6783 u4 4) u68 68) u98 98),Z2448,Z2448⟩,⟨Z3158,Z7459,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u94 Z3203 94),(R Z7531 u104 104),(R u1 Z15 1)⟩,⟨Z920,Z4152,Z920,Z920⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5463,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6805 u4 4) u68 68),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R u8 Z363 8),Z3393,(R (R Z7800 u104 104) u108 108),(R u8 Z363 8)⟩,⟨(R Z1121 u30 30),Z4396,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u37 Z1911 37),Z5780,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2657,Z6897,Z2657,Z2657⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z3633,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R Z1330 u30 30),Z4626,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2214,Z6046,Z2214,Z2214⟩,⟨(R Z2829 u56 56),Z7031,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z754,Z3818,Z754,Z754⟩,⟨(R u94 Z1531 94),Z5148,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2368,(R (R Z6731 u4 4) u68 68),Z2368,Z2368⟩,⟨(R u121 Z2978 121),(R Z7248 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3263,(R Z7649 u98 98),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),Z4212,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,Z5491,Z1799,Z1799⟩,⟨Z2557,(R (R (R Z6844 u4 4) u68 68) u98 98),Z2557,Z2557⟩⟩,⟨⟨Z472,Z3449,Z472,Z472⟩,⟨(R u21 Z1152 21),Z4460,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1973 37),Z5852,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2684 120),(R Z6925 u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨Z671,Z3690,Z671,Z671⟩,⟨(R u91 Z1378 91),Z4676,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2234,(R Z6256 u98 98),Z2234,Z2234⟩,⟨(R u120 Z2896 120),Z7078,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z777,Z3861,Z777,Z777⟩,⟨(R u94 Z1547 94),Z5177,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2401,(R (R Z6749 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3069,(R Z7300 u108 108),Z3069,Z3069⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3293,Z7683,(R u1 Z101 1)⟩,⟨(R Z1012 u4 4),Z4272,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨Z1835,Z5616,Z1835,Z1835⟩,⟨Z2589,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2589,Z2589⟩⟩,⟨⟨Z506,Z3522,Z506,Z506⟩,⟨(R Z1200 u85 85),Z4524,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2102 121),(R (R Z5974 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u101 Z2734 101),Z6956,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z699,Z3739,Z699,Z699⟩,⟨(R u27 Z1395 27),Z4956,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2290 37),(R Z6534 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2929 57),(R Z7137 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z796,Z3883,Z796,Z796⟩,⟨(R u27 Z1572 27),Z5330,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2436,(R (R (R Z6769 u4 4) u68 68) u98 98),Z2436,Z2436⟩,⟨(R u57 Z3112 57),Z7408,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3313,(R Z7763 u98 98),(R Z297 u72 72)⟩,⟨(R u21 Z1044 21),Z4332,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1894 101),Z5754,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2627,(R (R Z6876 u4 4) u68 68),Z2627,Z2627⟩⟩,⟨⟨(R u91 Z554 91),Z3578,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u120 Z1234 120),Z4568,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2150,(R (R Z6006 u4 4) u68 68),Z2150,Z2150⟩,⟨Z2784,(R Z7001 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z715,Z3775,Z715,Z715⟩,⟨(R u91 Z1427 91),Z5078,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2330,(R (R Z6713 u4 4) u68 68),Z2330,Z2330⟩,⟨Z2946,Z7184,Z2946,Z2946⟩⟩,⟨⟨Z830,Z4096,Z830,Z830⟩,⟨(R Z1630 u30 30),Z5409,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2452,(R (R Z6787 u4 4) u68 68),Z2452,Z2452⟩,⟨Z3172,(R Z7467 u104 104),Z3172,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3219,(R Z7542 u104 104),(R u65 Z20 65)⟩,⟨Z925,Z4166,Z925,Z925⟩,⟨Z1726,Z5467,Z1726,Z1726⟩,⟨(R u121 Z2516 121),(R (R (R Z6822 u4 4) u68 68) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u8 Z373 8),Z3417,(R Z7805 u104 104),(R u8 Z373 8)⟩,⟨(R u94 Z1135 94),Z4412,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1915 37),Z5788,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2667,Z6903,Z2667,Z2667⟩⟩,⟨⟨Z621,Z3641,Z621,Z621⟩,⟨Z1347,Z4644,Z1347,Z1347⟩,⟨(R Z2221 u108 108),(R Z6072 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u120 Z2839 120),Z7038,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z760,Z3824,Z760,Z760⟩,⟨(R u94 Z1535 94),Z5152,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2376,(R (R Z6736 u4 4) u68 68),Z2376,Z2376⟩,⟨(R u121 Z2982 121),(R Z7253 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3268,Z7656,(R u1 Z40 1)⟩,⟨(R u91 Z970 91),Z4228,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1815,Z5497,Z1815,Z1815⟩,⟨Z2562,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2562,Z2562⟩⟩,⟨⟨Z481,Z3463,Z481,Z481⟩,⟨(R u21 Z1164 21),Z4476,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1997 101),(R (R Z5957 u4 4) u68 68),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u120 Z2690 120),(R Z6936 u98 98),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z676,Z3696,Z676,Z676⟩,⟨(R u91 Z1382 91),Z4688,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2238,(R Z6320 u104 104),Z2238,Z2238⟩,⟨(R u120 (R Z2906 u104 104) 120),Z7092,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩⟩,⟨⟨Z783,Z3866,Z783,Z783⟩,⟨(R u94 Z1551 94),Z5191,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2407,(R (R Z6755 u4 4) u68 68),Z2407,Z2407⟩,⟨Z3076,(R Z7312 u104 104),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u120 Z3299 120),(R Z7740 u98 98),(R u65 Z127 65)⟩,⟨Z1016,Z4288,Z1016,Z1016⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5709,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R Z2593 u98 98),(R (R (R Z6864 u4 4) u68 68) u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨Z510,Z3539,Z510,Z510⟩,⟨(R u8 Z1204 8),Z4532,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2118,(R (R (R Z5990 u4 4) u68 68) u98 98),Z2118,Z2118⟩,⟨Z2753,Z6973,Z2753,Z2753⟩⟩,⟨⟨(R u94 Z703 94),Z3746,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u27 Z1399 27),Z5014,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2299,(R (R Z6540 u98 98) u104 104),Z2299,Z2299⟩,⟨(R u121 Z2933 121),(R Z7149 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z807,Z3951,Z807,Z807⟩,⟨(R u91 Z1586 91),Z5372,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2440,(R (R Z6773 u4 4) u68 68),Z2440,Z2440⟩,⟨(R u121 Z3132 121),Z7428,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3337,(R Z7774 u104 104),(R u8 Z308 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4348,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1898 101),Z5760,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2639,(R (R Z6880 u4 4) u68 68),Z2639,Z2639⟩⟩,⟨⟨Z565,Z3593,Z565,Z565⟩,⟨(R u120 Z1242 120),Z4586,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2166 u108 108),(R (R Z6012 u4 4) u68 68),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u120 Z2793 120),(R Z7010 u104 104),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨Z724,Z3783,Z724,Z724⟩,⟨Z1446,Z5085,Z1446,Z1446⟩,⟨Z2339,(R (R Z6717 u4 4) u68 68),Z2339,Z2339⟩,⟨(R u57 Z2950 57),(R Z7194 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z883,Z4112,Z883,Z883⟩,⟨(R u94 Z1635 94),Z5430,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2458,(R (R Z6791 u4 4) u68 68),Z2458,Z2458⟩,⟨(R Z3183 u30 30),(R Z7502 u98 98),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3245,(R Z7549 u108 108),(R u65 Z24 65)⟩,⟨Z930,Z4184,Z930,Z930⟩,⟨Z1735,Z5472,Z1735,Z1735⟩,⟨Z2541,(R (R Z6826 u4 4) u68 68),Z2541,Z2541⟩⟩,⟨⟨(R u1 Z424 1),Z3434,(R Z7811 u104 104),(R u1 Z424 1)⟩,⟨(R u94 Z1139 94),Z4428,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1959 37),Z5797,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u120 Z2674 120),(R Z6910 u108 108),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R Z643 u5 5),Z3649,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1357,Z4656,Z1357,Z1357⟩,⟨Z2226,Z6124,Z2226,Z2226⟩,⟨Z2850,Z7053,Z2850,Z2850⟩⟩,⟨⟨Z768,Z3835,Z768,Z768⟩,⟨(R u94 Z1539 94),Z5158,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2380,(R (R (R Z6741 u4 4) u68 68) u108 108),Z2380,Z2380⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7265 u104 104) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3276,(R Z7662 u104 104),(R u1 Z45 1)⟩,⟨(R u91 Z979 91),Z4244,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1820,Z5508,Z1820,Z1820⟩,⟨Z2568,(R (R Z6852 u4 4) u68 68),Z2568,Z2568⟩⟩,⟨⟨Z495,Z3508,Z495,Z495⟩,⟨Z1184,Z4490,Z1184,Z1184⟩,⟨(R u8 Z2020 8),(R (R Z5962 u4 4) u68 68),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2697,Z6942,Z2697,Z2697⟩⟩,⟨⟨Z684,Z3715,Z684,Z684⟩,⟨(R u91 Z1387 91),Z4704,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2242,Z6366,Z2242,Z2242⟩,⟨(R u120 (R Z2910 u104 104) 120),Z7114,(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩⟩,⟨⟨Z787,Z3875,Z787,Z787⟩,⟨(R u27 Z1558 27),Z5215,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2421,(R (R Z6759 u4 4) u68 68),Z2421,Z2421⟩,⟨(R Z3099 u108 108),(R (R Z7354 u98 98) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3303,(R (R Z7744 u98 98) u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1030,Z4304,Z1030,Z1030⟩,⟨(R u37 Z1880 37),Z5714,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2606,(R (R (R Z6868 u4 4) u68 68) u108 108),Z2606,Z2606⟩⟩,⟨⟨(R u27 Z518 27),Z3566,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1212,Z4546,Z1212,Z1212⟩,⟨Z2132,(R (R Z5996 u4 4) u68 68),Z2132,Z2132⟩,⟨(R Z2774 u56 56),Z6979,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u94 Z707 94),Z3752,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1403 27),Z5022,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2311 101),(R Z6554 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2938 121),(R Z7157 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z815,Z4064,Z815,Z815⟩,⟨(R u91 Z1596 91),Z5379,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2444,(R (R Z6777 u4 4) u68 68),Z2444,Z2444⟩,⟨(R u121 Z3143 121),(R Z7447 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),Z3373,(R Z7780 u108 108),(R Z349 u72 72)⟩,⟨(R u21 Z1099 21),Z4367,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1903 101),Z5768,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2645,Z6884,Z2645,Z2645⟩⟩,⟨⟨(R Z586 u4 4),Z3614,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4596,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,(R (R Z6020 u4 4) u68 68),Z2170,Z2170⟩,⟨Z2797,(R Z7015 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z733,Z3792,Z733,Z733⟩,⟨(R Z1470 u30 30),Z5095,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2348,(R (R (R Z6723 u4 4) u68 68) u104 104),Z2348,Z2348⟩,⟨(R u57 Z2954 57),Z7203,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z898,Z4128,Z898,Z898⟩,⟨(R u94 Z1646 94),Z5445,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2465,(R (R Z6797 u4 4) u68 68),Z2465,Z2465⟩,⟨(R u94 Z3193 94),Z7506,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u94 Z3200 94),(R Z7525 u98 98),(R u1 Z6 1)⟩,⟨Z913,Z4144,Z913,Z913⟩,⟨Z1657,Z5454,Z1657,Z1657⟩,⟨(R Z2484 u108 108),(R (R Z6802 u4 4) u68 68),(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R u8 Z357 8),Z3382,(R (R Z7797 u104 104) u108 108),(R u8 Z357 8)⟩,⟨Z1108,Z4384,Z1108,Z1108⟩,⟨(R u37 Z1908 37),Z5774,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2651,Z6892,Z2651,Z2651⟩⟩,⟨⟨(R Z612 u68 68),Z3619,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1307,Z4616,Z1307,Z1307⟩,⟨Z2195,Z6034,Z2195,Z2195⟩,⟨Z2824,Z7024,Z2824,Z2824⟩⟩,⟨⟨Z751,Z3814,Z751,Z751⟩,⟨(R u94 Z1528 94),Z5106,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2365,(R (R Z6728 u4 4) u68 68),Z2365,Z2365⟩,⟨(R u121 Z2975 121),(R Z7230 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3259,(R Z7646 u98 98),(R u65 Z29 65)⟩,⟨Z935,Z4204,Z935,Z935⟩,⟨Z1786,Z5481,Z1786,Z1786⟩,⟨Z2551,(R (R (R (R Z6841 u4 4) u68 68) u98 98) u108 108),Z2551,Z2551⟩⟩,⟨⟨Z459,Z3445,(R Z7826 u108 108),Z459⟩,⟨(R u21 Z1149 21),Z4446,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1970 37),Z5841,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 Z2679 120),Z6920,(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨Z668,Z3668,Z668,Z668⟩,⟨(R u27 Z1372 27),Z4670,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2231,(R Z6194 u98 98),Z2231,Z2231⟩,⟨(R u120 Z2890 120),Z7070,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z774,Z3858,Z774,Z774⟩,⟨(R u94 Z1544 94),Z5171,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2389,(R (R Z6746 u4 4) u68 68),Z2389,Z2389⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7272 u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨Z88,(R Z3289 u56 56),(R Z7670 u108 108),Z88⟩,⟨Z1002,Z4260,Z1002,Z1002⟩,⟨Z1829,Z5570,Z1829,Z1829⟩,⟨Z2582,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2582,Z2582⟩⟩,⟨⟨Z501,Z3517,Z501,Z501⟩,⟨(R Z1197 u85 85),Z4512,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z5971 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6952 u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z695 u30 30),Z3722,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1392 91),Z4728,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2284 37),(R Z6464 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2923 57),(R Z7133 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z793,Z3880,Z793,Z793⟩,⟨(R u27 Z1566 27),Z5278,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2432,(R (R Z6764 u4 4) u68 68),Z2432,Z2432⟩,⟨Z3105,(R Z7378 u108 108),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),(R u120 Z3308 120),(R (R Z7753 u98 98) u108 108),(R Z294 u72 72)⟩,⟨(R Z1039 u68 68),Z4320,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1891 101),Z5750,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2621,(R (R Z6873 u4 4) u68 68),Z2621,Z2621⟩⟩,⟨⟨(R u91 Z546 91),Z3574,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1229,Z4560,Z1229,Z1229⟩,⟨Z2140,(R (R (R Z6002 u4 4) u68 68) u108 108),Z2140,Z2140⟩,⟨(R Z2779 u56 56),(R Z6997 u98 98),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z712,Z3760,Z712,Z712⟩,⟨(R u91 Z1424 91),Z5065,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2322 101),(R Z6614 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2943 121),(R Z7180 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z827 u72 72),Z4084,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1627 u30 30),Z5401,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2449,(R (R Z6784 u4 4) u68 68),Z2449,Z2449⟩,⟨Z3160,(R (R Z7461 u104 104) u108 108),Z3160,Z3160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u94 Z3204 94),(R (R Z7539 u104 104) u108 108),(R u1 Z16 1)⟩,⟨Z922,Z4156,Z922,Z922⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5464,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2490 57),(R (R (R Z6819 u4 4) u68 68) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u8 Z367 8),Z3397,(R (R Z7802 u104 104) u108 108),(R u8 Z367 8)⟩,⟨(R u94 Z1132 94),Z4398,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1912 37),Z5781,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2661,Z6898,Z2661,Z2661⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3635,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1331,Z4628,Z1331,Z1331⟩,⟨(R Z2217 u108 108),Z6048,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2830 u56 56),Z7032,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z755,Z3820,Z755,Z755⟩,⟨(R u94 Z1532 94),Z5149,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2371,(R (R Z6732 u4 4) u68 68),Z2371,Z2371⟩,⟨(R u121 Z2979 121),(R (R Z7249 u98 98) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3264,(R Z7650 u98 98),(R u65 Z33 65)⟩,⟨(R u27 Z954 27),Z4216,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1812,Z5492,Z1812,Z1812⟩,⟨Z2558,(R (R (R Z6845 u4 4) u68 68) u98 98),Z2558,Z2558⟩⟩,⟨⟨Z475,Z3452,Z475,Z475⟩,⟨Z1154,Z4464,Z1154,Z1154⟩,⟨(R u37 Z1974 37),Z5854,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2685 120),Z6926,(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨Z672,Z3691,Z672,Z672⟩,⟨(R u91 Z1379 91),Z4682,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2235,Z6304,Z2235,Z2235⟩,⟨(R u120 Z2898 120),Z7083,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z778,Z3862,Z778,Z778⟩,⟨(R u94 Z1548 94),Z5180,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2403,(R (R Z6750 u4 4) u68 68),Z2403,Z2403⟩,⟨Z3073,Z7301,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3294,(R (R Z7733 u98 98) u104 104),(R u1 Z103 1)⟩,⟨(R Z1013 u4 4),Z4276,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5671,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2590 u98 98),(R (R (R Z6861 u4 4) u68 68) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩⟩,⟨⟨Z507,Z3524,Z507,Z507⟩,⟨Z1201,Z4526,Z1201,Z1201⟩,⟨(R u121 Z2106 121),(R (R Z5975 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u101 Z2738 101),Z6957,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u94 Z700 94),Z3741,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1396 27),Z4957,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),(R Z6536 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2930 121),(R Z7138 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u8 Z797 8),Z3885,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1580 91),Z5363,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2437,(R (R Z6770 u4 4) u68 68),Z2437,Z2437⟩,⟨(R u57 Z3117 57),(R Z7424 u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨Z298,Z3321,(R Z7771 u104 104),Z298⟩,⟨(R u21 Z1046 21),Z4336,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1895 101),Z5755,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2630,(R (R Z6877 u4 4) u68 68),Z2630,Z2630⟩⟩,⟨⟨(R u91 Z555 91),Z3579,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u120 Z1236 120),Z4572,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2162,(R (R Z6007 u4 4) u68 68),Z2162,Z2162⟩,⟨(R u120 Z2790 120),Z7003,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u94 Z716 94),Z3776,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1428 91),Z5079,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2332,(R (R Z6714 u4 4) u68 68),Z2332,Z2332⟩,⟨(R u57 Z2947 57),Z7188,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4098,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1631,Z5415,Z1631,Z1631⟩,⟨Z2453,(R (R Z6788 u4 4) u68 68),Z2453,Z2453⟩,⟨(R Z3180 u30 30),(R Z7469 u108 108),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3233,(R Z7543 u104 104),(R u65 Z21 65)⟩,⟨Z926,Z4168,Z926,Z926⟩,⟨Z1729,Z5468,Z1729,Z1729⟩,⟨(R u121 Z2525 121),(R (R Z6823 u4 4) u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3420,(R Z7806 u104 104),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u94 Z1136 94),Z4416,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z1939 101),Z5789,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2668 u56 56),Z6905,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z628,Z3642,Z628,Z628⟩,⟨(R u94 Z1350 94),Z4648,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2222,(R Z6076 u108 108),Z2222,Z2222⟩,⟨(R u120 Z2841 120),(R Z7043 u98 98),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z761,Z3825,Z761,Z761⟩,⟨(R u94 Z1536 94),Z5154,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2377,(R (R (R Z6738 u4 4) u68 68) u98 98),Z2377,Z2377⟩,⟨Z2998,(R Z7254 u98 98),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3270,Z7657,(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z4230,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1817,Z5500,Z1817,Z1817⟩,⟨Z2563,(R (R (R Z6849 u4 4) u68 68) u108 108),Z2563,Z2563⟩⟩,⟨⟨Z488,Z3465,Z488,Z488⟩,⟨Z1173,Z4480,Z1173,Z1173⟩,⟨(R u101 Z1998 101),(R (R Z5958 u4 4) u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u120 Z2691 120),(R Z6938 u104 104),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z678,Z3707,Z678,Z678⟩,⟨(R u91 Z1383 91),Z4690,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2239,Z6340,Z2239,Z2239⟩,⟨(R u120 Z2907 120),(R Z7108 u98 98),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z784,Z3868,Z784,Z784⟩,⟨(R u94 Z1552 94),Z5212,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2414,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2414,Z2414⟩,⟨Z3077,(R Z7333 u98 98),Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3300,(R (R (R Z7741 u98 98) u104 104) u108 108),(R u65 Z129 65)⟩,⟨Z1019,Z4290,Z1019,Z1019⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5710,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2594,(R (R (R Z6865 u4 4) u68 68) u108 108),Z2594,Z2594⟩⟩,⟨⟨Z511,Z3545,Z511,Z511⟩,⟨Z1206,Z4536,Z1206,Z1206⟩,⟨Z2122,(R (R (R Z5992 u4 4) u68 68) u98 98),Z2122,Z2122⟩,⟨Z2758,(R Z6974 u104 104),Z2758,Z2758⟩⟩,⟨⟨Z704,Z3747,Z704,Z704⟩,⟨(R u27 Z1400 27),Z5015,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),(R (R Z6542 u98 98) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2934 121),(R Z7150 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z809,Z4052,Z809,Z809⟩,⟨(R u91 Z1590 91),Z5374,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2441,(R (R Z6774 u4 4) u68 68),Z2441,Z2441⟩,⟨(R u121 Z3136 121),Z7430,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3339,(R Z7775 u104 104),(R Z326 u5 5)⟩,⟨Z1095,Z4352,Z1095,Z1095⟩,⟨(R u101 Z1899 101),Z5761,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2641,(R (R Z6881 u4 4) u68 68),Z2641,Z2641⟩⟩,⟨⟨Z572,Z3595,Z572,Z572⟩,⟨(R u120 Z1245 120),Z4587,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z6014 u4 4) u68 68),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u120 Z2794 120),(R Z7011 u104 104),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z725,Z3784,Z725,Z725⟩,⟨Z1447,Z5086,Z1447,Z1447⟩,⟨Z2341,(R (R Z6719 u4 4) u68 68),Z2341,Z2341⟩,⟨(R u57 Z2951 57),Z7196,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z894,Z4116,Z894,Z894⟩,⟨Z1640,Z5433,Z1640,Z1640⟩,⟨Z2460,(R (R Z6792 u4 4) u68 68),Z2460,Z2460⟩,⟨(R Z3184 u30 30),Z7503,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3247,Z7554,(R u65 Z25 65)⟩,⟨Z931,Z4188,Z931,Z931⟩,⟨Z1737,Z5474,Z1737,Z1737⟩,⟨Z2542,(R (R Z6827 u4 4) u68 68),Z2542,Z2542⟩⟩,⟨⟨(R u65 Z437 65),Z3436,(R Z7812 u104 104),(R u65 Z437 65)⟩,⟨Z1140,Z4432,Z1140,Z1140⟩,⟨(R u37 Z1960 37),Z5799,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2675,Z6911,Z2675,Z2675⟩⟩,⟨⟨Z645,Z3661,Z645,Z645⟩,⟨(R u27 Z1363 27),Z4662,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2227,(R Z6140 u104 104),Z2227,Z2227⟩,⟨Z2858,Z7056,Z2858,Z2858⟩⟩,⟨⟨Z770,Z3837,Z770,Z770⟩,⟨(R u94 Z1540 94),Z5159,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2381,(R (R Z6742 u4 4) u68 68),Z2381,Z2381⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7266 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3277,(R Z7663 u104 104),(R u65 Z66 65)⟩,⟨(R u91 Z980 91),Z4248,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1821,Z5529,Z1821,Z1821⟩,⟨Z2571,(R (R Z6853 u4 4) u68 68),Z2571,Z2571⟩⟩,⟨⟨Z497,Z3509,Z497,Z497⟩,⟨Z1193,Z4492,Z1193,Z1193⟩,⟨(R u8 Z2029 8),(R (R Z5966 u4 4) u68 68),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2700,Z6947,Z2700,Z2700⟩⟩,⟨⟨Z686,Z3716,Z686,Z686⟩,⟨(R u91 Z1388 91),Z4708,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2243,(R Z6370 u104 104),Z2243,Z2243⟩,⟨(R u120 (R Z2911 u104 104) 120),Z7115,(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩⟩,⟨⟨(R u8 Z788 8),Z3876,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u27 Z1559 27),Z5219,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2426,(R (R Z6760 u4 4) u68 68),Z2426,Z2426⟩,⟨Z3100,(R Z7356 u98 98),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R u120 Z3304 120),(R (R Z7745 u98 98) u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1033,Z4308,Z1033,Z1033⟩,⟨(R u37 Z1885 37),Z5716,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2615,(R (R Z6869 u4 4) u68 68),Z2615,Z2615⟩⟩,⟨⟨(R u27 Z522 27),Z3568,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1213 8),Z4548,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2134,(R (R (R Z5997 u4 4) u68 68) u104 104),Z2134,Z2134⟩,⟨(R Z2775 u56 56),(R Z6992 u98 98),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z708,Z3754,Z708,Z708⟩,⟨(R u27 Z1404 27),Z5026,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2313 101),(R Z6556 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2939 121),Z7173,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z816,Z4068,Z816,Z816⟩,⟨(R u91 Z1597 91),Z5380,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2445,(R (R Z6778 u4 4) u68 68),Z2445,Z2445⟩,⟨(R u121 Z3144 121),(R Z7449 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),Z3375,(R Z7781 u108 108),(R Z350 u72 72)⟩,⟨(R u21 Z1101 21),Z4368,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1904 101),Z5769,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2646,Z6885,Z2646,Z2646⟩⟩,⟨⟨Z588,Z3615,Z588,Z588⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4598,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2175,(R (R Z6022 u4 4) u68 68),Z2175,Z2175⟩,⟨Z2804,(R Z7016 u108 108),Z2804,Z2804⟩⟩,⟨⟨Z739,Z3799,Z739,Z739⟩,⟨(R u94 Z1476 94),Z5096,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2350,(R (R (R Z6724 u4 4) u68 68) u108 108),Z2350,Z2350⟩,⟨(R u57 Z2955 57),(R Z7205 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z901,Z4131,Z901,Z901⟩,⟨(R u94 Z1647 94),Z5447,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2471,(R (R (R Z6798 u4 4) u68 68) u104 104),Z2471,Z2471⟩,⟨(R u94 Z3194 94),Z7509,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3201,(R Z7528 u98 98),(R u1 Z9 1)⟩,⟨Z914,Z4148,Z914,Z914⟩,⟨Z1659,Z5461,Z1659,Z1659⟩,⟨(R Z2485 u104 104),(R (R Z6803 u4 4) u68 68),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u8 Z361 8),Z3384,(R (R Z7798 u104 104) u108 108),(R u8 Z361 8)⟩,⟨Z1111,Z4388,Z1111,Z1111⟩,⟨(R u37 Z1909 37),Z5776,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2655,Z6895,Z2655,Z2655⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3620,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1328 u30 30),Z4620,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2207,Z6036,Z2207,Z2207⟩,⟨Z2826,Z7026,Z2826,Z2826⟩⟩,⟨⟨Z752,Z3816,Z752,Z752⟩,⟨(R u94 Z1529 94),Z5113,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2366,(R (R Z6729 u4 4) u68 68),Z2366,Z2366⟩,⟨(R u121 Z2976 121),(R Z7231 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3260,(R Z7647 u98 98),(R u65 Z30 65)⟩,⟨Z936,Z4206,Z936,Z936⟩,⟨Z1787,Z5487,Z1787,Z1787⟩,⟨Z2553,(R (R (R Z6842 u4 4) u68 68) u98 98),Z2553,Z2553⟩⟩,⟨⟨Z462,Z3446,(R Z7827 u108 108),Z462⟩,⟨(R u21 Z1150 21),Z4448,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1971 37),Z5850,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2680 120),(R Z6922 u98 98),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z669,Z3670,Z669,Z669⟩,⟨(R u27 Z1374 27),Z4672,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2232,(R Z6196 u98 98),Z2232,Z2232⟩,⟨(R u120 Z2892 120),(R Z7075 u108 108),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z775,Z3859,Z775,Z775⟩,⟨(R u94 Z1545 94),Z5172,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2392,(R (R Z6747 u4 4) u68 68),Z2392,Z2392⟩,⟨Z3052,Z7279,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3291,Z7673,(R u1 Z99 1)⟩,⟨(R Z1010 u4 4),Z4264,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1830,Z5610,Z1830,Z1830⟩,⟨Z2585,(R (R (R Z6858 u4 4) u68 68) u104 104),Z2585,Z2585⟩⟩,⟨⟨Z504,Z3519,Z504,Z504⟩,⟨(R Z1198 u85 85),Z4516,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z5972 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u101 Z2729 101),Z6953,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z697 u30 30),Z3724,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u91 Z1393 91),Z4732,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),Z6472,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2924 57),(R Z7134 u98 98),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u8 Z794 8),Z3881,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1570 27),Z5317,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,(R (R Z6765 u4 4) u68 68),Z2434,Z2434⟩,⟨(R u57 Z3106 57),Z7399,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3309,(R Z7755 u98 98),(R Z295 u72 72)⟩,⟨(R Z1040 u68 68),Z4324,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1892 101),Z5751,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2624,(R (R Z6874 u4 4) u68 68),Z2624,Z2624⟩⟩,⟨⟨(R u91 Z548 91),Z3575,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u120 Z1231 120),Z4564,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2141,(R (R (R Z6004 u4 4) u68 68) u108 108),Z2141,Z2141⟩,⟨(R u120 Z2780 120),(R Z6998 u98 98),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u94 Z713 94),Z3762,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1425 91),Z5066,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2325,(R Z6616 u104 104),Z2325,Z2325⟩,⟨(R u121 Z2944 121),(R Z7181 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z828 u72 72),Z4088,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1628 u30 30),Z5403,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2450,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2450,Z2450⟩,⟨Z3169,(R Z7462 u104 104),Z3169,Z3169⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3205,(R Z7540 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨Z923,Z4160,Z923,Z923⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5465,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2493 57),(R (R Z6820 u4 4) u68 68),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u8 Z368 8),Z3412,(R Z7803 u104 104),(R u8 Z368 8)⟩,⟨Z1133,Z4400,Z1133,Z1133⟩,⟨(R u37 Z1913 37),Z5782,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2662,Z6901,Z2662,Z2662⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3637,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u94 Z1344 94),Z4632,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2219 u108 108),Z6056,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2831 u56 56),Z7035,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z758,Z3822,Z758,Z758⟩,⟨(R u94 Z1533 94),Z5150,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2374,(R (R Z6733 u4 4) u68 68),Z2374,Z2374⟩,⟨(R u121 Z2980 121),(R (R Z7250 u98 98) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3265,(R Z7652 u104 104),(R u65 Z34 65)⟩,⟨(R u91 Z964 91),Z4220,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1813,Z5493,Z1813,Z1813⟩,⟨Z2560,(R (R (R Z6846 u4 4) u68 68) u98 98),Z2560,Z2560⟩⟩,⟨⟨Z478,Z3456,Z478,Z478⟩,⟨Z1155,Z4468,Z1155,Z1155⟩,⟨(R u101 Z1995 101),(R (R Z5954 u4 4) u68 68),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u120 Z2686 120),Z6932,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨Z673,Z3692,Z673,Z673⟩,⟨(R u91 Z1380 91),Z4684,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2236,(R Z6312 u98 98),Z2236,Z2236⟩,⟨(R u120 Z2900 120),(R Z7085 u98 98),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u8 Z779 8),Z3863,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u94 Z1549 94),Z5181,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2404,(R (R Z6752 u4 4) u68 68),Z2404,Z2404⟩,⟨Z3074,(R Z7310 u98 98),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u120 Z3295 120),(R (R Z7734 u98 98) u108 108),(R u65 Z125 65)⟩,⟨(R Z1014 u4 4),Z4280,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5673,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨(R Z2591 u98 98),(R (R (R Z6862 u4 4) u68 68) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z508,Z3525,Z508,Z508⟩,⟨Z1202,Z4528,Z1202,Z1202⟩,⟨(R u121 Z2109 121),(R (R Z5982 u4 4) u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u101 Z2740 101),Z6958,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z701,Z3742,Z701,Z701⟩,⟨(R u27 Z1397 27),Z4960,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2294 37),(R (R Z6537 u98 98) u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2931 121),(R (R Z7145 u104 104) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z804,Z3888,Z804,Z804⟩,⟨(R u91 Z1584 91),Z5366,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2438,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2438,Z2438⟩,⟨(R u57 Z3118 57),(R Z7426 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨Z300,Z3326,(R Z7772 u104 104),Z300⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4344,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1896 101),Z5758,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2632,(R (R Z6878 u4 4) u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u91 Z557 91),Z3589,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,Z4580,Z1238,Z1238⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6008 u4 4) u68 68),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 Z2791 120),Z7005,(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u94 Z717 94),Z3778,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1429 91),Z5081,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2333,(R (R Z6715 u4 4) u68 68),Z2333,Z2333⟩,⟨(R u57 Z2948 57),Z7190,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4100,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1632 u30 30),Z5417,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2454,(R (R Z6789 u4 4) u68 68),Z2454,Z2454⟩,⟨(R Z3181 u30 30),(R Z7473 u108 108),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3234,(R Z7544 u104 104),(R u65 Z22 65)⟩,⟨Z927,Z4172,Z927,Z927⟩,⟨Z1733,Z5470,Z1733,Z1733⟩,⟨(R u121 Z2529 121),(R (R Z6824 u4 4) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u8 Z377 8),Z3432,(R Z7807 u104 104),(R u8 Z377 8)⟩,⟨Z1137,Z4420,Z1137,Z1137⟩,⟨(R u101 Z1940 101),Z5793,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2670 u56 56),(R Z6907 u98 98),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R Z639 u5 5),Z3644,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u94 Z1351 94),Z4650,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2224,Z6092,Z2224,Z2224⟩,⟨(R u120 Z2842 120),(R Z7045 u104 104),(R u120 Z2842 120),(R u120 Z2842 120)⟩⟩,⟨⟨Z764,Z3830,Z764,Z764⟩,⟨(R u94 Z1537 94),Z5155,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2378,(R (R Z6739 u4 4) u68 68),Z2378,Z2378⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7257 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3271,(R (R Z7660 u104 104) u108 108),(R u1 Z42 1)⟩,⟨(R u91 Z973 91),Z4232,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1818,Z5506,Z1818,Z1818⟩,⟨Z2565,(R (R Z6850 u4 4) u68 68),Z2565,Z2565⟩⟩,⟨⟨Z489,Z3495,Z489,Z489⟩,⟨Z1180,Z4484,Z1180,Z1180⟩,⟨(R u101 Z1999 101),(R (R Z5959 u4 4) u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u120 Z2692 120),(R Z6939 u108 108),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z680,Z3708,Z680,Z680⟩,⟨(R u91 Z1384 91),Z4692,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2240,Z6348,Z2240,Z2240⟩,⟨(R u120 (R Z2908 u104 104) 120),Z7109,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨(R u8 Z785 8),Z3873,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1553,Z5213,Z1553,Z1553⟩,⟨Z2415,(R (R (R Z6757 u4 4) u68 68) u108 108),Z2415,Z2415⟩,⟨Z3093,(R Z7335 u104 104),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u120 Z3301 120),(R (R Z7742 u98 98) u104 104),(R u65 Z130 65)⟩,⟨Z1026,Z4292,Z1026,Z1026⟩,⟨(R u37 Z1876 37),Z5711,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2598,(R (R (R Z6866 u4 4) u68 68) u108 108),Z2598,Z2598⟩⟩,⟨⟨Z512,Z3563,Z512,Z512⟩,⟨(R u8 Z1207 8),Z4542,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2128,(R (R Z5993 u4 4) u68 68),Z2128,Z2128⟩,⟨Z2771,Z6976,Z2771,Z2771⟩⟩,⟨⟨(R u94 Z705 94),Z3749,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1401 27),Z5020,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),(R (R Z6544 u98 98) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2935 121),(R Z7151 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z810,Z4056,Z810,Z810⟩,⟨(R u91 Z1591 91),Z5376,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2442,(R (R Z6775 u4 4) u68 68),Z2442,Z2442⟩,⟨(R u121 Z3138 121),Z7431,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3341,(R Z7776 u108 108),(R Z347 u72 72)⟩,⟨(R u21 Z1096 21),Z4360,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1901 101),Z5762,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2642,(R (R Z6882 u4 4) u68 68),Z2642,Z2642⟩⟩,⟨⟨Z578,Z3596,Z578,Z578⟩,⟨(R Z1248 u72 72),Z4588,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2168 u98 98),(R (R Z6016 u4 4) u68 68),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u120 Z2795 120),(R Z7012 u104 104),(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z726,Z3786,Z726,Z726⟩,⟨(R u21 Z1461 21),Z5092,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2342,(R (R (R Z6721 u4 4) u68 68) u98 98),Z2342,Z2342⟩,⟨(R u57 Z2952 57),Z7199,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z896,Z4120,Z896,Z896⟩,⟨(R u94 Z1643 94),Z5437,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2461,(R (R Z6794 u4 4) u68 68),Z2461,Z2461⟩,⟨(R u94 Z3188 94),(R Z7504 u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3251,(R Z7643 u98 98),(R u65 Z26 65)⟩,⟨Z932,Z4192,Z932,Z932⟩,⟨Z1765,Z5475,Z1765,Z1765⟩,⟨Z2544,(R (R Z6828 u4 4) u68 68),Z2544,Z2544⟩⟩,⟨⟨(R u65 Z443 65),Z3437,(R Z7818 u108 108),(R u65 Z443 65)⟩,⟨(R u94 Z1141 94),Z4436,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z1961 37),Z5805,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2676,Z6913,Z2676,Z2676⟩⟩,⟨⟨Z647,Z3663,Z647,Z647⟩,⟨(R u27 Z1364 27),Z4664,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2228,Z6178,Z2228,Z2228⟩,⟨(R u120 Z2886 120),(R Z7058 u98 98),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z771,Z3840,Z771,Z771⟩,⟨(R u94 Z1541 94),Z5162,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2382,(R (R Z6743 u4 4) u68 68),Z2382,Z2382⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7267 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3280,(R Z7664 u104 104),(R u65 Z67 65)⟩,⟨(R u91 Z982 91),Z4250,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1823,Z5550,Z1823,Z1823⟩,⟨Z2574,(R (R Z6854 u4 4) u68 68),Z2574,Z2574⟩⟩,⟨⟨Z498,Z3510,Z498,Z498⟩,⟨Z1194,Z4496,Z1194,Z1194⟩,⟨(R Z2032 u56 56),(R (R Z5968 u4 4) u68 68),(R Z2032 u56 56),(R Z2032 u56 56)⟩,⟨(R u37 Z2703 37),(R Z6949 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z689,Z3718,Z689,Z689⟩,⟨(R u91 Z1389 91),Z4722,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2245,(R Z6454 u98 98),Z2245,Z2245⟩,⟨(R u57 Z2915 57),(R Z7128 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z789,Z3877,Z789,Z789⟩,⟨(R u27 Z1560 27),Z5220,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2427,(R (R Z6761 u4 4) u68 68),Z2427,Z2427⟩,⟨(R Z3101 u108 108),(R Z7358 u98 98),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨Z247,(R u120 Z3305 120),(R (R Z7746 u98 98) u104 104),Z247⟩,⟨(R Z1036 u68 68),Z4312,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5735,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2616,(R (R Z6870 u4 4) u68 68),Z2616,Z2616⟩⟩,⟨⟨(R u27 Z531 27),Z3569,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u8 Z1215 8),Z4550,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2135,(R (R (R Z5998 u4 4) u68 68) u104 104),Z2135,Z2135⟩,⟨(R Z2776 u56 56),(R (R Z6993 u98 98) u104 104),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u94 Z709 94),Z3755,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1421 91),Z5029,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2316 101),(R Z6564 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2940 121),Z7176,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z819,Z4072,Z819,Z819⟩,⟨(R u91 Z1598 91),Z5381,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2446,(R (R Z6779 u4 4) u68 68),Z2446,Z2446⟩,⟨(R u121 Z3150 121),(R Z7452 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z352,Z3376,Z7789,Z352⟩,⟨(R u21 Z1102 21),Z4372,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1905,Z5771,Z1905,Z1905⟩,⟨Z2647,Z6887,Z2647,Z2647⟩⟩,⟨⟨(R Z590 u4 4),Z3616,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4600,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2181,(R (R Z6024 u4 4) u68 68),Z2181,Z2181⟩,⟨Z2806,(R Z7019 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z745,Z3810,Z745,Z745⟩,⟨(R u94 Z1483 94),Z5099,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2351,(R (R Z6725 u4 4) u68 68),Z2351,Z2351⟩,⟨(R u57 Z2956 57),(R Z7207 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z906,Z4132,Z906,Z906⟩,⟨(R u94 Z1648 94),Z5448,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2477,(R (R (R Z6799 u4 4) u68 68) u108 108),Z2477,Z2477⟩,⟨(R u94 Z3197 94),(R Z7522 u98 98),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38361 ok38361)
