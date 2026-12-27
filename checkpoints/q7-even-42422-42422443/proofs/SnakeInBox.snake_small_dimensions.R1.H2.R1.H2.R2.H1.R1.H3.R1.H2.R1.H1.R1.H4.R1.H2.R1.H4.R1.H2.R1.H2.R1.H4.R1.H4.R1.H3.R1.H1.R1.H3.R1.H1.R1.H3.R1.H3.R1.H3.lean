import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s18370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8560027915313891016712) (lf 57349) (lf 57349)) (node (lf 7583703081) (lf 1044916484390076436) (lf 7583703081) (lf 7583703081)) (lf 2007219) (lf 105560633245760)) (node (node (lf 9961448981879698046982) (lf 5682263784414951669772) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548349) (lf 1044919782925189146) (lf 1548349) (lf 1548349)) (lf 70927023808609) (lf 98415686647820)) (node (node (lf 10537361557) (lf 76971720097804) (lf 10537361557) (lf 10537361557)) (node (lf 6107586579) (lf 129749620408362) (lf 6107586579) (lf 6107586579)) (lf 3277117) (lf 103358119960618)) (node (node (lf 101716168319113) (lf 140746078633998) (lf 101716168319113) (lf 101716168319113)) (node (lf 1099008067021611172) (lf 1153024867290562620) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 7896017197248293535772) (lf 135805256188008))) (node (node (node (lf 1089541) (lf 8560081958509419560968) (lf 1089541) (lf 1089541)) (node (lf 417811) (lf 8707709960891962720276) (lf 417811) (lf 417811)) (lf 16980549813) (lf 136347495825504)) (node (node (lf 83417800140907063963435012) (lf 693631314334793740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7084401006900703232156) (lf 792723700276658212) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 141304291885248) (lf 98418102239246)) (node (node (lf 52228882915343) (lf 1044912086746726412) (lf 52228882915343) (lf 52228882915343)) (node (lf 66526963769431) (lf 9445579739234849751088) (lf 66526963769431) (lf 66526963769431)) (lf 3195211) (lf 96761721282608)) (node (node (lf 59926672416811) (lf 103361475477518) (lf 59926672416811) (lf 59926672416811)) (node (lf 66527500738601) (lf 129749620604996) (lf 66527500738601) (lf 66527500738601)) (lf 1144006672785342504) (lf 630578719320277000))) (node (node (node (lf 11074183301) (lf 1062924286098440200) (lf 11074183301) (lf 11074183301)) (node (lf 1564857) (lf 1044916484390502420) (lf 1564857) (lf 1564857)) (lf 1153058410315284664) (lf 806229004821676040)) (node (node (lf 10268893331) (lf 76970377691148) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 1062939679261229092) (lf 17114325151) (lf 17114325151)) (lf 3293453) (lf 12013387790)) (node (node (lf 55528894308389) (lf 1153002877057400846) (lf 55528894308389) (lf 55528894308389)) (node (lf 2064540) (lf 1062946276331159600) (lf 2064540) (lf 2064540)) (lf 3244397) (lf 135802303266876)) (node (node (lf 103915728511141) (lf 127550328864782) (lf 103915728511141) (lf 103915728511141)) (lf 110016382146554406048989228) (lf 8412679162496524402732) (lf 74773099036680))) (node (node (node (lf 11342651529) (lf 1062924286232985608) (lf 11342651529) (lf 11342651529)) (node (lf 16711622837) (lf 792718203121172506) (lf 16711622837) (lf 16711622837)) (lf 17249050861) (lf 1062947927477813256)) (node (node (lf 828746454143238280) (lf 9445525676248111906828) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1468229559387742274) (lf 96761721258026) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 3277083) (lf 846766893926080548)) (node (node (lf 15503515811) (lf 90164651393038) (lf 15503515811) (lf 15503515811)) (node (lf 57731139264581) (lf 103361475543100) (lf 57731139264581) (lf 57731139264581)) (lf 3473791) (lf 12013387844)) (node (node (lf 61026184060943) (lf 693635711173345300) (lf 61026184060943) (lf 61026184060943)) (lf 62129856946281) (lf 9150422825756193669166) (lf 693629112224530440)))) (node (node (node (node (lf 155655) (lf 846751500763217928) (lf 155655) (lf 155655)) (node (lf 106114751783081) (lf 792714902841458708) (lf 106114751783081) (lf 106114751783081)) (lf 2023603) (lf 1116998268758130752)) (node (node (lf 3288440841) (lf 6936642381429482881036) (lf 3288440841) (lf 3288440841)) (node (lf 68723570860085) (lf 1044919783328120858) (lf 68723570860085) (lf 68723570860085)) (lf 70927023611969) (lf 1044933529236733964)) (node (node (lf 10537361557) (lf 76973196492812) (lf 10537361557) (lf 10537361557)) (node (lf 1744981) (lf 1062977062656868394) (lf 1744981) (lf 1744981)) (lf 3195205) (lf 16576446506)) (node (node (lf 6789194545579406164104) (lf 96762929217550) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1108013067185963174) (lf 1062952873535307836) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 1144000075715575836) (lf 129754385465452))) (node (node (node (lf 4630585349) (lf 846751501300236296) (lf 4630585349) (lf 4630585349)) (node (lf 1466515) (lf 81370169245716) (lf 1466515) (lf 1466515)) (lf 991351) (lf 1144050653250650208)) (node (node (lf 83418980840616371656237060) (lf 9445426597056309575692) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1564735) (lf 9445525689442251440164) (lf 1564735) (lf 1564735)) (lf 3195139) (lf 7986511886)) (node (node (lf 12953297049) (lf 693635708220506126) (lf 12953297049) (lf 12953297049)) (node (lf 53332287332377) (lf 1044931877553078320) (lf 53332287332377) (lf 53332287332377)) (lf 3342667) (lf 1044933531652653104)) (node (node (lf 33538124898317) (lf 6308790286) (lf 33538124898317) (lf 33538124898317)) (node (lf 15638257893) (lf 1153049056546455620) (lf 15638257893) (lf 15638257893)) (lf 1035920280788975656) (lf 8707493781512778776584))) (node (node (node (lf 4764803079) (lf 74774173237256) (lf 4764803079) (lf 4764803079)) (node (lf 1466535) (lf 9445777882225291624468) (lf 1466535) (lf 1466535)) (lf 8523833451) (lf 74770213584904)) (node (node (lf 14429642899) (lf 1044912086343565324) (lf 14429642899) (lf 14429642899)) (node (lf 106115557171377) (lf 90167336026148) (lf 106115557171377) (lf 106115557171377)) (lf 3244303) (lf 81368558493716)) (node (node (lf 99517145063587) (lf 84666958954510) (lf 99517145063587) (lf 99517145063587)) (node (lf 69825364451415) (lf 1062946276331208752) (lf 69825364451415) (lf 69825364451415)) (lf 3285391) (lf 103366106398780)) (node (node (lf 130304812916909) (lf 127550328913934) (lf 130304812916909) (lf 130304812916909)) (lf 139104127590573) (lf 94565516967980) (lf 1152996279987585032))) (node (node (node (lf 221195) (lf 738667307118739468) (lf 221195) (lf 221195)) (node (lf 12416524441) (lf 9445525683944693301274) (lf 12416524441) (lf 12416524441)) (lf 16980484285) (lf 135798813736968)) (node (node (lf 85232590957989897477251082) (lf 846753702068322316) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1900680) (lf 1153018270220419114) (lf 1900680) (lf 1900680)) (lf 3195173) (lf 90164651515940)) (node (node (lf 8486285992611741450374) (lf 1062939679260966926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57731139018789) (lf 1044938474622861372) (lf 57731139018789) (lf 57731139018789)) (lf 7822230218754297856024) (lf 127550328717363)) (node (node (lf 104465417232550) (lf 6493992585651732906004) (lf 104465417232550) (lf 104465417232550)) (lf 62129856913457) (lf 1144009971320225838) (lf 693629114103578632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1044909887320309768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318457409704) (lf 8560081965106489327636) (lf 97318457409704) (lf 97318457409704)) (lf 1728691) (lf 9150548947436481200212)) (node (node (lf 82814444134824463330082835) (lf 666609716973174796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 95509714830349899919687724) (lf 90164651442212) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 70926889525313) (lf 135799082172428)) (node (node (lf 1286293) (lf 1062926485121859596) (lf 1286293) (lf 1286293)) (node (lf 134154714497172) (lf 140746079191082) (lf 134154714497172) (lf 134154714497172)) (lf 3342661) (lf 127550328561706)) (node (node (lf 90068884478223274941366282) (lf 96764405612558) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62129454243941) (lf 6308806724) (lf 62129454243941) (lf 62129454243941)) (lf 9372062967922403770396) (lf 630578715562180616))) (node (node (node (lf 2483200005) (lf 8560136001704948105224) (lf 2483200005) (lf 2483200005)) (node (lf 103915996881045) (lf 1153002877057794068) (lf 103915996881045) (lf 103915996881045)) (lf 2023655) (lf 1117019159479058534)) (node (node (lf 117110136316053) (lf 738667309400621068) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953575599) (lf 846766896207855652) (lf 12953575599) (lf 12953575599)) (lf 3326211) (lf 16576610318)) (node (node (lf 12886196376) (lf 846758097832804366) (lf 12886196376) (lf 12886196376)) (node (lf 12691792317210438565912) (lf 96762929397808) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3440987) (lf 96764405637168)) (node (node (lf 59926672416805) (lf 140746078846990) (lf 59926672416805) (lf 59926672416805)) (node (lf 1117020816129425576) (lf 1062977062656868422) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 8412499018511429255212) (lf 693629111150690312))) (node (node (node (lf 11208302727) (lf 74774173384712) (lf 11208302727) (lf 11208302727)) (node (lf 1368215) (lf 738675007189975066) (lf 1368215) (lf 1368215)) (lf 17114816699) (lf 98415418048520)) (node (node (lf 48929945329673) (lf 6936768482219049484300) (lf 48929945329673) (lf 48929945329673)) (node (lf 9445602264933595545776) (lf 1044925280483524644) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 3490065) (lf 1112518860265586708)) (node (node (lf 8412490009117514285188) (lf 1044919782924828686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12913153249393756520478) (lf 1062946276465541168) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3424627) (lf 16576610372)) (node (node (lf 130304812884109) (lf 1062977062656868366) (lf 130304812884109) (lf 130304812884109)) (lf 16913375404) (lf 9150611975841031946284) (lf 6493920521460625080328))) (node (node (node (lf 81000834017453136196747268) (lf 76970377461772) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33539064422427) (lf 8560136011600552755226) (lf 33539064422427) (lf 33539064422427)) (lf 115457138711704186634747966) (lf 806234502648332300)) (node (node (lf 102265185861787) (lf 9445579719443640451084) (lf 102265185861787) (lf 102265185861787)) (node (lf 876635) (lf 1044938474622779434) (lf 876635) (lf 876635)) (lf 3162411) (lf 1044933530847346724)) (node (node (lf 57727112224777) (lf 103358119886862) (lf 57727112224777) (lf 57727112224777)) (node (lf 130307497681061) (lf 103360401965116) (lf 130307497681061) (lf 130307497681061)) (lf 9150539907251877609496) (lf 7382695987)) (node (node (lf 1450033) (lf 738671708655091732) (lf 1450033) (lf 1450033)) (lf 70926084186161) (lf 9371909858729212428340) (lf 693629116787933192)))) (node (node (node (node (lf 1204359) (lf 792708305771692040) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 846758098370002964) (lf 1466419) (lf 1466419)) (lf 16712114405) (lf 1144031961552781398)) (node (node (lf 10403111059) (lf 9445399575458545303564) (lf 10403111059) (lf 10403111059)) (node (lf 139100906021045) (lf 1153011673150603300) (lf 139100906021045) (lf 139100906021045)) (lf 70926084087873) (lf 90163376324622)) (node (node (lf 10537312397) (lf 1062926485121908748) (lf 10537312397) (lf 10537312397)) (node (lf 16510541974) (lf 846773493277622320) (lf 16510541974) (lf 16510541974)) (lf 3260743) (lf 12013387818)) (node (node (lf 1417261) (lf 103359999082510) (lf 1417261) (lf 1417261)) (node (lf 62129454243881) (lf 127550328864836) (lf 62129454243881) (lf 62129454243881)) (lf 783718701655769128) (lf 630578717441228808))) (node (node (node (lf 10000343173) (lf 74771488866312) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424759956) (lf 81371243003924) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 113643749955258445950943288) (lf 806221308240166920)) (node (node (lf 7822230218758660702340) (lf 8707601870102859120652) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819325087) (lf 90164651655204) (lf 12819325087) (lf 12819325087)) (lf 3178765) (lf 135805256138766)) (node (node (lf 11208532131) (lf 81370168852494) (lf 11208532131) (lf 11208532131)) (node (lf 16980287645) (lf 96764405792816) (lf 16980287645) (lf 16980287645)) (lf 3514795) (lf 103366106218556)) (node (node (lf 33538124849165) (lf 129749620408334) (lf 33538124849165) (lf 33538124849165)) (node (lf 1941613) (lf 1153049056546455640) (lf 1941613) (lf 1941613)) (lf 810742498443296812) (lf 846751500762988552))) (node (node (node (lf 9740061028098481635332) (lf 1152996279988240392) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8120639529) (lf 84669777657882) (lf 8120639529) (lf 8120639529)) (lf 16980599021) (lf 135798813605896)) (node (node (lf 10268876937) (lf 792710506539778060) (lf 10268876937) (lf 10268876937)) (node (lf 11953868503918561476612) (lf 1062939679395774500) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 3277077) (lf 98416626171930)) (node (node (lf 11342766243) (lf 90162772344846) (lf 11342766243) (lf 11342766243)) (node (lf 15504023779) (lf 103359999148092) (lf 15504023779) (lf 15504023779)) (lf 3187075) (lf 135805256138820)) (node (node (lf 8707709976289488437388) (lf 140746079191054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 13503521126143666995246) (lf 7896017207143898185774) (lf 666607517547266056))) (node (node (node (lf 94568470126724) (lf 1044912086343335948) (lf 94568470126724) (lf 94568470126724)) (node (lf 1126004373065261234) (lf 84668704129050) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 140754603131070) (lf 846775145632071692)) (node (node (lf 15944730714125) (lf 1044912086343778316) (lf 15944730714125) (lf 15944730714125)) (node (lf 7315496973) (lf 5906137130) (lf 7315496973) (lf 7315496973)) (lf 3506479) (lf 90167335870500)) (node (node (lf 128104984289447) (lf 6308577294) (lf 128104984289447) (lf 128104984289447)) (node (lf 1099008067021611234) (lf 1153024867290513468) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 6346436651858344083484) (lf 1062977067421630568)) (node (node (lf 4362477615) (lf 738671710131486740) (lf 4362477615) (lf 4362477615)) (lf 2023669) (lf 9372062981116543303732) (lf 738665110243147784))))) (node (node (node (node (node (lf 155653) (lf 8707601867903835865096) (lf 155653) (lf 155653)) (node (lf 7583834161) (lf 1062930883167993876) (lf 7583834161) (lf 7583834161)) (lf 2056439) (lf 1116998268757999680)) (node (node (lf 1006739465) (lf 6051198665889813790732) (lf 1006739465) (lf 1006739465)) (node (lf 35738222026805) (lf 1044919782925336602) (lf 35738222026805) (lf 35738222026805)) (lf 70927023808577) (lf 135799081992204)) (node (node (lf 10537361549) (lf 76972122750988) (lf 10537361549) (lf 10537361549)) (node (lf 14430150867) (lf 7382548522) (lf 14430150867) (lf 14430150867)) (lf 3309885) (lf 103366105989162)) (node (node (lf 101716705222793) (lf 846773490995822606) (lf 101716705222793) (lf 101716705222793)) (node (lf 1892455) (lf 8707908141265799938108) (lf 1892455) (lf 1892455)) (lf 963856088607408156) (lf 1153049059969204328))) (node (node (node (lf 872488965) (lf 8707655911099364409352) (lf 872488965) (lf 872488965)) (node (lf 1482931) (lf 9445579723841686962196) (lf 1482931) (lf 1482931)) (lf 16443547861) (lf 138546787516512)) (node (node (lf 83418980732527781374738436) (lf 693631314737446924) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9298023808194401632412) (lf 792723700679311396) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 141304291852480) (lf 103358119960590)) (node (node (lf 10671579287) (lf 1062926485256241164) (lf 10671579287) (lf 10671579287)) (node (lf 53332287348761) (lf 96761721421872) (lf 53332287348761) (lf 53332287348761)) (lf 3244363) (lf 98418102419504)) (node (node (lf 33538124898341) (lf 1153024867290284046) (lf 33538124898341) (lf 33538124898341)) (node (lf 66528037642281) (lf 7382745156) (lf 66528037642281) (lf 66528037642281)) (lf 8486529186987256873000) (lf 630578720528236552))) (node (node (node (lf 738671712145571973) (lf 74774173220872) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1515687) (lf 81371243200532) (lf 1515687) (lf 1515687)) (lf 1121531563521933496) (lf 738665109102297096)) (node (node (lf 10671562903) (lf 76970511908876) (lf 10671562903) (lf 10671562903)) (node (lf 1581121) (lf 90165859631140) (lf 1581121) (lf 1581121)) (lf 3326221) (lf 16576790542)) (node (node (lf 88253503491431971867082756) (lf 738675003700232206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16913170588) (lf 96764405940272) (lf 16913170588) (lf 16913170588)) (lf 3309933) (lf 1044938479656304700)) (node (node (lf 97318390243469) (lf 129749620555790) (lf 97318390243469) (lf 97318390243469)) (lf 110016824881924623630434348) (lf 8486466138791496826924) (lf 1044909887320080392))) (node (node (node (lf 756688309476966532) (lf 1152996279988371464) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12953526441) (lf 8560081968405024210970) (lf 12953526441) (lf 12953526441)) (lf 17249050813) (lf 1112518859460280328)) (node (node (lf 1269787) (lf 846753700323491852) (lf 1269787) (lf 1269787)) (node (lf 1468220762288046086) (lf 96762929217578) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 3293467) (lf 846775147242684452)) (node (node (lf 11745419399) (lf 90165859352590) (lf 11745419399) (lf 11745419399)) (node (lf 64328745951333) (lf 1153024867290349628) (lf 64328745951333) (lf 64328745951333)) (lf 3309953) (lf 16576790596)) (node (node (lf 61026049810447) (lf 693635712381304852) (lf 61026049810447) (lf 61026049810447)) (lf 70926084202605) (lf 9371783754641110941742) (lf 6493947543058389352456)))) (node (node (node (node (lf 286727) (lf 74771354435592) (lf 286727) (lf 286727)) (node (lf 106114751766697) (lf 792714902975676436) (lf 106114751766697) (lf 106114751766697)) (lf 2056403) (lf 1144019866925006912)) (node (node (lf 149536802717708) (lf 666609715228344332) (lf 149536802717708) (lf 149536802717708)) (node (lf 68723839311925) (lf 792723697592254500) (lf 68723839311925) (lf 68723839311925)) (lf 70926889590897) (lf 1112516660705427468)) (node (node (lf 10537361549) (lf 1152998479011299340) (lf 10537361549) (lf 10537361549)) (node (lf 48933972254741) (lf 127550731649066) (lf 48933972254741) (lf 48933972254741)) (lf 3227973) (lf 4698038314)) (node (node (lf 8560118009301034123428) (lf 96763331870734) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 135255501365414) (lf 9445795918614033694780) (lf 135255501365414) (lf 135255501365414)) (lf 1026906484464451612) (lf 135805524623468))) (node (node (node (lf 1409392645) (lf 846751501434454024) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 1044916484390289428) (lf 1482805) (lf 1482805)) (lf 1040503) (lf 1035953266137808996)) (node (node (lf 99516071190675) (lf 738667307521572876) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341871) (lf 846766894463025188) (lf 8523341871) (lf 8523341871)) (lf 3227907) (lf 16576446478)) (node (node (lf 105563720745112) (lf 738671705165299726) (lf 105563720745112) (lf 105563720745112)) (node (lf 66526426865689) (lf 1062946276330995760) (lf 66526426865689) (lf 66526426865689)) (lf 3391821) (lf 1112516663121346608)) (node (node (lf 59927477723179) (lf 127550328700942) (lf 59927477723179) (lf 59927477723179)) (node (lf 16712016101) (lf 140746079191108) (lf 16712016101) (lf 16712016101)) (lf 9150620980841263448104) (lf 630578722004631560))) (node (node (node (lf 4764852231) (lf 1152996279988043784) (lf 4764852231) (lf 4764852231)) (node (lf 1466519) (lf 1062930883302752276) (lf 1466519) (lf 1466519)) (lf 8523833435) (lf 98415417835528)) (node (node (lf 10671546503) (lf 1062926485121482764) (lf 10671546503) (lf 10671546503)) (node (lf 12953559217) (lf 1044925280483475492) (lf 12953559217) (lf 12953559217)) (lf 3326223) (lf 98416223518740)) (node (node (lf 125906229469349) (lf 84667093172238) (lf 125906229469349) (lf 125906229469349)) (node (lf 52232909938719) (lf 96764405989424) (lf 52232909938719) (lf 52232909938719)) (lf 3309935) (lf 135802303397948)) (node (node (lf 130304007577741) (lf 129749620604942) (lf 130304007577741) (lf 130304007577741)) (lf 16913375460) (lf 1116987273641721900) (lf 5682263782215928414216))) (node (node (node (lf 352267) (lf 76968632631308) (lf 352267) (lf 352267)) (node (lf 16711622825) (lf 846761396904886298) (lf 16711622825) (lf 16711622825)) (lf 9445872513900345131196) (lf 135799081385996)) (node (node (lf 85232590957988797898440714) (lf 8560136003903971360780) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 745549) (lf 103358791122986) (lf 745549) (lf 745549)) (lf 3227941) (lf 135800692457508)) (node (node (lf 1384489) (lf 90167335747598) (lf 1384489) (lf 1384489)) (node (lf 59930162274341) (lf 1062952873400778812) (lf 59930162274341) (lf 59930162274341)) (lf 7822257240352062128152) (lf 7382548531)) (node (node (lf 11812593830) (lf 6936714443421567451156) (lf 11812593830) (lf 11812593830)) (lf 70926084202545) (lf 837768493180338228) (lf 693629115311538184)))) (node (node (node (node (lf 1106053) (lf 1062924286098227208) (lf 1106053) (lf 1106053)) (node (lf 105564995961004) (lf 8707655917696434176020) (lf 105564995961004) (lf 105564995961004)) (lf 9224480056518695862450) (lf 1117009263874277460)) (node (node (lf 10134659219) (lf 8559955859918876213260) (lf 10134659219) (lf 10134659219)) (node (lf 95509714816837451367415836) (lf 90165859401764) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 70926621089889) (lf 1153019920293822476)) (node (node (lf 12684861581) (lf 76973196640268) (lf 12684861581) (lf 12684861581)) (node (lf 52232775721031) (lf 846773491532791856) (lf 52232775721031) (lf 52232775721031)) (lf 3162439) (lf 127555362160682)) (node (node (lf 90068884532267570048622602) (lf 1153018270220419086) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 66527500755045) (lf 127550328717380) (lf 66527500755045) (lf 66527500755045)) (lf 6641602578033813061672) (lf 5460866824533992112136))) (node (node (node (lf 4630683653) (lf 8707709954294892953608) (lf 4630683653) (lf 4630683653)) (node (lf 134702322458773) (lf 81369766608916) (lf 134702322458773) (lf 134702322458773)) (lf 2023639) (lf 1144040757645934694)) (node (node (lf 6641530511650192507012) (lf 738667310608580620) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953575583) (lf 8560136017098110894116) (lf 12953575583) (lf 12953575583)) (lf 3178761) (lf 16576659470)) (node (node (lf 12886179992) (lf 81368424022030) (lf 12886179992) (lf 12886179992)) (node (lf 12691900403601495457816) (lf 96763332050992) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3162463) (lf 98418102747184)) (node (node (lf 33538393350157) (lf 5906153486) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449976939) (lf 129749754937414) (lf 7449976939) (lf 7449976939)) (lf 6862999537914772619308) (lf 738665108095483912))) (node (node (node (lf 91269532549255) (lf 1152996279988191240) (lf 91269532549255) (lf 91269532549255)) (node (lf 2023591) (lf 738675008666370074) (lf 2023591) (lf 2023591)) (lf 2072701) (lf 74771488727048)) (node (node (lf 10268893333) (lf 792710504794947596) (lf 10268893333) (lf 10268893333)) (node (lf 565315) (lf 90167336222756) (lf 565315) (lf 565315)) (lf 3424531) (lf 81371242848276)) (node (node (lf 8412526037914533249156) (lf 1062934181702746126) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12913288357932668993566) (lf 9445795912016963928112) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3252619) (lf 12013256772)) (node (node (lf 846773498580074636) (lf 127550731649038) (lf 846773498580074636) (lf 846773498580074636)) (lf 62129856897071) (lf 1116987273641852972) (lf 6936642379230459625480))) (node (node (node (lf 10470137988) (lf 76970511679500) (lf 10470137988) (lf 10470137988)) (node (lf 67624059232299) (lf 846761399723458586) (lf 67624059232299) (lf 67624059232299)) (lf 115457138711704186634616894) (lf 98415686270988)) (node (node (lf 102265051635858) (lf 76970512121868) (lf 102265051635858) (lf 102265051635858)) (node (lf 12175328519691929403402) (lf 1062952873400696874) (lf 12175328519691929403402) (lf 12175328519691929403402)) (lf 3195179) (lf 1112516662316040228)) (node (node (lf 97318121824421) (lf 4563746830) (lf 97318121824421) (lf 97318121824421)) (node (lf 134706081112293) (lf 1044938474623008828) (lf 134706081112293) (lf 134706081112293)) (lf 963853889584152600) (lf 12013387864)) (node (node (lf 26941189365801) (lf 738671709057744916) (lf 26941189365801) (lf 26941189365801)) (lf 70926084153393) (lf 1135006070466150452) (lf 738665108498317320)))) (node (node (node (node (lf 1335431) (lf 792708305905909768) (lf 1335431) (lf 1335431)) (node (lf 434227) (lf 846758099712180244) (lf 434227) (lf 434227)) (lf 16712114389) (lf 1035945569556414550)) (node (node (lf 7748434236364146507923) (lf 6493947545257412608012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021037) (lf 6936768495413189017636) (lf 139100906021037) (lf 139100906021037)) (lf 116061638510494949099438144) (lf 3422896142)) (node (node (lf 12684861589) (lf 76973196689420) (lf 12684861589) (lf 12684861589)) (node (lf 53332287348821) (lf 8560136023695180660784) (lf 53332287348821) (lf 53332287348821)) (lf 3293511) (lf 846773490995847216)) (node (node (lf 26941055131685) (lf 103360401735694) (lf 26941055131685) (lf 26941055131685)) (node (lf 66527500754985) (lf 129749620555844) (lf 66527500754985) (lf 66527500754985)) (lf 8412526037910170271784) (lf 6493884492663606050824))) (node (node (node (lf 11074084997) (lf 74772696825864) (lf 11074084997) (lf 11074084997)) (node (lf 9002839869819446395028) (lf 1044916484390453268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 141303956185273) (lf 74770213355528)) (node (node (lf 7822230220957683957892) (lf 738667312084975628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 17114325179) (lf 90165859614756) (lf 17114325179) (lf 17114325179)) (lf 3195149) (lf 129754385448974)) (node (node (lf 15235063971) (lf 1044916484389896206) (lf 15235063971) (lf 15235063971)) (node (lf 2064596) (lf 1153018270220599344) (lf 2064596) (lf 2064596)) (lf 3309929) (lf 135802303217724)) (node (node (lf 59927477723173) (lf 7382548494) (lf 59927477723173) (lf 59927477723173)) (node (lf 62129722662957) (lf 129749754937432) (lf 62129722662957) (lf 62129722662957)) (lf 9371756731943835041836) (lf 74771354206216))) (node (node (node (lf 11342520455) (lf 8707908112678497615880) (lf 11342520455) (lf 11342520455)) (node (lf 12953526453) (lf 792718201376342042) (lf 12953526453) (lf 12953526453)) (lf 139105067180221) (lf 1044909887320383496)) (node (node (lf 12416393365) (lf 8560081960708442816524) (lf 12416393365) (lf 12416393365)) (node (lf 11953940561512599404548) (lf 1153011673151160356) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 3162395) (lf 90163376373796)) (node (node (lf 11745435815) (lf 792723697592205326) (lf 11745435815) (lf 11745435815)) (node (lf 15504007331) (lf 103360401801276) (lf 15504007331) (lf 15504007331)) (lf 3219847) (lf 129754385449028)) (node (node (lf 1433647) (lf 6051225691885624573972) (lf 1433647) (lf 1433647)) (lf 13503584177088541573166) (lf 8412526041208705155118) (lf 666607517949919240))) (node (node (node (lf 2080497671) (lf 1062926485121253388) (lf 2080497671) (lf 2080497671)) (node (lf 9224227824150620029082) (lf 1044919782925172762) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 140204511772862) (lf 98415686483980)) (node (node (lf 33537051025429) (lf 1062926485121695756) (lf 33537051025429) (lf 33537051025429)) (node (lf 1495254455082844172) (lf 6308790314) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 3178801) (lf 98417297440804)) (node (node (lf 101716705222821) (lf 127550328487950) (lf 101716705222821) (lf 101716705222821)) (node (lf 1062977070778040484) (lf 1044938474623057980) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 6420223628153316507676) (lf 1112518865902731368)) (node (node (lf 7583703087) (lf 792714901499232276) (lf 7583703087) (lf 7583703087)) (lf 2056437) (lf 864793389479493690) (lf 738665110377365512))))) (node (node (node (node (node (lf 286725) (lf 738665113061720072) (lf 286725) (lf 286725)) (node (lf 91882494649641645491191848) (lf 81371242774548) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 2023651) (lf 1135012667535917120)) (node (node (lf 3288457229) (lf 666609713483513868) (lf 3288457229) (lf 3288457229)) (node (lf 68723839311931) (lf 1062934181703254042) (lf 68723839311931) (lf 68723839311931)) (lf 70927023743073) (lf 98415686696972)) (node (node (lf 1286299) (lf 1044912086343794700) (lf 1286299) (lf 1286299)) (node (lf 14295916691) (lf 127550328864810) (lf 14295916691) (lf 14295916691)) (lf 3350935) (lf 135802302988330)) (node (node (lf 128105521225897) (lf 96761587040270) (lf 128105521225897) (lf 128105521225897)) (node (lf 61029942616135) (lf 1044938475025793084) (lf 61029942616135) (lf 61029942616135)) (lf 85769423945756) (lf 1153057309863182440))) (node (node (node (lf 1409359877) (lf 792708308590264328) (lf 1409359877) (lf 1409359877)) (node (lf 1532083) (lf 81368558632980) (lf 1532083) (lf 1532083)) (lf 16443547829) (lf 139646433362016)) (node (node (lf 83418980840616371656237074) (lf 8559982881516640485388) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9298010295745849426076) (lf 8560081973902582349860) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 141304157634752) (lf 4563820558)) (node (node (lf 12819095707) (lf 9445795892225754628108) (lf 12819095707) (lf 12819095707)) (node (lf 66526426882073) (lf 96762929381424) (lf 66526426882073) (lf 66526426882073)) (lf 3260747) (lf 98418102566960)) (node (node (lf 24741897609229) (lf 4698177550) (lf 24741897609229) (lf 24741897609229)) (node (lf 13282160193960349040680) (lf 1062977062656868420) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 1026913081534218280) (lf 630578720930889736))) (node (node (node (lf 1105927) (lf 1152996279988027400) (lf 1105927) (lf 1105927)) (node (lf 1515671) (lf 8707908119275567382548) (lf 1515671) (lf 1515671)) (lf 1153058410315186360) (lf 806234502379896840)) (node (node (lf 14429659287) (lf 76971719868428) (lf 14429659287) (lf 14429659287)) (node (lf 70922862567473) (lf 1044925280483328036) (lf 70922862567473) (lf 70922862567473)) (lf 3162383) (lf 140746078707726)) (node (node (lf 88255274378863047984037892) (lf 792718200033984526) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53332690034775) (lf 1153018270220746800) (lf 53332690034775) (lf 53332690034775)) (lf 3211631) (lf 1112516663926652988)) (node (node (lf 130304007577765) (lf 7382695950) (lf 130304007577765) (lf 130304007577765)) (lf 110016824868412175078228012) (lf 963864885774172204) (lf 1062924286097997832))) (node (node (node (lf 106507) (lf 666609712007069708) (lf 106507) (lf 106507)) (node (lf 12953526425) (lf 8707655920994969059354) (lf 12953526425) (lf 12953526425)) (lf 16980549869) (lf 74774173081608)) (node (node (lf 85231410240267290920763402) (lf 846753700457709580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1468229558381068294) (lf 1062946276330831914) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 3326235) (lf 98417297096740)) (node (node (lf 15503581351) (lf 90166262005774) (lf 15503581351) (lf 15503581351)) (node (lf 59930430971973) (lf 103359999164476) (lf 59930430971973) (lf 59930430971973)) (lf 6641602569237720039448) (lf 140754065293380)) (node (node (lf 91276186993368266130636814) (lf 693635713857699860) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 62129856946225) (lf 963865984212058158) (lf 6936669400828223897608)))) (node (node (node (node (lf 548871) (lf 74772696612872) (lf 548871) (lf 548871)) (node (lf 864788446912544936) (lf 792714904183635988) (lf 864788446912544936) (lf 864788446912544936)) (lf 1859795) (lf 9372062987713613070400)) (node (node (lf 149536802701320) (lf 666609715362562060) (lf 149536802701320) (lf 149536802701320)) (node (lf 68723570810925) (lf 846766893926006820) (lf 68723570810925) (lf 68723570810925)) (lf 70926889590849) (lf 76973196337164)) (node (node (lf 12684861595) (lf 76972122898444) (lf 12684861595) (lf 12684861595)) (node (lf 14295916693) (lf 1153049056546455594) (lf 14295916693) (lf 14295916693)) (lf 3260741) (lf 12013207594)) (node (node (lf 8560118005452542083208) (lf 1044931877552914446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 135255434215590) (lf 1153024867290693692) (lf 135255434215590) (lf 135255434215590)) (lf 1116978477548830748) (lf 140749501890670))) (node (node (node (lf 2483134469) (lf 846751502642413576) (lf 2483134469) (lf 2483134469)) (node (lf 33538661720085) (lf 1062930883168206868) (lf 33538661720085) (lf 33538661720085)) (lf 2040055) (lf 9150621013826612281444)) (node (node (lf 117108257235091) (lf 6493992581253686394892) (lf 117108257235091) (lf 117108257235091)) (node (lf 8523341855) (lf 846766894597242916) (lf 8523341855) (lf 8523341855)) (lf 3293443) (lf 4698038286)) (node (node (lf 10604478616) (lf 81366679191566) (lf 10604478616) (lf 10604478616)) (node (lf 66526963769369) (lf 96764405776432) (lf 66526963769369) (lf 66526963769369)) (lf 3211609) (lf 1062947930162167856)) (node (node (lf 59926403964941) (lf 129749620391950) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638241449) (lf 127550328864838) (lf 15638241449) (lf 15638241449)) (lf 1116985074618597416) (lf 9445363544462503018504))) (node (node (node (lf 4765048839) (lf 74773099642888) (lf 4765048839) (lf 4765048839)) (node (lf 1564839) (lf 1153002877058138132) (lf 1564839) (lf 1564839)) (lf 17114833147) (lf 806241099449761800)) (node (node (lf 14429708439) (lf 76973196263436) (lf 14429708439) (lf 14429708439)) (node (lf 12953526449) (lf 1062939679261392932) (lf 12953526449) (lf 12953526449)) (lf 3408145) (lf 1044916484390150164)) (node (node (lf 6641602578041397330052) (lf 84668301131790) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69825364451359) (lf 1153018270220795952) (lf 69825364451359) (lf 69825364451359)) (lf 3457393) (lf 12013060164)) (node (node (lf 130304812884133) (lf 7382745102) (lf 130304812884133) (lf 130304812884133)) (lf 138554371768492) (lf 1144008871808598060) (lf 6051198663690790535176))) (node (node (node (lf 1155085) (lf 792710503452491788) (lf 1155085) (lf 1155085)) (node (lf 16711622809) (lf 846761398247063578) (lf 16711622809) (lf 16711622809)) (lf 2089087) (lf 806225706555179020)) (node (node (lf 85232590957989897410068490) (lf 8707709956493916209164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 876621) (lf 103359999082538) (lf 876621) (lf 876621)) (lf 3260709) (lf 98417297260580)) (node (node (lf 26940786647049) (lf 1153011673150554126) (lf 26940786647049) (lf 26940786647049)) (node (lf 64328208785445) (lf 103361475559484) (lf 64328208785445) (lf 64328208785445)) (lf 7896161310237346398232) (lf 12013387846)) (node (node (lf 12752126127) (lf 738671707312914452) (lf 12752126127) (lf 12752126127)) (lf 70926084186217) (lf 864790090944610356) (lf 693629115714191368)))) (node (node (node (node (lf 1204357) (lf 74774173007880) (lf 1204357) (lf 1204357)) (node (lf 105564995961000) (lf 792714905660030996) (lf 105564995961000) (lf 105564995961000)) (lf 7852564565) (lf 117655261151318)) (node (node (lf 10403094675) (lf 8707529812508821061644) (lf 10403094675) (lf 10403094675)) (node (lf 106115557187757) (lf 1044925280483098660) (lf 106115557187757) (lf 106115557187757)) (lf 70926621089857) (lf 81367283171342)) (node (node (lf 1286285) (lf 1152998479011446796) (lf 1286285) (lf 1286285)) (node (lf 16510542034) (lf 846773491667009584) (lf 16510542034) (lf 16510542034)) (lf 3211591) (lf 135805256138794)) (node (node (lf 90068884532266470469812234) (lf 103358656905230) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57731273498665) (lf 129749620408388) (lf 57731273498665) (lf 57731273498665)) (lf 8412490009113151242280) (lf 5682227753418909384712))) (node (node (node (lf 4630814725) (lf 846751504118808584) (lf 4630814725) (lf 4630814725)) (node (lf 6936804533563976614036) (lf 1044916484390305812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2039929) (lf 1144050653250650224)) (node (node (lf 7822122132367603810436) (lf 738667311011233804) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 17114341567) (lf 8707709969688055742500) (lf 17114341567) (lf 17114341567)) (lf 3293449) (lf 127550328561678)) (node (node (lf 1335331) (lf 81368558239758) (lf 1335331) (lf 1335331)) (node (lf 6376087579) (lf 1044931877553094704) (lf 6376087579) (lf 6376087579)) (lf 3277151) (lf 103366106054716)) (node (node (lf 59927477755949) (lf 6308806670) (lf 59927477755949) (lf 59927477755949)) (node (lf 7315742763) (lf 1062977062656868440) (lf 7315742763) (lf 7315742763)) (lf 7084360466799689891884) (lf 74769609375752))) (node (node (node (lf 1122313) (lf 1062924286098653192) (lf 1122313) (lf 1122313)) (node (lf 2023575) (lf 84666959085594) (lf 2023575) (lf 2023575)) (lf 70926889492541) (lf 135798813409288)) (node (node (lf 84122774184073) (lf 792710504929165324) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 8707908128071660404772) (lf 581699) (lf 581699)) (lf 3195157) (lf 792718200235491354)) (node (node (lf 8412526040113556504708) (lf 84669777526798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12913288357382577635358) (lf 1153018270220927024) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3424633) (lf 16576659524)) (node (node (lf 1062952877965025444) (lf 1153049056546455566) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 69826438324271) (lf 1144008871808729132) (lf 666607516205088776))) (node (node (node (lf 11543879812) (lf 76971719639052) (lf 11543879812) (lf 11543879812)) (node (lf 138001528627387) (lf 84667093516314) (lf 138001528627387) (lf 138001528627387)) (lf 140754603163894) (lf 135799081615372)) (node (node (lf 102265185853586) (lf 76971720081420) (lf 102265185853586) (lf 102265185853586)) (node (lf 7315497029) (lf 103361475477546) (lf 7315497029) (lf 7315497029)) (lf 3244331) (lf 1062947929356861476)) (node (node (lf 92919941079177) (lf 4697964558) (lf 92919941079177) (lf 92919941079177)) (node (lf 130307766132901) (lf 1062952873400926268) (lf 130307766132901) (lf 130307766132901)) (lf 9150548914451132366872) (lf 7382745139)) (node (node (lf 3288719405) (lf 8560027921910960783380) (lf 3288719405) (lf 3288719405)) (lf 13577380161132323209264) (lf 1144013269855109172) (lf 6493992579054663139336)))) (node (node (node (node (lf 1335443) (lf 792708307113869320) (lf 1335443) (lf 1335443)) (node (lf 483379) (lf 846758100114833428) (lf 483379) (lf 483379)) (lf 16712114357) (lf 9150621006130030886998)) (node (node (lf 1220629) (lf 693631312992616460) (lf 1220629) (lf 1220629)) (node (lf 106115557138589) (lf 792723698934480932) (lf 106115557138589) (lf 106115557138589)) (lf 141304359002305) (lf 12012830734)) (node (node (lf 12684861581) (lf 1152998479011495948) (lf 12684861581) (lf 12684861581)) (node (lf 66526426882133) (lf 8707709976285125509168) (lf 66526426882133) (lf 66526426882133)) (lf 3342663) (lf 98418102403120)) (node (node (lf 33538393350187) (lf 1044938474622779406) (lf 33538393350187) (lf 33538393350187)) (node (lf 66528037642341) (lf 7382696004) (lf 66528037642341) (lf 66528037642341)) (lf 864783494948585512) (lf 6936606350433440595976))) (node (node (node (lf 10000375941) (lf 74773099479048) (lf 10000375941) (lf 10000375941)) (node (lf 9002857884217955877012) (lf 1062930883168370708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1153058410315284712) (lf 666607515064238088)) (node (node (lf 7822230220957885309060) (lf 9445471633052583362572) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226783) (lf 90166262267940) (lf 12819226783) (lf 12819226783)) (lf 3244301) (lf 135805524606990)) (node (node (lf 15235080355) (lf 1062930883167813646) (lf 15235080355) (lf 15235080355)) (node (lf 1736860) (lf 96763332198448) (lf 1736860) (lf 1736860)) (lf 3178861) (lf 103360401735731)) (node (node (lf 59926403915789) (lf 140746078863374) (lf 59926403915789) (lf 59926403915789)) (node (lf 110016824881924623630630988) (lf 1062977062656868446) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 8412553061706957799468) (lf 74771488423944))) (node (node (node (lf 10268778629) (lf 1044909887723470856) (lf 10268778629) (lf 10268778629)) (node (lf 12416622761) (lf 792718201510559770) (lf 12416622761) (lf 12416622761)) (lf 16980598973) (lf 1044933528968298504)) (node (node (lf 101715094446217) (lf 8707655913298387664908) (lf 101715094446217) (lf 101715094446217)) (node (lf 11953940565910645915652) (lf 846773490995822634) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 3195163) (lf 98417296883748)) (node (node (lf 15503532199) (lf 846766893925957646) (lf 15503532199) (lf 15503532199)) (node (lf 1876069) (lf 1044938474622844988) (lf 1876069) (lf 1876069)) (lf 3416479) (lf 135805524607044)) (node (node (lf 26941189349391) (lf 6493947549655459119124) (lf 26941189349391) (lf 26941189349391)) (lf 13503584177088541540398) (lf 7896044228741662457902) (lf 8707529810309797806088))) (node (node (node (lf 3154239495) (lf 76973196034060) (lf 3154239495) (lf 3154239495)) (node (lf 1126003273486450842) (lf 1062934181703090202) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 2105473) (lf 98415686500364)) (node (node (lf 33537051025421) (lf 76973196476428) (lf 33537051025421) (lf 33537051025421)) (node (lf 6107603027) (lf 7382532138) (lf 6107603027) (lf 6107603027)) (lf 3178813) (lf 1153057305299779620)) (node (node (lf 97318121808009) (lf 129749620178958) (lf 97318121808009) (lf 97318121808009)) (node (lf 1099005867797004452) (lf 1062952873400975420) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 6420241642551826022428) (lf 127550731649075)) (node (node (lf 3288703017) (lf 846758097832984596) (lf 3288703017) (lf 3288703017)) (lf 2007267) (lf 963872581281824826) (lf 738665111585325064))))) (node (node (node (node (node (lf 548869) (lf 792708304429465608) (lf 548869) (lf 548869)) (node (lf 106114751783085) (lf 6936768486617095995412) (lf 106114751783085) (lf 106114751783085)) (lf 2023635) (lf 1144019866924875840)) (node (node (lf 3288457225) (lf 6493920523659648335884) (lf 3288457225) (lf 3288457225)) (node (lf 33539064504349) (lf 1044919782925385754) (lf 33539064504349) (lf 33539064504349)) (lf 70927023743041) (lf 135799082041356)) (node (node (lf 103914386186389) (lf 1062926485121712140) (lf 103914386186389) (lf 103914386186389)) (node (lf 14430134419) (lf 129749620555818) (lf 14430134419) (lf 14430134419)) (lf 3178821) (lf 12013043754)) (node (node (lf 128104984289417) (lf 96761721257998) (lf 128104984289417) (lf 128104984289417)) (node (lf 135255501365474) (lf 9445777904215524180028) (lf 135255501365474) (lf 135255501365474)) (lf 1116978477548699676) (lf 129749754937395))) (node (node (node (lf 2483101701) (lf 9445525674049088651272) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 81369766592532) (lf 1466531) (lf 1466531)) (lf 16443416757) (lf 1135043453861691488)) (node (node (lf 83418980840616371454885892) (lf 8707556834106585333772) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9298023808193998979228) (lf 8707655926492527198244) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 3162371) (lf 12013043726)) (node (node (lf 104464276209814) (lf 1152998479011627020) (lf 104464276209814) (lf 104464276209814)) (node (lf 66526963769429) (lf 96763332034608) (lf 66526963769429) (lf 66526963769429)) (lf 3293515) (lf 98418102616112)) (node (node (lf 59926403964965) (lf 5906137102) (lf 59926403964965) (lf 59926403964965)) (node (lf 13282196226605860028456) (lf 127550731649092) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 9150611973642008690728) (lf 8559919828922833928200))) (node (node (node (lf 1006706695) (lf 1062924286098456584) (lf 1006706695) (lf 1006706695)) (node (lf 1564851) (lf 1044916484793237524) (lf 1564851) (lf 1564851)) (lf 8389615707) (lf 1112479277041090568)) (node (node (lf 10671546515) (lf 76972122521612) (lf 10671546515) (lf 10671546515)) (node (lf 12953575601) (lf 1062939679261245476) (lf 12953575601) (lf 12953575601)) (lf 3211535) (lf 98416223354900)) (node (node (lf 88255274414894044026257412) (lf 846761396367736846) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69825498701915) (lf 1044931877553291312) (lf 69825498701915) (lf 69825498701915)) (lf 3244399) (lf 103361475477555)) (node (node (lf 103915728511117) (lf 140746079010830) (lf 103915728511117) (lf 103915728511117)) (lf 110016824881924623227781164) (lf 1026915279752134700) (lf 74774172778504))) (node (node (node (lf 122891) (lf 693631310173945868) (lf 122891) (lf 122891)) (node (lf 16711688377) (lf 792718204194914330) (lf 16711688377) (lf 16711688377)) (lf 16980549821) (lf 98415418392584)) (node (node (lf 85232590831888008332066826) (lf 846753701665669132) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1908873) (lf 96764405612586) (lf 1908873) (lf 1908873)) (lf 3178789) (lf 135800692441124)) (node (node (lf 15503515783) (lf 1044925280483049486) (lf 15503515783) (lf 15503515783)) (node (lf 59930430971941) (lf 103360401817660) (lf 59930430971941) (lf 59930430971941)) (lf 8412490000317058220056) (lf 16576610374)) (node (node (lf 104465417232550) (lf 738671705568083988) (lf 104465417232550) (lf 104465417232550)) (lf 70926084202601) (lf 963865985285799982) (lf 693629113969360904)))) (node (node (node (node (lf 286739) (lf 74773099266056) (lf 286739) (lf 286739)) (node (lf 864788446912544936) (lf 792714904586289172) (lf 864788446912544936) (lf 864788446912544936)) (lf 1859763) (lf 963886874932985940)) (node (node (lf 1812111379) (lf 666609716570521612) (lf 1812111379) (lf 1812111379)) (node (lf 95507501207548606221221916) (lf 90164517224484) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 70926889525345) (lf 98415686828044)) (node (node (lf 12684861589) (lf 1044912086343942156) (lf 12684861589) (lf 12684861589)) (node (lf 16443416725) (lf 129749754937386) (lf 16443416725) (lf 16443416725)) (lf 3293509) (lf 6308651050)) (node (node (lf 90067113590792198824411146) (lf 1062946276330831886) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1908841) (lf 5906153540) (lf 1908841) (lf 1908841)) (lf 1144000075715706908) (lf 140754065293422))) (node (node (node (lf 4630618117) (lf 846751503045066760) (lf 4630618117) (lf 4630618117)) (node (lf 101716973625493) (lf 81371242987540) (lf 101716973625493) (lf 101716973625493)) (lf 2089207) (lf 1117018059967430756)) (node (node (lf 117108257235077) (lf 738667309266403340) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953575611) (lf 846766895805202468) (lf 12953575611) (lf 12953575611)) (lf 3318163) (lf 12013207566)) (node (node (lf 12886196380) (lf 792714901499052046) (lf 12886196380) (lf 12886196380)) (node (lf 12691900407449987498068) (lf 1153018270220582960) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3277145) (lf 1112518862144634928)) (node (node (lf 26941055082509) (lf 7382532110) (lf 26941055082509) (lf 26941055082509)) (node (lf 16712016041) (lf 129749620555846) (lf 16712016041) (lf 16712016041)) (lf 7895990184446622285868) (lf 666607512983814152))) (node (node (node (lf 10134560903) (lf 1062924286098604040) (lf 10134560903) (lf 10134560903)) (node (lf 2023615) (lf 738675005847797786) (lf 2023615) (lf 2023615)) (lf 16980598971) (lf 846775145363636232)) (node (node (lf 1253401) (lf 1152998479011069964) (lf 1253401) (lf 1253401)) (node (lf 17248559281) (lf 90167336173604) (lf 17248559281) (lf 17248559281)) (lf 3440913) (lf 1062947928283119636)) (node (node (lf 8412526040113757855906) (lf 84668703784974) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12913288357932669026390) (lf 8707908134668730171440) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3482023) (lf 16576462916)) (node (node (lf 130303739076749) (lf 140746079059982) (lf 130303739076749) (lf 130303739076749)) (lf 15906668716) (lf 1026915280557473836) (lf 666607514460258312))) (node (node (node (lf 3020136461) (lf 846753699786244108) (lf 3020136461) (lf 3020136461)) (node (lf 1531963) (lf 846761398649716762) (lf 1531963) (lf 1531963)) (lf 70927023726687) (lf 806229005090111500)) (node (node (lf 86871888846994) (lf 846753703142064140) (lf 86871888846994) (lf 86871888846994)) (node (lf 876611) (lf 103360401735722) (lf 876611) (lf 876611)) (lf 3309861) (lf 135800692654116)) (node (node (lf 57727649128485) (lf 96760244813838) (lf 57727649128485) (lf 57727649128485)) (node (lf 130307766132963) (lf 1153024867290366012) (lf 130307766132963) (lf 130307766132963)) (lf 954846690329395224) (lf 129754385449048)) (node (node (lf 12752117926) (lf 738671707447132180) (lf 12752117926) (lf 12752117926)) (lf 62129722695729) (lf 963869282746941492) (lf 8707556831907562078216)))) (node (node (node (node (lf 1335429) (lf 6936768480020026228744) (lf 1335429) (lf 1335429)) (node (lf 105564995944616) (lf 9445525680646158417940) (lf 105564995944616) (lf 105564995944616)) (lf 16980582645) (lf 1117010363385905238)) (node (node (lf 14161191059) (lf 666609718046916620) (lf 14161191059) (lf 14161191059)) (node (lf 139101174472891) (lf 1062939679261016100) (lf 139101174472891) (lf 139101174472891)) (lf 70926620958785) (lf 84665818103822)) (node (node (lf 1548445) (lf 1044912086343991308) (lf 1548445) (lf 1548445)) (node (lf 135254360342678) (lf 846773492874969136) (lf 135254360342678) (lf 135254360342678)) (lf 3227975) (lf 7382392874)) (node (node (lf 90068884532267569981440010) (lf 103358791122958) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 66528037642343) (lf 7382548548) (lf 66528037642343) (lf 66528037642343)) (lf 7084333443002902364200) (lf 6051162634893771505672))) (node (node (node (lf 9463472261) (lf 9445579717244617195528) (lf 9463472261) (lf 9463472261)) (node (lf 9002857885867424759972) (lf 1062930883168223252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 70926621024345) (lf 16576790579)) (node (node (lf 7822230220957885309074) (lf 8560027917512914272268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819325103) (lf 9445579732637779984420) (lf 12819325103) (lf 12819325103)) (lf 3326217) (lf 127555362160654)) (node (node (lf 2885984291) (lf 81369766199310) (lf 2885984291) (lf 2885984291)) (node (lf 12765696389844703002650) (lf 1062946276331012144) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3318163) (lf 103358791122995)) (node (node (lf 59926672416781) (lf 127550328717326) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449960491) (lf 127550731649112) (lf 7449960491) (lf 7449960491)) (lf 8412526040109193527340) (lf 792708304429236232))) (node (node (node (lf 2751668233) (lf 74774173433864) (lf 2751668233) (lf 2751668233)) (node (lf 9076653869361316282518) (lf 84668301262874) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 17249050875) (lf 135798813556744)) (node (node (lf 10268893321) (lf 792710506137124876) (lf 10268893321) (lf 10268893321)) (node (lf 11953940565911115702338) (lf 1044925280886259748) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 3227925) (lf 806241100657721370)) (node (node (lf 8412526040113757855876) (lf 1153006175592333326) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70925010329689) (lf 103358791188540) (lf 70925010329689) (lf 70925010329689)) (lf 3449251) (lf 127555362160708)) (node (node (lf 1062946280693858444) (lf 129749754937358) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 13503584177088541573222) (lf 9372062976718496792620) (lf 666607516339306504))) (node (node (node (lf 11544002701) (lf 76972122292236) (lf 11544002701) (lf 11544002701)) (node (lf 855787295844221082) (lf 84668301475866) (lf 855787295844221082) (lf 855787295844221082)) (lf 1153061709118619838) (lf 806241099718197260)) (node (node (lf 1286173) (lf 76972122734604) (lf 1286173) (lf 1286173)) (node (lf 5167947789) (lf 4698177578) (lf 5167947789) (lf 5167947789)) (lf 3309867) (lf 1112518861339328548)) (node (node (lf 97318121824393) (lf 5905924110) (lf 97318121824393) (lf 97318121824393)) (node (lf 134706081079461) (lf 103361475706940) (lf 134706081079461) (lf 134706081079461)) (lf 1116976278525444120) (lf 12013387870)) (node (node (lf 3288719401) (lf 8707601874500905631764) (lf 3288719401) (lf 3288719401)) (lf 111830139851395718072385586) (lf 1144013269855240244) (lf 6936714436824497684488)))) (node (node (node (node (lf 89070240841860) (lf 792708307516522504) (lf 89070240841860) (lf 89070240841860)) (node (lf 417827) (lf 8560136008302017871892) (lf 417827) (lf 417827)) (lf 16980549845) (lf 1144039658134208608)) (node (node (lf 29139004465171) (lf 693631313126834188) (lf 29139004465171) (lf 29139004465171)) (node (lf 139101174472885) (lf 792723699068698660) (lf 139101174472885) (lf 139101174472885)) (lf 141304224751809) (lf 96760446189582)) (node (node (lf 1302559) (lf 8707908114877520871436) (lf 1302559) (lf 1302559)) (node (lf 48934106603545) (lf 846773494351364144) (lf 48934106603545) (lf 48934106603545)) (lf 3162443) (lf 135801497747504)) (node (node (lf 26941055131661) (lf 1062952873400696846) (lf 26941055131661) (lf 26941055131661)) (node (lf 62129454227497) (lf 127550328913988) (lf 62129454227497) (lf 62129454227497)) (lf 8486466136592473571368) (lf 630578719186059272))) (node (node (node (lf 11074117765) (lf 1044909887320522760) (lf 11074117765) (lf 11074117765)) (node (lf 1515699) (lf 81371243151380) (lf 1515699) (lf 1515699)) (lf 9445854497302812360888) (lf 806225706286743560)) (node (node (lf 5838659603) (lf 792710503452721164) (lf 5838659603) (lf 5838659603)) (node (lf 17114325167) (lf 1044925280483311652) (lf 17114325167) (lf 17114325167)) (lf 3260685) (lf 7382392846)) (node (node (lf 1351717) (lf 81371242594318) (lf 1351717) (lf 1351717)) (node (lf 16913170588) (lf 1044931877553242160) (lf 16913170588) (lf 16913170588)) (lf 3195245) (lf 103366106267708)) (node (node (lf 59927477723149) (lf 6308954126) (lf 59927477723149) (lf 59927477723149)) (node (lf 110016824881924623630630956) (lf 129749754937438) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 8412580083304722071596) (lf 74772696383496))) (node (node (node (lf 11342520453) (lf 9445777875628221857800) (lf 11342520453) (lf 11342520453)) (node (lf 12416622745) (lf 792718202718519322) (lf 12416622745) (lf 12416622745)) (lf 17249050869) (lf 1112516660436992008)) (node (node (lf 12416393353) (lf 792710507613519884) (lf 12416393353) (lf 12416393353)) (node (lf 97926681115943859833552900) (lf 96761587040298) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 3244315) (lf 806241101328810020)) (node (node (lf 11745419427) (lf 90164517175310) (lf 11745419427) (lf 11745419427)) (node (lf 59930430972003) (lf 1062952873400762428) (lf 59930430972003) (lf 59930430972003)) (lf 3441023) (lf 7382532147)) (node (node (lf 61026184060971) (lf 693635711039127572) (lf 61026184060971) (lf 61026184060971)) (lf 13503584176538450182190) (lf 837765194645454894) (lf 666607519023661064))) (node (node (node (lf 3154370575) (lf 1152998479010840588) (lf 3154370575) (lf 3154370575)) (node (lf 1126004372998078618) (lf 84669777870874) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 70927023808625) (lf 135799081844748)) (node (node (lf 33537050976269) (lf 1152998479011282956) (lf 33537050976269) (lf 33537050976269)) (node (lf 6107619411) (lf 5906153514) (lf 6107619411) (lf 6107619411)) (lf 3244349) (lf 98418102239274)) (node (node (lf 128104984289445) (lf 7382319118) (lf 128104984289445) (lf 128104984289445)) (node (lf 1099008066820260004) (lf 103361475756092) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 7895990175650529263644) (lf 127555362209896)) (node (node (lf 4362477609) (lf 81368424202260) (lf 4362477609) (lf 4362477609)) (lf 2007251) (lf 1135009369001033786) (lf 738665111987978248))))))
set_option maxRecDepth 524288 in
private def p18370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x642228c1c502a10aee15d845104f131d61d983d3078131ce27b84aa80f3073c01f807898e3072c03b4c6f88ca0c4226bc4d709bd31b62308bc68a5704842954c6b86260b820c5c263031514c629880f285c30e141704c6997fa0b6a633c0b3016a3196213823698c7023c07c852698c305340a883770471317e23083d098bb06946084c5b89e6304262cc31305c530461db8137182102f61db84d2816f02f400a80b698af0adc2824c5586160b62629c00b05c905de0bb806298a311841e54c4f88a60f2a226c4a5094611342214c4d857611442214bfb86e62fea625c4e105e531261ae83ce89cb0b4c02484ad0a220b62073c3350a52139407345ab81be16aa623c2e3188b310c16c4c3f86d230fa621c5130a0d31061b482da987f0b6c1c285070a260b9261ec375079d0d461a885350a3112ce28984b28197031c065801e986b049407982790a0a30be20583fb06220d0a263c081098e0642615c11500ed157e09b819089bb137404044739866018a1fbc47307ee157a614c2cf0261307e0808c1a830f061c10a4c1183c6064229bc1010a6d301e2a583d89803023c0754beb870a0b922b1c2e507b215762a5851a8ab300ec2ac455b82fa085a2acc17d00c5155e0318553858e30d22a8c0d9185515265e082148a73034c06d82568a6f025405a4533803a02ca0c1c199042d05de0bb818304ad14c61128c28874b0b4c1d2452f80ca3042295c02b1801149e0348c068873066c5f54327865a0c9a0c7c06b031d0656035819485b30b4c16c419780d6065a0c9c06b03250b7616982dc85bf0b4c16f42d785a60b5a16dc2d305b510a6214843888e710ac2394471885611c2076c06901d9039603480e481d701a407540e980d203a2170c2d505c10b9616a82e481cf01a4073408180ce0202171c2d505c501c603280708a0b089460f43f78aae0fda048c557012112b628284ac89cb141427244cb8a0a132a269c55b09a500462ad801089d3156c27444d18a72134217dc55d05f5149629b85628a0714dc28145238a9214ba253c553094d145e2a9851689531564254447b8ab211ea290c5590a650fde2a883f6866f14c419b42fb8a560bea179c52505e5147e29182f289a7148417944b18a4e0bca254c51f05e502462698090802312a400844ad89620042255c4ad0021129e255801088f7129c008447985ea30ba136c42d04d911de2178476883310b420c4445885a11121c5c431071511d6217847484ff089413f4443885e11ea21fc42d088510f6216843e886710b421e4409885e11e204dc229013508e61118238871b10c41c6438788620e1a18ac43306290c662198318871310241c44c3b86120cf229ac5490a69300603280f9011e300403843a7886e0e9a61cc18302ee049409182568a9714dc2a54c3788de0f6a61ac2cd1867013c0288256986300640314c2f85b630b62bb83c09843045425bc03700e5055e28284b6829f055c00b814e8977156c25d44f1984213c2615c03900c530a660f83408ae710b42b9427b844a09ea13cc22504f10c5e219831684cb04bc096826505a1309e00d8150984b006c0a644d58ab6135226bc55309ad308e015803311e530862ac8506983f113c13c4c0d861e303260ecbd50a7914062a48500836b06d40d98906898714142614c1b812a03ba60cc11500e50e26124840f07110e961d282da982f045c09944e18a92138260ac1c10419304e1148227003d13ae27583c298230be4015807109d60f022a1c5370a85303e14d8c0d889e11aa605c2450482049a294c52905e5110621684409813020c411453f8ab614fa5e3c42d178d09b61368bc6980f0cd409080e68a13156c2844c058a2614f2601c469068130060738bff89b612e25fec4c30a0a14425fdc36f08252fe60ad81ee97ef10bc226847497eb088c14f825b084208e25f9c25b05a115562ab8554847b088c11e4bf18446096c11c454f885a1074130843e8a9b153c2a64bef884a08ea11bc223046d08ee111823a97db2fac57281bd117d2fae0d281a711b92fa60df8adc95172a9c45681ad15152f9e17c81ad076a0f0a23bc44d08ed07b60d2881283d707ac12681ec97cb04440994be381462f8628684d98a9213622b7c125024603cc11282790806095a11ac223046909f6112844f04f909de1128276870310b42b7435b886205841ad838886f70dec1fe838084d71184252833b04d6106c2214bdf8c0e189424a862897bb0904126818c8b83170419085c697b7108c1bc453b807a03821d2c50f074a12be257853a97b3073c01f80748aef1504285c5530a15046612682d0807b00f408c8072888b099c2224575885a09ac2224571838601d21c5c15d07150c7618e85710aea0c6c2bb457384da11122b7c26d08850c761938573063a15ba193c321064e15b220cc41908792f5e1f78bd2832301ac0c84bd58ab213c25e9c2f506ca0f025e8c2d306d60b6a5e7c2d305ea0dac01a82da89ef12bc27b418984c606225e6c0d901652f2e01a82d305b6051c5e4c50f09df14dc27744f38ab613ca263c4c709e52f1e20b8440978b00d40b783690289144e2ac851297870f941e045ad89e2156425c44c58ab213122d5c0d704ad136e2ac84da89bb1374263c55b098d13ae2a1853709810e7e2a984ea87230e44318839f0b550e461c883950b592f060c2817904ad) (ReplayFast.packedGroup 6 0x1dd2255c125058e04ba177c04119a9086610f821b005a051a0c3c0f7067901f6615807d0cca011c41b873100ce061c0cc8221043a087c0e181cb0df21e1c38b80270ebe32d41698c72830f020c346407d906e1cc40cc86370432087410f89a30d1a288c3a3807d0df200ec0e2817d0e2e1e1c65a84f70982061c369802b01fe339a0c3c11101b2155c099407d906e1cc44d1868d0332019c110821d043e086c0168717030e1df40a384e717aa06540c782ef00fa12aa3bec75f06d20b9c3be4187906e1cc447887870e2e268c346802d14461d1c0cc821d043e086c27784f70a06051c0c7835d03b6061c3be83690ebd061e10e821b0796114c14882c3030d23c641b873113461a340168199043e086c55b84c109de23c255bc8370e62268c34682f9005a04fc5118747033218dc10c807101ee03fc66086d2944720dc39889a30d1a066410e821f043607240e087170f0e1be465a802d09ea0e7c478c8f1028d268e0cc821d043e086c55f81c30f0e1be438b8cb511e213d41cf8147006a1d7a478c36b0ebd20de04380850cca3084346445196c6006e4d18cfd170e2dbc0258b7919ee2c842288ab70036141c2898beb171911465b7804b19fa2e1c67d88f105ee00bc61f8b8c80372e0441b803b19f623c466884510616006c5118b8b81b21562228ccfd170e33ec47882f7005e2e0441b8c4105b62adc1ae836502fa11445c54c958616325267bccfb19ed33f65c082e7106d33ee5c08c21106d33e61cf84f49703268c67c8b8111e133e604189a297a3106c2194bc997920b6a5c0cb63184220dc5c08b8b194a33e25c0c11500e600fc55b803d144600cc5e88b7916de141c2898801170133e60438b2093fb019c02589fc86070c0c18a4c9787660f841e04c578536315a214c06904e20edc64b40b1884e02c463d425984b210a267bc08511e1127e12d8421046d099e24f8267178d33d60d6895899e705f40a84cf1882e10ca0c9cbd509b6064c0c782f1001e03aa12ec4630681052e12e8425029608ea20ec41d033e06a458b441d95c606cc5764261883a098421f4cef84c2107411b4ced826e050a675c1db042933a623483d099cf06b4672c2f900e1338e20d838099c3119c2094cdf807e01ca203c3b7080d33760258bea984f004c6134cdb88de0d5c314435986b20e1a259c4b300b101d601b8074982f0b2c60b4cd989c6048e27b81948133026409180ee99af097411a4cd584620532669c17502720532664c3b71991112e234811706810ab622582ad069a0fda258c069076a06ac13882f30962138427b80eb001e32d203bc1d100ed334617b802f05b1333e07b8c3a999b0dd41e64ccb82160cf2664c46f07ad166e116836902e2166a663c01d02a502e601c80b900c53316234846706f1330e661895f12ce0d944b44cc399860da41b589d0998726b41b389aa997b02bc056801e99070c5c18e4b83837e320a584cb83161206fc5784b83835a06a45c14bff811e00ac0758bff00e12b2e56588d4995f06f40d68a8c990706a40dc8a9697d306b45f44ad7941203ec52d46118186049a1e3c0b10c210efe1df82ed078d2b5608b8463067d2b4627781428c2f13bc309c4c100e11846213823a8c1f06fc0de8a9a86570cac58e81b9154d0cae0d981af15690ca60258080864f012c023881a864b01040594323812602ca029c05318250c7e1b283670dc90c7618e8325064e0c8c18f8612864f18441948616864b0cac19383250c1d2b2e46c831311ad2b160db83e507850b9602582e4957f00dc6414aa5821601cc1a08a95802a03cc65480ee93eb04740e3807689d70be42758070916f0b2c109480186260b8e02582e28de3259c55f86f113ea2b2c40088b700560bdc5528ac50a0e144c02582e306262b42400ccbd157e2b5417a82d3195e141c28984c50a1630844008a9500d60ed44b380470a3e2b445628ad705c6078c1a58080997b0454610880118e232f2657ccaf1842200408a8077157e0bd456a81cb197932be37889f51842200455f8cb115952a966578abe8de300f445b81110de11bce25c807081b7036c16681328de31bcc3788967010a020c5528801198305dc65fc0d9026505de06c8039058e0b2c1668c671866024c0bb4cbd954a021c4b34cbb8486038265cc3e308de189265bc0f7180530d661a80ee996b0ed40ca4cb380920b8a658c02918a932be16c830b159532b600f8c1302be095a203c1df032509ee157827a87f30fe4203831093fb0b544fe4cab8582110a642c0f7033201c22b8c03f0ae1306e6428c1a99530ae42824ca7820a0cf21ddc3bb05b5329608a8c709947114c1a04ca182fe071410b4c9f80ca069409b8071094e12f263fc2e318fe0c8c0514c9d88c20d0264dc2cf042d27f65f583b3192527ae4fe81a513d5051609b814481cf023c0734c99806a13c45e8447985a60d941f7847897a30bd45e84c97989603aa5e4cbc902892f5e0d08bd68173006405c4c95806a0dac16f4c938a2e147a648c3b503420642647c3b50321323601b8c8b821601ca644c4f105b5321e17a82d8895b12b428882da990b0ae40794c83839601d2640c5230a31131e0f184c6978714fc5e14c7f86360b8a63ec51709bd0336066831897870ecc5e14bd7876a2f5a63dc25f047131a66348070860f0c1c18b4c79821202540794c77876e)) (q (ReplayFast.packedGroup 6 0x3f40c986f28853020c214461182d633aa214c2cf085206640de81bf042e05fc1d7877512b910a602a802f05ee2de42318b810a2a02b407b8111020a01c425e850b190e10a449a830b136510a616980490c2227144df8977133224dc4a6808f0851184662c88f1127110ee4b18c5912c902b622b82cf025e04cc19e8cab0186128c21d83af01c2085410b80ad057a315c0798610970300bc17b84bb0a1201c46678c8696f300bc19d8341061203dc298480f821a0d0234cc2310d311f86407821b0fc10426084834296df03e410d86f296c716b465a4b2187660f845e94ad185ee00bc1b282da81e304140784ac587060f6255bc117067d2a5e2848bce944706b457049a3835e067c54b48f18066315241bc271080d0a4e1b4819b0525127624e84768f0f02c411c8421067d1df618283108eeb118c25243c585ea0b6c2bb83c48ee3012462c476b8612321a3b4c50b190d1d7e00580588e8f007419244a9876612a2269c3b309a51cf615a84088e6f0ecc1e1473187660f9438846b599321a8a34dc3ef0d35037606e86b4874b04e40a941f3870a0d941f283b305ea0b6c32183a50a1e07cc603472187661c4238dc50f0a860efa073c06901cd1c5e0fe83a488530cd42144711806a0dac0d886428e1f0e1434b470b8446089c200840f06f2054a380c03901aa024c05a46f981260c921ddc18102ea095a0c8c00b00020eec0c84107820e03ca362c0c304ad1ad611783248d5b144c5f546a3876a069c2af469b86ca0ed40d0869b000a190a34fc3b30c851a6e5eb8c1d19210b5e18482d68d2f0edc34b43db83be0f6a34cc095020e0c9210dc06904351a5e0ef83d88d2b053c5fa82168c7b08c4087863b85960a9a30bc0fd01fe1f2a309c0ff061614c60388bfd05b1048e17b802f01fa09c409180708a070b340c28216832f07240cb4293826e1b82110c1c919d1087e09b8c76843b20440d4883084370cd4254421980922faa0c7c223044a0a92063c229044a03ca03ec0c701860c92008c2f7005e086c10f821d002201f40cc821903e2088435180890c760a4c03884c109ee140c14781f9031e1a6a149c6a301ee03f407f86970d2a307c04a80d900720d0409280b3026611845f94221843201f40cc8011043e086c17b802f039a1a6c34c8cb700e2088426081f715a1086603e80110d3e0724351821901ee03f407f86970d2a0a4604a84ab0a610866008869f00fa071434c81c90d46066410e821b05ee00bc038821909820d742818c4f052501f6008821d04360bdc017807d0d3e112c35181b305221a5c07e80710982140c14781f904421a6a148c01100fa1a7c22586a303660bdc017810506820cf4148830909fe142c16c4291843a086c229846105220b143624221843a087c17b802f033e184c0c7407d8022088410f82f7005e0b4c032807d0c7618f41e7421985ee00bc0dc8617043118f61ae82db0a0e11ec02486ac832f11a41e6407d8022087410f82f7005e01f434d83b705ce1ad431e869902fa084410b81db032e13d428582b105b607bc1ae815f0aad18f610f821b005e06941b486f90c7918ce1c283e708de18ca309c4f70c251be627a839f028d1ba6118814e8dc300d45e446db805a327a272c02909c91b5617c8ac48a570cd429546d381f22ffa05ec06b01791b3601a8c3e8d930bd464a460f836e183a35fc1b717d11a360df8cae8cb700d46204653838a30f2048c2210121192601d8cd28c870bd461682da893f0a7c24f43c784be0f1a03ec07d0d7d004622580108c7b087410f84ad876e065203dc2cb042d004600884ad002201ec01782d300ce088410f804b08f6021428386d50c6f041426fcc3b19a112b60428720802312b4321807d095a137c01782d300ce088410f804b0022020c28a8beb0cb512b626f84ad0c6e071432484df0c6e06640e2802f05ee0b4c0338221043a087c025847b094e141c27a863d031e078c03e463d8e22310436d463789be12b401782f705a6019c110821f0c6e194c38581a900fa0edc36484f509ee129c260804500e2156407f80d90c79194e01782d300ce088410e821f0096129c00884f50a2a01f45f587110352078c0c746378c6e192617b86e90372192231bc63700f9192610f821b0ed20da45e54637805e0b4c0338221043e086c025847b0022139c28a8beb0de206e46248146824713041db812289bf137c31b86438106194a31bc4df071e18da26fc02f05a6019c110821f0096129c27a868d038a020c173864309be1922346c02f05a6019c110821f009611ec283868c8d93087410f81a903291a3601782f7079e0d7416d44ad8e6e1c04042871b095a0714370821f005e0b4c03382210096129c27a84df98ba01f2256c02f05ee1cdc1e7835d05a6019c110821f009612b2076c50705b501ee01782d300ce088410e821f00f603f439e8121066a03b426f84a700961cda03dc02f05a6019c110821f00f6137c253804b05ee1a3425c80710e6e06a4385407b805e0b4c0338221043a087c29380e501d601ec03f82f1094e13d40cb870e8d1b019c110821d043e136c23d807b01c9199608283408c7b1b24041863d005e0b4c0338221043e012c008851505ce1b345f5807c8c6f0b9c3b445378072036429b4557807633ca03ec07d0d1a019c110821f0ed60b5402587710ebe00bc00885151002) (ReplayFast.packedGroup 6 0x95a0a2c429015a00bc17b87490b162a3416d850f0a22150c26180710d1a2c840a282cb10950516346858b151a00bc17b82db0a1e150c5908511098601c40a2884b9096114407f8a4c909703dc1f68ca3077d051601782f705b6143c2a18b210a22130c03884f709de212c0a28b1107da0efc2298a0501f2203c52c484b805e0bdc16d850f0a862c8428884c300e227e456d80f907da294c42583be8d1b00bc17b858b151a0b6c28884c300e21a341658a9908be2162346c58b151a1bc401782f705b6143c27b84ef028a1a3254cc45101fe292242cca4701fe2e12346c02f1616117c586458b8d1a21640d681bd07720dec3788a9900de0fb408b858a9097114c4074749815a10a43a4884a950f2e3442f4749805e0bdc5438bc9151a0b6c28884c300e203dc287854301061d243a58bd716421e343c7817710c52f5e3c2878302ee217a3a5c02f05ee1444261807101ee143c2a18bd68e9300bc17b82db0a22130c03880f70a1e150c22f8be517ce0fb41df84550e9620d43a4817697cf1dfc3c0817710b92f965c083ed077e11545c68834979300bc17b8a87151a0b6c28785430106043c1658bc917af2f5c5908cbf10c52f5e65f885e979300bc17b82db0a1e150c08782cb08be2e041f683c1076a04cc06c8814970332fc42e4a8d86d60d943784a87837a06b40df8a8d035a06f41dc837b10b201bc3788a99021e0fb42c5485986ca06f4378484b88520ee4056802f05ee330c16d850f0a8613bc27b884b05962e0442583b90852330c1bd80ad022e2162425c02f05ee0ee42148cc305b6143c2a180ad10962f2454389d507c22762543c02f150d2f261e083bf0766276422a89a097032e045e483ed12da05144c04bc992ce05144bd4b8197920f02543c3ed08be274a42cc1bd12ce25b41f6806f0b15214e06c803902660b341058c3118cd212e0de81bf12b9191e00e8017017510a60568429109606640de82e710b2214c1658213042e0b2c08b8083018604bc3238645057a2f02429c1bf037a214a42cc19905ce06fc0bf8191042e33f41638409010620b44178a871069214e04187f6909710a40568bd705ce2e0428a808310a6212c400885897af10a417382f716f22e04229851501061dac424885110af200442b476b805e0bdc1f183b3078613ac2a080f70a161dac19e46e990a21f7c309c02f05ee184a214c6e908521ba4056802f05ce2e0428a861108760dac22f87c7138a2f4e4dd8771139910ee3d98961009210ea308c9c7137a273c3b887c8828b1a8c30881448dd305fc0c886e9035a06fc4b846e9815a0bdc37482e716f21f045fb87c70f921efc543c35719711e1e22a80ff09d508be06c8111064a08bc2b78c1e8dd305fc0c880ad077200bc17b86e9150e01c426084bd0a86142c3c389c7133211544e28b8787c61cda543c0f715030cf41a0841f08d6102c188478785ee32c45c08935127214543b846e982fe064405683b9005e0bdc3c389990dd21444261807101ee03f44a68c790cce30341a0478782fe064401787870cd2321c28385130fc3265c3b8899a8f0f05fc0c880ad077200bc17b86e90a0e144428984c300e203dc07e8667061e0d04235844f18f2252c3b8894e8dd300bc34fcc870cd30c24333c1110679117e1f1869e888703fc038442f83821ba21d2c45501fa13aa0c8c2cb170d02b633480ad059e00bc17b83a5032206640de81ad0ab6085c109806103b630a408f86f106ca0b6c28384c506522a420c8c2cf005e0bdc0c8836505b61444261807101ee04cc0308443042906460c882cf0f0e018410a8667005e0bdc22f442d885a10bc2514787859e00bc17b813301ee01c4333c4bd0a162f3c3784191859e05f410a855b038200bc17b819106ca0b6c28884c308bf01c407b84428323076c01782f7171a2e0428a844301ee01c40c88b6916e620045bd4443826604bc15e844283230bdc5bc84531702145401784c1097a150c27b850b190e0c2419e810503222c144788a00832300bc17b83b50de62f9c0c88a811506316454343a58cd20b3c1d28199037a06b42ad8958874b02b41dc802f05ee0e9466182db0a22130c03880f70cd20b3c097813300c2085415e80ad0887199c22f845708860e0425143a58cd202b4167802f0ab607041d2899d12e20d941da864307c226821d2c3a517921f821d2c2f70cd22de422982cf02fa08540ed855b038202b401786b70d72274c4bd83b30de60f144a8835d074916ae5e48642874b05f401d8b8d020a04cc25580df0b561e1c1d240c3818604ca333c667067d204604188108187030c09747e1805e0bdc1b287e097930ecc1da897e8cd302b4174466799c61292214c1bd19e902b617380ad08522f4c5eb82cf005e0bdc5f2836b179e143c28385110a86131428984c300e203dc099812f1792047c06182e50652076c63a82150cce19a41d78bc10582128a5e4c02f05ee0dac5e4884897cb1fec3fe8b810ffe14544004bd7837a06b43f94bd3815a10a401782f70f660dac0de87c717930ecc3f0c3c50307114c5bc40ad82fe0b3c0c182e702fe10a4167802f05ee0b4c10b82150382076c5bc80ad01ee04440828071097212f42858c870f962f2440a83b30fc12f261da86f3043620ba3e5c7eb06161f2a15dc505057612825c6c0d917c92e1e0e082168eeb310c64346f384e2))) (q (q (ReplayFast.packedGroup 6 0x20b407e87ea8c3320bc07e87ec84db09b413381328c2320ac07e87e88adf020c0484505848207ba272c56f01dd024604882e70d721adc22dc0d902221c52048c2e9030604d404886af0d620bdc017866702220884184830f061a266416c83410a221164261841300e20dbc07e827312990cde087845a84e731e460f82b9060102460c181350121049607780f3024a09ca180c19704e714141e5409185ee00bc333811106120c3411082d9062a18f41a086530a0e11845fb85130c2210ec04887bd0f821f1c09dc313017f0d5c2378618812300bc17b82d90a0e144c5e9877b026e00bc17b82d90a22130c03880fd0a0e144c28784f70a1602741698065076e04ec27284ad0a3e1dc46598301017e024413983368ef725e43b889748277048c09d84ac830704d40c180ad05ce1de43bd82f7005e036433482d90a22130c03880f70e2b04cc0bbc0d915b605da140c2af0429060e05682f7005e060c041866905b208762838513109e211c4008854830702b43e280ad05ee00bc33482d902cb141c28989c313721dc44e54135833205940d481350306010410e817d0f0e1c540bc421d826a059414087e1010608723f0c13502ca1d0e0d4897a830704d40b281b90de104d6173813482f300e406c878e826b05e40cc818302f206640b281a9037204d43a14745988620023a1c959030701040bf837502a204e40bf8ca104220b1c0f7417982ca0a0458482e702ca06a4056897d015a020c409416582f2059401c819901b20b9c3a287430f1e05f455981a515e105960bc816503060bdc017817f0c7a020c3c6c7f7034a202231ec669188a19720b2c179030606642818211042e0b1c167865f0c7a0dd40b2465f8332085c16782c70422140c17b802f0c7a1e340b2835d05b6141c289865e82cb0f340f78bc702ca0ec23c6c95d034a25c232fc65f010620bc400882c8cbf020c415465d8f721f844cc463d815a267c041883282f305e42c5c10f01b2116e165813282f3043c0bc81990f1a116c40880830cbe1974165863d042608c40bd817305420adc2c5463d8596084c0ad818d04d204ca22dc1990d6e1ae4165807b0426056c41882310c7a0a8422d82b704fe14e434c483192ce06944bd478d82f21e320f6c1ed100505e60878811033205e4165821303de0af40974811833201ea3e1cb01034a2b1a06ac0d508e51e3e0318553042d060e0c188308f1b02b442d808313a111ee3d981a50f69027e04f847a8f0f088c113814c8f0b114c3464441978e110420d834285930b2410a442f983e31e46548108827709bc63c894a81770104118842f05de007409d8bdb01751e0e28984b88f032b141d8476b87660d941f0864289e313c410f4769859e084a3a5c455170d1be61b583c48b570b2c60a44298dd220d2212c50911e10efe0be8190874b109463d4183810626720a2c065066a312c631413581061fca056c0ad005e0bdc09a83a5028a060c1b282db0a1e14442a184c31642212c0384183828a0e9409a8429015a060c524801b0c262ee20c1c5ab03060f8c5c28613176d060e0178183170a0efc585418385ee060c3b545ab948e287c22a876a877f0ed43c34145828a0704165855b074a1d2c2d58083005e0bdc1b282db0a22130c03880f70a1e150c5908145038202b443183ed0df20efa2d5c02f05ee0e943a5836505b6143c2a18b21015a27641f685aa8e97045c0a281c10596156c3a5471b8e360b6a3a5c3a5028a07043c08083085202b442f874b0ed221723c0c14503820e9421480ad13aa045c3a589d30ed3114c3b543a5885200bc17b81ad037e0e943b48a9906ca0b6c283851315ea33745754769822e05141d28769005e0bdc1b282db0a0e13142878543035a066404182cb0e9604bc229811f0d1a20540be820d1606076c1944769835a10a40a283a50596066440846f988a61d2a1d2c1bf035a25c401782f7074a0d9416d850f0a8606b40cc81170df21d2e165812f0546203c15c80c3024e04ba382c0cf01510e960d6842912f504d60a28429015a00bc17b8705026a0e941b282db0106143c2a18b210ed2218c3a5878d0f1e2c323b4c02f05ee0e941b282db0a22130c03880f70a1e150c59083ed07820efc1da845308aa2bd40e082310c751d260be8c2717150e961d287850f06020c42f8b8b0aa62a1a1d2c3a508a615060888340874b04443b587810efe020c42e8b8b0aa62e0209ac705015a00bc17b8135074a0d9416d850f0a22150c261807101ee15044c083b519460f122a0c3ed07820efc1da845512e10e962148705015a275409a899d13a6115401782f707662e1c1f183a50a7a15044a885130a16321c4e48309138226dc29b87710f8504d63828145085202b401782f70596070408782310c760a84229826f026a25ec1b282db0a1e150c1df83ed130104d602083b5078a0d740aa801d026a02ec0ca83090ed213d2382c145033206b40df874913f21c1438180831012156c586c0d915b7154c2ac4a9987722c224fcc749028a27e417b8365033208c4087863b08a600bc16d850f0a861a340d68083102a281602080d902fa30942ac49f985961d240d68199028a10a4408c55b102121661d983e307791d260df81ad12e200bc17b8429028a06b44bd836505b6143c2a18199021e08c431d86f988a625fc346c3b307c20ef22c5c5390df2) (ReplayFast.packedGroup 6 0x118c40740bb88ba338204fc30d012e02d2048c6170fca03e43e9404f80e21bcc13884c1097201fc27b84db01ca03a400782f10329002610e8091013e002402180ad05ee00bc06b804f01762dd45d78bbb147a03fc30c8cdc817702b405d85070a2605e43098a3719ba292a05dc0ad05ee00bc16c88f1061228dc5258cdd0a2a12ec0c3404f81b204445c68b8b025a0b1c05d804f024d035e05682f70876035c0b2865b075a141c309851302f1035e1c7837b01b2044409a8b8d10a60da416784450ba2171c1968566812302b404f899f0012024449e8613138502ee0888290813f027c1df821c813f010c00480bb01ae0b2c05682f7005e0b4c032843b171a059432d8369075a143c283851109ee144c2618071045e304409b8bb31796012c04f41738b8217420b2c20d04f627da06bc043015a0bdc4b4865b0a0e144c02180ad06de270a05dc0bb015a010c17b80831006196c28784f710c2317440940bb8012010c1c780ad05ee1f144b48cc302e21b8409b897c8013010c05d806f0012035c1b9822b015a0bdc017816502e60d7416d85070a2605e40d4822f960233745874179971233745b54173833202b4017817902e60c2c28684d9046508ae056823b015a2e0c55a420d958e337456c4173815a0bdc32d88f102e5035e00480ad06e6020c1174009817601bc1b980d7080a0b2c0cc80ad05ee00bc08b800902fa08340ed8c17025e033c08f82bd03de192409c822b0aae0d7416d85070a1a131426c832901520c2c5d7400981ae010c05d806f06e6101405682f7005e305c067843b11e20c2c283850d0a26136405180090f8620045f58bbe88772b345d781ed1775101616581990ab602b44fb81a514050eb651b8a4b03db012c36640d783da02b41b980830cc2198c05d87dd059601bc0cc82f7005e045c60b812f0186033c08f833d06120b64283850d098a136405480a30456002415080810572076c06b85aa83db07b41b9c0bb008602b417b893d138623c4283851306df272c4dc8c6b13ad08ce0be8c27029e15641158704843b010c0bdc38f05d105e651081a9140505ce4fb817d140606a40c88a2081af05ec0b982568177035c02080910332010c1c78083017605f43a48a050f0e08cc1bc840502f102ee0cc838f015a08bc3308663021e0b2c11880bb054205cc165810f043908be41981a9102508760978c17057214e206bc091015a020c10e80d7045e08ee0d281b915e508be056813481af035c401421d8b1602440f6c083015a07b209ac6f70dea116a06bc083037220ca048c043015a1af435d838f08b60ba2021c13500860244117821d04760bdc017836f06ba0b6c28884c300e203dc19e8b7907f2108c18883c9081a1044182837d02fa00ec2ad82110f1e0b1c166855301ae32b21b7c14b05ee00bc1e781c50de20dbc1b9861301fe2c145db80710b5a30421b7ca01148e290451a8a3b1822012c62c851709e908ee17b8091008604d410e822f06de06640a5823b06e606e4378817d0ab60ddc10882c717e219240f7423b8476287a1b9cb7b16d210a45b9427b988623c211dc1a9140108be09a80430122052c4ce89c10086024449d87430c25052e08b82cb039211a41538197029601ea10ec04305d104d60218091015a27440568a4517620bdc5da88f10a0e144c4008bbc80870b9c0214125838a08ea021c135012209ec0418125043a00bc17b835d05b61444261807101ee141c289806d06ea010c1b9822116f20cf430883ad07920fe41888305018e026425582110a06058e656816304ad087609a8125012209ec0418199005e0bdc1ae82db0a0e144c1ba822f075a197c0dc87fd0ff620043ff4125812204d413d8083043a0492214c74511e104960cb843b032e0bdc017842916f2119423d85070a22144c261807101ee184419e877d024911ee17b802f05a60b644788309101a213419e83b7028a04143e5443b8fae1f3c3ed87d30dd21f6440086530a2a316c3e6421d826a024413d8083043909ee17b802f04f61ebc21d835d06ea0b6c23d856e88771ebc21d81970f72184c3df443b833208ec23d427b85ee00bc13d850506ba0b6c21d856f844215ba21dc505005e0bdc1ae82db0a0e144c1ba843b034a1dec4bb450584f60dbc0cb82f7005e0b4c282856f05b232c418489c5137e0cf41db8b6f020a25322b7c2f7005e141c28885130986110c32e450592e2184c4bb436f83320f3a13dc2f7005e24d449c89370ee2145425d850905b60b641ae830906de061e0c38070843b06640cb83cd04f6119410e436f8332065c1e68465043a27ac0d481b913cd09ee3c681a903721fca10ec17f029e2fd410e8238847705fc1ba8695199908be1658469032e045c66683730c76052c11d821d841e060e1218504826b0b9c09a416596ea06a45834135812202b417b813501061f74427821d11e104d605682f7127a1f144e18165196102460c1802f05ee04d4048836f06ba0b6c28884c300e203dc06c8b8d16f2088409682c708b208bc63c81270496095422d422f859a036401c822504f6116c04a8253045e319a1b7c19702220f3c0e2885281230ba41738183012204d42b7836e8c331e0c038436f85ee00bc333811106120c3c186822105b20d04283851108b2144c26180710c2209cc063836f0826196432a88010cad184630886191002)) (q (ReplayFast.packedGroup 6 0x3d63998723023a0664350804b0dfe04dc07a83a10dae048439340f58e46012c399811d0332089411481370742047c07a411d827e079c37f81e9095a068c33b811d07e907a61248723081e091c208824b0e6607a41c68725062e0e7c1898726873f17142d783d30b85079e124824703ce1cb437f81a7027e103c200837f0e3a0dac1cf85b08aeb020c350454d8aea06b42a645758ce606fc38145618ac206f40df86e28ac319c40dd86788a9b06ac33c450581061a9a278c5710de90c7e017876a853f0c7c14f439f873e1ccc27886a0893b088c1148504853f0dac3ab429d80761c2a058c0b1053a0a7c1a0439385ce0df21c8ca6101f2283a0fec1fd0af207d42bd41fd83ee07f42be433f87a20dea0a8c03b02a106c62c781b1034222aa12fc58d0b1d05460ba81508163097c5fa80b10ccd097e09480b1067d08e60d486f28157097c0558238856b0ad424e41518272054211cc23907fe026a15bc2b7072218bc1c9862c89ff021c46c44c78106207a13cc2af04f111c64698871010e1e7a219c0870f510fd658983f508e223442198b1488e30fd440b8083130502e62ba8bd1017110ce40b847117b210cc54d851509e630ac0cc8add163e30444c144718952006c40b84c708e2141a263cbcf153612de01f8c18886710cc00d44718a2610ce3b88b1688330bdc16d43f580360b9c20c851507e9106628484191842234220ccb1716260bdc66888f10cd2281a1facb17162a2c6c6358b1e875f10cc20c8417079508ce09b827106a20a3c0fb823309fd0cbe1898357065d0e8e4008c43179d0e861db84c6873b078c2c2439b8be60a0c3024399806a1be21cbc215075e12921c9c3990b4d0ade15b83970b4a0e4c2d4439787420e6c31542b787460e5c1ce85a2850311c41fa854d0ac109de13b82b705010bce5a68b3b05e6285c25b803d11c112de5a282f3142e199c1848b2f096e165e6218cd085a30acc16842f3965e0bcc4708993022a01cc01f8aa9185606645a28b3b169a2d54400851509e6304457442f385e6165c41340a3811e03ec051459d811e00cc07c8be319a10bce1798b4c896f20044c942f385e6144c59d899310022d12179c50705e603dc25b88e101f218dc53442f38a0e0bcc5348c8d0c6e2382179c08f0b3e0cd403484b900660b4c2708c2111c20bdc038819905e616742288ce916a60ecc5aa459f8a4e264a2cec1a915d1166618280f28b2f020c4c9458f97da2a2a2a3c1af0a8d12ce16a821a817b0b5405e4113822612ca183c09518350326064830684d710b413544a989522c744cf858f010e20ca2c7c99f09522c74610808511d912a65af84a91066002461088ec8877009c21d44a989522c74043899e8953267c04188ed16d601242b88ab516ea006c62c851509e630ac0cc8b8918222bca115c2d50951087e1d986d480372bbc5ad858f143a08ac537821f105e308447480f916ce0b5404787410e7e0bdc2cb8b19015a266c5be804b00361b6c558803b038a05f42ad81290f1d165e10f882f184223a4042899a843f2d6c5bf899b0b2e306401f8ab11856066408a899b010e2c646388b7d15de0bd41b581e3043d163e4cd803d11d21d0439f858e8b2f020c474422b820a0d0411588e9152a01ca115c105045620bc041899a8457165c04e8c8d11d2266c00d80851631006e5b38b5b067a0d0420f80ad16fa2dfc64e801b04da2dc418882e7081a010c1c3822a8b2f1d0439f8a1d007a23a44cd858f81060214417845b163116360db89a28b170364087812a8b0b33742aec55d0acd15be34d88c28acf0f841c283b307b1157e52d8b2702422612195c60f065515660428b2489fb092c20883168837106c21f435184e2064c27e828e85c70c4c1a882e28aaf03f407f8928850f160c2fe82870bdd14e62c7858d0902161224cc5390932180c24386288a8f06e40d28adc8933121424c860c8a731254249847f0c0d0556020823102a914ce04280890f61080e1288cba83f714cc10181fb0b2d14ce2cc81f90b3914be37f8abf0c95141601c8bcc8a0711a455b429380162f12113c16f0525054e11382230082054a03bc11300ed13c60f186fe818f041406344db84e216ca150c22504460b2c0e082a08967089411181c705960a82256c4ad0dbe069437f44ad835e067c36e439f873e077c0f0869c873f1b040ee871884670e7c0a141c3838608ca0a3c1370062051a253c1c5046705f4119418f8216031a08ec11d08d207440c7420d841a22d223dc2f9037e1d2a000c76b16420004356853c87170e2c1ac835b02a1118e0d1855e85df14cc177445d8f0e05fc344432d826e01ac19643cd88c20f321a7c3130ee211bc28c8535069d0cb60478271094e13d41964107812a041a21dc04902e212cc5f5440b97d630141e0440587660f642a2854709e6145c6298c8e875b11bc1ab831306a50dce04d840d070d0dbe205846a81cb0d9c07240c5818a0c62196c13709590bc619a80fb04e204dc1db81a319b230020a3c22d028d0ae62a285470a12145c16d800117d508ee189823a85231b4436782568477167c30d83a30c3908ce01d8786845f230c0d188e484570e1421b83e70c61087e01a8c89043d083623788bc832b1e243c58256830f0b3c099417988c212820b2c4f10cb504d615c827e81d311a440740e5837a0ecc1f0852e81af) (ReplayFast.packedGroup 6 0x1084227829908d508ce160847683bf0a840ef824703c62b7a0efc97303be26120ffc0831031046612181188327142c32d414384e204dc11981ff03f2050c0c984e686df0ecc546864286b3318c63e8800869f0bdc5bc4347810621120e3c11b038d0c5e1ff836e85df010411881cd021e0bba14ec08711bd0a46148829d0b9a11fc2e542a1965a091c4d7429f931a010c4d5429d890a124c2eb42918ba6175424085c884d3021440c414f84d2053a12fc3a906b1016602480d100b1091e0ee81e115f906c60cc80750362097c4658439117106c612f81b0847f02145a4414f82b6053a11dc5330fc60ba40c687e683d30d9438d41c78462191c0aa40f98c42188c2468600812307a407c802b012208ec11f87eb05ce2a0c53b81c714ad08fe11d809101f2297c0568a768477024407c81e904761ec404287e3015a1f9a11dc2e701f2024407b823b047e091c0568948848f091c01582f905220c2c16f850f0a860d04229821f0d1a298a148ca7b14ea0be44a7894518d606dc5e1851485071574635423f81ee03e4015809104760ee407f82910616002411f828305f20b7c042850714c629742898c6a85230ecc17c8a6b14ea29ec53c8801010a0e144fe83e10626146c28c8a5b0a96148c60b833d07ae033c184834706610a0e1b2808514c5091e4a88365129108ee07c80910056091c11d89491512299c0e38a58848f02b453f423b81f202740428a5d0722296c40082258616165a048c0f901fe03dc112823b0122091c0428a65001229f2123c34108d211841368a7114e6114421b83e70c420d5c00d423f810a2982048c1e901f2027407b82e70122300c3f7423b81f203fc07b8a85068211a4536422583d203e411d8225129908ee17387b0844b03e44a580f912a203fc07c894712a611a455b894f12aa0c2463585150a1233444a44223886e0cba0f4c083011203e407f809d01ee01544a389450596079e099812f0186302c07041a7876a069c1e04155839a05520e3c3b5034211e20e1caad1002006a076cb5901da239c0e181e881db070c2548b590ae22abc1b5803d143600cc17a80ed15da15c455781c309522f5435181c716ed070e0e18ca511cd071e0f1899883872d945bb899916b2070c557804b02a6010a0e1c57111ce079c41681c3038e07a605684a883cf15c404188e683872dcc5b28aed03c6161425481c515da020c41682e703862dcc5578b6518ba059427a41c3807605f410b82110562070c0f7824302be31820e3cabf11ce0e3c0218b5883871cec39c808508b60fd20e0c08707e906560f0846f07b9063e1c281df080905c61d983e10815059628b8cdc82a70bdc366414f857a1b12089cbf707a103d60ce840681df005407740c786ae0d3a029c053018e19ec01e840108220454188833c818f016c02985050ca1014e02d80f5018e063c02986610c7206540e58c710ae214bc08981030c8a193c0b8864080a703d4063805b08020924123823f0822092c1118053007a044c29d8311029e13c43b7829109520c2c068822d0ad1053e07a8053022615c401e81cb18e2040c0a786cb0dda1ce438681710db1053e200841101ea014c01e8311047e092c02d853b02ca320c1d5815280a7063c02d8401047e1044125868109fa1a14029866d01c20c4418580d10ada0c4c33e4053829e199c0578052829f091c125822518f204440a74195831e016c31f803d0c71063e02d821d01e906361c7804280a7016c029406b80d60edc2944171844a088c0d1822d09b5059607a80c700b6103c2008249048e08fc1258223007a15c4089837d031a054c3bc84f10522166c254415383960f3a063c0c70496016c11f853b048e092c0c78115029f049c09640c782a60ee407a840f080202b406383790d120d940a78165022e0a820b2c6790a9a089411185bd0b9e16dc1f682830d260b3c2df414f8d1210041dc840f06f2016c31c80f5049208fc0c6867100f605c42b08594818f03d405681530446031c0a78164818f03d4056838f02a60ee4207840106fe05fc0c8845d0082031a0a9c0f5081e10041dc815306fe07041bc835d0332016c05686390ce619e401483b5078a114c22a86930492091c16781ef072d054e0cc805b01ea054c05686390d1200a43b5868e82a703d40ca817f0382054c063c05b01ea100411f84110496089405686390ce619e4336868101c20c44068830b0ad609c4063866e832b03d405681658ce20dac02d80f5015a18e401482f50d020b6c28385130cfa1dc4342414f82fe053a08ec2f703d9017e17b816480b7047402f805b1825047608e82e70712103c20081c306fa065407a823f087e0adc35b86f10e26010c0f186890d6a2afc3bc4195832a070e17381e6832b065433d86a7023a1b9438382e718ba13d428b875719ba1d320cac0f50d4e047420784010492091c11181c3157e01d401e837f0dca1d6c0e386c70e0e07bc39a822d03c6176c173829e823b07a407a8249048e08fc125868f0ec21b043b68777023a070c55f85150df62a5c0ca41e985ce079c3b086c10eda1ddc08e86fb0efe0bdc28a85090cb5079e07a84a702fa0a7208ec8010ee503d608e864d01ea1b7c01d8401047e10441258723062e1c9c1738c130e660e24394843f0e4a016c1c2823a823b04742ba8676823b03d436f803f00aa014e124824b00a5)))) (q (q (q (ReplayFast.packedGroup 6 0x5f42ad8211058e05d40f741e584422394482888d11620da429741ab834e06ac46b88db10da221c66e80330616145428c85090a460b741ae88d918a2088c17941ab835621e4449890f009600cc185891718b2145411084f30a1223ac16e835d079e23240e281670de106ae1748221041e08340f2851510ca2224279828d0356220a146c891038a00ec62f8113071618cc44c420f870a21d44738cdd0a2a13cc462818502ce0f9c459820f12290796019830b041a145428482dd06ba0da41e781c503c9083666e8c6b10ed07961c288b510d2200428a84f30a120b741ae83cf18a222ac0cc852907ce0612046c04d011a23cc6528b22811b013404681e5194a2ca20f2cbd9194a30845928a09153a10ec40c408d91f201341c283b910e223dc1748cdd00aa145428d851d011a152c26584cd05f623041db81e3017a0f7c1a683288357059c442404d809a069e61082e8809b15ac0268901120e22344828c2307660bd41b283e10ed60c2c478850f0a1a150c26c83bd08a60d043328117113e239414680a6809b15ac02688d711ba236c43681a7110d01362b5804d123e21e4449890f05ea012c47885070a26316448b404d85d215ac02a804d011a134427c41a785ea15b2026c385009a21ec44a854d19ba145428d851d0a12152c26588f105da232c1ec81e307ce0f7c194892508da047c16784a11852128c20b8380809b0e141d9800107c2066415c856707ae076c3b4804d041a10e40d3839d0355069e29c88c6809b0ae42b383e1070a0ecc1eb82ab06ca0bd45e786cd0a1e012c0268543034e079215cc36505ea0ae22b6c48511e115ae2b582e880ff0ecc1f183ad00fe30da2b5cc2111f623cc43888f9073a23022b4c1771719158608880d9171a04b416381268abb0214593414f859e326c216814e8aaf239c450825b1189153661089108a7311bc46740dd82220372073c12101cd06d60da88d48217042c1a04533972e012c4d7433b88c20cea297c8c30a5e059a298c1b7144514be67c80a487b3232c43d83b703c60f62294c87f117a304446740ef821603bc64545058366184a281cc1f0f290f1e08b81c908d218ec60b83c70a050aee63c8307057508ee07e823a884f109c5e741ab835621ba27ec1bf088512b61db84ac879b009c01289f6841f071423082cf079a1294135820f06ee13c60c1843e89b7006c44888b5118e096c451443b81a210ea142c2cf094212946268cef050900160028ce489a706143cc44ad83c630da24cc07f07b9125e0b38798892b2f745fc409b84a6026a248c08f0833200463e8526877700ec1dd8062815702ac20c448f83ba078446641b5836a12a40db88e4891b07842c241af86ca0e22016c02d035e01c2245c4610cc912266218c6a890b310c66e44818a3a11f626583288197007406544438056110a23ac0871349035612a80d488e7324c3b843fb88a61992192c0d9064903e623e86250e7a2fdc1fd80f886b70cd41ad443d893211cc21e8497091218d221ec4730932182c240860888170a5c08c43a78a720e9c24984850b210fee204847504820fec21e41a187d21c3a081c1030815063e0d0818e85130bdc14441e985ea07a20c7c3e5031d120e16784a480b3009402c419587d60652065c0cb024d11fe07e80ff13c106760ce83f511ca067c57541758076090c0ba80b1816219220cec47f033a06cc461447f91aa06a45704479920a010c5c9439b914203ec44742d1805200cc017879281f303e41688627092a1812168c491091e122c301428b825a0b440994289805e14c2142c285073617fa142c28505160a242fd42858bd60a142f6447389322f7c31084830c010e9e2c3847f0b1109d601c8274845f08bc4588aad03522a42117c473045d05be0b783a688ef151c4ae81b312b511ce0d281b915d50c8e0dc845481a70104118810f01a60c8a027c0fd0352013a0a3c11101b200ec04a8099060e03740a3414381f6050a235c83d062620ea22ec0910aae24c222dc105186911561b4838985ee0e220cdc79100861eea0a1c19b0285113e0dc861281ab00e406a442798861dc2209c35d05b90b8e19a82e2868708f4213846506850d6e13886d2854b02540808c66813709441218051013632b213ac095003d095e1ad82b6829f04bc099814f042502ee05d841304ae09d4152443982fa16aa192c231021e0c920aac10f02aa08c406c874687230e4457342a78366067c57a427f81b21a62064c0c90639046e234811b039a08c415282a7055e09fa210c8810242224220cc015198d0f6e1db83da814f023c07d80a68823072445b440f85861282205cc19002a27d461a4407870a0612196c7f906ce2102164c23d0b01096e018832c846b096c11a41858096078c1db8562816302c42394167834630420a3c3bb08e5050e018822d028502a60c282c8814b068c0a340038152000c0524109885e11a4084416182c2059c00f44058056024403842e382420d5c171440180022a721f6c2f9192d0f165a389c9010a245a1e0c2f50e6d0ea6042881c873f021c46b4397810e221a1c8c1a907e90e260178c6882ef12740bb437f833a20da12ec11704b901ae16a806a818300bc20c40ab818202aa1bcc0ed162d0cb60d1832c858300ac5b742a185aa134a091c1a902450a6614c809111c603ec44e42999432277c07e888a848f) (ReplayFast.packedGroup 6 0x1e8c3c9879b0f421e7c0f087a5011620041ba85150a360f2c284854b08c223c43d682ed01c500c6018806910ea21b4432887310ee21a43b8816d011b14740ab805880d300c41cf84ff014e039c2258397073e13fc0e080690152041404c8c9d0686038418c8087011a2b2c179822d03e9039e043808d01e20e8c46a4069811e03ec20c808711a900c63c887a30f261e943cb879b006207843cf830b00d21e8440085150a3614242a588f105ba0bb41ae8c510f5a038e1f58c3680d31e6c3d483e500d103861a08233056a04ba054c0871135029e04388d280d31e7c3cb87a90e421e6a001c2e7004e000c09280a70152219c43a879110e621dc438887b00d20cd416a80e08153022c05480e3111e23d448880ed11420e6c16983b301cd038e04580a901c60834453889f11020bd421440e380ce07e419a82d305a2038c051888d01c22252051c0d10616028a071c2d309522394070c3b305ea11ca051c08f01f6099405140a9921a224448c88f70036228c06880250616321c5f080a2814f04940828099030a2a02045c7a30f261e843d2879f0f520c2c40082d10ee9000e173802703e20e3c001887510ca1e44439887710e221a4068802506160c4c3b8808b0a2a146428e84cf0a12148c0ab855505ba0cc4199805906da0d5c12c4003800606aa013c2cb022e305c061820301c209040f780a88007011c001819504de009c48a888f01da2434237822d014e228408284ab0cca0d0c204826d0bee17d424985f8814f23d416980e30aad009e001826f032a009c10280a7041e0a14446889f12160414255846f06ae0d0c20485f5045a2392142c3131002145428c85090a460a1408284ab0cca329c232830906220b742cc835d06010a1644088a901a20c2c1ab833084df314423083ab0905083e45181798cca329c2328311060a116a053c0a71112006c472808f066a031c20c845101ee3272053c027008e083c0bc888d045a0c2c04780fb014e099626b852682f30cd409083131002031c28a851909aa14d41aa846d02f22264068830b014505e61678178841f038c16984da840b222c47988f711c607e444e822d0626041404c84ab193a0d0c18c840911fe07d623785f0832b22c444188af116a22cc189880101a2009418585150a32142429182dd06620d741ab8c511179000e0ca8907112a0f3448c891111f622e4254831310020344116830b0a2a146426a85230146000c19988a701ee10d42558a81059e11320cac047076607d401382050376065410788f511420fec1cc420f840a06ec1068bcf0732141c22985130cca227c40088a2841b222c47988f7113a03441898801020a12ac653851915020c2429182cf066610d4226420581da006c47283a311c5065607183b3032a223c47a890d07360b4c073c2f501cd06560dd83b303f20b4c5e782f5032a0e64283850d08a6144c10d84d906822244481891d01ee023c63f828483f3038c44588f311ee0a6424841f59162220c45788b51166079640081b5804a0c2c3ba41ab8f461e843d2879f0f2e20041d185150f5213cc11084970f3906561b581bb08bd06160bf82cf030e08540c180e081f30d5c23780f881e310cc46e408d811a22b2026c217092a084a000c0f1009a00f40888001193a0614480890510e6242c04384370f422e3422289030e7a336a0c2c111000200f40c28879121e021c0f087a701b204b408f83290992145c4008916830b044464e803d07d20e140c2887510fe10dc10688770a3611bc1ab854b0a4a126c0fc83dc830b0e141f4803d010e0784269811101b204b408f8165865205942644001807a0004483890510e607842b788f28003044401e81f1000221e4487808703c21e9c06c812d023e0ca4264851705f5000601e818510f6079415c800103ea159a0c2c111007a078402581ab01b204b408f848117d505de0258beb0a3214d428d854b070a0f9c2378499075903c6026803d01e2235433f82e901eb04442b440f1809a0ba4088803d171a03d407888db0d1605da07ac86d0cd605da078c11101b204b408f803d19ba1474265832903c622fc5c68111007a19d40bb404d809a06d40d3820f01e224144398903030a112c46181e107d22404446830b184607c4472819d01ea13d45ea84f30a1613ec2a282dd095a0f6c1ca890b08da0814230840e830b0fa446186970a8a13cc07a844b11c903d61bf80f5113e09bc0828665194e166463740f181e221d443c820d0a36152c0d0886a81e3083c0f881e1030a243c48b88010a3a132c194811f0242229408280e901e2327409782af04c906160f0804b07d20e145f581850ac6145428d851d05da14242a584cb0652065447888c4832b22442108195020a327444c420f91e621c447c838503c2337428d851d0a96132c19488f70242065444e848b11fd06d6026820f034e06d201fcc21183200fc40141b583e20a344838901111a241461182f506ca0c2c3b58c87036a143c08b85430f0a0d02146c1f1051a247c43c8893121e0bd447885070a260bee40083c4851b0fa41c2828d10ca21ec019800105ea0d9438b428d870a0fa402581e119ba158c2c2851505da22542128910841f083c0d388f2841f069c47c804d03cb23ec24688708357021c0f085850f5102360438796809b013404681a70356014c33f887311aa0ba40f28175838a)) (q (ReplayFast.packedGroup 6 0x107c164410d964e04ec591410b85ce022a081c083010a1f42078cc5d100d03be04287f481db020c3ea408b81160ba206fc841065a06f41f6853d17aa317440540c385f213f2045c0010116030c06f80851652284459a82f711e2141c2898801168d037e04280df022e005460180e4802b06f41b383ed002a14f4591851319b90396595811d166d037e042854707ea037c5918a0b01fe115206fc3f5009633740a9851509e6059c56f40c38de202144f48a9f153a089466e40218de20cac04280208117022c06180df08d2072419f819681bf00040f8805306f6043404c80df068209740048b9306322fdc5d4813b173d037e165810d0682329c097825d08ce33c41fc8c39062210341c382b68187022c04680a7820a0d0465384ab08ca03b2046c1050682329c20f83110b320c5c62682cf030e338c251408b8116029c04681c908d20b2c08b863b054630bc09a812b01be2fbc0cb408d800202340048ba5145629ec17c81bd0185023600480e5011a06f451640e5812203945ca8a7d06b22e82053c08b0002029c07980ef008611e45158a7b06b22e7a077c0ef01e2006a077c0ef02060bdc19181ed08fd040e5128a2902ee28c2079c461059e0cec1358c51094a085421184f081e30ebc22883e7086e0d5c31040ef812206e419180ef14f229d4635851509e6304452a40ef81de2e441788af681df0b54025835904b62bea053c0a700122e945ae81bb14562e9453d82f9018714ac5cf40a7814e002450c81b9011b28940468a2c814f024407284a90372115453e8b95011e10645d0408d85f20d9c02581708117000437880a701160f1c04680ad151e0e7455c40a781860f1c04680ad014d022e37881050682329c255808b083e0234076c311081a16641be830081871bc405382f701da23c428385130186070a076c2d300ce276c4f789f31002048419a83130a32145c0b2851f0a6a0f541aa40c385ee184c47885070a26337411740a7949e27b455c8359157902360048ac0811702b417c89ed15562ae427e878319b901ce0df8ce4808f2cac2c28b2280432a9c2008a9e802b0f8401a836e800727d4552400180020b9c0018115007a01cc66f8c2b002a00846528c9d00ee116c19e8341083e0f241368311081a00fc0978047026500fe08c838d03120ec2010c11519be00f40348021007e022c053816d018624f44e589b9011a270a061c16d07660f943888933135211d44d3808d811a1dc2053c92b12d2258c4b2895f12c206d43b8408b931e26144ad89871312109c4c5403f8f661edc3e287310f7500860538087014e078408a8069185606640398021002a337c01e803f011603bc079810b199603340f5829b083e08f406187dd10aa213c42384a9062608b42ec40c383c20f9407385e708d620e2045c0c301ce215442787ef0116211a061c839107620f43f3808b90020484240403f8f9a00fc3ff87fd0ff21fec185808a814f04540348c2b033201cc00a8cdf007a0c9c05380c303aa03b4079829b021503b607680e715ca2d24532813702420e82076cadf0abe04dc1d040e78766328c1cc40e3964e282452d8ad709222c8a061c9e9154e2a845518a9d03ca2a7a053c81d1046206440d881f07461fd2034c03d022a27d408180691501020607d835080ff0bd46584069822a0b3c0c3812f008f030c605853a8007000417380030222011c3c8806910f6327443f887710ea0444333887300630c0c189803080d321dc43a8871005221cc3b885150a121a7a023c00100060b9c0348111008e01fc64e8667060603841cf80871596236405f82f280ff0e7c04388d90cce0c244698029014d011e08881f101b6014c3338309061a0d0403f8683121a240447a80471222088464e845918da2fec473891501c209cc1e7846f087a231413e88a1040e078c13885e2808f00a41a08453008e019c17a8c870a1e141c2a184c50a2608ac1728cb30696038c1a28349010203841e9862480ff01fc08883410cce0c0c187830d01b608843298c9d08b231b411b80e101ce03b433f88b112162fec2378357087a0f3c2fa861f041605042d040ed8626200428a84f3017e114445e8167119d039e1108687003624745fd843d04e60f3c1058207118e09dc45181e304e2177c2f083210bb901fe08883410cce0c0c1878309008e01fc33f8903120e23cc1d982d300520bd46438507098a086c44f8c1f18f20264183811f178202040ed821504220b3c607407f8682039c18988010a32148c05480e100fe02fc492407f9002146429a851b0a961454284807f11fe00a464340e788a6011c47b891900520bd4643850f0a0e150c262851305ca0e0c071891d04da21641ae836b076205fc45a40e3859e053c0978199023e0f041e9808080d31e8c3d087a51002146428e8523099601a43cd81e10652047c090850280d31e8c3d081110f4a0c4c333830906060d0403480a9859e061c22b812f019e32ac1998435094501a63d6803181c202fa001c2e7000601a4018887510da21944398871004a0344185887706261dc428a851b0a321474284854b0a46055c47882dd06660164176835d086a05ac10081f70f0100c6034803101520dd41e5846117ee07ac1cf808711b20bcc45f846f06ae078c2f440a980d20e7c1cb802508e20c2c04388d9014f235446e808b8eea2002034c0310f22) (ReplayFast.packedGroup 6 0xbd400387df11e2141c2898857109102c60468c2100d102360698007011a0314058408d81a6001c06480bb000e03245cb85330ec6034c07a82e71746001c5d38a2f06b2316453f8519011a329c29180d70612088c5d540c981a6002406486670612039e66880e38a0e144c04280dd800e2ce44008b4a8193001c00482f701922ecc5df84291495034e003892311fa034c46f8909010e1eac00382f512360b9c40084291242145444b83650a120b5c33340d3800e23f417a8909000e1a4448d88010852145444b850901ea199c3d5830900520b62065c861010e2d42064c007019202145a540c9815a0bdc0428007167210a450a40c5801202da05dc085165902de003808501062092058c0831085027e2878507095e144c40088b502de2472018c80119020cba013c315018a027a010c29504f10056020817d042e0844158818303de094c058400d8562060c01340078002020c0008007001a00840888c9d002a0214018400d804204440038015001a00040428c9d103e208417980b587ce03e2010c015001a000401082f7010a02dc40f4015800e0004036801500ce003600680d9000e00040368015012e0b9c01d80ca801b00040428007000201b400a802105ee025c05a80bb01a6282c0648ae101d20edc0068a5c81a7001c000806d002a008417b80b5012e02ec173880108521454508850902ca03b466840bb83c62b8421489fa816b02ec003800100da0054173803b016a0364065c111019502d605d800105ce008417b8085141e09ec05a40bb800e00040368015012f07140be807b0ab6084416682c7004e2e2c02881ee8043001c000806d002a008407880678ca60ba2010c00100da0054003802100ce037406c80e3039a09fc192823101a60554177810f0452025c324837106ee060405d84030235038e04280d900a61c7c0a38111025a3274605828a81bb001c000806d002a008403380dd010a2c8c504835901d2296a06ec007000201b400a802100ce02145918a0907ea0c4c07f80e3020a329c0f581df060615fa033c03b038a129c0be82e719360e2c2ad81910422044c16682c7004e2e2c2a9874f0eb218cc3b2402782fa071401d80e718c10086000806d002a001c3aa875302ea1572003c047000e00840138001010a00246044027804e008400a80070002019c04282f700a61cbc59b880108521454509850901b204440a38b8d19a204b415983090e02049a033c23f0001009e003800900010086013802100020214000808301ba001c03380010222206c40085150a12137a06ec0010106001c03382f5016f1f44214881a80cf000404284c6804f0b9c0008021002a001c17a83b305a6021406e802700ce0d9418f80c10d7e141c13f85130436200452e4067804e0004042805305ea019c3958b35028e20045318515066a0a82013c001010a0bd401380b71669009e17a8801085214540138a1081bb02141e280b50a2a009e2848ad08043001c0568000800f011c0038027004223ea013c0dd004e040206ec027000e11c2013c00101de001c041801502fe064401382f900ce20a441c88010a2a12ec15080dd01860cd416787d50fce044415d4101800e03c604281fe81df001c17440dd8a7e11ec1a34007800e011e0368000800f0b9c0008007010a2ca40ef8046800f000400a817d000e2e843ae8b9505ce064407a808d145a0d6453e4007802a0efc00082f9000e2d5c1738b5d020e27f2003c015000e040c5c58101012a014406e84e4800f000417c80ef037e041c07880fd0a56042c086804f000e12c2086c70901e9042e4ff8a2505aa12c2083c0ef002a00ec19a80f1020603640808c79012a02cc1a08187048d040e173808c81e329d41738a7b0b0a078c52a40ef97220b9c5cf858503c62bea006c121028a318c00684dc81cf057c0f740a38052028a072c2d508e5035612580d4816f0f8418f80b70a6103261fa8a0b033a184a05bccdd080e145421289fa816b2d1c66e8b3281532fec1e7408b8116032405a4027810620f2010c0831081005601380150002008404180a9010a044464e803185e60b9c40d81110cce00c440f40a985ce044407782690152021441140a9837a039a010c111071e0004173866706120c0c0218341010620f441c804b0626316428c8523015221145fb80be802b009c00080b70106005401080e5010a208440c83690182143c27b80f081cb044401c80d901972e3404f812d193a0b0c08f808b062a1cf418e8309010a0bcc0868cd10a1e141c29285130a42032c5a383ad1669032e1f3843719ba2ccc2378357093500860778111007203645c6809f010a327454f82f3062a1cf409d8aa2802b00840428015168e2d3c59483a31669005600a80e4804303bc088803901b22e34096802105660d0414b849f020e032c05940b78002037c04180b681bf044406d82e9078e00e406c80f5025a0a9412a824f024d02de08180b70012037c41f41038222036c01c80d901ea0cdc15282550ac102de08886f1016e00241748c9d01ea038421886eb0dfa18cc37740b78ff21b9c07a408b8a9e2f4405b40278002042c013808b020503b60908309194e2772045c00101060004013810b010a206417b881b0852207a013c10b011600041c78027008603b4041883d107220a43fc8359062603fc11687e7020a02643328ca70632))) (q (q (ReplayFast.packedGroup 6 0x4d6003892a825f001c43e412b800e1e42092c00712650486003893a823b001c49f411b800e24da087c0071399043600389908217001c4ec4107800e25fa081c00713890406003899681f3001c4ce40f3800e2652078c007134d03be00389b081db001c4d740e7800e1eea072c0071309038e003896e81bf001c4ba40dd800e24b206bc007137d033600389b48197001c4c540c9800e25e2062c007139102f600387c08177001c4e540b7800e273a059c007130d02c600389b68153001c4de40a7800e275a051c0070f5d027e0038980812f001c3da408b800e25da043c0071381021600389d28107001c4ea4081800e26aa03dc00712d501ae003896880d3001c4b6405f800e270a02dc00712f9013e00389d08097001c3e44041800e1efa01fc007138d00d600386c28063001c3594021800e1a9200cc0c30972144c260854b0a8600ac07f81bf05f201941d98567070a11ec1f0822b192e31ac17084eb07ae111c17f835f06c60aac1fb40138032004c059400589c6138427b84bf000a32d200ac007135100364d28007806200340108c21002a0ee4003808700d22d0a006c02118420032014c3c10aee321a006c00d000e0004428401186ca329c332830908a60b7c2bb8010802b00340008035005200840038851194a005201acc21004100c600680008053003400380011775008600680070002244a00ac087168500461b2868c801b00fc0038021002200340048b9c801b001c0108011001a28fc0f8805b00522b3c0e28014805300440108007001a28fc173813f01bd004601480210022001c3a880f4805300340038a2700230b9c02081e3004207c402d800d000e00d40088a33175a1d9c0148147158500460208021001a001c00880311475004602583b703c60bdc0178009070a2fac00885630a2a146c28e83e70a1202f42a584cb05b633441ef8329082a0d8417e842b055900d60068007006a00c44f140358082078c17b802f004207c4003823906f2008402081e3001a001c1658009012e104401a82bd0b1628ec01489f08083008400482e70042001c04b8aff160a047454940318042002401080970101008601082f7000e02145a1803114be2cf4090833516622b8c0f1847d00d500c60038021010a2d0c01882f7005e2cc4025853706120b64283851317d60b9c59f4031801a00c201fc083000e20ec10e808a806b072403d8bf9082100a60d2805e801b020c003800d006a00a401f82e7171e2e6466e851509e602145928af918ba025c55d4035806a00fe0068007173900d6006800717360034003883b000e2be41738b8f073a2e62014c035001b003410e8029001b003402782e7007e001c020808516822cc42428ad0807f0274173844b02f2001c01f80070096021459f8b3d14be2fac63e8c62809f0b9c01582f70012025c02181f1013a001c0a580a706f202441918a93009e2942006c007010a027c5a18007015a2eec04e800d05ce2b3c1e380a7176e2ddc0488322813f001c428408d866a0392045c083005101060038085167d00c60038030807f02145984035800e20ea018c085141900a600383a880431564003c031010600c40468007004223f465280c4804300c40038021005200f414e4029804200c401a8055011a01040148115185601dc5528c9d067a0d04232826d07920c44206803f03cd010601881a70053001c14e4021806a023400381f100a600a401e86911236242406f83c70cce044418988ef061a0c0c06d8c9d068203842208c65124e116421e8357015200841434029806a00c4020808d0052001c65283c71236225c48488ef014609bc142404180620154174403580620154046800717b2019c14e4031806200f400380350f56210c020808d016e02060c680de806b02040038035017600d4040803100720b9c0644035810200c401c80d9008200f4046800711fa22ec48488df02220b9c01a8c9d1242249c045836907e60c2404f82dc810300c4020808d05ce037a020c031007a001c02087ab016e00c402080670119010605882e70082001c04080bb01930364046802f05ee044464e808b0612038c16c40b1812e0232040c0d9007a023400386911212044407a8c9d025a237c49381eb091e033448d835706261792018c0b101ae001c01887df010202dc3d54081800e2094402808d022a30ac03b8c9d03322a9441a881510c61fc411681dd058a0202018c031000e032401880cb01ba00c4065808d000e041419e8c9d06120c0c0738ba317562e5c5b0831306ae03fc2c14031984200c2065c44b011902c606b80b1011a112c0bc80cb01bb001c04880bb000e0c2c1448085072102c60468bd9000e1eac018c2e7000e23f444b830b0066023405880310a2a118428484130795035e046800d011a001c65283c701ae210c3d587df100a113c41a40d7811a329400382e7014e03cc01880d7148628e44f282e31499035e04683c7000e024406b80dd00860c8c00d8a7306b22db206ec00717462e5c1ac8a7e81af001c5698ac906b2294a018c00711fa246c44b8921124e24241858437006100360e280670296156c0be800d0421034e0d482888197001c064c085142902c600389091002246a046c0b1000e0234610884300d203160438b2c816302340038c210162032c01e8c21018a021c0038a1500fe141c28980dc818b) (ReplayFast.packedGroup 6 0xdc01240179992022a003c007015a02dc03b801b0085001e034825106320bdc0368051048600d400e8017027205640af813d00c60b9c067803b000e0cf4184841b19a21444261805d0b3a01040488167005a05d2020c66501d206c4020405d830604d4090822701b9010666284690392075c0b9400780da116c0ea81d3000e0a240fe830b030500ee07b811703aa0a241c4830b026a0da4090403580a20934124825304a200d4093803b077604b409880f7022e04640ea82e7071207241ae8c50807700d4034803b022e018402e80f705ee00bc173804103aa0a24038830b097a04d40c98120808303dc028804103320e241ae80ab003d01060a683a502a100ee034804100a201740308169049a090c124825304a20cf40b18305013500d60348051020a329c3328035083e0c441828599003e00ec02e8251063201b40998267052e102c0ea82e708c20e4c0e481d902e501a6028824d04a2044406c8551025a056413a812680830104028815d0aa10106173804100f201a41288319063901e6121843f07fa0e1a034c05d02c201041738251194e0dca020c2e702ba01442a88387006b10341fe831080630e3c0058031021a0fcc0818437021e0c4c1ab8615035a1882018c103006e04bc00d8040801700dc097800b0215006e01b812f00e600bc1c780530a2a14b422583af003601a4085401b806e04bc21b8035021e00c400d82e107ce03d43108185063603fc06980c8806b31ac1118035061603d408e4077806e04bc0c0800d0282015400282e7019a02c403980b5015101ce2308c5f00cf06641a74055806e04bc011c055000300140448001019602cc0ca83130ee2145428480b3000a0654024802301ca0bdc62388f10612199c0c1400180e6000c00280490002019c174821d078e04dc078801501e609bc62c8313037203bc28a851908de031c1ab84bb0a6a0d4c1758335023e110c0be8c1f024901ce10e800c80cb021c062813b0105015e00a800d06ba097c02b8c5f022618cc0774057838a04dc052814e80a70bdc25d8509018233441ae8309079e321419e4001800a000c0bd8089000202cc004800c8003022400081a50086069a000c089004601941d982f90002032c0ca808d0ee205d428a8ca70a120c2416c80e480030be41d9808900a601940218057059e005412e80f1085a02343b8851509760004079817d018604146538125030e036c04c8307015e02540b18548800302240004057876603c400a80ef011a0c4c1f1835702fa18541818ca6800307340004025801e04ba001c103000a015c08e8025008204bc01b80a701a201cc086857113ea000c03d817f02ee08b404780fb01421364286807f01d901ce02b811d000a03440128041025e00dc0538c2b096e066403d80ed02da0bd4364836b0a221b840ab875e80af0104025c03d025d0106007810d043a03b2007c089000b025c0738041037601dc09783b5009604fc00280a3018612e417c80bd013e0b4c10d8ca702e10016025813f00ee04bc02081bb00ae065c0db80bd013e10bc0b8823b066a09c400280eb00f2003c5b18072809701040dd83b500ee04bc02b8197036e0be405e809f017e012c1f88ca7156e05c422983c30a7a12cc0a240bf813e2b52014c02908a60d3a04fc09f017e039c18480fd036e334428382f700f2051405e81b507660f9401484b308a6038207ec041037503863328170817f01dc097409f832e015e03b812f013e01061748041071e01dc0cd4041832e039c02b8145008202f418981b5089604fc0d98613069e028c23081110cce012c0708303017d016e0cf805a816f00240d3409f837602b40734079805e008c073406985ce03bc005c2f7005e02a401f808300f20304668865b11e20d741848069031a071c04f8451035204240df80fd024601c400586ad097101e6054803f0106141c2898c6b016d01de02381b480eb06dc25d853f19ca087c02cc0f71945015e01b812a809b03b40e48c97010100de08a804d008e00dc0da81e1013a01e4638807b021a05b403b81eb046a335c0fd404d808e013403b817e809b011c5ec807b03c200dc0da8025045a016408681cb18e201d408381a3009a05ac02b821702521592026c07b0346164c08682090b6a16e40ad81db00f607740f7804d09ce0aa415f838f17aa16ec231848708920a0203ac04718e203dc0e58bd900f607841168037036a00941098211020e0b0c0b581a303ba13b4280828f04e2000c0bb4059808e2f6403d81e1045a00dc0da802502da041c0ee84ef096a060402c8102806f011c0f08075039e074455f810d02fe01ec08380371916050c0bb41e1808e00f408e41df807a04920d6c31506320ffc122843e825f000409740e3836e06b407141dd834633b2003c00708b9066e003819a83ab001c23b41cd800e0a7a0e4c0071985070e00386bc8383001c35541bf800e255a0ddc0070f8906d600387c68357001c4dc41a7800e26b20d2c007131d065e00387b6832b001c4c44191800e1aa20c6c00712810626003893c830b001c49c4183800e24ba0c0c007137505fe00389a082fb001c4a44177800e25520bac007128905c600387b082df001c4a54167800e250a0b2c0071319055600386b882a7001c4b8414f800e25ca0a5c0071269051600387bc8283001c4d9413f800e1ee209bc00712bd)) (q (ReplayFast.packedGroup 5 0xdc09782e900e6098400085730171001e00280030002020407680f10222005463585190a460cf464e8309044603ba002c0770007000c02f80f1007604bc00280ad032a00bc081814103e60b9c04340058006017c078803b025e003405681948007000402580070006001417381cc800b003c00380090166032c0008111000a00bc17b8049062630ec623400f8006000404e808103be0b9c01240078002012c001800700a20202003c1f100060004020800d02220b9c06c8007171a055400c801b0316127c0098550801b003c0204003801a00040088039184204bc017800905ee044406c8027171a005c00c845304ce0c7418482d90a1e141c2778513003a070c05d81ab0036316403580030525007601783ef036e07a200dc001171a044406c812d0566127401c81471816049c06a8c33012601f40a4801e803315040004017984204bc00481a5019602cc56883130a0e144c170810c801b069c0068011800200f4012400d8002070407a80e5001a03b40c7814e8007268c0d240018002004400c8037025e00bc021805300ee145400b80050432000a00bc0190002004401b812f005e014c2a2807700e6010c00d8031007e035c1c283e7002d0066008800100120102008c001002a049400880ed008e04bc01181a701da011c09782f90042064400280f105ce00340408283003231ac0ed80f30a2a10e429f8137037a0132008c00101da049400a844b001a03cc02a800501e20b9c189808105c21454274805718a202d40774001802200040d3801d05ce00b200ec01101ca005404080f1001a03b4635851b0a9606840a740018022049400a801d025e03940768001010200ac078800d18d601d428a401d808e03b2008c029002204bc023810c802300a4086801d0052069417a81830066032c01a82d307660b040ba801100020592014c01d006a0104027802900030b9c0004029805e016c0148103028207cc0434029805e0c2c02c808507ca00a202cc02f07de07a402c81ae80b7047418f8120809f062405d80a700b60144027405b85ee017c47884890355014604482e700090106097803b808e30840014035833200d4615812e806b00d40db805a806b06640d28c2b01c604ba00ec01d005b00dc012c001025d0076173801d006e04bc012808702ca112c28280f8804b007401b812f05ee00940ca80cb021a02cc24488f0804b007401b812f05ee112c0bc802d006a00942a284bb0a121014478841c806b043c0bb82a7020e0d6c0bf402d806e04bc0b7819d0202037c1ad80cc804b0684045850502a500760c28183003a046c173814b02420474635851b0a96068406e401d8306) (q (ReplayFast.packedGroup 2 0x14148806f00020ce41d340018cce0002002c0010cce000c003800f07920024002800d00162fdc21e8469006e04bc01780530a2a0004174803906060ce4009803117d6011400a8cbd00c2095a00ac0630416098c1454013800a0194042400f800600dc097806707a10036001803700e604ba004c0070006) (ReplayFast.packedGroup 0 0x20b9c0084001800e00340048003006e04bc005800f17ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18370 : (runProg 6 (evenMask 217) (s18370,get4 s18370 0) p18370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h46 h80 h85 h98 h104 h108 h110 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u110 (R u104 (R u101 Z1933 101) 104) 110)
  have u40 := (R u104 Z2011 104)
  have u112 := (R u110 (R u104 (R u80 Z2476 80) 104) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u103 := (R (R (R u104 (R (R Z2061 u72 72) u102 102) 104) u112 112) u120 120)
  have u100 := (R (R (R u104 (R (R Z2063 u72 72) u102 102) 104) u112 112) u120 120)
  have u36 := (R u100 Z1818 100)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have good : Claims4 f s18370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6802,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u8 Z1220 8),(R Z7223 u85 85),(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u121 Z2934 121),(R (R Z5734 u112 112) u120 120)⟩,⟨⟨(R Z326 u39 39),Z6901,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1500,(R Z7366 u99 99),Z1500,Z1500⟩,Z3270,(R Z6074 u108 108)⟩,⟨⟨(R u80 Z698 80),(R (R Z7002 u99 99) u108 108),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u57 Z2083 57),(R (R Z7602 u85 85) u99 99),(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z3602,(R Z6405 u85 85)⟩,⟨⟨Z1029,(R (R Z7106 u71 71) u85 85),Z1029,Z1029⟩,⟨(R Z2593 u98 98),(R Z7726 u111 111),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z5119,(R Z6696 u119 119)⟩⟩,⟨⟨⟨Z35,Z6825,Z35,Z35⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7245,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u121 Z2979 121),(R (R Z5847 u112 112) u120 120)⟩,⟨⟨Z480,(R Z6925 u108 108),Z480,Z480⟩,⟨Z1547,(R Z7505 u108 108),Z1547,Z1547⟩,(R (R Z3314 u112 112) u120 120),(R Z6122 u71 71)⟩,⟨⟨Z739,(R Z7032 u119 119),Z739,Z739⟩,⟨Z2229,Z7642,Z2229,Z2229⟩,Z3663,(R Z6457 u99 99)⟩,⟨⟨Z1099,(R (R Z7126 u71 71) u119 119),Z1099,Z1099⟩,⟨Z2662,(R (R Z7760 u98 98) u111 111),Z2662,Z2662⟩,(R Z5402 u112 112),(R Z6722 u99 99)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6845 u98 98),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1379 91),(R Z7283 u111 111),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z3101 u108 108),Z5966⟩,⟨⟨(R u91 Z541 91),(R (R Z6961 u85 85) u98 98),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1598 91),(R Z7528 u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z3378,(R (R Z6162 u71 71) u119 119)⟩,⟨⟨Z898,(R Z7052 u71 71),Z898,Z898⟩,⟨(R (R u110 (R (R Z2379 u102 102) u109 109) 110) u112 112),(R Z7670 u108 108),(R (R u110 (R (R Z2379 u102 102) u109 109) 110) u112 112),(R (R u110 (R (R Z2379 u102 102) u109 109) 110) u112 112)⟩,Z3813,(R Z6516 u111 111)⟩,⟨⟨Z1132,(R (R Z7154 u71 71) u108 108),Z1132,Z1132⟩,Z2776,Z5482,(R (R Z6743 u71 71) u111 111)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z6881 u119 119),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u91 Z1424 91),(R Z7338 u111 111),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u110 Z3198 110),Z6018⟩,⟨⟨(R Z615 u108 108),Z6981,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z7569 u85 85) u99 99),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,Z3446,Z6357⟩,⟨⟨(R u91 Z977 91),(R (R Z7086 u71 71) u99 99),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2544,(R (R Z7695 u98 98) u119 119),Z2544,Z2544⟩,Z3884,(R (R Z6562 u98 98) u119 119)⟩,⟨⟨Z1158,(R Z7179 u99 99),Z1158,Z1158⟩,Z2860,Z5529,(R Z6766 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6807 u85 85),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1232,(R Z7228 u98 98),Z1232,Z1232⟩,(R u121 Z2938 121),(R Z5747 u120 120)⟩,⟨⟨(R u8 Z365 8),Z6906,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1507,(R Z7393 u119 119),Z1507,Z1507⟩,Z3274,Z6086⟩,⟨⟨(R u110 Z704 110),(R (R Z7007 u99 99) u119 119),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z2117,(R Z7627 u85 85),Z2117,Z2117⟩,Z3633,(R (R Z6412 u85 85) u98 98)⟩,⟨⟨Z1036,(R (R Z7111 u71 71) u108 108),Z1036,Z1036⟩,⟨(R Z2642 u119 119),(R Z7730 u119 119),(R Z2642 u119 119),(R Z2642 u119 119)⟩,(R Z5177 u112 112),(R Z6702 u119 119)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6829 u98 98),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7252 u98 98) u111 111),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u57 (R u27 Z3003 27) 57),(R Z5851 u112 112)⟩,⟨⟨Z485,Z6931,Z485,Z485⟩,⟨Z1553,Z7511,Z1553,Z1553⟩,Z3319,(R (R Z6131 u71 71) u98 98)⟩,⟨⟨(R u80 Z815 80),(R Z7037 u71 71),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z2236,(R Z7648 u98 98),Z2236,Z2236⟩,Z3670,Z6478⟩,⟨⟨Z1103,(R (R (R Z7132 u71 71) u98 98) u111 111),Z1103,Z1103⟩,⟨(R u100 Z2676 100),(R Z7765 u98 98),(R u100 Z2676 100),(R u100 Z2676 100)⟩,(R Z5408 u120 120),Z6728⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6854 u99 99) u119 119),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1384 91),Z7289,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u57 Z3116 57),(R Z5977 u85 85)⟩,⟨⟨(R u91 Z554 91),(R Z6967 u85 85),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1643,(R (R Z7537 u99 99) u119 119),Z1643,Z1643⟩,Z3385,(R Z6197 u99 99)⟩,⟨⟨Z911,(R (R Z7058 u71 71) u98 98),Z911,Z911⟩,⟨Z2394,(R Z7679 u111 111),Z2394,Z2394⟩,Z3823,(R Z6526 u119 119)⟩,⟨⟨Z1136,(R (R Z7163 u71 71) u111 111),Z1136,Z1136⟩,Z2797,(R (R Z5490 u112 112) u120 120),(R Z6747 u71 71)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6887 u71 71),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1428 91),Z7342,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u110 Z3204 110),(R Z6024 u119 119)⟩,⟨⟨Z642,(R Z6987 u111 111),Z642,Z642⟩,⟨(R (R u100 (R (R Z1868 u98 98) u99 99) 100) u108 108),(R Z7577 u85 85),(R (R u100 (R (R Z1868 u98 98) u99 99) 100) u108 108),(R (R u100 (R (R Z1868 u98 98) u99 99) 100) u108 108)⟩,Z3489,(R Z6365 u99 99)⟩,⟨⟨Z985,(R Z7092 u71 71),Z985,Z985⟩,⟨Z2557,(R Z7701 u99 99),Z2557,Z2557⟩,Z4982,(R Z6585 u99 99)⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z7203,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,Z2866,(R Z5571 u112 112),(R Z6770 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6814 u85 85),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1250 u72 72) u120 120),Z7234,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u121 Z2944 121),Z5793⟩,⟨⟨Z429,(R Z6912 u111 111),Z429,Z429⟩,⟨Z1522,(R (R Z7492 u85 85) u99 99),Z1522,Z1522⟩,Z3279,(R Z6096 u119 119)⟩,⟨⟨(R u110 (R u80 Z710 80) 110),(R Z7019 u108 108),(R u110 (R u80 Z710 80) 110),(R u110 (R u80 Z710 80) 110)⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7632 u85 85) u119 119),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z3641,(R Z6433 u85 85)⟩,⟨⟨Z1065,(R (R Z7116 u71 71) u119 119),Z1065,Z1065⟩,⟨Z2648,(R (R (R Z7736 u98 98) u99 99) u111 111),Z2648,Z2648⟩,Z5191,(R Z6713 u71 71)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6835,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1350,(R Z7256 u98 98),Z1350,Z1350⟩,(R u121 (R u91 Z3040 91) 121),(R Z5863 u120 120)⟩,⟨⟨Z501,(R Z6950 u99 99),Z501,Z501⟩,⟨(R u91 Z1584 91),(R Z7517 u111 111),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z3327,(R (R Z6144 u71 71) u108 108)⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),(R Z7042 u71 71),(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R Z2245 u36 36),(R (R Z7653 u99 99) u108 108),(R Z2245 u36 36),(R Z2245 u36 36)⟩,Z3737,(R Z6485 u119 119)⟩,⟨⟨Z1108,(R (R Z7136 u71 71) u98 98),Z1108,Z1108⟩,⟨(R Z2695 u120 120),(R Z7791 u99 99),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z5425,(R Z6732 u71 71)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6867 u108 108) u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1390 91),(R Z7313 u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z3144 121),(R Z5990 u98 98)⟩,⟨⟨Z580,Z6971,Z580,Z580⟩,⟨Z1654,(R Z7557 u111 111),Z1654,Z1654⟩,Z3397,Z6224⟩,⟨⟨Z932,(R Z7064 u71 71),Z932,Z932⟩,⟨(R Z2404 u39 39),(R Z7685 u119 119),(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3837,(R (R Z6544 u98 98) u108 108)⟩,⟨⟨Z1141,(R Z7167 u71 71),Z1141,Z1141⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),Z5496,Z6752⟩⟩,⟨⟨⟨Z272,(R (R Z6891 u71 71) u98 98),Z272,Z272⟩,⟨Z1455,Z7349,Z1455,Z1455⟩,Z3233,Z6046⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z6991,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u37 Z1885 37),(R Z7584 u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3517,Z6386⟩,⟨⟨Z1005,(R (R Z7096 u71 71) u85 85),Z1005,Z1005⟩,⟨Z2574,(R (R Z7713 u108 108) u111 111),Z2574,Z2574⟩,Z5026,(R (R Z6645 u108 108) u119 119)⟩,⟨⟨Z1201,(R Z7208 u108 108),Z1201,Z1201⟩,Z2874,Z5631,(R Z6777 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6819 u98 98),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R Z7238 u98 98),Z1254,Z1254⟩,(R u121 Z2974 121),(R Z5822 u112 112)⟩,⟨⟨(R u65 Z443 65),Z6916,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1533,(R Z7500 u85 85),Z1533,Z1533⟩,Z3284,(R Z6113 u71 71)⟩,⟨⟨(R u110 Z715 110),(R Z7028 u111 111),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R Z7638 u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,Z3647,(R (R Z6442 u85 85) u119 119)⟩,⟨⟨Z1095,(R (R Z7121 u71 71) u108 108),Z1095,Z1095⟩,⟨Z2654,(R (R Z7750 u98 98) u108 108),Z2654,Z2654⟩,(R Z5336 u120 120),(R Z6718 u85 85)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6839 u98 98) u99 99),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1356,(R (R Z7263 u99 99) u119 119),Z1356,Z1356⟩,Z3074,Z5954⟩,⟨⟨Z509,Z6956,Z509,Z509⟩,⟨(R u91 Z1591 91),(R (R Z7522 u98 98) u99 99),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z3372,(R Z6156 u71 71)⟩,⟨⟨(R u65 Z859 65),(R (R Z7048 u71 71) u111 111),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u110 Z2374 110),(R (R Z7658 u99 99) u119 119),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3763,(R Z6506 u108 108)⟩,⟨⟨Z1112,(R (R Z7142 u71 71) u99 99),Z1112,Z1112⟩,⟨Z2753,(R Z7829 u108 108),Z2753,Z2753⟩,(R Z5439 u120 120),(R Z6737 u71 71)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z6877 u111 111),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u27 Z1403 27),(R (R Z7330 u85 85) u119 119),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u110 Z3192 110),(R Z6012 u111 111)⟩,⟨⟨(R u80 Z602 80),(R Z6977 u111 111),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1734 u36 36),(R Z7564 u119 119),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z3417,(R Z6266 u108 108)⟩,⟨⟨(R u91 Z964 91),(R (R Z7082 u71 71) u85 85),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2516 121),(R (R Z7690 u98 98) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3866,(R Z6556 u98 98)⟩,⟨⟨Z1147,(R (R Z7172 u71 71) u119 119),Z1147,Z1147⟩,(R Z2829 u39 39),Z5513,(R Z6757 u108 108)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z6897 u71 71),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1495 u85 85),(R (R Z7357 u98 98) u111 111),(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R (R Z3262 u111 111) u119 119),Z6058⟩,⟨⟨Z676,(R Z6997 u98 98),Z676,Z676⟩,⟨(R u37 Z1915 37),(R (R (R Z7590 u85 85) u98 98) u108 108),(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z3542,(R Z6393 u119 119)⟩,⟨⟨Z1022,(R (R (R Z7102 u71 71) u85 85) u111 111),Z1022,Z1022⟩,⟨(R Z2588 u98 98),(R Z7717 u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z5073,Z6690⟩,⟨⟨(R u8 Z1209 8),(R Z7213 u119 119),(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u121 Z2930 121),Z5651,(R Z6796 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u8 Z1221 8),(R Z7224 u85 85),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u121 Z2935 121),(R Z5735 u112 112)⟩,⟨⟨(R u8 Z354 8),Z6903,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1501,(R Z7379 u108 108),Z1501,Z1501⟩,Z3271,(R Z6076 u108 108)⟩,⟨⟨(R u80 Z699 80),(R (R Z7004 u99 99) u111 111),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u121 Z2093 121),(R (R (R Z7603 u85 85) u99 99) u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3603,(R Z6406 u85 85)⟩,⟨⟨Z1032,(R Z7107 u71 71),Z1032,Z1032⟩,⟨Z2594,Z7727,Z2594,Z2594⟩,(R Z5165 u112 112),Z6698⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6826,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7247,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u121 Z2980 121),(R (R Z5848 u112 112) u120 120)⟩,⟨⟨Z481,(R Z6927 u111 111),Z481,Z481⟩,⟨Z1550,(R Z7507 u111 111),Z1550,Z1550⟩,(R (R Z3315 u112 112) u120 120),(R Z6125 u71 71)⟩,⟨⟨(R u80 Z751 80),(R Z7034 u119 119),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z2230,(R (R Z7643 u98 98) u99 99),Z2230,Z2230⟩,Z3665,(R Z6458 u99 99)⟩,⟨⟨Z1100,(R Z7127 u71 71),Z1100,Z1100⟩,⟨Z2665,(R (R (R Z7761 u98 98) u111 111) u119 119),Z2665,Z2665⟩,Z5403,(R Z6724 u108 108)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z6846 u98 98) u119 119),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u91 Z1380 91),(R (R Z7285 u111 111) u119 119),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z3102 u108 108),Z5973⟩,⟨⟨(R u91 Z544 91),(R (R Z6962 u85 85) u99 99),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1606,(R (R Z7532 u99 99) u108 108),Z1606,Z1606⟩,Z3380,(R (R Z6164 u71 71) u119 119)⟩,⟨⟨Z904,(R Z7054 u71 71),Z904,Z904⟩,⟨(R u110 (R (R Z2380 u102 102) u109 109) 110),(R (R Z7671 u108 108) u119 119),(R u110 (R (R Z2380 u102 102) u109 109) 110),(R u110 (R (R Z2380 u102 102) u109 109) 110)⟩,Z3816,Z6518⟩,⟨⟨Z1133,(R (R Z7155 u71 71) u108 108),Z1133,Z1133⟩,Z2777,Z5483,(R Z6744 u71 71)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z6883 u119 119),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1425 91),Z7339,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u110 Z3200 110),Z6020⟩,⟨⟨Z618,(R Z6982 u98 98),Z618,Z618⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z7571 u85 85) u108 108),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,Z3447,Z6358⟩,⟨⟨(R u91 Z979 91),(R (R Z7088 u71 71) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2552,(R Z7696 u98 98),Z2552,Z2552⟩,Z3891,(R (R Z6564 u98 98) u119 119)⟩,⟨⟨Z1164,(R Z7181 u108 108),Z1164,Z1164⟩,Z2861,Z5531,Z6767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6808 u85 85) u98 98),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1238,(R Z7229 u99 99),Z1238,Z1238⟩,(R u121 Z2940 121),(R Z5749 u120 120)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z6907 u98 98),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1513,(R Z7489 u85 85),Z1513,Z1513⟩,Z3275,Z6088⟩,⟨⟨(R u110 Z706 110),(R Z7008 u99 99),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z2132,(R (R Z7628 u85 85) u119 119),Z2132,Z2132⟩,Z3635,(R (R Z6413 u85 85) u99 99)⟩,⟨⟨Z1037,(R (R Z7113 u71 71) u111 111),Z1037,Z1037⟩,⟨(R (R Z2645 u99 99) u119 119),Z7731,(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,(R Z5179 u120 120),(R Z6704 u119 119)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6830 u99 99),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,(R Z7253 u98 98),Z1307,Z1307⟩,(R u57 (R u27 Z3012 27) 57),(R Z5853 u120 120)⟩,⟨⟨Z488,(R Z6946 u85 85),Z488,Z488⟩,⟨(R u27 Z1571 27),(R Z7512 u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z3321,(R (R Z6132 u71 71) u98 98)⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z7039 u71 71),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z2239,(R Z7649 u98 98),Z2239,Z2239⟩,Z3672,Z6480⟩,⟨⟨Z1104,(R (R Z7133 u71 71) u98 98),Z1104,Z1104⟩,⟨(R u100 Z2687 100),(R (R Z7768 u98 98) u119 119),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z5409,(R Z6729 u119 119)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6855 u99 99),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1385 91),(R Z7290 u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u57 Z3117 57),(R Z5978 u85 85)⟩,⟨⟨(R u91 Z555 91),(R Z6968 u85 85),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u80 Z1646 80),(R Z7548 u108 108),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z3390,(R Z6206 u108 108)⟩,⟨⟨Z924,(R (R Z7059 u71 71) u99 99),Z924,Z924⟩,⟨Z2395,(R (R Z7680 u111 111) u119 119),Z2395,Z2395⟩,Z3824,(R Z6528 u119 119)⟩,⟨⟨Z1137,(R (R Z7164 u71 71) u111 111),Z1137,Z1137⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z5491 u112 112),Z6748⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R Z6888 u71 71) u85 85),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1429 91),(R Z7343 u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z3206,(R Z6032 u71 71)⟩,⟨⟨Z643,Z6988,Z643,Z643⟩,⟨(R u37 Z1875 37),(R (R Z7579 u85 85) u99 99),(R u37 Z1875 37),(R u37 Z1875 37)⟩,Z3491,(R Z6368 u99 99)⟩,⟨⟨Z989,(R (R Z7093 u71 71) u119 119),Z989,Z989⟩,⟨Z2560,(R Z7702 u99 99),Z2560,Z2560⟩,Z4993,(R (R Z6593 u99 99) u119 119)⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u119 119),Z7204,(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,Z2868,(R Z5591 u112 112),(R Z6772 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6815 u85 85),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z7235,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u121 Z2945 121),(R Z5799 u112 112)⟩,⟨⟨(R u65 Z434 65),Z6913,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1525,(R (R Z7494 u85 85) u108 108),Z1525,Z1525⟩,Z3281,Z6098⟩,⟨⟨(R u80 Z711 80),(R (R Z7020 u108 108) u119 119),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z2175,(R Z7633 u98 98),Z2175,Z2175⟩,Z3642,(R Z6434 u85 85)⟩,⟨⟨Z1066,(R Z7117 u71 71),Z1066,Z1066⟩,⟨Z2649,(R (R Z7737 u98 98) u99 99),Z2649,Z2649⟩,Z5314,Z6714⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6836,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1353,(R (R Z7258 u99 99) u108 108),Z1353,Z1353⟩,(R u121 (R u91 Z3041 91) 121),(R Z5865 u120 120)⟩,⟨⟨Z506,(R Z6952 u108 108),Z506,Z506⟩,⟨(R u91 Z1585 91),Z7518,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z3351,(R (R Z6152 u71 71) u111 111)⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R Z7043 u71 71) u98 98),(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R Z2247 u36 36),(R (R Z7655 u99 99) u111 111),(R Z2247 u36 36),(R Z2247 u36 36)⟩,Z3750,(R Z6486 u119 119)⟩,⟨⟨Z1109,(R (R (R Z7138 u71 71) u99 99) u108 108),Z1109,Z1109⟩,⟨(R u37 Z2703 37),(R (R Z7794 u99 99) u119 119),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z5431,(R Z6734 u71 71)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R Z6868 u108 108),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R u91 Z1391 91),(R Z7318 u119 119),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z3158,(R Z5993 u99 99)⟩,⟨⟨(R u80 Z592 80),(R Z6972 u98 98),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7559 u111 111) u119 119),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z3405,(R Z6225 u119 119)⟩,⟨⟨Z933,(R Z7065 u71 71),Z933,Z933⟩,⟨(R Z2407 u39 39),Z7686,(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3854,(R (R Z6550 u98 98) u111 111)⟩,⟨⟨(R Z1142 u85 85),(R (R Z7168 u71 71) u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2813,(R Z5503 u120 120),Z6753⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z6892 u71 71) u99 99),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1456,(R Z7351 u119 119),Z1456,Z1456⟩,Z3234,(R Z6050 u85 85)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6992 u98 98) u99 99),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R (R u37 Z1888 37) u39 39),(R Z7585 u85 85),(R (R u37 Z1888 37) u39 39),(R (R u37 Z1888 37) u39 39)⟩,Z3519,Z6388⟩,⟨⟨Z1016,(R (R (R Z7097 u71 71) u85 85) u98 98),Z1016,Z1016⟩,⟨Z2578,(R Z7714 u108 108),Z2578,Z2578⟩,(R Z5029 u112 112),(R (R Z6646 u108 108) u119 119)⟩,⟨⟨Z1202,(R Z7210 u111 111),Z1202,Z1202⟩,Z2877,(R Z5636 u112 112),(R Z6793 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6820 u99 99),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7241 u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u121 Z2975 121),(R Z5828 u120 120)⟩,⟨⟨Z455,Z6920,Z455,Z455⟩,⟨Z1535,Z7501,Z1535,Z1535⟩,Z3289,(R (R Z6117 u71 71) u85 85)⟩,⟨⟨(R u110 Z716 110),(R (R Z7029 u111 111) u119 119),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z2224,Z7639,Z2224,Z2224⟩,Z3649,Z6449⟩,⟨⟨Z1096,(R (R Z7123 u71 71) u111 111),Z1096,Z1096⟩,⟨Z2656,(R (R Z7751 u98 98) u108 108),Z2656,Z2656⟩,Z5346,Z6719⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6841 u98 98) u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1357,(R Z7274 u108 108),Z1357,Z1357⟩,Z3096,(R Z5957 u71 71)⟩,⟨⟨Z510,(R Z6957 u119 119),Z510,Z510⟩,⟨(R u91 Z1592 91),(R (R Z7524 u98 98) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z3373,(R Z6158 u71 71)⟩,⟨⟨(R u65 Z866 65),(R Z7049 u71 71),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u110 (R (R Z2376 u102 102) u109 109) 110) u112 112),(R Z7659 u99 99),(R (R u110 (R (R Z2376 u102 102) u109 109) 110) u112 112),(R (R u110 (R (R Z2376 u102 102) u109 109) 110) u112 112)⟩,Z3799,(R Z6508 u108 108)⟩,⟨⟨Z1113,(R (R (R Z7143 u71 71) u99 99) u119 119),Z1113,Z1113⟩,⟨Z2766,(R (R Z7830 u108 108) u119 119),Z2766,Z2766⟩,Z5442,(R (R Z6738 u71 71) u98 98)⟩⟩,⟨⟨⟨(R u100 Z177 100),Z6878,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u91 Z1421 91),(R Z7333 u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z3193,Z6013⟩,⟨⟨(R u80 Z603 80),Z6978,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1735 u36 36),(R Z7566 u119 119),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z3441,(R Z6349 u85 85)⟩,⟨⟨(R u91 Z967 91),(R Z7083 u71 71),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2529 121),(R (R Z7692 u98 98) u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3868,(R Z6558 u98 98)⟩,⟨⟨Z1148,Z7174,Z1148,Z1148⟩,(R Z2830 u39 39),Z5515,(R Z6759 u111 111)⟩⟩,⟨⟨⟨(R u8 Z305 8),(R Z6898 u71 71),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1496,(R Z7358 u98 98),Z1496,Z1496⟩,(R (R Z3263 u111 111) u119 119),(R Z6062 u98 98)⟩,⟨⟨Z677,(R Z6998 u98 98),Z677,Z677⟩,⟨(R (R Z1931 u40 40) u46 46),(R (R (R Z7592 u85 85) u98 98) u111 111),(R (R Z1931 u40 40) u46 46),(R (R Z1931 u40 40) u46 46)⟩,Z3545,(R Z6394 u119 119)⟩,⟨⟨Z1026,(R (R Z7103 u71 71) u85 85),Z1026,Z1026⟩,⟨(R Z2590 u98 98),(R Z7723 u111 111),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z5074,Z6692⟩,⟨⟨(R u8 Z1211 8),(R Z7215 u85 85),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u121 Z2931 121),(R Z5656 u112 112),(R Z6797 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6804 u119 119),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1223,(R (R Z7225 u85 85) u119 119),Z1223,Z1223⟩,(R u121 Z2936 121),(R Z5736 u112 112)⟩,⟨⟨(R u8 Z356 8),(R Z6904 u85 85),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1504,(R Z7380 u108 108),Z1504,Z1504⟩,Z3272,(R Z6082 u111 111)⟩,⟨⟨(R u110 (R u80 Z701 80) 110),(R Z7005 u99 99),(R u110 (R u80 Z701 80) 110),(R u110 (R u80 Z701 80) 110)⟩,⟨(R u121 Z2100 121),(R (R Z7614 u85 85) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3613,(R Z6408 u85 85)⟩,⟨⟨Z1033,(R (R Z7108 u71 71) u98 98),Z1033,Z1033⟩,⟨Z2600,(R Z7728 u119 119),Z2600,Z2600⟩,(R (R Z5174 u112 112) u120 120),Z6700⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6827 u119 119),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7248 u98 98) u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u121 Z2981 121),(R (R Z5849 u112 112) u120 120)⟩,⟨⟨Z482,Z6928,Z482,Z482⟩,⟨Z1551,Z7508,Z1551,Z1551⟩,(R (R Z3316 u112 112) u120 120),(R (R Z6129 u71 71) u98 98)⟩,⟨⟨(R u80 Z753 80),Z7035,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z2233,(R (R Z7645 u98 98) u108 108),Z2233,Z2233⟩,Z3666,(R Z6466 u108 108)⟩,⟨⟨Z1101,(R (R (R Z7128 u71 71) u98 98) u99 99),Z1101,Z1101⟩,⟨(R Z2670 u36 36),(R Z7763 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,(R Z5404 u120 120),(R Z6726 u111 111)⟩⟩,⟨⟨⟨Z88,(R Z6847 u98 98),Z88,Z88⟩,⟨(R u91 Z1381 91),Z7287,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z3103 u108 108),Z5974⟩,⟨⟨(R u91 Z548 91),(R (R Z6964 u85 85) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1621,(R Z7535 u99 99),Z1621,Z1621⟩,Z3382,(R Z6165 u71 71)⟩,⟨⟨Z906,(R Z7056 u71 71),Z906,Z906⟩,⟨Z2383,(R Z7672 u108 108),Z2383,Z2383⟩,Z3820,Z6520⟩,⟨⟨Z1134,(R (R (R Z7156 u71 71) u108 108) u119 119),Z1134,Z1134⟩,Z2778,(R Z5484 u120 120),(R Z6745 u71 71)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z6884 u71 71),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1426 91),Z7340,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u110 Z3201 110),(R Z6021 u119 119)⟩,⟨⟨Z639,(R Z6983 u99 99),Z639,Z639⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z7575 u85 85),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z3449,(R Z6362 u98 98)⟩,⟨⟨(R u91 Z980 91),(R (R Z7090 u71 71) u111 111),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2553,(R (R Z7698 u99 99) u108 108),Z2553,Z2553⟩,Z4953,(R Z6568 u98 98)⟩,⟨⟨Z1169,(R Z7186 u119 119),Z1169,Z1169⟩,Z2863,(R Z5559 u112 112),Z6768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6811 u85 85) u108 108),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1248 u72 72),(R Z7231 u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u121 Z2942 121),Z5751⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z6908 u99 99),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1518,(R Z7490 u85 85),Z1518,Z1518⟩,Z3277,(R Z6093 u119 119)⟩,⟨⟨(R u110 Z707 110),(R (R Z7017 u108 108) u111 111),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u110 Z2150 110),(R Z7629 u85 85),(R u110 Z2150 110),(R u110 Z2150 110)⟩,Z3637,(R (R Z6422 u85 85) u108 108)⟩,⟨⟨Z1039,(R Z7114 u71 71),Z1039,Z1039⟩,⟨(R (R Z2646 u99 99) u119 119),(R Z7732 u119 119),(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,(R Z5187 u120 120),(R Z6710 u119 119)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6832 u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1324,(R Z7254 u98 98),Z1324,Z1324⟩,(R u121 (R u91 Z3029 91) 121),Z5854⟩,⟨⟨Z489,Z6947,Z489,Z489⟩,⟨(R u27 Z1572 27),(R Z7513 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z3325,(R (R Z6133 u71 71) u99 99)⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R Z7040 u71 71) u85 85),(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨Z2242,(R (R Z7650 u98 98) u119 119),Z2242,Z2242⟩,Z3726,Z6482⟩,⟨⟨Z1105,(R (R Z7134 u71 71) u98 98),Z1105,Z1105⟩,⟨(R u100 Z2689 100),(R (R Z7778 u99 99) u108 108),(R u100 Z2689 100),(R u100 Z2689 100)⟩,(R Z5412 u120 120),Z6730⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6864 u108 108) u111 111),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1387 91),(R Z7292 u119 119),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z3132 121),Z5982⟩,⟨⟨(R u91 Z557 91),(R (R Z6969 u85 85) u119 119),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u80 Z1649 80),(R Z7549 u108 108),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z3393,Z6217⟩,⟨⟨Z930,(R (R Z7061 u71 71) u108 108),Z930,Z930⟩,⟨Z2398,(R Z7681 u111 111),Z2398,Z2398⟩,Z3829,(R (R Z6534 u98 98) u99 99)⟩,⟨⟨Z1139,(R (R (R Z7165 u71 71) u111 111) u119 119),Z1139,Z1139⟩,(R (R Z2801 u117 117) u120 120),(R Z5493 u112 112),Z6750⟩⟩,⟨⟨⟨Z247,(R Z6889 u71 71),Z247,Z247⟩,⟨(R u91 Z1430 91),(R Z7346 u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z3211,Z6034⟩,⟨⟨Z644,Z6989,Z644,Z644⟩,⟨(R u37 Z1876 37),(R (R Z7581 u85 85) u108 108),(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z3493,(R Z6374 u108 108)⟩,⟨⟨Z1001,(R Z7094 u71 71),Z1001,Z1001⟩,⟨Z2561,(R (R Z7703 u99 99) u119 119),Z2561,Z2561⟩,Z5021,(R (R Z6594 u99 99) u119 119)⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R Z7205 u98 98),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,Z2870,(R Z5601 u112 112),(R Z6774 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6816 u85 85) u119 119),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z7236 u119 119),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u57 Z2954 57),(R (R Z5819 u112 112) u120 120)⟩,⟨⟨(R u65 Z437 65),Z6914,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1528,(R Z7497 u85 85),Z1528,Z1528⟩,Z3282,(R Z6101 u71 71)⟩,⟨⟨(R u110 (R u80 Z712 80) 110),(R Z7021 u108 108),(R u110 (R u80 Z712 80) 110),(R u110 (R u80 Z712 80) 110)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R Z7634 u99 99),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,Z3644,(R Z6436 u85 85)⟩,⟨⟨Z1067,(R (R Z7118 u71 71) u98 98),Z1067,Z1067⟩,⟨Z2651,(R (R Z7738 u98 98) u99 99),Z2651,Z2651⟩,Z5321,Z6715⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6837 u119 119),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1354,(R Z7261 u99 99),Z1354,Z1354⟩,Z3052,(R Z5870 u120 120)⟩,⟨⟨Z507,(R Z6954 u111 111),Z507,Z507⟩,⟨(R u91 Z1586 91),Z7519,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z3357,(R Z6153 u71 71)⟩,⟨⟨Z830,(R (R Z7044 u71 71) u99 99),Z830,Z830⟩,⟨(R u37 Z2291 37),(R Z7656 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3754,(R Z6494 u98 98)⟩,⟨⟨Z1110,(R (R (R Z7140 u71 71) u99 99) u111 111),Z1110,Z1110⟩,⟨(R u37 Z2710 37),(R Z7827 u108 108),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z5432,(R (R Z6735 u71 71) u85 85)⟩⟩,⟨⟨⟨Z141,(R Z6875 u111 111),Z141,Z141⟩,⟨(R u91 Z1392 91),(R (R Z7322 u85 85) u98 98),(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z3173,(R Z5996 u99 99)⟩,⟨⟨Z593,(R Z6973 u99 99),Z593,Z593⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7561,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z3413,Z6245⟩,⟨⟨Z934,(R (R Z7066 u71 71) u119 119),Z934,Z934⟩,⟨(R Z2408 u39 39),(R Z7687 u119 119),(R Z2408 u39 39),(R Z2408 u39 39)⟩,Z3860,(R (R Z6552 u98 98) u111 111)⟩,⟨⟨(R Z1143 u85 85),(R Z7169 u71 71),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2821,(R Z5505 u120 120),(R Z6754 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z6894 u71 71) u108 108),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1477,(R (R Z7353 u98 98) u99 99),Z1477,Z1477⟩,(R (R Z3258 u111 111) u119 119),(R Z6052 u85 85)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6994 u98 98) u108 108),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u37 Z1911 37),(R (R Z7586 u85 85) u119 119),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z3521,Z6390⟩,⟨⟨Z1018,(R (R (R Z7098 u71 71) u85 85) u99 99),Z1018,Z1018⟩,⟨Z2580,(R Z7715 u108 108),Z2580,Z2580⟩,Z5033,(R (R Z6681 u111 111) u119 119)⟩,⟨⟨(R u8 Z1204 8),Z7211,(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R Z2884 u40 40),(R Z5637 u112 112),Z6794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6822 u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7243 u111 111),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u121 Z2976 121),Z5829⟩,⟨⟨Z459,(R Z6922 u98 98),Z459,Z459⟩,⟨Z1538,(R Z7502 u98 98),Z1538,Z1538⟩,Z3294,(R (R Z6118 u71 71) u85 85)⟩,⟨⟨(R u110 Z717 110),(R Z7030 u111 111),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z2226,Z7640,Z2226,Z2226⟩,Z3651,(R Z6454 u98 98)⟩,⟨⟨Z1097,(R Z7124 u71 71),Z1097,Z1097⟩,⟨Z2658,(R (R (R Z7752 u98 98) u108 108) u119 119),Z2658,Z2658⟩,(R Z5369 u120 120),Z6720⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6843 u98 98) u111 111),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1358,(R Z7275 u108 108),Z1358,Z1358⟩,(R Z3099 u108 108),Z5961⟩,⟨⟨Z511,Z6958,Z511,Z511⟩,⟨(R u91 Z1596 91),(R (R Z7526 u98 98) u111 111),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z3375,(R Z6160 u71 71)⟩,⟨⟨(R u65 Z872 65),(R Z7050 u71 71),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R u110 (R (R Z2377 u102 102) u109 109) 110) u112 112),(R (R Z7668 u108 108) u111 111),(R (R u110 (R (R Z2377 u102 102) u109 109) 110) u112 112),(R (R u110 (R (R Z2377 u102 102) u109 109) 110) u112 112)⟩,Z3810,(R Z6513 u111 111)⟩,⟨⟨Z1114,(R (R Z7144 u71 71) u99 99),Z1114,Z1114⟩,⟨Z2774,(R Z7843 u111 111),Z2774,Z2774⟩,Z5448,(R (R Z6739 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z6879 u119 119),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u91 Z1422 91),(R Z7334 u99 99),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u110 Z3194 110),Z6014⟩,⟨⟨Z605,Z6979,Z605,Z605⟩,⟨(R Z1736 u36 36),(R Z7567 u85 85),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z3443,(R Z6350 u85 85)⟩,⟨⟨(R u91 Z971 91),(R Z7084 u71 71),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2541,(R Z7693 u98 98),Z2541,Z2541⟩,Z3875,(R Z6560 u98 98)⟩,⟨⟨Z1151,Z7176,Z1151,Z1151⟩,(R Z2831 u39 39),Z5524,Z6761⟩⟩,⟨⟨⟨(R u8 Z306 8),(R (R Z6899 u71 71) u119 119),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R Z1498 u85 85),(R Z7359 u98 98),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z3264,(R Z6066 u99 99)⟩,⟨⟨Z679,(R (R Z6999 u98 98) u119 119),Z679,Z679⟩,⟨(R u57 Z2070 57),(R (R (R Z7595 u85 85) u98 98) u119 119),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3598,Z6400⟩,⟨⟨Z1027,(R (R Z7104 u71 71) u85 85),Z1027,Z1027⟩,⟨(R Z2591 u98 98),(R Z7724 u111 111),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z5088,(R Z6693 u119 119)⟩,⟨⟨(R u8 Z1213 8),(R Z7216 u85 85),(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R u121 Z2932 121),(R Z5680 u112 112),(R Z6799 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6806 u85 85),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1229,Z7227,Z1229,Z1229⟩,(R u121 Z2937 121),(R Z5737 u112 112)⟩,⟨⟨(R u8 Z359 8),Z6905,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1506,(R Z7388 u111 111),Z1506,Z1506⟩,Z3273,(R Z6084 u111 111)⟩,⟨⟨Z703,(R Z7006 u99 99),Z703,Z703⟩,⟨(R u121 Z2106 121),(R (R Z7615 u85 85) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3632,(R (R Z6410 u85 85) u98 98)⟩,⟨⟨Z1034,(R (R Z7109 u71 71) u99 99),Z1034,Z1034⟩,⟨(R (R Z2641 u99 99) u119 119),Z7729,(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,(R Z5175 u112 112),(R Z6701 u119 119)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6828,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7250 u98 98) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u121 Z2982 121),(R Z5850 u112 112)⟩,⟨⟨Z484,Z6929,Z484,Z484⟩,⟨Z1552,Z7509,Z1552,Z1552⟩,Z3317,(R (R Z6130 u71 71) u98 98)⟩,⟨⟨(R (R Z776 u71 71) u111 111),(R Z7036 u119 119),(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨Z2235,(R (R Z7647 u98 98) u111 111),Z2235,Z2235⟩,Z3668,(R Z6474 u111 111)⟩,⟨⟨Z1102,(R (R (R Z7130 u71 71) u98 98) u108 108),Z1102,Z1102⟩,⟨(R Z2673 u36 36),(R (R Z7764 u98 98) u119 119),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z5405,Z6727⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6853 u99 99),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1383 91),(R Z7288 u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u57 Z3111 57),Z5976⟩,⟨⟨(R u91 Z550 91),(R (R Z6966 u85 85) u111 111),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u80 Z1640 80),(R Z7536 u99 99),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z3384,(R Z6194 u98 98)⟩,⟨⟨Z908,(R Z7057 u71 71),Z908,Z908⟩,⟨Z2385,(R Z7678 u111 111),Z2385,Z2385⟩,Z3821,(R Z6525 u119 119)⟩,⟨⟨Z1135,(R (R Z7157 u71 71) u108 108),Z1135,Z1135⟩,Z2779,(R Z5488 u112 112),(R (R Z6746 u71 71) u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6885 u71 71),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1427 91),(R Z7341 u119 119),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u110 Z3203 110),(R Z6022 u119 119)⟩,⟨⟨Z640,(R Z6985 u108 108),Z640,Z640⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z7576 u85 85) u119 119),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,Z3488,(R Z6364 u98 98)⟩,⟨⟨(R u91 Z982 91),(R Z7091 u71 71),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2554,(R (R Z7700 u99 99) u111 111),Z2554,Z2554⟩,Z4960,(R (R Z6576 u99 99) u108 108)⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R Z7202 u85 85),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2864,(R Z5562 u120 120),(R Z6769 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6813 u85 85) u111 111),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1249 u120 120),(R Z7233 u111 111),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u121 Z2943 121),(R Z5789 u112 112)⟩,⟨⟨(R u1 Z411 1),(R Z6910 u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1521,(R (R Z7491 u85 85) u98 98),Z1521,Z1521⟩,Z3278,(R Z6094 u119 119)⟩,⟨⟨(R u80 Z709 80),(R Z7018 u108 108),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u110 Z2162 110),(R (R Z7630 u85 85) u119 119),(R u110 Z2162 110),(R u110 Z2162 110)⟩,Z3639,(R (R Z6429 u85 85) u111 111)⟩,⟨⟨Z1063,(R Z7115 u71 71),Z1063,Z1063⟩,⟨Z2647,(R (R (R Z7734 u98 98) u99 99) u108 108),Z2647,Z2647⟩,(R Z5189 u120 120),(R Z6712 u119 119)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6834 u111 111),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1347,(R (R Z7255 u98 98) u119 119),Z1347,Z1347⟩,(R u121 (R u91 Z3038 91) 121),(R Z5857 u120 120)⟩,⟨⟨Z500,(R Z6949 u98 98),Z500,Z500⟩,⟨(R u91 Z1580 91),(R Z7515 u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z3326,(R (R Z6142 u71 71) u108 108)⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R Z7041 u71 71),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R Z2244 u36 36),(R Z7651 u98 98),(R Z2244 u36 36),(R Z2244 u36 36)⟩,Z3729,Z6484⟩,⟨⟨Z1107,(R (R (R Z7135 u71 71) u98 98) u119 119),Z1107,Z1107⟩,⟨(R u100 Z2693 100),(R (R Z7779 u99 99) u108 108),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z5423,(R Z6731 u71 71)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6866 u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1389 91),(R Z7310 u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z3138 121),Z5986⟩,⟨⟨Z565,(R Z6970 u85 85),Z565,Z565⟩,⟨(R u80 Z1652 80),(R (R Z7550 u108 108) u119 119),(R u80 Z1652 80),(R u80 Z1652 80)⟩,Z3394,Z6222⟩,⟨⟨Z931,(R (R Z7063 u71 71) u111 111),Z931,Z931⟩,⟨(R Z2403 u39 39),Z7682,(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3830,(R (R Z6536 u98 98) u99 99)⟩,⟨⟨Z1140,(R (R Z7166 u71 71) u111 111),Z1140,Z1140⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z5495 u120 120),(R Z6751 u85 85)⟩⟩,⟨⟨⟨(R u8 Z261 8),(R Z6890 u71 71),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1447,(R Z7348 u111 111),Z1447,Z1447⟩,Z3219,Z6038⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z6990 u119 119),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u37 Z1883 37),(R (R Z7583 u85 85) u111 111),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3495,(R Z6384 u111 111)⟩,⟨⟨Z1002,(R (R Z7095 u71 71) u85 85),Z1002,Z1002⟩,⟨Z2568,(R Z7704 u99 99),Z2568,Z2568⟩,(R Z5022 u112 112),(R Z6642 u108 108)⟩,⟨⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R Z7206 u99 99),(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,Z2872,(R Z5625 u112 112),Z6776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z7237,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u121 Z2973 121),(R Z5820 u112 112)⟩,⟨⟨(R u65 Z441 65),(R Z6915 u119 119),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1530,(R Z7498 u85 85),Z1530,Z1530⟩,Z3283,(R Z6105 u71 71)⟩,⟨⟨(R u110 (R u80 Z713 80) 110),(R Z7027 u111 111),(R u110 (R u80 Z713 80) 110),(R u110 (R u80 Z713 80) 110)⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z7636 u108 108),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,Z3645,(R (R Z6441 u85 85) u119 119)⟩,⟨⟨Z1068,(R (R Z7119 u71 71) u99 99),Z1068,Z1068⟩,⟨Z2652,(R (R (R Z7739 u98 98) u99 99) u119 119),Z2652,Z2652⟩,Z5329,Z6717⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6838,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1355,(R Z7262 u99 99),Z1355,Z1355⟩,Z3069,(R Z5946 u119 119)⟩,⟨⟨Z508,Z6955,Z508,Z508⟩,⟨(R u91 Z1590 91),Z7521,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z3359,(R Z6154 u71 71)⟩,⟨⟨(R u1 Z836 1),(R (R Z7046 u71 71) u108 108),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z2299 u46 46),(R Z7657 u99 99),(R Z2299 u46 46),(R Z2299 u46 46)⟩,Z3756,(R Z6497 u99 99)⟩,⟨⟨Z1111,(R (R Z7141 u71 71) u99 99),Z1111,Z1111⟩,⟨(R u37 Z2716 37),(R (R Z7828 u108 108) u119 119),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z5437,(R Z6736 u71 71)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z6876 u111 111) u119 119),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u91 Z1393 91),(R (R Z7325 u85 85) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u110 Z3187 110),(R Z6004 u108 108)⟩,⟨⟨(R u80 Z596 80),(R Z6975 u108 108),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1733 u36 36),(R Z7562 u119 119),(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z3415,Z6246⟩,⟨⟨Z935,(R Z7067 u71 71),Z935,Z935⟩,⟨Z2441,(R (R Z7688 u98 98) u99 99),Z2441,Z2441⟩,Z3861,(R Z6554 u98 98)⟩,⟨⟨(R Z1144 u85 85),(R (R Z7170 u71 71) u119 119),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R Z2827 u39 39),Z5507,(R Z6755 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z6896 u71 71) u111 111),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1494 u85 85),(R (R Z7355 u98 98) u108 108),(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R Z3259 u119 119),Z6054⟩,⟨⟨Z671,(R (R Z6996 u98 98) u111 111),Z671,Z671⟩,⟨(R u37 Z1912 37),(R (R (R Z7588 u85 85) u98 98) u99 99),(R u37 Z1912 37),(R u37 Z1912 37)⟩,Z3524,Z6392⟩,⟨⟨Z1021,(R (R (R Z7100 u71 71) u85 85) u108 108),Z1021,Z1021⟩,⟨Z2585,(R (R Z7716 u108 108) u119 119),Z2585,Z2585⟩,(R Z5039 u112 112),(R (R Z6682 u111 111) u119 119)⟩,⟨⟨(R u8 Z1207 8),Z7212,(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u57 Z2929 57),(R Z5649 u120 120),Z6795⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z6824 u111 111),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7244,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u121 Z2978 121),(R Z5842 u112 112)⟩,⟨⟨Z465,(R Z6923 u99 99),Z465,Z465⟩,⟨Z1539,(R Z7503 u99 99),Z1539,Z1539⟩,Z3303,(R Z6121 u71 71)⟩,⟨⟨Z724,Z7031,Z724,Z724⟩,⟨Z2227,(R Z7641 u119 119),Z2227,Z2227⟩,Z3661,(R Z6456 u98 98)⟩,⟨⟨Z1098,(R Z7125 u71 71),Z1098,Z1098⟩,⟨Z2660,(R (R Z7759 u98 98) u111 111),Z2660,Z2660⟩,Z5392,(R Z6721 u98 98)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6844 u98 98),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1378 91),(R (R Z7276 u108 108) u119 119),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z3100,Z5962⟩,⟨⟨(R u27 Z528 27),(R Z6959 u85 85),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1597 91),(R Z7527 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z3376,(R (R Z6161 u71 71) u119 119)⟩,⟨⟨Z883,(R (R Z7051 u71 71) u119 119),Z883,Z883⟩,⟨(R (R u110 (R Z2378 u109 109) 110) u112 112),(R Z7669 u108 108),(R (R u110 (R Z2378 u109 109) 110) u112 112),(R (R u110 (R Z2378 u109 109) 110) u112 112)⟩,Z3811,(R Z6514 u111 111)⟩,⟨⟨Z1115,(R (R (R Z7153 u71 71) u108 108) u111 111),Z1115,Z1115⟩,⟨Z2775,(R (R Z7846 u111 111) u119 119),Z2775,Z2775⟩,Z5458,(R (R Z6741 u71 71) u108 108)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z6880,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u91 Z1423 91),(R Z7336 u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u110 Z3196 110),Z6016⟩,⟨⟨(R u80 Z608 80),(R Z6980 u119 119),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1737,(R (R Z7568 u85 85) u98 98),Z1737,Z1737⟩,Z3445,Z6354⟩,⟨⟨(R u91 Z973 91),(R (R Z7085 u71 71) u98 98),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2542,(R Z7694 u98 98),Z2542,Z2542⟩,Z3883,(R (R Z6561 u98 98) u119 119)⟩,⟨⟨Z1152,(R Z7178 u98 98),Z1152,Z1152⟩,(R Z2832 u39 39),(R Z5525 u112 112),(R Z6762 u119 119)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z6900 u71 71),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1499 u85 85),(R (R Z7360 u98 98) u119 119),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z3269,(R Z6068 u99 99)⟩,⟨⟨Z688,(R Z7000 u98 98),Z688,Z688⟩,⟨(R u57 Z2076 57),(R (R (R Z7598 u85 85) u99 99) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3601,(R Z6402 u85 85)⟩,⟨⟨Z1028,(R (R (R Z7105 u71 71) u85 85) u119 119),Z1028,Z1028⟩,⟨(R Z2592 u98 98),(R (R Z7725 u111 111) u119 119),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z5107,(R Z6694 u119 119)⟩,⟨⟨(R u8 Z1218 8),(R (R Z7217 u85 85) u98 98),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u121 Z2933 121),(R Z5691 u112 112),(R Z6801 u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18370 ok18370)
