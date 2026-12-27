import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s32259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 57349) (lf 57349)) (node (lf 3154452519) (lf 9150485864056349065240) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 9298239993616737894484) (lf 876635) (lf 876635)) (node (lf 62129722712165) (lf 8707556835206096961550) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 3288604687) (lf 3277149) (lf 3288604687) (lf 3288604687)) (node (lf 26941189365801) (lf 8855446047466539712540) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785941) (lf 1112477078420455438) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084186161) (lf 8117288049742616723476) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 85232590957988797898440714) (lf 900827138327379996) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515577) (lf 9150548923247225389096) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 1062947930162167856) (lf 123709890978005) (lf 123709890978005)) (node (lf 2039929) (lf 8781388857392947822624) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031887) (lf 954870336271843392) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 9298276001523035996206) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 6493992581253686394892) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808609) (lf 8781641067768174051376) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630618117) (lf 3473717) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606218145828) (lf 756690502258327580) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 893005) (lf 9372026976508780085344) (lf 893005) (lf 893005)) (node (lf 139104396091621) (lf 738668411193950222) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645491191848) (lf 9372080982320913285148) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1108003719927611542) (lf 1112519959374577678) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753663525040) (lf 9445525680646158417940) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 51129237069845) (lf 1144021518340046878) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711688377) (lf 1080959575597105196) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 1112519964609069148) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816747) (lf 891800694129475616) (lf 17114816747) (lf 17114816747))) (node (node (lf 4362346527) (lf 1080973874818842696) (lf 4362346527) (lf 4362346527)) (node (lf 12953526433) (lf 8265096213702441074752) (lf 12953526433) (lf 12953526433)) (node (lf 1099008066820260004) (lf 9445525676248111906828) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002337) (lf 120953259130948) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 13356032135) (lf 13356032135)) (node (lf 15704899746) (lf 1008892084880769052) (lf 15704899746) (lf 15704899746)) (node (lf 647183) (lf 639588120886624268) (lf 647183) (lf 647183)) (node (lf 69826438324327) (lf 1062927584633323534) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954848893111279762) (lf 3473785) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1466515) (lf 954855485616783400) (lf 1466515) (lf 1466515)) (node (lf 8120868889) (lf 98417028661280) (lf 8120868889) (lf 8120868889)) (node (lf 1859763) (lf 1153002877058088980) (lf 1859763) (lf 1859763))) (node (node (lf 121506572230805) (lf 109964249595948) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980123835) (lf 1026937269984591916) (lf 16980123835) (lf 16980123835)) (node (lf 9371954918370892693662) (lf 5903624713299868942348) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980599005) (lf 8117360116132747804708) (lf 16980599005) (lf 16980599005))) (node (node (lf 123708011454617) (lf 1080981571400237142) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042054213) (lf 8855392028460266979400) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273498665) (lf 8707854071681992327180) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506746634698944) (lf 1153042459476688988) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1278093) (lf 3244363) (lf 1278093) (lf 1278093)) (node (lf 11879702671) (lf 8265006121918684200988) (lf 11879702671) (lf 11879702671)) (node (lf 794697) (lf 891811141905858572) (lf 794697) (lf 794697)) (node (lf 9372026984762365821102) (lf 1062927584633618446) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429642887) (lf 878300893584719896) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123072213014) (lf 9150449844055423057960) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846151899) (lf 135800692441124) (lf 16846151899) (lf 16846151899)) (node (lf 16712114357) (lf 8781442897289941483546) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454287) (lf 900827139937992756) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592303) (lf 1135033558256893996) (lf 4362592303) (lf 4362592303)) (node (lf 794657) (lf 8117261023746805940236) (lf 794657) (lf 794657)) (node (lf 141304358887647) (lf 1153011673151111204) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 29140078370853) (lf 1117018065000661092) (lf 29140078370853) (lf 29140078370853)) (node (lf 4899528773) (lf 9372026963314640552008) (lf 4899528773) (lf 4899528773)) (node (lf 66527500509225) (lf 6493920524759159963662) (lf 66527500509225) (lf 66527500509225)) (lf 3162383)))) (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 8265105198911463276568) (lf 11745435815) (lf 11745435815)) (node (lf 1794253) (lf 9372081013107238862932) (lf 1794253) (lf 1794253)) (node (lf 68726792478765) (lf 6493974567954688507918) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 270349) (lf 3277151) (lf 270349) (lf 270349)) (node (lf 35737416622121) (lf 8486529180390187106332) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653364884) (lf 1112485874513608718) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584161841) (lf 8781370836397368541204) (lf 7584161841) (lf 7584161841))) (node (node (lf 102814874558611) (lf 1026927927893983260) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639541) (lf 8486529186987256873000) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218653) (lf 1153057306105086000) (lf 139103322218653) (lf 139103322218653)) (node (lf 140754200477940) (lf 8191147090228696973344) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 7010483411371519295630) (lf 1026927930309902400) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11806492703664705568816) (lf 9298059835337991585850) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 59930430971973) (lf 8191093036038052151308) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023611969) (lf 8781650074967428808752) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 10920940896786848227364) (lf 7822176177757792567324) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 5167947789) (lf 8855473108646722584676) (lf 5167947789) (lf 5167947789)) (node (lf 9298240007368016167116) (lf 792711604306575374) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801187861) (lf 3211631) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607913) (lf 1144001175226777630) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839167561) (lf 806241100255068180) (lf 5839167561) (lf 5839167561)) (node (lf 2023669) (lf 1062930883168206868) (lf 2023669) (lf 2023669))) (node (node (lf 51129505521677) (lf 900827139132686376) (lf 51129505521677) (lf 51129505521677)) (node (lf 9150449853405299277976) (lf 1135009369000722476) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664121374) (lf 5903597691702104670220) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9372081034554964132026) (lf 990879885931806752) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6509830173) (lf 963886881576763476) (lf 6509830173) (lf 6509830173)) (node (lf 17248559265) (lf 9298167925027583557696) (lf 17248559265) (lf 17248559265)) (node (lf 108203214782563847118798886) (lf 76972793823244) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358904001) (lf 1071978764487606340) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13490266265) (lf 3195205) (lf 13490266265) (lf 13490266265)) (node (lf 26941055082509) (lf 1144000075715149852) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 806229005090111500) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567638062) (lf 8707754993589701623822) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 1134999473395957800) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8120770585) (lf 990890335050367008) (lf 8120770585) (lf 8120770585)) (node (lf 8121131109) (lf 720660607338283034) (lf 8121131109) (lf 8121131109))) (node (node (lf 88521223348365) (lf 131954482479148) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953493661) (lf 1144030862041055276) (lf 12953493661) (lf 12953493661)) (node (lf 6510338141) (lf 7305577262904345001996) (lf 6510338141) (lf 6510338141)) (node (lf 17249050861) (lf 8781442902787499622436) (lf 17249050861) (lf 17249050861))) (node (node (lf 1008911880453079196) (lf 1026943873429831776) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115943859833552900) (lf 8855401035659521736776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500755017) (lf 8707863078881247084556) (lf 66527500755017) (lf 66527500755017)) (lf 3227907))) (node (node (node (lf 13691486349) (lf 3178833) (lf 13691486349) (lf 13691486349)) (node (lf 105015240155279) (lf 8486403079600620503068) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 999897532962947084) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 9445795893325266255886) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330428900450345598996) (lf 1008913529116033048) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515671) (lf 8486403086197690269736) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 135800692736036) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 1062934181703090202) (lf 16443547861) (lf 16443547861))) (node (node (lf 86441664369572614550798358) (lf 1035935128759353396) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341791) (lf 9150422825756193669166) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212065) (lf 8781343810401557757964) (lf 123710025212065) (lf 123710025212065)) (node (lf 140203773386943) (lf 96764003123248) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274378863047984037892) (lf 1117019164512288870) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028807) (lf 9371909876321398472788) (lf 7047028807) (lf 7047028807)) (node (lf 1925227) (lf 8191020979543525720078) (lf 1925227) (lf 1925227)) (lf 3227925)))) (node (node (node (node (lf 1335431) (lf 3522857) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 9150593950447406153752) (lf 15503515811) (lf 15503515811)) (node (lf 1925327) (lf 9150621006130030886998) (lf 1925327) (lf 1925327)) (node (lf 68726792429613) (lf 8191075022739054264334) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 8855473069064303984668) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 891811142040076302) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 738671709728833556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 981886983952629915) (lf 1135014318951071772) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639529) (lf 9150620980841263448104) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344028) (lf 16576741444) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140754200477880) (lf 9445525687243228184608) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8191210140627843072142) (lf 1135014321366990912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806492703664302850080) (lf 8855392020763685584954) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 107598678076773038304280612) (lf 9445471633052583362572) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889525345) (lf 1153018270220877872) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1171591) (lf 3359035) (lf 1171591) (lf 1171591)) (node (lf 101716705222821) (lf 8855193845887406506012) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906611405) (lf 9298240003512342544486) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413930598604) (lf 792711606722494478) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 83418980840616371454885892) (lf 3457393) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1080969475564880040) (lf 8412670147600688250910) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8120967255) (lf 806232304564568090) (lf 8120967255) (lf 8120967255)) (node (lf 2007219) (lf 8781541973183208931348) (lf 2007219) (lf 2007219))) (node (node (lf 10478164982626875817996) (lf 1026927928699289640) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564859) (lf 1116998268757737516) (lf 1564859) (lf 1564859)) (node (lf 140202833862815) (lf 7305550241306580729868) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492573) (lf 999887085186564128) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521357631641) (lf 1035944475614822484) (lf 88521357631641) (lf 88521357631641)) (node (lf 9445602264933327044768) (lf 9298239982621621616704) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1108016365720846534) (lf 8117459182130410602508) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304224751809) (lf 140746079141956) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 109962438312070) (lf 3342661) (lf 109962438312070) (lf 109962438312070)) (node (lf 1433647) (lf 9150368772665060474908) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 806234502648332300) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 990869990327156750) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893331) (lf 3473789) (lf 10268893331) (lf 10268893331)) (node (lf 12148056213) (lf 8412499016312405999656) (lf 12148056213) (lf 12148056213)) (node (lf 6376104027) (lf 1062947929088426016) (lf 6376104027) (lf 6376104027)) (node (lf 8389566549) (lf 8781370839695903424538) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506840682637) (lf 878300895061114926) (lf 121506840682637) (lf 121506840682637)) (node (lf 105565599989916) (lf 1035951066443415596) (lf 105565599989916) (lf 105565599989916)) (node (lf 8657838175) (lf 8707529812508821061644) (lf 8657838175) (lf 8657838175)) (node (lf 16980549853) (lf 8117459195324550135844) (lf 16980549853) (lf 16980549853))) (node (node (lf 2617548835) (lf 1080987068958376032) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 9150593976835685220424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227529) (lf 1071933684510949388) (lf 62129454227529) (lf 62129454227529)) (lf 3547567))) (node (node (node (lf 95668115988614) (lf 3293521) (lf 95668115988614) (lf 95668115988614)) (node (lf 16040452263) (lf 8265096193911231774748) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 1062947927746248716) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202601) (lf 8117261028144852451348) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12416393365) (lf 1116999920173121560) (lf 12416393365) (lf 12416393365)) (node (lf 1466519) (lf 8265096200508301541416) (lf 1466519) (lf 1466519)) (node (lf 53332555767837) (lf 891811144321777712) (lf 53332555767837) (lf 53332555767837)) (node (lf 991351) (lf 9445723842328297963546) (lf 991351) (lf 991351))) (node (node (lf 105014166282395) (lf 1144021519816441908) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575611) (lf 8265096203806836424750) (lf 12953575611) (lf 12953575611)) (node (lf 123709958095008) (lf 720652910756888588) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445881518900173848766) (lf 8117459201921619902512) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125906229436579) (lf 1135039060579942512) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 9298167936022699835476) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 9445399576558056931342) (lf 16040960235) (lf 16040960235)) (lf 3490073)))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 8264852999531353325596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398220994) (lf 9298185957018279116896) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 110016824881924623630434348) (lf 9445453619753585475598) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10403111059) (lf 3539303) (lf 10403111059) (lf 10403111059)) (node (lf 7583703085) (lf 9298239962830412316700) (lf 7583703085) (lf 7583703085)) (node (lf 118211661586583) (lf 98415820996622) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153054011731837104) (lf 8191147083631627206676) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18143888236565) (lf 900827138461597726) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622745) (lf 9298275998224501112872) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 135805658841156) (lf 1826911) (lf 1826911)) (node (lf 17114833147) (lf 87967910101024) (lf 17114833147) (lf 17114833147))) (node (node (lf 2214846493) (lf 1008916280780783688) (lf 2214846493) (lf 2214846493)) (node (lf 106115691323553) (lf 9298239979323086733370) (lf 106115691323553) (lf 106115691323553)) (node (lf 134156258156770) (lf 8191147079233580695564) (lf 134156258156770) (lf 134156258156770)) (node (lf 70926621089857) (lf 108858631045188) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 10134610055) (lf 10134610055)) (node (lf 828759099802173604) (lf 783712100156801052) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695823) (lf 9372081028500401651824) (lf 1695823) (lf 1695823)) (node (lf 69826572574827) (lf 891790796243107854) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108525703317) (lf 3375481) (lf 117108525703317) (lf 117108525703317)) (node (lf 417811) (lf 9298167906335885885470) (lf 417811) (lf 417811)) (node (lf 8120885273) (lf 806234503990509600) (lf 8120885273) (lf 8120885273)) (node (lf 2056419) (lf 9445723839029763080212) (lf 2056419) (lf 2056419))) (node (node (lf 10805813403) (lf 1135014319756378152) (lf 10805813403) (lf 10805813403)) (node (lf 2056379) (lf 1008916274136809516) (lf 2056379) (lf 2056379)) (node (lf 9371954918371161194702) (lf 8707502790911056789516) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 14020088513050675347548) (lf 1062937480238268448) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123708011454623) (lf 1144030866671910996) (lf 123708011454623) (lf 123708011454623)) (node (lf 811075) (lf 9372081002112122585152) (lf 811075) (lf 811075)) (node (lf 9076870067985174806694) (lf 8781541968785162420236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303419248833) (lf 1062958370959196230) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 221195) (lf 3260743) (lf 221195) (lf 221195)) (node (lf 91277957943850287122137102) (lf 8855274910680699322396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040714383) (lf 76970377764876) (lf 16040714383) (lf 16040714383)) (node (lf 140203773452463) (lf 999877189581914126) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 3408255) (lf 10671546515) (lf 10671546515)) (node (lf 516153) (lf 7822257249148155150376) (lf 516153) (lf 516153)) (node (lf 14832853203) (lf 1153019921635999776) (lf 14832853203) (lf 14832853203)) (node (lf 7852433461) (lf 792718201376342042) (lf 7852433461) (lf 7852433461))) (node (node (lf 14832345237) (lf 1116999921649516590) (lf 14832345237) (lf 14832345237)) (node (lf 138550948823196) (lf 1144037459110920236) (lf 138550948823196) (lf 138550948823196)) (node (lf 6510321697) (lf 6051225687487578062860) (lf 6510321697) (lf 6510321697)) (node (lf 70927023726687) (lf 8781641061171104284708) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1368227) (lf 1035953271707844708) (lf 1368227) (lf 1368227)) (node (lf 8486430125394151096454) (lf 8855473093253559795784) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139051561) (lf 9445804899425009385484) (lf 57731139051561) (lf 57731139051561)) (lf 3244301))) (node (node (node (lf 927837191354310790) (lf 3277145) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131403384938639) (lf 9298113862040845713436) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241820741) (lf 1153019920293822476) (lf 6241820741) (lf 6241820741)) (node (lf 70926084186217) (lf 6051252713483388846100) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 32437673631771) (lf 878297595318222876) (lf 32437673631771) (lf 32437673631771)) (node (lf 1368215) (lf 9150539916047970631720) (lf 1368215) (lf 1368215)) (node (lf 105180088500219139439820828) (lf 999897535378866224) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2040055) (lf 8117306070738196004896) (lf 2040055) (lf 2040055))) (node (node (lf 105014166282383) (lf 1080971125435793466) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325103) (lf 9298167915131978907694) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 720652913172807692) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841393) (lf 9445624775231123537968) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1026919682362613922) (lf 1144052856904466556) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 745549) (lf 8855473099850629562452) (lf 745549) (lf 745549)) (node (lf 1958123) (lf 693632412504244238) (lf 1958123) (lf 1958123)) (lf 3277083))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 90117) (lf 90117)) (node (lf 6912548903) (lf 7896161310237346398232) (lf 6912548903) (lf 6912548903)) (node (lf 99740291233317385855844362) (lf 9372026969911710318676) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 68727060930667) (lf 8781343811501069385742) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 270351) (lf 3342685) (lf 270351) (lf 270351)) (node (lf 35737416622125) (lf 9150593952646429409308) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206549) (lf 806234502782550030) (lf 134705007206549) (lf 134705007206549)) (node (lf 7584194609) (lf 8191075026037589147668) (lf 7584194609) (lf 7584194609))) (node (node (lf 85232590957989897410068490) (lf 954870333855924252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543157) (lf 8855446054063609479208) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 1112518862144634928) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658034793) (lf 792721499911225376) (lf 8658034793) (lf 8658034793))) (node (node (lf 122606218076303) (lf 963877535526600768) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 8265006135112823734324) (lf 17114325151) (lf 17114325151)) (node (lf 8634112179769926238370) (lf 738667309266403340) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808577) (lf 9445723854422925869104) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2483200005) (lf 3506485) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331929636) (lf 6420223628153316507676) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 630797) (lf 9298276029010826690656) (lf 630797) (lf 630797)) (node (lf 132507057823949) (lf 8707601871202370748430) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 29139004497941) (lf 3244397) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783081) (lf 6420223629252828135454) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553853078) (lf 1153057303823384590) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007733) (lf 891794094777991188) (lf 1007733) (lf 1007733))) (node (node (lf 51129237069837) (lf 107213658357800) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416524441) (lf 1116988373152940076) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 135804585050206) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816731) (lf 8707755003485306273824) (lf 17114816731) (lf 17114816731))) (node (node (lf 2214830105) (lf 1117002671837872200) (lf 2214830105) (lf 2214830105)) (node (lf 17248559289) (lf 8412670166292385923136) (lf 17248559289) (lf 17248559289)) (node (lf 134156258156708) (lf 891789696731480076) (lf 134156258156708) (lf 134156258156708)) (node (lf 141304359002305) (lf 1062970465587003460) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11342651527) (lf 3522881) (lf 11342651527) (lf 11342651527)) (node (lf 15704998062) (lf 1035913683047645212) (lf 15704998062) (lf 15704998062)) (node (lf 6375989319) (lf 1112467182681440268) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 1071934784022282254) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087250813074) (lf 3539321) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482805) (lf 1008898681950535720) (lf 1482805) (lf 1482805)) (node (lf 8120967241) (lf 135800424005664) (lf 8120967241) (lf 8120967241)) (node (lf 1728691) (lf 8781713109969049321492) (lf 1728691) (lf 1728691))) (node (node (lf 10537361549) (lf 123158389325868) (lf 10537361549) (lf 10537361549)) (node (lf 12550840477) (lf 1035944469373550636) (lf 12550840477) (lf 12550840477)) (node (lf 9371950412022486253726) (lf 6051198665889813790732) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224719069) (lf 8191147092427720228900) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 864779649745649816) (lf 1117010368419266646) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 97926681115943860034904130) (lf 9371900862525073948744) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 66528037642343) (lf 8781641047976964751372) (lf 66528037642343) (lf 66528037642343)) (node (lf 9482770504547611443392) (lf 1153052355081388136) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13691486349) (lf 3260747) (lf 13691486349) (lf 13691486349)) (node (lf 16040468655) (lf 7822320292945868685340) (lf 16040468655) (lf 16040468655)) (node (lf 925769) (lf 1112497969007476748) (lf 925769) (lf 925769)) (node (lf 9372026984762097385646) (lf 1071934784022577166) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7895918115861830975622) (lf 878304192119652376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515699) (lf 9371810772940340330536) (lf 1515699) (lf 1515699)) (node (lf 14967070875) (lf 1112497970618089508) (lf 14967070875) (lf 14967070875)) (node (lf 16980549861) (lf 9445525683944693301274) (lf 16980549861) (lf 16980549861))) (node (node (lf 52229017165851) (lf 954870335466537012) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592287) (lf 1135043453861691436) (lf 4362592287) (lf 4362592287)) (node (lf 8657838113) (lf 8191048000041778364428) (lf 8657838113) (lf 8657838113)) (node (lf 141304358887615) (lf 891809487940780080) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528357437477) (lf 1135032463510175844) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 8265105231896812109908) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205487820872) (lf 666610814739972110) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326223)))) (node (node (node (node (lf 548871) (lf 3375401) (lf 548871) (lf 548871)) (node (lf 11342766215) (lf 9150548914451132366872) (lf 11342766215) (lf 11342766215)) (node (lf 1925325) (lf 8855446079352376918102) (lf 1925325) (lf 1925325)) (node (lf 68727060930661) (lf 720654010268516366) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 401421) (lf 3293535) (lf 401421) (lf 401421)) (node (lf 3288719401) (lf 8855464061865049227292) (lf 3288719401) (lf 3288719401)) (node (lf 134154714497172) (lf 98415820701710) (lf 134154714497172) (lf 134154714497172)) (node (lf 8657969201) (lf 6493992585651732906004) (lf 8657969201) (lf 8657969201))) (node (node (lf 102815008776339) (lf 1035935127148740636) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543145) (lf 8855464068462118993960) (lf 4362543145) (lf 4362543145)) (node (lf 139103053717661) (lf 135802974158916) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284664) (lf 792721502327144480) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8191075032088930599054) (lf 1035935129564659776) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11806492703664705568800) (lf 7896161328929044070458) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 59930430971941) (lf 738667311682322444) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889590897) (lf 9445732861622180626480) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4764852231) (lf 3473719) (lf 4764852231) (lf 4764852231)) (node (lf 97318121824421) (lf 8264898035527627112476) (lf 97318121824421) (lf 97318121824421)) (node (lf 7315628109) (lf 9150621013826612281444) (lf 7315628109) (lf 7315628109)) (node (lf 1135039063399416036) (lf 7305703364793423233038) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 83417800140907063963435012) (lf 3244399) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105564995961000) (lf 9297942726354516951070) (lf 105564995961000) (lf 105564995961000)) (node (lf 8120885333) (lf 1112485874916261908) (lf 8120885333) (lf 8120885333)) (node (lf 2056437) (lf 1071938082557165588) (lf 2056437) (lf 2056437))) (node (node (lf 51129237020685) (lf 954870334661230632) (lf 51129237020685) (lf 51129237020685)) (node (lf 1531963) (lf 1008911876090232876) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 6051171644292049518604) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2072701) (lf 8707854082677108604960) (lf 2072701) (lf 2072701))) (node (node (lf 4362346521) (lf 1008922877850550356) (lf 4362346521) (lf 4362346521)) (node (lf 106115288670369) (lf 9371954901322555981888) (lf 106115288670369) (lf 106115288670369)) (node (lf 108203214782563297027211302) (lf 1062926485121695756) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304358772929) (lf 1153043558988234820) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11275534470) (lf 3227973) (lf 11275534470) (lf 11275534470)) (node (lf 59926672416805) (lf 7822203199355556839452) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989263) (lf 1112473779751305228) (lf 6375989263) (lf 6375989263)) (node (lf 110621361578709332299202606) (lf 8781541969884674048014) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2080579607) (lf 3391869) (lf 2080579607) (lf 2080579607)) (node (lf 12416622757) (lf 6862972514117985091624) (lf 12416622757) (lf 12416622757)) (node (lf 12691792315561036808216) (lf 1112510064977739808) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 8121131093) (lf 8117288053041151606810) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805813397) (lf 136352529055788) (lf 10805813397) (lf 10805813397)) (node (lf 16980123829) (lf 1008923970718318636) (lf 16980123829) (lf 16980123829)) (node (lf 53332690051105) (lf 8117234002149041668108) (lf 53332690051105) (lf 53332690051105)) (node (lf 17249050845) (lf 990882084149559332) (lf 17249050845) (lf 17249050845))) (node (node (lf 1008911880453079192) (lf 1035951072684589152) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 8781650055176219508748) (lf 66527500754985) (lf 66527500754985)) (lf 3318163))) (node (node (node (lf 1171471) (lf 3211601) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 8855337961075482624028) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 1112511163147206668) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202605) (lf 9445804900524521013262) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893333) (lf 1026927927625547800) (lf 10268893333) (lf 10268893333)) (node (lf 2023609) (lf 8855337967672552390696) (lf 2023609) (lf 2023609)) (node (lf 68725987057755) (lf 1112519960850972708) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547829) (lf 1153006175592677402) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572614550765582) (lf 1080971125033140276) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 9297996778346138517550) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490593) (lf 9445426597056309575692) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099734106334) (lf 1062946276330995760) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274414894044227608580) (lf 1135033563021803622) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028807) (lf 8412724220483030745172) (lf 7047028807) (lf 7047028807)) (node (lf 7449976939) (lf 666610817155891214) (lf 7449976939) (lf 7449976939)) (lf 3277077)))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 8855464059666025971736) (lf 11745419399) (lf 11745419399)) (node (lf 1794243) (lf 9372081014206750490710) (lf 1794243) (lf 1794243)) (node (lf 110016824881924623630630988) (lf 720654012684435470) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10134659219) (lf 3457381) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 9150620974244193681436) (lf 3288703017) (lf 3288703017)) (node (lf 6376054855) (lf 990890333842407438) (lf 6376054855) (lf 6376054855)) (node (lf 141303419363505) (lf 792714902841458708) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 981886983818403986) (lf 1144021518205829148) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639513) (lf 9298194933431208296488) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811278492) (lf 129754385449028) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523849851) (lf 891800691847757856) (lf 8523849851) (lf 8523849851))) (node (node (lf 8191210140077751713934) (lf 1144021520621748288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575601) (lf 9150539925943575281722) (lf 12953575601) (lf 12953575601)) (node (lf 107598678058756990325784612) (lf 792710504794947596) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70926889525313) (lf 8781713125362212110384) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1237127) (lf 3391803) (lf 1237127) (lf 1237127)) (node (lf 11879653541) (lf 9150341751067296202780) (lf 11879653541) (lf 11879653541)) (node (lf 14832738445) (lf 9298276032309361573990) (lf 14832738445) (lf 14832738445)) (node (lf 1135039063399366860) (lf 8707655914397899292686) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 83418980840616371656237060) (lf 3482023) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131954281685160) (lf 8855392005370522796062) (lf 131954281685160) (lf 131954281685160)) (node (lf 6510272537) (lf 1112485875318915098) (lf 6510272537) (lf 6510272537)) (node (lf 2023651) (lf 990873288862040084) (lf 2023651) (lf 2023651))) (node (node (lf 10478164982626875768844) (lf 1035935127954047016) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12819325083) (lf 1135012667535654956) (lf 12819325083) (lf 12819325083)) (node (lf 140202699612375) (lf 8117206980551277395980) (lf 140202699612375) (lf 140202699612375)) (node (lf 68727329366109) (lf 8707863089876363362336) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123705863954589) (lf 1080980471888609364) (lf 123705863954589) (lf 123705863954589)) (node (lf 565315) (lf 9372026958916594040896) (lf 565315) (lf 565315)) (node (lf 1108016365720846502) (lf 8191246158425383026700) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304224686305) (lf 1071986461069115460) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13423149208) (lf 3162439) (lf 13423149208) (lf 13423149208)) (node (lf 26941189316623) (lf 9297942725255005323292) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 1112479277309526028) (lf 13893165199) (lf 13893165199)) (node (lf 132507192058031) (lf 8707854072781503954958) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 16443154597) (lf 9150368779262130241576) (lf 16443154597) (lf 16443154597)) (node (lf 6241869851) (lf 1112518861070893088) (lf 6241869851) (lf 6241869851)) (node (lf 8389566517) (lf 6493992588950267789338) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832378013) (lf 878307492130979886) (lf 14832378013) (lf 14832378013)) (node (lf 138551351525556) (lf 1080987063388209196) (lf 138551351525556) (lf 138551351525556)) (node (lf 6510338081) (lf 8781316788803793485836) (lf 6510338081) (lf 6510338081)) (node (lf 16980484317) (lf 891802893152731172) (lf 16980484317) (lf 16980484317))) (node (node (lf 11208532131) (lf 1117015865977405536) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 8486529204579442917448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227497) (lf 1152998479011577868) (lf 62129454227497) (lf 62129454227497)) (lf 3383707))) (node (node (node (lf 113260302033030) (lf 3178841) (lf 113260302033030) (lf 113260302033030)) (node (lf 12819226767) (lf 8412670146501176623132) (lf 12819226767) (lf 12819226767)) (node (lf 14698569875) (lf 1112518859728715788) (lf 14698569875) (lf 14698569875)) (node (lf 7584211049) (lf 693635713455046676) (lf 7584211049) (lf 7584211049))) (node (node (lf 12416458905) (lf 1135014318682636312) (lf 12416458905) (lf 12416458905)) (node (lf 1564839) (lf 8412670153098246389800) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 1112497971423395888) (lf 68725987057693) (lf 68725987057693)) (node (lf 1040503) (lf 6493992592248802672672) (lf 1040503) (lf 1040503))) (node (node (lf 122606352326811) (lf 878307492936286266) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575599) (lf 8855392014166615818286) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564941984) (lf 7305631306099873546252) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9408965512754617893054) (lf 891809490222497840) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229469349) (lf 1144046259834699888) (lf 125906229469349) (lf 125906229469349)) (node (lf 860233) (lf 8855464092651374805076) (lf 860233) (lf 860233)) (node (lf 15906726115) (lf 5903651735997144842254) (lf 15906726115) (lf 15906726115)) (lf 3162395)))) (node (node (node (node (lf 106663500726406) (lf 3375413) (lf 106663500726406) (lf 106663500726406)) (node (lf 1384489) (lf 8412426952121298173980) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 8855473106447699329120) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623227781164) (lf 6493992582353198022670) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14161207443) (lf 3228009) (lf 14161207443) (lf 14161207443)) (node (lf 4362477609) (lf 9372026939125384740892) (lf 4362477609) (lf 4362477609)) (node (lf 122609976533143) (lf 135799216341006) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507124990128) (lf 792714905257377812) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 18143888236557) (lf 954870333990141982) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 9372080988917983051816) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034775) (lf 135802974437446) (lf 53332690034775) (lf 53332690034775)) (node (lf 16980599019) (lf 1062937480237973536) (lf 16980599019) (lf 16980599019))) (node (node (lf 35736342749213) (lf 1026930672914726923) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744817) (lf 9298276008120105762874) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820260004) (lf 792710507210866700) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926620958785) (lf 1062958370958917700) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (node (lf 12550791331) (lf 837755296490553372) (lf 12550791331) (lf 12550791331)) (node (lf 647239) (lf 9372081032898448162936) (lf 647239) (lf 647239)) (node (lf 69826572574823) (lf 990869989521653774) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136316053) (lf 3408249) (lf 117110136316053) (lf 117110136316053)) (node (lf 1482931) (lf 9298194927933650157598) (lf 1482931) (lf 1482931)) (node (lf 8120967253) (lf 1112479278651703328) (lf 8120967253) (lf 8120967253)) (node (lf 2056403) (lf 8781650059574266019860) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682651) (lf 1144021519011135528) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845856923) (lf 1026930672914726956) (lf 16845856923) (lf 16845856923)) (node (lf 8265145767599913156766) (lf 8781289767206029213708) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17249050875) (lf 1071944679627227168) (lf 17249050875) (lf 17249050875))) (node (node (lf 106113677893785) (lf 1008923970718318603) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630403) (lf 8265096218100487585864) (lf 1630403) (lf 1630403)) (node (lf 62129454243941) (lf 9445624755439914237964) (lf 62129454243941) (lf 62129454243941)) (node (lf 9482770506747171700960) (lf 1071965570348154950) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594819598) (lf 9150422815860589019164) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 98415686483980) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9372026984762366017742) (lf 8707863079980758712334) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642899) (lf 3441023) (lf 14429642899) (lf 14429642899)) (node (lf 466983) (lf 8264979106917989695528) (lf 466983) (lf 466983)) (node (lf 16846135515) (lf 806241101328810020) (lf 16846135515) (lf 16846135515)) (node (lf 16980582645) (lf 8117360110635189665818) (lf 16980582645) (lf 16980582645))) (node (node (lf 14832345229) (lf 1135014320159031342) (lf 14832345229) (lf 14832345229)) (node (lf 138551351476380) (lf 1035953265466703916) (lf 138551351476380) (lf 138551351476380)) (node (lf 8657838173) (lf 6493947545257412608012) (lf 8657838173) (lf 8657838173)) (node (lf 115457138711704186634747966) (lf 999889284209819684) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15235080355) (lf 1080989262411497483) (lf 15235080355) (lf 15235080355)) (node (lf 8486466154191170060422) (lf 9150620998433449492552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 5682263785514463297550) (lf 66528037642313) (lf 66528037642313)) (lf 3260685))) (node (node (node (lf 2214715405) (lf 3178845) (lf 2214715405) (lf 2214715405)) (node (lf 131404458745999) (lf 8265105201110486532124) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241820693) (lf 1153057303689166860) (lf 6241820693) (lf 6241820693)) (node (lf 7584194665) (lf 6493974571253223391252) (lf 7584194665) (lf 7584194665))) (node (node (lf 85231410240267290920763402) (lf 878300893853155356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2023591) (lf 9298113868637915480104) (lf 2023591) (lf 2023591)) (node (lf 105181121531399715726917660) (lf 1112511165563125808) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2089207) (lf 8191093047033168429088) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326799) (lf 1116999922454822970) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325087) (lf 8855473078959908634670) (lf 12819325087) (lf 12819325087)) (node (lf 15504023779) (lf 8707583855704349605900) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841377) (lf 8191345257408394657840) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125356406513826) (lf 8265006119719660945432) (lf 125356406513826) (lf 125356406513826)) (node (lf 876621) (lf 9150621005030519259220) (lf 876621) (lf 876621)) (node (lf 1925347) (lf 8117261024846317568014) (lf 1925347) (lf 1925347)) (lf 3326235))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 155653) (lf 155653)) (node (lf 6912598055) (lf 8265096191712208519192) (lf 6912598055) (lf 6912598055)) (node (lf 1695949) (lf 9298276022413756923988) (lf 1695949) (lf 1695949)) (node (lf 68726792478821) (lf 9445426598155821203470) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 401423) (lf 3162463) (lf 401423) (lf 401423)) (node (lf 3288719405) (lf 9298167905236374257692) (lf 3288719405) (lf 3288719405)) (node (lf 134155184283858) (lf 1112479277443743758) (lf 134155184283858) (lf 134155184283858)) (node (lf 8657969257) (lf 720657311219318804) (lf 8657969257) (lf 8657969257))) (node (node (lf 87421711769747) (lf 963877533110681628) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639465) (lf 9150593959243499175976) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218709) (lf 1112519961656279088) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121032761) (lf 7305703374689027883040) (lf 8121032761) (lf 8121032761))) (node (node (lf 122606218043535) (lf 1008913531800387648) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581121) (lf 8265096207105371308084) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 7305649320498383061004) (lf 1876069) (lf 1876069)) (node (lf 70927023743073) (lf 999895881279586352) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4630683653) (lf 3522869) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440740) (lf 6862945485923151052828) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6241755205) (lf 9372063005305799114848) (lf 6241755205) (lf 6241755205)) (node (lf 139104396091597) (lf 8781388847497343172622) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849705) (lf 963857187447603230) (lf 132503030849705) (lf 132503030849705)) (node (lf 9076798001593970114710) (lf 806232304161914900) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007715) (lf 990873288056537108) (lf 1007715) (lf 1007715))) (node (node (lf 18143888187405) (lf 878300894658461736) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 1135002771930857516) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 5460875833932270125068) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 17114816699) (lf 8781541979780278698016) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342732825) (lf 1135017070347386952) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953460897) (lf 8855446067257749012544) (lf 12953460897) (lf 12953460897)) (node (lf 1892455) (lf 990868890010025996) (lf 1892455) (lf 1892455)) (node (lf 141304358969585) (lf 1153042459476590660) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13490135175) (lf 3547567) (lf 13490135175) (lf 13490135175)) (node (lf 15704998050) (lf 1116978477548273692) (lf 15704998050) (lf 15704998050)) (node (lf 7449731143) (lf 806225706555179020) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567834702) (lf 1152999578522910734) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 954862087519248530) (lf 3187075) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11363716797751741530148) (lf 1026913080728453160) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510157849) (lf 891811143248035872) (lf 6510157849) (lf 6510157849)) (node (lf 9224480056518695862450) (lf 6051252716781923729434) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572230797) (lf 125357412614188) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980074677) (lf 1117009263874179116) (lf 16980074677) (lf 16980074677)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297)) (node (lf 17249050869) (lf 792723701350400036) (lf 17249050869) (lf 17249050869))) (node (node (lf 1008894837821505688) (lf 1135024766928781398) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 97926090784102505085681668) (lf 8265105225299742343240) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243913) (lf 9445723834631716569100) (lf 62129454243913) (lf 62129454243913)) (lf 9482761497348356702400))) (node (node (node (lf 1671309) (lf 3293515) (lf 1671309) (lf 1671309)) (node (lf 97318524477583) (lf 8265042150715703230492) (lf 97318524477583) (lf 97318524477583)) (node (lf 925793) (lf 990890333708189708) (lf 925793) (lf 925793)) (node (lf 9372022478413690945710) (lf 1152999578523205646) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1253401) (lf 878307490654584856) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 7822320299542938452008) (lf 1564857) (lf 1564857)) (node (lf 14698569883) (lf 1112510065246175268) (lf 14698569883) (lf 14698569883)) (node (lf 16980549845) (lf 990876586591420442) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165839) (lf 1008913530995081268) (lf 52229017165839) (lf 52229017165839)) (node (lf 8523358271) (lf 1144050653250650156) (lf 8523358271) (lf 8523358271)) (node (lf 8657838113) (lf 693631315408535564) (lf 8657838113) (lf 8657838113)) (node (lf 141304358756543) (lf 990888681219326000) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 55528894308389) (lf 1144039662764933220) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259987013) (lf 8855401042256591503444) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 7305577264003856629774) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178773)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 8486511163792654336024) (lf 15503532199) (lf 15503532199)) (node (lf 1695939) (lf 9150593984532266614870) (lf 1695939) (lf 1695939)) (node (lf 62129722662957) (lf 7305631307199385174030) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 401441) (lf 3318163) (lf 401441) (lf 401441)) (node (lf 4362477615) (lf 9150611967044938924060) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653364884) (lf 78073312083982) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111225898279995991999184944) (lf 738671707312914452) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 837756402579759250) (lf 1080971123422527516) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543129) (lf 9150611973642008690728) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 135804584968260) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153058410315284664) (lf 8707655924293503942688) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8191210140627843104918) (lf 1080971125838446656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11806492703664705503264) (lf 8265096210403906191418) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 57731139018789) (lf 8707601870102859120652) (lf 57731139018789) (lf 57731139018789)) (node (lf 70926889590881) (lf 1062946276331290672) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764917767) (lf 3506487) (lf 4764917767) (lf 4764917767)) (node (lf 11342766245) (lf 8412471988117571960860) (lf 11342766245) (lf 11342766245)) (node (lf 6241755149) (lf 9150666049822886068324) (lf 6241755149) (lf 6241755149)) (node (lf 1080994218402152652) (lf 8117360104038119899150) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131953275027624) (lf 8855337962174994251806) (lf 131953275027624) (lf 131953275027624)) (node (lf 5839167513) (lf 98416223354900) (lf 5839167513) (lf 5839167513)) (node (lf 2007267) (lf 1153002877057794068) (lf 2007267) (lf 2007267))) (node (node (lf 10477894764999764770828) (lf 963877533915988008) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1414197357364863026) (lf 1026926274868150316) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 140202833862871) (lf 6493893502061884063756) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889607277) (lf 8781641058972081029152) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6509830169) (lf 1026937269984591883) (lf 6509830169) (lf 6509830169)) (node (lf 141300197695649) (lf 8855473088855513284672) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143526599) (lf 1071933684510654476) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751857) (lf 129749620686916) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13423018118) (lf 3260741) (lf 13423018118) (lf 13423018118)) (node (lf 59926672416781) (lf 8264925057125391384604) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731087) (lf 806232303625043980) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735787) (lf 9445624756539425865742) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5838675991) (lf 3416479) (lf 5838675991) (lf 5838675991)) (node (lf 12416622741) (lf 7822203205952626606120) (lf 12416622741) (lf 12416622741)) (node (lf 12691900407449651839000) (lf 1112511164489383968) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 8121131061) (lf 720660609754202138) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682645) (lf 138551552344108) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980123805) (lf 1144031961552699436) (lf 16980123805) (lf 16980123805)) (node (lf 794719) (lf 8191020978444014092300) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 90166933356580) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1008911880453062808) (lf 1080987063388209163) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 56630687899719) (lf 8412724213885960978504) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 9445732841830971326476) (lf 57731273269289) (lf 57731273269289)) (lf 3326211))) (node (node (node (lf 3154370575) (lf 3244369) (lf 3154370575) (lf 3154370575)) (node (lf 131403519221903) (lf 9150485866255372320796) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916691) (lf 98415686778892) (lf 14295916691) (lf 14295916691)) (node (lf 7584211053) (lf 5903651739295679725588) (lf 7584211053) (lf 7584211053))) (node (node (lf 10805780631) (lf 1035935126880305176) (lf 10805780631) (lf 10805780631)) (node (lf 1564851) (lf 9150485872852442087464) (lf 1564851) (lf 1564851)) (node (lf 68725718605909) (lf 98418102403120) (lf 68725718605909) (lf 68725718605909)) (node (lf 16443416757) (lf 990876587396923418) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357615255) (lf 1116999922052169780) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228243487) (lf 8265006131814288850990) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474209) (lf 6051252709085342334988) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099734106302) (lf 1071953475719954480) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517145063587) (lf 1144040762276560998) (lf 99517145063587) (lf 99517145063587)) (node (lf 598085) (lf 8855446078252865290324) (lf 598085) (lf 598085)) (node (lf 7315742819) (lf 8707529813608332689422) (lf 7315742819) (lf 7315742819)) (lf 3326229)))) (node (node (node (node (lf 1335443) (lf 3440943) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 8855473066865280729112) (lf 15503581351) (lf 15503581351)) (node (lf 1925315) (lf 8486529217773582450784) (lf 1925315) (lf 1925315)) (node (lf 110016824881924623630630956) (lf 8707583856803861233678) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 9298194926834138529820) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376054807) (lf 1112510063769780238) (lf 6376054807) (lf 6376054807)) (node (lf 141303419347121) (lf 7305703368091958116372) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 981886983952621714) (lf 878300893987373086) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526453) (lf 9150666016837537234984) (lf 12953526453) (lf 12953526453)) (node (lf 9298154428528259072156) (lf 135805524607044) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8389615675) (lf 990879885126303776) (lf 8389615675) (lf 8389615675))) (node (node (lf 1318945) (lf 954873085252239432) (lf 1318945) (lf 1318945)) (node (lf 12953575585) (lf 9298113878533520130106) (lf 12953575585) (lf 12953575585)) (node (lf 130307497681061) (lf 7305703363693911605260) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889394241) (lf 9445795912016963928112) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1368199) (lf 3440955) (lf 1368199) (lf 1368199)) (node (lf 12416524453) (lf 9297915703657241051164) (lf 12416524453) (lf 12416524453)) (node (lf 15906480269) (lf 9298276037806919712880) (lf 15906480269) (lf 15906480269)) (node (lf 1957999) (lf 8781442890692871716878) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 3539315) (lf 99516071190675) (lf 99516071190675)) (node (lf 434227) (lf 9298113863140357341214) (lf 434227) (lf 434227)) (node (lf 8120885321) (lf 98416626008090) (lf 8120885321) (lf 8120885321)) (node (lf 2023635) (lf 8707854076080038838292) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397525) (lf 1080971124227833896) (lf 88521223397525) (lf 88521223397525)) (node (lf 16845889723) (lf 1144019866924613676) (lf 16845889723) (lf 16845889723)) (node (lf 122610245099679) (lf 8190993956846249820172) (lf 122610245099679) (lf 122610245099679)) (node (lf 14020102025499227619436) (lf 8781650066171335786528) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 106113677910169) (lf 1117009268907638868) (lf 106113677910169) (lf 106113677910169)) (node (lf 581699) (lf 9298276011418640646208) (lf 581699) (lf 581699)) (node (lf 1108012517094375590) (lf 891789699013197836) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141303956250817) (lf 1153051255569743940) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 106507) (lf 3211591) (lf 106507) (lf 106507)) (node (lf 11142112670088899641358) (lf 7379535384781250838556) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16040845519) (lf 806241099718197260) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 8781641049076476379150) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 16443154581) (lf 9297942731852075089960) (lf 16443154581) (lf 16443154581)) (node (lf 6376087579) (lf 1071955128343183392) (lf 6376087579) (lf 6376087579)) (node (lf 7852564565) (lf 738675005847797786) (lf 7852564565) (lf 7852564565))) (node (node (lf 10537312397) (lf 900827139535339566) (lf 10537312397) (lf 10537312397)) (node (lf 1135012671697354908) (lf 1117015860944044076) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 794717) (lf 9445399575458545303564) (lf 794717) (lf 794717)) (node (lf 9445872513900345131228) (lf 990882084955062308) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351843) (lf 1135030264486920288) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 8855464086054305038408) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 8781713105571002810380) (lf 66527500738633) (lf 66527500738633)) (lf 3178765))) (node (node (node (lf 113261375774854) (lf 3211609) (lf 113261375774854) (lf 113261375774854)) (node (lf 16040583343) (lf 8855392004271011168284) (lf 16040583343) (lf 16040583343)) (node (lf 8043744303020015894674) (lf 1071955127001006092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657969263) (lf 8781343814799604269076) (lf 8657969263) (lf 8657969263))) (node (node (lf 828750302635278484) (lf 1144021517937393688) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564823) (lf 8486457129393218813992) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 990890336124108848) (lf 68725718556701) (lf 68725718556701)) (node (lf 974951) (lf 738678304382681120) (lf 974951) (lf 974951))) (node (node (lf 88521357582479) (lf 954870335869190202) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 9150539919346505515054) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668512) (lf 8117288045344570212364) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105473) (lf 8707755012281399296048) (lf 2105473) (lf 2105473))) (node (node (lf 98967322140834) (lf 1135043458626453624) (lf 98967322140834) (lf 98967322140834)) (node (lf 1646790) (lf 9298185950421209350228) (lf 1646790) (lf 1646790)) (node (lf 16846266603) (lf 6051225688587089690638) (lf 16846266603) (lf 16846266603)) (lf 3195163)))) (node (node (node (node (lf 1409392645) (lf 3391797) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 9150296715071022415900) (lf 57727649128485) (lf 57727649128485)) (node (lf 630853) (lf 9150666047623862812768) (lf 630853) (lf 630853)) (node (lf 132507057873125) (lf 738668408778031118) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14161240211) (lf 3309929) (lf 14161240211) (lf 14161240211)) (node (lf 7583703081) (lf 9298275991627431346204) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568553951430) (lf 1062947927880466446) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153054011731837104) (lf 8707655917696434176020) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 51129505521691) (lf 1080971123556745246) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526441) (lf 864786790262095916) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 135804450832476) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599003) (lf 1071944679626932256) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214846489) (lf 1026930679290298440) (lf 2214846489) (lf 2214846489)) (node (lf 141300197744801) (lf 9372080998813587701818) (lf 141300197744801) (lf 141300197744801)) (node (lf 129757741858980) (lf 8707655913298387664908) (lf 129757741858980) (lf 129757741858980)) (node (lf 70926084087873) (lf 1071965570347876420) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 13355835527) (lf 13355835527)) (node (lf 15772115119) (lf 900805692213264412) (lf 15772115119) (lf 15772115119)) (node (lf 778319) (lf 639588116323221516) (lf 778319) (lf 778319)) (node (lf 62129856897071) (lf 999877188910612494) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136348821) (lf 3424633) (lf 117110136348821) (lf 117110136348821)) (node (lf 1532083) (lf 9298239963929923944478) (lf 1532083) (lf 1532083)) (node (lf 6510256153) (lf 806241101060374560) (lf 6510256153) (lf 6510256153)) (node (lf 2056371) (lf 9445732846229017837588) (lf 2056371) (lf 2056371))) (node (node (lf 86322065875085) (lf 107214463729708) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953542837) (lf 1117002666804314156) (lf 12953542837) (lf 12953542837)) (node (lf 9371954918371161194654) (lf 9445372553860781031436) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139105067180253) (lf 8781713116566119088160) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 123705863938201) (lf 1026938375871692886) (lf 123705863938201) (lf 123705863938201)) (node (lf 1728707) (lf 8412670170690432434248) (lf 1728707) (lf 1728707)) (node (lf 66527500755045) (lf 8191345237617185357836) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506747171700928) (lf 9445732885811436437596) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 3020136461) (lf 3162443) (lf 3020136461) (lf 3020136461)) (node (lf 11879702695) (lf 9297996768450533867548) (lf 11879702695) (lf 11879702695)) (node (lf 647241) (lf 76973800456204) (lf 647241) (lf 647241)) (node (lf 9372026984762366017710) (lf 8781650056275731136526) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671546503) (lf 3539327) (lf 10671546503) (lf 10671546503)) (node (lf 466967) (lf 9297996775047603634216) (lf 466967) (lf 466967)) (node (lf 14832853147) (lf 1112485875990003748) (lf 14832853147) (lf 14832853147)) (node (lf 16712114405) (lf 8191147086930162090010) (lf 16712114405) (lf 16712114405))) (node (node (lf 8117288054694580748428) (lf 878304193998700596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564735) (lf 1080989262411497516) (lf 1564735) (lf 1564735)) (node (lf 6510321697) (lf 693631312992616460) (lf 6510321697) (lf 6510321697)) (node (lf 115457138711704186634616894) (lf 1062939679261524004) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1859747) (lf 1080989262411497539) (lf 1859747) (lf 1859747)) (node (lf 8486466157489704943750) (lf 9150666034429723279432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 5903624714399380570126) (lf 66528037642281) (lf 66528037642281)) (lf 3293453))) (node (node (node (lf 3288457229) (lf 3195229) (lf 3288457229) (lf 3288457229)) (node (lf 8781505959783715618958) (lf 9371909845535072895004) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704818709) (lf 806225706689396750) (lf 5704818709) (lf 5704818709)) (node (lf 62129722695729) (lf 720657308803399700) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 85232590831888008332066826) (lf 878304192388087836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023575) (lf 9371900844932887904296) (lf 2023575) (lf 2023575)) (node (lf 105181121517887267174711324) (lf 98418102698032) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2023655) (lf 738678306798600224) (lf 2023655) (lf 2023655))) (node (node (lf 122608365609119) (lf 1144021520219095098) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325179) (lf 9298194936729743179822) (lf 17114325179) (lf 17114325179)) (node (lf 15772459235) (lf 8781370831999322030092) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841345) (lf 990888682024828976) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125356406538405) (lf 7896107267041817853976) (lf 125356406538405) (lf 125356406538405)) (node (lf 745551) (lf 9298194957620464107604) (lf 745551) (lf 745551)) (node (lf 2056427) (lf 8191048001141289992206) (lf 2056427) (lf 2056427)) (lf 3391773))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 90119) (lf 90119)) (node (lf 11342766243) (lf 9150539907251877609496) (lf 11342766243) (lf 11342766243)) (node (lf 1679555) (lf 9372062998708729348180) (lf 1679555) (lf 1679555)) (node (lf 59930565189677) (lf 6051252710184853962766) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 3288604685) (lf 3211615) (lf 3288604685) (lf 3288604685)) (node (lf 62125695688749) (lf 9371954881531346681884) (lf 62125695688749) (lf 62125695688749)) (node (lf 120960574963860) (lf 806241099852414990) (lf 120960574963860) (lf 120960574963860)) (node (lf 70926084153393) (lf 8707583860102396117012) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 102815008792731) (lf 1008913529384468508) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 9298167911833444024360) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 1153019922709741616) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643749955258445950943288) (lf 8117360113933724549152) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122608365592719) (lf 1026926274868174912) (lf 122608365592719) (lf 122608365592719)) (node (lf 11806208975238511067168) (lf 7822320309438543102010) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 64328745951333) (lf 8117306059743079727116) (lf 64328745951333) (lf 64328745951333)) (node (lf 70927023743041) (lf 8707863098672456384560) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 10920940896786848227366) (lf 7379454319987958022172) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7315497029) (lf 9372081019704308629600) (lf 7315497029) (lf 7315497029)) (node (lf 139104127590605) (lf 9445471634152094990350) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801155093) (lf 3342701) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607919) (lf 1008893184392396830) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510272597) (lf 1112477078823108628) (lf 6510272597) (lf 6510272597)) (node (lf 111830139851395718072385586) (lf 81370840334356) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129505521685) (lf 878307491728326696) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622809) (lf 954865381221548076) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 5682236762817187397644) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16846119099) (lf 8191345248612301635616) (lf 16846119099) (lf 16846119099))) (node (node (lf 4362346525) (lf 1144024269602144328) (lf 4362346525) (lf 4362346525)) (node (lf 17248559281) (lf 9150593972437638709312) (lf 17248559281) (lf 17248559281)) (node (lf 61029942616135) (lf 999876089398984716) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358904033) (lf 1062971565098647620) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13490266247) (lf 3178821) (lf 13490266247) (lf 13490266247)) (node (lf 128655344124066) (lf 1134992876326191132) (lf 128655344124066) (lf 128655344124066)) (node (lf 5302181903) (lf 1112470481216372748) (lf 5302181903) (lf 5302181903)) (node (lf 110620845065368920025317422) (lf 8191246159524894654478) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087519273109) (lf 3219847) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11363716797751741530132) (lf 1116985074618040360) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8120967193) (lf 1112497970349654048) (lf 8120967193) (lf 8120967193)) (node (lf 8389599349) (lf 6493974574551758274586) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832345243) (lf 126456924258348) (lf 14832345243) (lf 14832345243)) (node (lf 16980074653) (lf 1135023662652096556) (lf 16980074653) (lf 16980074653)) (node (lf 6510338141) (lf 666609715228344332) (lf 6510338141) (lf 6510338141)) (node (lf 141304224653533) (lf 8707655926492527198244) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8265006124671624773784) (lf 1144031966183538774) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 97926681079912863791333380) (lf 8412679177889687191624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243881) (lf 999876090070286348) (lf 62129454243881) (lf 62129454243881)) (lf 3162371))) (node (node (node (lf 13691486349) (lf 3342667) (lf 13691486349) (lf 13691486349)) (node (lf 131403519221927) (lf 8412616103305648078876) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396716473472877428808) (lf 1112510063635562508) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 1974385) (lf 8781713106670514438158) (lf 1974385) (lf 1974385))) (node (node (lf 2214797333) (lf 954870333587488792) (lf 2214797333) (lf 2214797333)) (node (lf 1515687) (lf 8412616109902717845544) (lf 1515687) (lf 1515687)) (node (lf 16846119067) (lf 98417297391652) (lf 16846119067) (lf 16846119067)) (node (lf 16980549813) (lf 84669375217690) (lf 16980549813) (lf 16980549813))) (node (node (lf 52228882915343) (lf 1026927929504596020) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 1144052852273938476) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490653) (lf 8707556834106585333772) (lf 141302345490653) (lf 141302345490653)) (node (lf 140204578824415) (lf 999895880608284720) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 55528894341157) (lf 1080990367493259366) (lf 55528894341157) (lf 55528894341157)) (node (lf 598087) (lf 9150548947436481200212) (lf 598087) (lf 598087)) (node (lf 108807751488355205353373736) (lf 8117234003248553295886) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195157)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 8855446045267516456984) (lf 11745419427) (lf 11745419427)) (node (lf 1794255) (lf 9298167937122211463254) (lf 1794255) (lf 1794255)) (node (lf 68727060930605) (lf 8117288046444081840142) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (node (lf 7583703087) (lf 9298185919634883772444) (lf 7583703087) (lf 7583703087)) (node (lf 134155184283796) (lf 135799216046094) (lf 134155184283796) (lf 134155184283796)) (node (lf 141303419363565) (lf 8117306064141126238228) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 981871590655615122) (lf 1116999920441557020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120705081) (lf 8855473075661373751336) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 12013338692) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 136905708437688) (lf 8781442900588476366880) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 8191210140627843104910) (lf 1116999922857476160) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788228421268019740704) (lf 8412670162993851039802) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 59930162274341) (lf 8781388846397831544844) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889590849) (lf 1071953475720249392) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 4765048839) (lf 4765048839)) (node (lf 11879653543) (lf 8486258964412544385052) (lf 11879653543) (lf 11879653543)) (node (lf 7315496973) (lf 9150666050922397696102) (lf 7315496973) (lf 7315496973)) (node (lf 1135039063399416012) (lf 8191147080333092323342) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 83418980840614172431630340) (lf 3309935) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 131954281685166) (lf 8265096195010743402526) (lf 131954281685166) (lf 131954281685166)) (node (lf 6510272585) (lf 135799618699284) (lf 6510272585) (lf 6510272585)) (node (lf 2007251) (lf 8117459186528457113620) (lf 2007251) (lf 2007251))) (node (node (lf 10478164982626875818004) (lf 1008913530189774888) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11585104751532957909018) (lf 1080969471201902636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025162911) (lf 639588117464072204) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727732019293) (lf 9445723845626832846880) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6510092321) (lf 1026937276360065108) (lf 6510092321) (lf 6510092321)) (node (lf 141300197630113) (lf 9150666030031676768320) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407143297191) (lf 1152998479011282956) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224751841) (lf 130849266532420) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13423149190) (lf 3293509) (lf 13423149190) (lf 13423149190)) (node (lf 59926403915789) (lf 8855220867485170778140) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 1112477078286237708) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090799) (lf 8191345238716696985614) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838725143) (lf 3441021) (lf 5838725143) (lf 5838725143)) (node (lf 101716973625493) (lf 8264925063722461151272) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 135800424300576) (lf 1794139) (lf 1794139)) (node (lf 8389566565) (lf 8707583863400931000346) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805813389) (lf 139651063988268) (lf 10805813389) (lf 10805813389)) (node (lf 16980025501) (lf 1026943867054456876) (lf 16980025501) (lf 16980025501)) (node (lf 6510338081) (lf 666609717644263436) (lf 6510338081) (lf 6510338081)) (node (lf 16980549869) (lf 1062939679261229092) (lf 16980549869) (lf 16980549869))) (node (node (lf 1335331) (lf 1080987063388209219) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848834) (lf 8855446071655795523656) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642341) (lf 1062926485121990668) (lf 66528037642341) (lf 66528037642341)) (lf 3514795))) (node (node (node (lf 81605370723245044522893318) (lf 3260753) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11745419407) (lf 9298059818845317169180) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 135799082123276) (lf 14698602707) (lf 14698602707)) (node (lf 62129856946225) (lf 693635711039127572) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10805780629) (lf 1080971123154092056) (lf 10805780629) (lf 10805780629)) (node (lf 1466535) (lf 7896161319033439420456) (lf 1466535) (lf 1466535)) (node (lf 68725987057749) (lf 135801497747504) (lf 68725987057749) (lf 68725987057749)) (node (lf 9298276040562678857908) (lf 8707854079378573721626) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88521357615247) (lf 1135014320561684532) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341871) (lf 8855301942174068244526) (lf 8523341871) (lf 8523341871)) (node (lf 140752589668572) (lf 6493974566855176880140) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099733975230) (lf 1153018270220582960) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125905424130211) (lf 1117024662070427760) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047028805) (lf 9150593983432754987092) (lf 7047028805) (lf 7047028805)) (node (lf 8255283307) (lf 8781316789903305113614) (lf 8255283307) (lf 8255283307)) (lf 3408153)))) (node (node (node (node (lf 1597587) (lf 3457327) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 7895918118056491204636) (lf 15503515783) (lf 15503515783)) (node (lf 1925339) (lf 8855464099248444571744) (lf 1925339) (lf 1925339)) (node (lf 110016382146554406048989228) (lf 8781370833098833657870) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161191059) (lf 3457383) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 9150666010240467468316) (lf 4362477613) (lf 4362477613)) (node (lf 122609976631495) (lf 1112511163281424398) (lf 122609976631495) (lf 122609976631495)) (node (lf 140753663541484) (lf 8117360107336654782484) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1286173) (lf 878307491057238046) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 9298239969427482083368) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976408625308) (lf 130853897093188) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523833403) (lf 999887084515262496) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022470681) (lf 963880284506996808) (lf 18144022470681) (lf 18144022470681)) (node (lf 17248559295) (lf 9298194943326812946490) (lf 17248559295) (lf 17248559295)) (node (lf 134706081079461) (lf 8117360102938608271372) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926621089889) (lf 9445804919216218685488) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1630343) (lf 3506491) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 9371702679952213475356) (lf 12416589993) (lf 12416589993)) (node (lf 129757137707148) (lf 9372063014101892137072) (lf 129757137707148) (lf 129757137707148)) (node (lf 62129856929895) (lf 9445525677347623534606) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136283283) (lf 3252619) (lf 117110136283283) (lf 117110136283283)) (node (lf 483379) (lf 8855446048566051340318) (lf 483379) (lf 483379)) (node (lf 5839069209) (lf 1112511164086730778) (lf 5839069209) (lf 5839069209)) (node (lf 2023603) (lf 8781641052375011262484) (lf 2023603) (lf 2023603))) (node (node (lf 88521223397517) (lf 1116999921246863400) (lf 88521223397517) (lf 88521223397517)) (node (lf 1532059) (lf 954873077803057196) (lf 1532059) (lf 1532059)) (node (lf 140202699579551) (lf 639588119879991308) (lf 140202699579551) (lf 140202699579551)) (node (lf 14020102025499227619420) (lf 9445732852826087604256) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 123705863954585) (lf 1135023667417153620) (lf 123705863954585) (lf 123705863954585)) (node (lf 680003) (lf 9372062987713613070400) (lf 680003) (lf 680003)) (node (lf 1108016365720617126) (lf 8707754992490189996044) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141303956119745) (lf 8781650087062056714310) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 122891) (lf 3227975) (lf 122891) (lf 122891)) (node (lf 11142328850567662002214) (lf 7822257242551085383708) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972559) (lf 1112485874379390988) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735727) (lf 9445723835731228196878) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 9002839869819446395028) (lf 9371729708147047514152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967087323) (lf 1112519960582537248) (lf 14967087323) (lf 14967087323)) (node (lf 7852564533) (lf 738675008263716890) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506572181645) (lf 1008913530592428078) (lf 121506572181645) (lf 121506572181645)) (node (lf 138551351525532) (lf 1135030259721961516) (lf 138551351525532) (lf 138551351525532)) (node (lf 8657838173) (lf 5903651734897633214476) (lf 8657838173) (lf 8657838173)) (node (lf 2089087) (lf 8707854084876131860516) (lf 2089087) (lf 2089087))) (node (node (lf 15235063971) (lf 1144037463741677664) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 9150611991234194735176) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 9445795892225754628108) (lf 66527500738601) (lf 66527500738601)) (lf 3195149))) (node (node (node (lf 113261375897743) (lf 3227993) (lf 113261375897743) (lf 113261375897743)) (node (lf 16040452239) (lf 9150539909450900865052) (lf 16040452239) (lf 16040452239)) (node (lf 1744981) (lf 1112519959240359948) (lf 1744981) (lf 1744981)) (node (lf 7584210993) (lf 9445426601454356086804) (lf 7584210993) (lf 7584210993))) (node (node (lf 1269787) (lf 878288799225069596) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 8855392010868080934952) (lf 2023615) (lf 2023615)) (node (lf 105181121531399715726983244) (lf 1112510066051481648) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 974935) (lf 7305649331493499338784) (lf 974935) (lf 974935))) (node (node (lf 122606352326807) (lf 963877535123947578) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114341567) (lf 9298113871936450363438) (lf 17114341567) (lf 17114341567)) (node (lf 140752589652128) (lf 8191075021639542636556) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023841401) (lf 8781541988576371720240) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125355601207458) (lf 1144050657881211000) (lf 125355601207458) (lf 125355601207458)) (node (lf 647245) (lf 9371972926716181774420) (lf 647245) (lf 647245)) (node (lf 1941739) (lf 6493947546356924235790) (lf 1941739) (lf 1941739)) (lf 3244315)))) (node (node (node (node (lf 2483134469) (lf 3424565) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 9371657643955939688476) (lf 57728185999397) (lf 57728185999397)) (node (lf 761933) (lf 9298240000213807661152) (lf 761933) (lf 761933)) (node (lf 139104396091627) (lf 8117306060842591354894) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7748434236364146507923) (lf 3178861) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583834161) (lf 9372062967922403770396) (lf 7583834161) (lf 7583834161)) (node (lf 1108007568553951382) (lf 1112518859862933518) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753663541424) (lf 8781442893991406600212) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 15944730714125) (lf 1116999920575774750) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526425) (lf 1008901980485435436) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 1112518865097424988) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980598971) (lf 8117459193125526880288) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342749209) (lf 1035937878545055816) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526449) (lf 7822320312737077985344) (lf 12953526449) (lf 12953526449)) (node (lf 134155788370084) (lf 8781442889593360089100) (lf 134155788370084) (lf 134155788370084)) (node (lf 141304359002353) (lf 1153030364848504900) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 13355901063) (lf 13355901063)) (node (lf 12483674274) (lf 954848888547016732) (lf 12483674274) (lf 12483674274)) (node (lf 909391) (lf 806222408020246540) (lf 909391) (lf 909391)) (node (lf 69826572574767) (lf 78072305451022) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 810733705035423890) (lf 3449251) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1466531) (lf 9372080983420424912926) (lf 1466531) (lf 1466531)) (node (lf 8120868937) (lf 1112485875721568288) (lf 8120868937) (lf 8120868937)) (node (lf 1859795) (lf 1071938082557460500) (lf 1859795) (lf 1859795))) (node (node (lf 10537361557) (lf 107215269134380) (lf 10537361557) (lf 10537361557)) (node (lf 12953542813) (lf 1008922871206674476) (lf 12953542813) (lf 12953542813)) (node (lf 9371954918371161129118) (lf 5682263784414951669772) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980599021) (lf 792723698934480932) (lf 16980599021) (lf 16980599021))) (node (node (lf 123708011454621) (lf 1035945575126450262) (lf 123708011454621) (lf 123708011454621)) (node (lf 1859779) (lf 8486457146985404858440) (lf 1859779) (lf 1859779)) (node (lf 57731273498697) (lf 990868890815528972) (lf 57731273498697) (lf 57731273498697)) (node (lf 9482770506747171569856) (lf 1071977664976060508) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 81000834017453136196747268) (lf 3195211) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819243183) (lf 9371783744745506291740) (lf 12819243183) (lf 12819243183)) (node (lf 925775) (lf 135799081828364) (lf 925775) (lf 925775)) (node (lf 8855513644349823500462) (lf 9445732842930482954254) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429708439) (lf 878287699444989976) (lf 14429708439) (lf 14429708439)) (node (lf 516119) (lf 8265006128515753967656) (lf 516119) (lf 516119)) (node (lf 14967070931) (lf 98417297096740) (lf 14967070931) (lf 14967070931)) (node (lf 16712114389) (lf 792718203792261146) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 878307492533633076) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 1117018059967332396) (lf 4362592315) (lf 4362592315)) (node (lf 1056865) (lf 7305604284502109274124) (lf 1056865) (lf 1056865)) (node (lf 141304358985967) (lf 1071946878650482724) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1351717) (lf 1080989267981631588) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9298239987019668127816) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 6051198666989325418510) (lf 62129453998121) (lf 62129453998121)) (lf 3326221))) (node (node (node (lf 122893) (lf 3244381) (lf 122893) (lf 122893)) (node (lf 1450033) (lf 8412724189696705167388) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 806232303759261710) (lf 51132995510293) (lf 51132995510293)) (node (lf 8657969261) (lf 7305631310497920057364) (lf 8657969261) (lf 8657969261))) (node (node (lf 85232590957989897477251082) (lf 878307490923020316) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361316282518) (lf 8265105207707556298792) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105181121531399715324264476) (lf 135801498042416) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2023639) (lf 8707601881097975398432) (lf 2023639) (lf 2023639))) (node (node (lf 87421577519247) (lf 900827140743299136) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819226783) (lf 9298239972726016966702) (lf 12819226783) (lf 12819226783)) (node (lf 15369789603) (lf 9445453618654073847820) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808625) (lf 8707854091473201627184) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1368103) (lf 8265042148516679974936) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 9150666041026793046100) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 693632414920163342) (lf 1941613) (lf 1941613)) (lf 3440925))))))
set_option maxRecDepth 524288 in
private def p32259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe6415182ff007201c288bc0ef222d0eae1d5911b8066446a88fc39904d60ac288ec2332145446e01a82fea22f445c06051198b4e178a88bc00f009544561e39113a01e185a888c5f9221f098c120510d807609e403a510b82fe0bfa884c4d90d8920be1708845105d1fd646387f4a20f09dc8795105802a030a3ebc8c70fad440e1de8418a20326144c98781131d220644088ad109943fe0b790bc96371c8c3b74b1996322c1c3c08b1aa1fb09cc17f50fb8062012a7eac2771fa92c0637c8b00a1f3075412244a18dfe128287bc31f009543d611a80f1009543ce2fc8660a1e300440fb50ef802207d2876c00f00e5201e4488806a1d7156427c509181a64242874c4f910fa21aa450c8a1118e21aa3f3c8c70fcd41c637f90708fd322dc3f447f38fe6231442350e7877e17ec20c50e58bf61b12843c4d7210d438e018804ea0df1bfc83750e1859e0bfa7dbc43f087a3eda86fc017083143762718110a14f15ac85350db8ed214fa86cc0f3046a014a86bc7610cc143561df86c4a19f04dc8678062a1a700c403a50d181e20bfa867c409021d4336077804ca19707540fa47df90761f7a864c031218f09dc03a487d918e21f2862c21b0095430e26b87610ace14fa860c277217f17e481450bd812a408285dc5f9048d42e60188072a02f10cc80b50b78dfe1bec2a150b588121014859c6ff0df614e2858c2ef0d8216ca857c23500a1227644e83c6a15b054c0e650ab84da01d23fcc8ad0ff142a63498660a14f1d8429f50a58aaa34ca39dc73b0e8a1b12851c1d503ed42860a580c0a13f0e741d682fea13b101c3eec2c1057e006a30cc7dd0c31426e2aa85611e4d42662aa8dbca12f1f1432b87be9033223440c50958ec21eea849c55f0a9a15547de4ff788623fda848c04f009a0c8c07a48a582ea05e417f4541911a229229ec541081e14f2847c0db093d209e37d837d104d1dbe37d876ea11b1c4c37987790c7e1d6a845cd6f02463c1a844c2e905ca064a843c5690a25219e4338402a10b2124435500d8df24032388c6f90e21420e18f831d0095420646388a0a07f40fc163470d864e1c3283fc3770f520ec2197c2b701f20cba83ec2b7065d41ee17482e50311235646b88d4a0f30224696470b8df20c94385507789aa059c07e507585ea0ec2424c8c7109141ce07e87d59fb61f52838c0df20df11a4250506d8fbe20ec428506b910a2314434484390862114469481f917e207a834c0a7058d20c646b8830a0cf378403f8d44a0cb01fc7054e6f824639ba831cf7307c23da2106c20d0b69418673e8d47023639ba82fc6f90e15417637c870ca0b71b8c3108754a0b31be4192870c904b0d841c347d18fa22092163c2b5058d415e37d87190ed541566b983e11ae1410637e9040a0a74134113480f9166203a828c841117b22fc45e504f80da0962826c80f116623020c7c81d1175062e0c582f5031d412e0908d56a0931f4442150479dda36fc08d8f28912f22cc44b50458df21b7482082e70e15410e37c86e106361c2a820c57b0b6940fe41f881d919a2072413c7250edd1f4e3e9882705c1203642088bf101922c645988b0a07b04a4736503b8e321b1281cc6eb05ad40de37d83810ede1dc435e826705fd1fc6091811b1d011f3e3e787f0a06b0af437d87250d890b5e15d82d6a0670d9c818c715065940be38c876ca05b17dc814502b829a0732814c1d50481409e0e98218a04b21343f5c8ad0fd5408e234848aa0431374087501f8dfe035c234849ea03b1be436e8a06a0371be480d4aff8df22bfa2d1c6fd042216042d9459d8b3a1ab42d14ae388f211f46f34ae195c62b7c3c08ae0a0370c9436f870e986f2eac610879918492ebe5d78c350efa30da80cc095021d405e0a88062a02b1ba42cc50138292018a44ec84f0bca1f2e3e5889ca02310d4032500f9146212e45b884a82af10cc0ab8062a01b0c8438848759092231c43a425984b220561708815117e20a21ecc3bb07b1193637c83250e2114ce2c486791859123e37f864d083211bc2998723093e0bd43b74487890e1abc247500b8d561aec24248179166205a804c2c101b23f5a803c20d0b6d281e192870e940b28145038a0b094e2842802c0bb09152c06193871095ff0c9c3874aef95de2c0458284a715f12bbe5778aff09562bc2577c4b109762bba502ca03141212ac5024a03896212ec50150038dba1c22800c07300ea013c02680df06fe0c8c7eb465f84c6197a7ffc4270b12185a7fec4fb0fb71f6c7fdc8ad11013fe61d984270b1e009c1e34ff78bee10627fac5f108313fce4278809911a20227f8c4df0d893fbe199817102193fb627184188e1b1b6c3864feb804e08742c681e89fd3098403a4fe7864608e2429c8c510a53f96008804e9fc719bc30b4fe185c2206c46b88269fbf08cc0274fd987061c647ec47e1918a1f827eec0ed05fd3f6e46287f28fbb229444687dc85bf162c30b42dd85ba0b7c1c5432d856e0cb27ecc6fb0a621e843b74fd78dfa083417f4fd588b201e27e9c1ef0035196637d86591fa308542dc4fcf9f9e30bc2e98b109f9f16ec2e08b149f9b16ec2df8bdc9f9708342d94c1b86060ad40f382c4982b306c60a85c3182d306e2e785bd18353f2606b849e98231bd437b8c1096d30d7c1b08b689f8f00fc1ee4fc586060e222d4c5790b51) (ReplayFast.packedGroup 6 0xdfc869521788ae061c85c465588a600dc32a5215886605140315213884a11fc8cb8881230948461848706a21b162488647e5812200948ec90250fca0fe47ed80fca41f02448f6520d8e4a0df61be876ca32f00948cb520b88ae060c85c52099ff6100a848d091009943ae23c90eaa40300c445788cb2401481e218862ca40b1f7c02f520385fe480607890faa3ff037c2514fe38bd63f8a7f4c0311fd121d61e28875099522be03988af00e9409623e91d9204a0f123f6c7ed110509e613c827b05fd47f624085f4a3f700c483b50fd84de43f28fcc185030e0bfa457c37f115d47de0188fdea30b152c8c251f58282025408951f3812e47c624b8474a3df07c400d51ed82c647ae26a80fca3d3168c1ee5139888a44e2885c1812215479e2fa8418a3cb03c488d51e3802207e28f0c49908e947561dd91d4a3b311f48ec51df81d60bfa8eec04105fd476e04880aca3b3039c056474d88621d342418514a3af0de413e51d58be244ba8e9c43500cd1fa63f487f6a3a3124c8e051cf863a08e28e6c25d0481472e05f86ed018147260bd84572171471e22c90b1114a42e28e2c5a50bc9470e2b68512a38311142d383ce8beb17d42f986c4a36710c48d951bf83ba167a047c015011e07d4057c2c3015d46f63e585e6a377124c1e851b9a2121b142fa8418a36f175451951b584ee091a8d9c62d0c621d1c34f517d888a45f28d8c01503ed46be2fb82408e7b1cf436251ad89ca1b128d5c2772059440e3a6873d2212440c36251a9823e459a8cbc425232d19561ec865507ad469e2298074a34b11f41e251a387ca4662863c459218d4686018919f84c201c48cec031036205e40ba88cb0095466e3a38628a33316341e3519788fe0f128cac7c50f861c643b9519386fa1c943b951918af616ca8c7c405082218b28c6c07300720bfa8c5c469093d46262f886910c59461e3fc84029f9b1a4411982ad223e0acc1338fdd1f99461626884f89fbb03cc7ee51838936038a8b0c4d122c146068bf83c4a2fb16341f2917ca2ff214c423517d878e169c423885307a545ee128902ca2f3149c8bbc88910b145d60ee86c4a2e70ebc2b582af0566097c46580ed02ee45528b8c4d7089e3fda8b7c7610a71432622c90c8a2db024409080fca2d70bfc8b4c0d901ba006a8b3c09101f91826374848c8c0f11fc012842b0c12181c27e888122894596007804ca2c7211c269882a9fdb11547f651618a8e13e28afc037003545760e7832b04891f261208243039e0cac3e487f70201456e2028062a2b3446c0255157875e070a8aac3af0395454e09a9018a2a30f7c027514f871620cc41f514d83a6006a8a5c3af0d260ac241cc83911b94526095801d00bd233609a88cca28f16bc81348bf89c622fa8a2c47f07911a9e82486a6a2871d843e0514181da232a89fc88d0c8d44f623d84f8a277134c0488100a273169c1e9511587a6191c883c88d10b543fe01b9076a1b71a5c861c2330565429e07790778466012a1d5c399075541ce077804aa00b03cc0e648c589aa2312800c25d05fd3f361d5804a9f8b11441eb4fb788b242e2501c4110481235e229803d00f1233604a80c0919708bc11b82fe918f114c01e8072912b00dc1dd912c8e6f225443c8736913b0ecc44e465580624002247c655091d231600e9072917f115485348b788aa436a45ac05920ed1fc608f87f091671bb4802475d898e280a2d4c6f50b5116ae37a85aa878b0ecc1e243c987660f221e1c3b307850f1e1d983c68e0f1bc438346f38de61d723adc6f30eb5040e02c810281f7016407d410180b2040207fc05901fd0f3e1da83ce87a70ed41e948ad8b7a3f3207ec05901f90b1615a82c485930ad4164406f80ae01ba1e8c3b507a1226e1af8fc480bf015402f4893826a43fa448c459220d211621d8fb6907711548614839908a20e2408c84510211f3645f87cc801b20ec00647fb90761fea3f6c83b0fd91f8e41d87e290bb231c42e480191222002442c8b3112521e646688ca9067233441947fd919a1ff2409c8d71025200e46b880290ef22b443c47c9916e1f22432c8b71135218e45b887690af22dc42b482b918a20aa3e3c8c50f8d218646288848d4f22d4353440390c6100a42fc8610805217642f8402905b2194201482b90ba100a170c82d05c120a641582e08f9b20a4170400d8f9a00323e4c7c900191f1e3e3800ca21b109c88a470d8df21c32846c36f2119083637e820ca11f11c4847502f8df640ba801c6f92005281e37c8a06a00f1bf480343dd87760f727e3c3bb1f8d1dae37d876a8ee71bec3b9476d8df61db223ac3bd08e91c3e37c870e8e131be438447718df61dc204fc2c1013d16d637e85b49fa31bf47e845b98dfa16e22d8c6fd0b61306e36b8c1a9f971bf47e545b38dfa16ca2dbc6fd0b6d0f6e1dd83da87af0eec1eb4583877e160a7e4c6ff1f91127637f849c894b1bfc252449f8dfe127a251c6ff094542c622c910c8d6f1adc85851378f5a4162608c6f1182144d601e84531fd122264568888a0e7015408f809120e6017a899c5af043144c616780bea25f114420c510989b64422896c1d5003544ae17f912981e608dc02551278eb229f2892c0ef224343ec11b822f114a44840e15123880a103c28748af84ca0bfa446c88d115d19263ac8648a15711648555121914a)) (q (ReplayFast.packedGroup 6 0x1d2431552d7873e08c4159522f89ae159c91752d589ae3fda969c4411bde10f475d91c901123a22945c11725153aee21f8ebaa3bb00fc8ee52d181a614ea967c44507a14b360ea81faa25f0eec89752cb81ae1282964c26504d23f7286fd0df022502ce23e80b299cf111c67352c781a2027a962c7530ea216625f3c53107061dc2576caed1c3a38842c48e2295db2bb42c6858f1cc12bb6720858b1c7d2ba6378831301961f323eacbe715da170c57441018122007408087d500bd4afe15e82bb257d4a369468d94a543054c1ab45038e96140a3a1c0bb2541140e9608743082e0ea43df90970df6140c95382408a07140c376835aa587495c7ee4259840a096230dc0d501a2006a30ac61507f6186a7aec08b010a310a3a1cf5d01de1d0a13ac27104ea0bfa960c1530e96144295fc15307521d2c1aa52bd843a2c2a3a1c74309b2054c3a5848b0a214abe95692ae8e871d0c36f92bb82a6144295cc58914214ade2c7858b1b511fe63fc886ea56b109c2c483ef078d4ace34792529ebb054c7ae52b18fe603f2957cc8700fe3152956c08b010a30fa955c0851a5d4aa606d801aa54f0afc0ee9108978b124c5e252a58b5a0f72951c6fd0df61992950c6ed05ad30360428d2497a32f446ce80851a712f46045807f1c652f2e06c801a9423362c2c78dce941702146cd4a09811638c2500c423083a36a24ffc7430dd214424fec37f06f642ea262c4c513fa28244ff84b11401282625c84b317a127f62628bc513fa131c5e544c59422131450484c31415131626484c51819284625784b5096e284294fc02b088e01ba94ec43d0a9a119a94dd08507854a56012928495cf4a5457352118d9a484294cc5cb15214a5e41888c897cf17742e38bda8bbf17142ed85df1621281637e86fb0cb51d76502875d17ce12cc2568bee97cf2f9c25e8c0c8ebb13043ae84b917c54a5694a92970bbe17445865297a52a2c542ec8c2ca52b176c2f085d516152b9e573929517aa175c5ee52958ba617745eb4ae795d62bb42e78ae6a51b124c6cc52718bd610fc41550a98ec242a2936c139250114ae0af84910a55467e0af853aa2570cac07f5127848a09041bc827105fd4486268843d10b9145e01583d28a231444204851681bb0374069804ca06f013402782091fcd100e201927100c93d867fd84fe8807100c9468efc9ebf1d642944f5b886601927aac861108d1866217861900bd3d361d282ae9daf05f40bb88ca9d23124c673c02b07a1180615282408807100c1d98f4c880746846c5808b1e8a01fc710926d1ebe44ac8e48f5b19ce3d54268843f084601543008e911dae100c7fd929099cf46846c5808b1e8a01fc7108ce919ce467c890919f2342362c03f8e2123923d6c0458f4524da3d7c0188ed719d2339c07680f3115e15342298f530946124c53d81b70ada01c47b09037224d44ae0188ce919ce17a4130824300e209041bd817503b244aa8cfd1a11b1601fc710808b1e8a00c46748ce7233d45b6269916ca52717dc122529188f64582947c14f00c546860a780608c0346843008efd2477052403046018c02020c71046018c023d6c6748ce70062115c90b8073030a48040468f449ebb0ea40e64601a342055c7aa84d10a8e10f40aa91a102ae3d5420f8ed723a63d347ae83b307da11e427c887f1ff6212c43783c50786119c001860b0c0248ea441c7fb1105112e2258526a343362c9478ce919ce022c03f80891e8a38848d08efca51f33a4673808b00fe02247a28e21224a3bf2944c3c5110213e276bc1171dae01846c54ed7a5123bf476b811719d2339c045807f1e8a44947105289a5124a360448d8aa51710cc0314ed79dae362c944c11700c14a1e0b790b89daf3a4408b812b023e04947aa8ed71dfa4a1c944816f00fe3882944c3a509ba33a467390210222070c007833300fe388403882651fb94a1e0458f44a50b10741e2528381e20b3405f52818816102493fc337022649f600a8244a4f7013402780d31195456e8ad90d2a4f3116403a527791960aaa93ac09524e70cdc089527188663d547a6841b080a018408b814f02aa050c77e8e911dae1574041847f09a6388427c90b910f6057c7ed916ca4df1164869526d80fe3884935c031215549a682181f48c671dc43b582e50d56417a315c62b081618ca38ec2090471083e00d87dd041e0bfa38dc71b0e3a1062933c36f0eb549962de85a8a4c709ec0bc8076a4c31f0c3e086db140d497e38c87a10ea9497638b907ca34f00f48d3502f8e261d6a3cfc79f0702195c817525b8d561abc296849f05ea1dba92cc6510ee1495e35486b50915495621e846720d61492929c5f10c5d494638c876ea49f135c22a8418a49b0a940fb524b8a92119a924c71f0489491e2ad867508cd4916233924389d6184a920c4750be948fe0bd81caa47b105c316516f88aa45ba91dc4031ff613da80cc13502e6406291ac13b246948e622b817b00e548de3a3856d0a26105c314523582e60722919c3af056548c64158868a45f1d1c286522d88ce48ae42b886ca15f21b42334ff381e242ba7f5c0270b1a3fac7f983c6a453138c0c84fed8bf23fb28dac5f9236907a67f981e8a44f22bc912c18500e5488e130806500ea102c0088240a4431504416521f88ae01ca90ec0270b1e0f2290dc5f10d1e1d8432d5219a172) (ReplayFast.packedGroup 6 0x1e3c4214101823e0402938c42124e148de2189236a48f10fc923517d804e45f28ecc02523b11f9608c87e48c0f100430351a3884a4de20c7c309031d3a462b593288fab1e2c9a84447888e3a422efc5df0fa9140e2b68502a307009c8d1403f807e460a8a2c02522894d36184934c8a2f111c28b46f386d61bca952c45125494b062b692c0a43b109c90e525d86d64972931c45924c545262169148917f05cc45f513b824244ea889c42722260f1a9dcc5f721f14ede3d7870c8e870c643a1506f81ae41ba847c6ff211d4ed636e870aa767104431753b1828e0cdc97182a706ad4cc62189330a75f0e94159513987ca44e29d6d085078d45c61dd9170a7570dcc13e53a989a2149a9d3c33724fa04329d2c0951fde0e9409a9275066e105c9b2824506a2090c0b68011059a083a9d1c0d709324c3a9d0c479273f0f8c969539d812a22529cdc6eb0b314e6613182aea5f34334077813522820eac97c539784c64b8a466c0ef11994e562bd8fca85730ae415a801d025602c285ec14121794e4e08b8062a72313740a38514a71f107421f867323464e368428466a427049c9094fef82723fba8a0d38d009a4504027538d806a00cc7ee88cb00a54e2e1a0834703854e1e0b99386a7130cc412f823ea70f138c09c810ea70b17dc1988242a353153c24984430a4d1fde8d4847d0fee212c9695383864e417a9c0c5a711394dfe13092faa5ef4bdc17f50eb884a43aa9bec7f9241d4dee1f08ff8a6f311e48b05377805246ea9bac0b50035481e06d83dca29b17dc90350e1a29a438286ac3bd21a9483e08c920ea6e717e412153718232476a9b7c6df0e114db61da84d1088620aa9b5c5310edd4066271901883d307a41e3510d876644329b4c3e922714d9e2f586690c2d198e1b58717065a20e43ad465d8cc6104432e418fa69a063c9085365812a04328a6c3bb008245328ddc44323754d8e06b80f4a6c31dc4413837706ad4d7e13190bea6bb1b5c163535b823e04846e053598c221cd29abc6c90bae4d561888706a6a7037c0c953518d8e1774383534f8da60b1a421c30f0d8e1c541c588430e694d3636682c48f631ec4190905ca69708cc0fb534991aa40ba9a3c67b1b354d1638a907ca6870e043b8534186f2198299fd0430c9a07e299ec83d11aa1d6a76bced700954cee3a585128de71c5c37953398d22494a99bc3170dd607cc16b53358dc20c6c38753338d2a1d2431753318ea618ba997c3bb077a4b2a867c16f026e433c031800f080a01ca996c37f009a013c06e909101e2082417f532b8dbe2bfa994c76502fa14fa993cb010c9a014a3f1c7e3111d4c8619182fea5931934580804a82a305447b58d131a2a4c84042808d1c823c6c9648459006242c49318fdd264b0fd40265323859608d40fa532182a21a6a98fc7510d894c5e26e8147262d4c7617f90fd066208fa98dc4df0a7149d609f9274a6332bfc0e65317866e0442033c1432502019a98ac4150cc94c16229803d118e0f5c0af84910a4d4bfe23480c2a593469c0a88f9b84ee1a6a325c08d1e3509b601e88710c962234200864482a305441ef92ff009e00dc1f38f9a82f7020c78d415182f636ac136886b10fa05449648e4101063c6c80b8fa3083e018408b813702923ba475484d32279448620f912082a305442b08f1a82a34c140a88e40a60b05ec6d5808326094c4e015913884db05ec6d5826d0cce4b2472080831e36405c7d19311883e155423352c982f6488c6d5415182f636ac6898d150a8a0544964803122b606c40384fb38ac2119a136c43f088210ec7d98e4104da3e6a91fc47b09953e9e205824482f705ec03f8e40978b105400d417b82f6022478d426d84da469a0bdc17b178a4bfc87d4bc58062344c68a80ed01e622bc22983f482f74bfc6898d15262205ec78d923f1b5601fc720805301e64724989803101da3e9c45784531f36128c5e2523fa5fe05ec78d931100a603bc80b8ea9090e3e8c2aa847b177548c6918846682f7020c8718e4082a305ec7d385510a923ed47d183af02a207320bdc17b247e115c1538076a62747242a68fa6a6234bfc02990e31c82020c03f8f1b1b5606f40305153812a454c2729021261f472c24280c0a61b00dc1ec530b8af616c2983c07b1c814bfe97f8f1b054a344c68a92fb1c824c1c03f8daaa61308fc00a8112a60f4bfc8d08f1aa60b3c6c80b85551f454c0e072854503954c0607281c2a5ff0a9404180891c8236ac86992fd880a019297dc031046e08bc4528070a15b0e9485652f982e2070a97bc09902da043a97ac2d103e94bce0a583a906b54bc611681d303e94bbe04980eb01854bb62fb8ec2a5d7165c2ca86c48c97114c4388869111a2184294852502be124403c83dd04a2169432552e98366231a973c3a9074a1a7a7d4c43f087a3ea291ec40924794b9621f841d232e421492352e3866e090a86fc4e70676437a911c065080a488a970c1f703fa075c16986c4a5bf134c08e80fca5a710a401083c4a33f12448cf4ec383aa0cdc122461f8862105c30f851487ef0ffc1fb824f0c2d3afe0ea823e9d770f1444084f69d63037c24f4eab89c6125c04e847488bb11046f7843b1d6210f475d83fd07ee4b4c6a988c702f63aac744845d202201840328ebf1d86045c21985891d6e43ac23c92dd90fe4b6e42583c2a5b3))) (q (q (ReplayFast.packedGroup 6 0x1624085808d1ae635b40c182770b4e35f2085c3db198e1624341841d006202346b98d6d0306169c08545ab8036024c87e42a181d6024c07141eb8d0601dc20e83db011a35cc6bc843b0b1207ac12882771afa17ac2d38647115222ac84088651fc60a4c2f241eb806207540e8c075081a104422b801b048e01c406c941a821749e46be4077883a0f6c1e5845300ee042c86981d103d63d1c7c68f0d004e16342b083c7109621b49fa82771f2507ae1e5845321a642e401881d10b3a10740468eff1e72009c10e858d0d1222741e385a5109e213442583dd0f961fac43685e7253a3ccc905852f1d9e07ac2aa84c709763cac219815700c63a1c08b91da83d73ce47cd8c1483a3167420e83b303a207ac7858ef30cf616247fc884f108e212c2a0886d04ee1a6c78789db0bd649c49fa861309d63c820f5c41d03d619ec2b082a11ff221344258ffb10da4fd423383fd00c2019408b843321d609dc7c042a18ac2162433d841d054221344258ffb10da119c1fe806100ca045c21990eb1e810a8620e93bd07863a2c23c81571e8107ae7a2856103d609dc87a41eb9ff2212c436841d08ce10fc13b8f8e83a3094420e8683011a50342c48bf31ff2009c1258183043a213c42591131fd6150440c88090f9621b41ff85ed0bde17ac0e88615054207ac2f384670b561e3c36685550e6d2fce341841d281a16242ce82770d363c0421f8bf302ae3be423c8555284f4e341e14bf38b1239e423e8bf31eb6121aa06cefd004e163c12591130bd609dc79d410ba86201dc1ed940d1ade36046cd8ff9109621b420e856127ea042c6cf540d87b601dc046940ca83b42147fc540d8d0635b4013858f0496444c2f5810b1af94f962f59112a7c721ac424939da77a3fe46a14183804e087444e4077830601da87ac67b0cda3e3a813c67b0cfe3e42790cf5b1e0d1f960c0929c84f7421494e4183a04e114c85c92190305061e2a9909a8307225403080d9020a063203bc41d07b609ec6ce8d6f00ee367c336843f030636642b0846710d621249de81871a89061623b83c2830709ec6ce80771b3e17ac21f866d1ade10741ed83b308ba21a49f88d5b03064e746a24183883a35bc336845d030321ac42493bc80ef09ec6b78d9d07b6366c0c18d4500ee06041dd9417118e42c40c241838cf6107401292b5109621b422e8d99118e057c0c187e51ab5117621e855308cd09ee22e8f20830b00c40c2827aa1c300c487a910a8cab0eeca0b865488bb042c1ed902708b9061e44a809303aa0eeca0b90bd030e43f446b50bd846a509a813c3bb282e114c8d38cf380724f922bdc1d52645061e0188187030a0bfc87e822d204e15ec8d8445d8d0610741d9845d011a35f46bb843f0bd6225494e809510d24fc46ab445d8d06107422e929d283911761dd9417083a0ecc435886910924ef46a68d5308ba17ac9f8889503aa34fc04c93e3285109ee87a82fe8303061c0bfc27b11ad01de229889504ee075446b80d900ed05060a090bd012a03140bf818121c1331e0468d7893fb114ca0643db93fa1bfc37e83df00620f6c1f08cc7011a33ca8b3c11922cd50b6269942ca86335ec0468d9c93fb27f41f0942f19e20234662542f80620eec3ee542d823a13e2a14c1d5285150ae9388868a8530cdc11f5427859e07d2a12c16309aa149a8c3c05909aa461c9075185824e4612a11c095027e02fa8c2c47f23094fc602c93f0a8430cdc1ab541f8b1e092c30b541d811a35da790c08d1af527f6a0e845307de3c840469062821709dc8d3407784ee42ec03b810b13fa06322bdc57b2322166437592f0a83b0f7ca0c541b86f6042c0c65419806242e499690d2a3eb13748fa541780621f7281ec375055d1fc63f8903d024a04ac765503d8fe240f4738522585760afc0fd40398072489227dc4d3024613eaa0ac2d12827052ca08c3a506b5503e20484170c5d503637e86ff007a0f7230fc4310c56187c318446988d21212a05c43f0cea157c233506d80be41b41e2540984d205e403854079796014aa02d1970fe645b2a01c0ef21f550068cb906d22914ffe2fb862ca7fb10fc21d8f249e6f15242ad8f36a4032f2c8d3826904ca231c22983bb00624eec87d87dd01e248049e693fb8dfa0f725e5c237234e09a413288c708a60eec93580310fba4f341ee86fd0b462f2a790c3ef07c23c829fcc03127ef0fd402751b9886246e29d9c40527654fd621f867308cd4fce21e93f189aa20aa913c4570062489a9f7c5f704c2090a9f6c2bb057a0d629f5c2c1057a044a22ec43f08b94fa677c81231d893ef62a985651f7922be039817f115d43b60af87570a51408609d816f21da40829f3c23500954f960ea93e3a64643f28d6c4e723594f8601890cca74f17dc9d353df88124f7620b8630a7b71c0c26653d98ade07229ebc4a10a854f5622b8078a7a70b2c0fe53d1880a104431846b98d561ae42cf53cfa79a0f728c6c8a523194f3637f80df05fd041e1a9810706b54f2e3a49250a3bf477c8ac53c9868209129e3c4310ea6054c84353c59fba012a9e1c69104c63d32324c4490c914f061f7938e979700c45e588caa77f1b8c2cf53bd88fa4a529ddc0eb21f54e8e1d282aaa6f3034c07a536185a207f29acc0db274507a601381e8a2a704d48a95025804a40929a8d05726c14ca636793589087) (ReplayFast.packedGroup 6 0x505c6228c6d0916166423e8589135d2f26581829b174902be05792f0975b01dc8e4913f01ca2ab4076803118d2060434180d10d861ac495f9417093e122c38786a1138226cc25589ee955b10744fe8c63188e2eb463540d180ee44fc076803118d2060434191c9238e1a6c0bc84a307ea03440278bc9045a20644528071155a0e042918be082f30eec22991a7118e05e4452820f042a47b684783dca27f00c4634932500960eec22989fd118e08b4a0b8179231931a607993e696db10746288c6918ca3fe42a4843d27192286450861481a347246d9843b01a121ce6c488731b9503468e48c6b1a9a36cc6348dc7004a471c0688dca830301dc8e48031083a37240c08d8d004e2db46e08479250a212c436929d0cee431c6ea4b6d8302363403b91c91b9210745b6886b10923e6c6e74b6d8a9a4a743458677051e0a7c14e8dd71baa0ea4960856d0e962db456f901b212d060603b913f239237246388c73083a44e494e81811aa144fe3448dcea27300c4a0180ef045a08d499288a5118d44c6049801aa04b1fd48f64feb802a02fa7dbc47d26e13d861bb87709dfb1eec7884efb88f23d0207ec49301f93b468cb847f024e3d844264ec589aa14a2679c5af07b9336e049931c99ab057c29449bb83ae160a302c05913750f6e200884910fa0f0c30284f6828b1d9c39441058b0a0f0a03bc07707b633540828065080a42e40af814499af151423341459eb633dc0308155028632aca028cb2820b1ad417e803119b61a0c0a2808d19ae17ac8708cbb03aa01840328405080e42e400d810502aa027a66dc08d19a5335603b8c15989e023462b414588b21bec37e82770bf21992085c3bb07e903c6078913081fb039c5bd40dd8122046481240d18b4e162433785eb084e0f1c889889d109e0a0489f4005800a3f6c96f407787b601dc08580fd028a034406e49bb89a649c206ec06100ca1014219814302aa42e47838ec71cf6057ca0240d1828a10741d9868301a243249fe913901ca336c66a8cf31dee3bec78080dd182a124c2a6929d0bd64854075886b0ae23be425189bb224133ce341841d1ff2438442585eb10da4a7479a4cd581ca1a0c20e83b308ae482c01c90b902be33cc0ab80f11d8a43842f58cd521f93b167808ec51df201642aa84d31d1350ac2334cf38d0633cc7fc90e1108e10042f58fdb1da23a24a0280911fd63cb2679cec51cf200949de847d280a02444268ef90fd610cc9c980ac99b71a0c9fe841d00620ecc8ad90d300e2045c22b80d319b603d40ab813d01ba3fe4870884d0bd63fec79a91a31e59336e06980e50d06107417280f1031a485460a8ff921c221342f58ffb1e6a3cb49488e88982b107477b8efb175a39e2439c5eb21c1037677d8f011d8a17ac9f8886925390346018932524f2305406e804925160754439806503ee07d4068840723dd30560188457007233cc0788872975b153497e4b85909e150430a48758b1e07a2439c27310e5132e2c785891df9061e9c68ff8828b1074018808d2272039490b867b0cfe19b45d681450996055c07880eb030e336c5c28f491f123ddc7c08027092611e443a4b8588b23edc858910b1829132e5d692170cda44e4072808d083a4324996414581ca10740ef80dd00922e140ab80eb030e05147c48f771f02124c265414588b23edc858814518292e16072841d170a4cb67c48f771d3e158497ec49316f52e1622c8fb72432034c0c684a301ea48541808319064e061c2b8848715de08a440888c3170a11f423c8e96970b2fbc9088b8499b71b0c35886c10fba336c67a84850b42163c23c89ae975b0fd45d65217811a485a945c319219549e68698411205149be2c793e490e709bc43982fe99e7115c01c80f505c6115c67990d2a42f00c41fa8bad01ba167481b8f4524de1a6c5ea40dda5fa438c1168031243242e406e818d028a42425d6d0e30062115c8698bad206d44e601893248133026400d504da09a1c1a870c0270b1e092c8894fb385760afc0fc4f458b1e16247a24cc78aba3dea60ad219031a42e25d6c0311f6621ce84e806481fb042c03b83db01f9132e23c887509960004439885323752dee012847d10e9051601890e1027a427403140fd883a2dec423884b1fb6214c4368cc71e1a3ce479186890876119c60a8f330a923cac219815700c63a1c08b81451d9e135404880fd02be147c7db91c11e792dee5bd92fd21712dee20e8031198e33447868f391e461a248c18eff22723cf434d85a727f2401c4f3912d01b220641ba837f175a0a345bd4c1599a2115c60a513999a2116460a4feba51603f2663ccc7011a3dd27d9c457242e00e440c4f9b804e4662663ccc70d3602347c68f930ce6169c1fa90e3200e2f62790c15500c1331e22c808d1a0230561fa941897e7101c03249db85760afc35886c10b3207e2085c10b286122ae0758093018122a608b84f8903308d411682fe901319b47d947378ec2366209fc13f022517be18c81f48bdb124ca12428385220a0c56741eb81a60bfa0c1c1d525e9042e0858d9b0cf601dc6ca843b1ade0f6c0f582510bda367c2f585a70c8e22a4455884910ae060a2f6cc550062116403983f5265907ae6cd803103d649e46cf41eb8cf6107403a84571b32117443588691092214c0c1d2b5000244e2085c077083a0f6c34181eb198e)) (q (ReplayFast.packedGroup 6 0x1a5c39585450f2a44441ab941127da3ffc65181d906620b3417f531d8cf619fc73253178c2e0ffc233512b82960e942ff824f00ba100c64289090cf603bc9d28a8b039a070c6fa86970a8a057c13185f908ce090c1fe912aa28f0b448a35243843621d28a3cfeb25e9445e0a69116970b163c5c28ff8a2734a0c88d50f58abe3e3633f84669f0f212c436940a8fef0fb43fb47c38df21bec3e14ed38fba3f723fbc07f0fed38862b690ad02a63e4c96047f79f1a3b4c34986670bfe0084214805507662bb41e3884f108e212c2a0886d0fee093c7128e210bd63e1c9fa86131c3e151439590ad02a614447c9c74328211fde01084290bfe3e3457683c7109621b442887df109e150476986930cce0ebc889861500be0ffc20085e90bd61cac08b84670a8a13cc0e681c91caa03bc0af8def0fee4ec47014f8d875e17fc11982ab1f1a075412f825d214607d415d86eb1fba1acc2cc4f8d846641dc83680529da701fc87a83af0bfe00842148aed078e213c42585410f9621b4769824f05660abc710821b04c638949fa85451f253b4e87a8021085217fc57683c710a21f7c02f8117109621b442785410b3a0ebc97f91390cf6443430a8bd507fe1cac233854509e607340e48fff0f8201240798f8d07063b4c1585139875e4e6473150f5875e430a836c03707e940ae0b98139066e43727ffcfff0399400613391469f1b3e342884fff81a607227c9c5eb0cd2179c30987010e561f127c6d32b0f893e1e2f593f5248649c27bbc43b07da10a42aa938d27413dd62f5866d0c2d3d268d681149e8b03bc8154f439fba456277ec66d08cd3b4e6498c9520013a76010850d0a2611dc08b906c912711e474043db85a2508a06cc74306b501de86483db01b24c5c4498f4707da01dc2148f9323923e1c2a68f8d1d333e6c66dd08527e9224e1ed931701b20fb403b8429239244fca158f8701ca03b474e854d16f605e42498f7487b74c5c06c931d00ed036698b807708520fb444980d907b6093c74593bd109621b40448ef3006247248638f431dfa3d221edc031218e4f948e483ed0852008466d93bd2802214442587df10da017c08b811f1d323e041ed8ee09d3310fc7a24cdb9d16485c74f40d991264c5c03b80d91da600848e4913f19b603b4423884d109605e442987eb10da430489c80e507da10a40108e9908fa0174056800901223ffc7bb91bb1f113ffe3368f45253a06c49458edc9da743247694f458cda502c94e84671f163b742a283a902de0722769c0d9239201dc98b889307da10a40108ed3109e214442585410fbe21b402f8e99023e47247a293931dc13d161f6866d0bd63ffc94e8f849d333a7c74c8efd8cda4a72769c893262e01dc0108cda81b34c5c03b8ed3007a27f404488c7197a075444a932301b250a266dd2b519b53b4e03b931707da10a4010913901123c148608efc99b70fb49de8e9a91270fb498b8077085201541d98cdb28623d1412780312392431c7a18f490cda17ac94e800310d23d049f988931da53d1603b931719b650c41f68429004200c48e480ef2806086ca1b83bb08a627f446391a70fba08247a288a5078e4bfc18b88510fbe017c08b80bf211e0f742d290c71f1e43d444e543780ee4c5c66d9431286b00c4a19c3f5219950c69f2824f01123bca9f2c3ed006200840448ef30b1e50c497fc66d27c9336ea1580770112336c97f5431a18e3c3aa14c1d5285150ae077913e99b700f41dd87dd13fa0b440ea889525e24c8c66d5139a18244e297fc3ed262e01dc21480211e0a430421d8efc893f423c97f849e82f300c463491c9077627f4a0b8178a85343f40e8541b806231a48e354198b1210a4010866907ca4e02a06c14d0a214f9e15d80c2a7c708542db539d8dc61682925c43f24954e4e0b7928aa65b0c5417f4efd9e1e17ac3368f0b0d36162495a85a7109e212c2a0888d0f9621b430986450bc64fd439587570f021c042a28efca21b19ec886531d81123c3298bc08b00ed4bf622493f0a34b00948d252df812e121295cc56909ae22da94dc03100e14a2e76183370272105c088526f81a2498e441916ca49717ac32352178cda49ba89cc43f08763dda870d197110203427b8c15f118d0346269847f024213e203bc077234203425d6d08525092db67be8f710b4e3e02556c6ff0df614f2439d0b124c6116415d8315231903461f680d11b3a01dc01891c91b3221cc6cb80030cda431c6cf487381a201dc8e48d99087a367462a8c57083a43246cf866d0bd64a74439886b1b02212489c93bd1a89284e2d385e490e736741d98ff9108e4fc46ad83db82de4c5a001c4790aaa10741d9929d10d621241ed9285000644820c0c43d2495034603b8031239206043418bad01a22ab490b9403219a03bc34190e116da107403b859d25720fd48d388c70412229419290c70d3621cc6168a13253a130494d5217883a4e7413d9216a4f321b494e40d180ee44fc07780d0a42f10746de8d4d0aaa2f869c69196975b01dc5d6814d280603bc89f90e117c20b0415d80bea1c30bac17d823897c301dc5d680ef00624334a018077029a0fd48d388c704122294166831d018e0734282835a975b060403b91c900622eb48638683083a21cc9f1929c955b1a0c1ff843d21c23622068c077239244fc0728aad0302034436186b10d82) (q (ReplayFast.packedGroup 6 0x29ac53485c314d9326e240809701812bae2ef8bdd17b2172c57548518bee40a40ea8431249a4ffa047d11d011d1f7e80a86bf091507a69148112811f01fc0598e2315da0084214808f11563e6c42887df00be045c0598c9f193a022470a81e91bda500408f8e5319363802702c55f27b5326e1d290e483d30e947cd884b10da41b4077821b039a07a42a281cf27ea4444733408f80fe02cc730807f011d08c610d85e6820300ac8be408f874a017408080b3085200846f682310466430c3338c9b1ca6465c23f9303109a38043f58ffb011e468c72d408f82724e1c0b99301011d326e8d2847d109a212c3f5886d19364a7472d4c9b82a60e942b490ad039203940b980ad01223802118c101016637b41d2805d115610a4010859d1c462bb47cd884d0fd608c4729847f2606380409c848714e508c664f8c9d074a054c8728e0108fa024453980b1015a0b0c07294110a0a42b2115c23104560bfa080c07f01663984702805d0166326c7298c9f115610a4711859d15da3e6c4268ffb0296040470084d308f213e453984fd0a8a1caca2687432825326e45580b3193639860448e14993701740a683a520da3d14119856d0c9a16745768e690e062a32455c07f0112384c1d288ab1bd6421c72880891c2604ac64d8c99287e39842148021055e0acc981825f1bfe232c0b693a782724e9aa1fc8ab210e3984348869500fe50faa10c13928414c0e8cb884d1ff61fac23f9405012203440af9303015950fe6f58e511cc64b94732508780fe421aa1dc5f72871421ea1f88ab1cc210a40109086a82b08cca1d508788621d4c0a990871cb210f48a686670d2a3994921886b1092187e1e383c50b0a11dc30f514d82a60e943a9835b229a4cdc9d75309866e4c22872c4dd02a60cdc95081130e821d4400a809d21ca0912455c07f11551ec638687b1039922ae0448e131cc2505464d8c9901de052c1d2906d289a070c1199441055e0dfc4658093115605dc8e584850ade1afc2cf92d8a883398464d8c9920da5104a0ace61282a50fe0448e12a82b1d4c8369415287d51360a583a50399512e20b8514a89310fc72e4e6180fe02cc7305447812a511609a80bea887137c2a15441829603bc1d281cd03861a541529385119605dc2b7543f8bee1d4c998943928260a9416a91bf235d41b6077805320da012aa1ec0eb22b150ee02583ab056550e63a984310c6150de35a8484a84717dc9984f5f889a13540b38f5ea7cf1d4c30f51e5809e479402952ff80fe385a780d04320be1b740fc4b8586ee1982133c2672845185e16093e6816717fc88e80890c2e00c493580b301f610a401084cb078e4bfc427885110963c0479d85410fbe21b433d826100be2e1498b80750e5615142798405081e3a7479646178c2e17fc88e54198abe4e329cbc6b120bd185e0448617016603ec214802109960f1c42887df00be02cc07d807f283237742fc811f272e37ca30bc089016603ec214802109960f1c42887df00be045c05980fb085201fca0c8e07190231fc30b85f92222098c1c9839f002a076412182ff067a03ac05f5431874e0acaa0cc02100fe381c90b8e16816717fc88e80b2a80f48049fc538985760afc0fa40b3816600c4935824f01f63fa489a82610822115c03892e304860cc40c680d30096086c20180891dee5064780511d8466060c88e52c784be0e4c155465f8bf2197a88ec233223a07549c4932303ea0aec16985990d661afc1df857d22b2446c00d8ec3258d02ce0449431280e03ec214802100ba01fc1198ddd190231fc88e81d50b0a4c8c9c481f5078e4564161884d01ca1fac0595431a80e50ae1198182a84709ac17f54078112093c07d93f380fe381a9d8d05d20be1b7c28a532d85764cb285dc263217543ce13190f2a1a70b449b092f5002a075c80a80c499d71ebc8214875874e0aba07dc3ed01f600c49d891a710ea33a611993f690eb33ac07d8031276201c40ba90d30822469ca04926b0852281c9c9821b19d209040e78874a72700c48d393f699d703ec01893b100e205d48698411234e502493585ff049e281c674939305560ebc34b4ce98436232c6758ce3283233a28cac1390385281e15e82bf048d1dce8ca9261140e1aac3b953e58bd616243349112a763098407d43d980625024935845313fa469ca0383d904ca1adc7ee53a584360aaa89fd1f7227e0fd40768178a7270984156531da81642148d252438aa2119a86dc26105552cb67ee88cb21b503ee1f680fa8fef2234128864881f703ec3fb935f074a2cb28b1d163232d44ae8ee849b07b943be11590db84ba0aaa702c2d101de08cc87790768cd717ac335861296bb17ac3348612965b17fc86d40fb80fe03ea30bc26322220aac0e792428c2b134427b44fb8b1e16242014101a4ea104c9d240fb96ba1fdc98e8021085217fc57683c7109621b442887df109e15042ce83a501f6017c30b8615262e045c200872b165a0d5c3ca832b066e37c40808e0481f72d743fb931d004210a42ff8aed078e21347fd88471fb616741278e271bbe017407d81530272387c6fa87310ab613ea07dc3a514ce2a2c34b82630bf24e5c12182ab1bea0cac02480910386057c07d4ca38bf24e5a5aec7f7004210a42ff8aed078e212c43688471fb6213c2a0859d02960e9498e85ff22562cb45ae8615262e) (ReplayFast.packedGroup 6 0x388a6afc43904c200c403883cb01fa02241fa8e611e352f2e5e5889e90cb36cc2a9803100ea115c6d98d731a9201c40af8865046e08bc8858d5f241e13543fa888710ea513a432c03110c9227e1f48673113e39a22dbd0070b6e012c17393789cd30fac8e84e2381123c4a5e5c3f9092646a48bb91c09427012c71182aa913f215c93c451b87d2284a276d1c10962178a21cc0fd087217ac21f842109da093c28d8d471ae208dc5e58fe904c2489c6d184111b4e0ed497191871ab913b607e84ec8a3717fc935826121b639a41564439a26a03f421c84211ea6146c7ba858b09db13b46c1451b8cda108421f889f0a82214c4388f771f7635c47898055076a0fa493893f50b4e146c1e74fbb88ba0fa40448da29eef369c0448f169ea736a40448f189d33162c5624d8b927a07944a24b5b8ac2155478a4a03a6fa4a72251c0d70945219686d8071073e4de402544ed81123bd21ecc575184103f607e83d923ee48041fa43d9a4460f62275c4ed07850f6607e9455140649ac2758c7518ee03f4018826100e221949358a0309d600c46c783d91baa098403a84571b963fe4425886d084e35f422e867b1ba121968ce912489d713ac07e9201286913ae07e9407046e086c20e94552402280c275866d16b6314c6288d851ada362c91385a70b1236242f2845d10ca21b25adc43901fa51549008a0300622d6c7f4826103a2104403882bf04860dec503c3f524f513ae07e9407046e0f6420e9455140636346388c73244e281a07ece9901fa3d4c2758a0324d6488c6c74f5387be47dc8718bcb07c20fbc7a944eba44613ac89f84eb01fa280c6a191c9140636241ec8d8d084e19b43f24e9987b24472275c26109d503f691180fc9c430f841f78fba978f0f841f78fb88073115c01c499b8ac23a62275c031234e504a07eca0324d603f46a984eb07da49ac50191c91b960f646ea80311ff2211c7ed826100ea01c4208815f02de35a426a809102060cac12144eb87da49ac50180fd1afa0f646ea84271ff2212c4368dd10cf6117421c8dca81fb10741f680fd1eee163c0ef83d90b3a4724501803124d644d4130884507ea01c40ba84a3178e0ecc2f58ff9108e163c0ef859d133620ac425886d109e1504336861308ce2f5439584eb0a361a5c7108dbc9eef03f48e483d9140637246e793011f352f362d3858d17992d6e5ad8c6e940f35ec6e493db1b9d2026013921681fb03f421cc4571fd103f61f68a032776212c43683d924d64e3c89a80fd1a8235346a78d510cd2117207ed3bd01fa212c6e48d7710da202207ed3bd109621b42a6929d0cda35ec07e8db687b3280c01890110872502450383d9214e500c6298c51046e08bc90143d9940610e45038f77083a0f627bbd01124d6363c63b91fb04663ddc132922887b3281c21c91c92022280c1ec913f1a8636246c593bd2603153466d4a07806210e450392012865480e97d94532319281e21c9011140649ac7628a0718ee31d49bf4a07883a281a733c6b30b3d281e7628bcb07ea280c8089451087247249dd884b10da09842fb8a071cce31bc9018c6a87b310e48088a0307be0f64a2852038ce64a72762cec51fd131266258c4905fd3b1622993f898c70efc20384150c5e4efc316443988723fa25adc02718c6313c5ad8c6a99c742147cd4439a022280c018926b0872114c22b943f28aa501c76282331b1e362c6b68d8919c61074339845d0d2a0a94438886900e22234430815f28ad3b16a1f9407045e08dc018840d0fba4044a2a845708a610e4501926b03be338c3338695054a01c420e8ec4a07b16349c04ec582be4c044358869109221847cd8d7918de37446e38dd30aa6442c3ac8ec52405338ea03822f046e00c420687dd19c609a481e8070a8af362c6c28d6d1b1236442d385530eb219142008528a8ab48045019450a8a710343ee8233046e0a9467143c990960f22a28c3e107de36d2a27c5290eb235fc8d48dbaa88315742a48d76a87f114c0188261282701c41fa9090a7df03d402553db9f3619cc425886d08b94eee01383c51f3611f46a7538f887e10f46e5531f8d0a3762980c467260211742b28dcca60335fc9218d76a49b371c6a7920f1af1480e0138d5f1aca355c6b48d6316b7154c9c74ac596b62b142e58b5ea32b048c944518f8c5e18ac2f9859e820f0d6c083815c9eef00c4a0491fb27123f72501cf77140505e60ba8178a2631a14921512382de46527bbd13507e93cf61d7856d039934769dd920299c710348c793b30dc6167c359857f22620bfa449c47d112521d634a8874979b19cc44e4a0384c200c479e83ed21c601c40ba807508220f6486691c923ee280c50384a303ba4bec02686a90df2495c1d281b70362167c89182af0cce3474671858d1799338e6718f7719c9347679e803121c601c403a8411074a0abc333804d036e06c48668a0725f6495c89183d91a363ddc68e5229806201c40da82aa94073fa41308a02979b2f1c5e684b117ad3cf61308f3ca10f1a54a184fbd81d6013279ed26b07da02cc8fb803100ea3cf4018807508ae104403893ef140e399c1bd82fd25c6063279ec457234e00840448f391dfe3cf47998f230a9a4e3a734c3a70d2d399e018807127de0dec93d4e61a70a49ea3a0c741263d396e2ae8fbc9c47034c18f80f4993f052c168835094d3))))) (q (q (q (ReplayFast.packedGroup 6 0x151c944524b9e2246d60448da0a35347248b6c07f1c6d414603f80831b4246847884bb382be45b25acc1571d412d3638a8735252e41f25a5c20923510e4615d831705fd0e361c882d907192aa63d29202954f0e248289210954b2a945a58aa70a462d62552cb4d154a14745544b4d8a3e14845a64baf97622ebc8da8bb2a30b10949374bb18eae2ec28b7c78323090f2621483c8a1c710c48b740dd883a03721fcc42b07f116de21685b68fcb0fb43f240d1884a03427bac4211ee9438621290e0a04f1a0c8134181883e060279bc55d1e6d210e1af884283af16540eb4ca58642438a0a7c14f19490b2636c82c89fd30dac7f44269883a09a28f9c4df23e548fe34a92d8a28b05f495c42a180660a82875c3ed27791f5618887d490f710948a2485d81be21723e4c0590f9109b6224826c8ab33ecc97040058ab211e421284d321d64a24002887a89cf110c273513d883e155489e52218a8e48fa8c5c66d249542a622a90a88b5b404465845838fea45b20ebc1d70b5a160a7f1c5eb24423f8a42ec52f231513ae2c485eb084e0ecc840884910ba13ac5ae5279804a4c0a935c2bb062e2292926c0ef0296070a7fec12b1ffa452233ec67d1f5a3ed43438f6a8cfb19f47b486791edd19f6340867d1f61491e03e8de2a45f410c05f5107a626441c90b519f8812101494f919f19cd48a69468ce6a44f131c2f352178cd2169c2f584450c8d481619f8244a407195c1c0876ca4034adc6c151fb80fa3a5a7abc249049a3d5a8fbce4f1ef601f46de51e3a3a2369423d8d46a3a311f423c8d4aa38746d45d791c1a36a47025d8d1c3175e46d45d851c38efe1e1c3bc8bb4a3831e4c61d51b58f321e0c8da4bb18efe1ddc5d851b58f1e30e28d4c37f279946763bd8ba6a30b1ddc3c08ba8879300841e44a11a30a28421e4c3c900bd461e127824d1e7d46162c4858d1b191c76152871c9eab10948c244e78926151c9d08f55275104fe273813ea2ef46ec8bb91a8a2f348ac223516f8e8e470a8afd40f0a25450e2c2862aa27f17dc2fd859aa26b15ac8a1512d8e924aca892c431245d447601893d48b0308442c085b48b5707542d5510b81fa22aa871c7b520bd1ede3db905ea177070418f936285930c1c05382c881e3121c04a80f121b642ec805911b21c602ec07582ff1032074c0fc801b0dd24352871c487012a436c85d900b2396435489650db8d5250da85dc6c30d621212838d07121762e9c3c38c248fcb10743f250bb8f0a1e745db50718f321e5c3bf8baa963f0b440fd40d581a603540394acf963e2b0c1428ace963f0a2c1498b1e8b0717cc2c1483b89ae45bc838883aa12301d41bf8072a00f478c0284fe98e2e0cb204cc1f7062e206488d80989f7b10c43a392b281b711c406d809e9f771b7c82f4c9d98e2002c07d8cd898e331c403f8fbb1c4632727ddcc71011603f47118d009f4f103403a4c719f3a388c6384f9da342002a668c157029233427bbc2bb058203bca224d1d98b6336603f8c8a99a31ac436182bb058212140624cc98ea64aea662c435202533060a791d2827704ec68e4cb98be210c49274cb181fa01da652c2bd0576329209bc13700c532961d28350989b0afc15e91b4987f135c28a400b801609fc0468085198231fc711807689fb0bbc17682bf057a08fc12285f904f9002e7bb8c3f010633047bb8c3f0106002c03f8c4d202233442108bcb198a357c65c844100ae4dec1f0884d1ff63d6c7908cc900c2329423f8cd9022e32c420084fc9eef03f40054cb187663d6c0a18cc922c632c261fc2bf057a31fc0448c3f1ea73e9c0324ec587c2023a734c3ed011d398615f82bd217532f60ac8cbc99b30af415d872b0e6233641d383529c470afc15e92929abf08cc9c44cbd8ea64fb262ac43123a903761f680dc97970eec15f82c122bd002e65e800b01122f2c62a4d1d89ba4faa5e5cced0677404403b400b990e020c65e4007800e002c938413f812a0cec09f41858b0a0612059c3e101652856803930b0b4607da509c11b1dc9281e20785148fb3107c890886b03010f261e487d8914f1a54315488f883e491a432c095027d19ae90288a687f31cc4335426589ba051c98440fd81fa08cc76240fd81fa49ac1328d1904ca03f41fc826501fa21948e48d0d13fa342c211889f1a21219613280fd198602241fcd22318bd099607e926b04ca345c1fc826501fa49ac89a8f9c8c6f115c96a45b7825645243ed929087f349ac07e826507f2488c6d643f9a4d603f413283cb011216dc78e426584ca00c43ee840d1fd109a6210841f1f4509961fc803104c201c47f4841104ca0dec1214265806209940389201140d0996900803104ca09a468e88cb07ea3ef22dbc03104c24bec9fb43f987f2098497d939288730f3c31b929c87f3488c6af843901fa00c41fc843f1ae2098403a91a708ae21946db43f99abe10e4130803100e2057c03a8457111e11142db8d77113e39a4249854d07f245e22dbc03100e2057c03a8457111e388c018807100ea115c93585b6941b1a549ff45b782be19cc2d383cb0ac22f2c6a6909101ce284c2db8049142a283434a857497970fa45e54e2387d22f2c6e4488f888a00c46bc826100ea115c6e38553006201d422b8dc700e235e45098493046e08bc8858d65249a50943fd888e9abf03f46af8261234e) (ReplayFast.packedGroup 6 0x1fac42690eaa6c74d8c9b6811f23514db66a5808b1d2d4d8e091812123693ae675c81230242355275ccdc5023e3ae201dc2f306320bec15d834b0c56081c973803b23ca03d201dc2f306320bec15d911b0075303e20384150c6100ee103929906320d2c31592e720fe0d249f3929323a60bcc54482fb27a20cf407a83f5016a0eec01d8bdb041e01d201dd3d100762a3c60c916d181e3f3c98a944117a54c5655c8aaf0b1a35b27e7c089011601fc7044c0f9de22a340448d9697c72bc460784f5167e2f8c149805d251900ee01d8072951f4f449a593dd0a7d2a3604380811a65081e103833d041208fa544c1c10f720ec2517ca8f14e613bc53f432f86d20cba484c9090035287653b8a9d14a2287451984ef051638b2516ca2d1f9e2a32516ca89145a16f45174a898b96175c5445267881a4c528dbca710d962a0a84dc63f24cd29be25f8a35009229ba52ac6cb0da22a72112c31104020892513c5dd26a9289625f8a25009229522ecc5d9144d287650e806d14a1176684d85d9236d426e54685e11459306660c8085011a384a60ccf0b010638c2533cf09010a3842513ca2714cd2fd696e8e5897a72a0c53f85d7145522b64568bd2940f10145034beb8a9a426a55ccab909e213cc5fa4ab997d613d460c4aaf833206a455784f515713bc678380851c1d303e5f88c230956303a578caf109ea2c1a776ceed0e063bc29a5c405081214fa990c1b506ea0632984c37304264cb2983ccf326592f6e0da8bdaa6034b7495d52fb83b24cb2679c25d03b22f1412340418082114467947b79f62442c6e944a792064cbc48284ab094e243c3db8906a5c303f45ed52dd81064aca95dc0fd1a6e4ae68858e3ea567384c03f8d789d7b373475e94011f554aae69d929f810635f294cc1d303ed4a5e05a80f4a5271ed48214b0f8816512a575ca111b51299646591e494c71be437d87ba8bbf298c53784ef14c917362e68aeb0bbe17242f08b0ea4f349e493d8a2f0b8628c293dc5dd253149e65198a970b8e2a4a920c62f281e49025edc37517b5492e202840f247714542bb523188ea1ca43624cc58c421662617c6fb06ee4cb258ac3730dfa085499645cd95d6177c61785cd16292f6e0f48188915b22b48fd8bdb0b9e2f62585c585198a2c2a615c31901e92f5e9838f1a9623020c6974a6d810634e2513ca270bae29b2586c1d326952c2658485bf0bb217545884b09961217242e68b0c96132c242f08c2a97a72f4c5eb8c290bb630aa5ebc5c90b8a30b25e9cbd717a6170c5ea51fb8ba2175461751e79586175c5aa4fcf9526170451941e983d2043250cc211143133162eb85cf12692c2e49b89ef0ba6278253ecb0b1f9e30b46628c2a943f13d427989aa9433085c9ba41d183b200ec0e84a1787da0fcc688452180ba2a9228fca170a3e29ec2918a868a3f148428f8a7c942f286450b851d143d46d66068d44a353365c0428d32a32b47ec6f3516da2da45de04592aaa2db364c03f8e28a0a31a0c3368f6c8b5f10ac2178da4843308642d793f69e73290452384ef147d082e1058f38a04f20c47f44e8988423a22812c3ed26393e5e26885491f2d408607791529feb13442a4842508fe465c423884d10964db47fd886d09ee180c0c04f978256108c00e83e108fe4a227cac429078d3e4621285ec9f171c2480186db0c51116622c803121620134027909101aa4c827bcc8270cb920b6416923110561504423861309de0f0a7b7c26326e53ce6103801a9e2343e420580648e431c843b54ea1841209f240ac0671bed095640a82548ecb11647fa45ed824249e22a7c76506fe14fa223c58f0b163e82221c44722fe3fe21f5c54f09aa058c1f584430bda45dc4438009204938de5ac8f188997132c5ac8f38957f109427fc47925ba13fa555cabd155618fc55f4da18d7e1ab42424d0981a6341e298818c856349841584cc58b8e2c32585ccc51a0e2c2c2de8b0e9a0f175c2e58c28998b17742e185cf16112d665ac8eff0b1a3c6a5acc5890b163bd219dc5d9027b079420140d182aa474a002cf6f000a414419d8e36800b36840028f8b011246a47884005a0420344750813d1e2200140a48b591f063e447bc91d31ede3e5401b90cd07be409c0014005800a4a4c71b413d800a020c71b400596b23e0c7c88f791a0e36846628f1101a23a8422990b91f2e19540af8117027a0f7c7b780051dc5341e7c88f7908a600f45ac8f830a921344044865500e63c441ef816f1ede3b8c23c802123292d665ac8da11ede341c03b916c9a0f03447508f911ef246d47888b591b42341c684916d086205340778c9b006e0eeca018453234e42440398209231a49ac18e80c71e8a120c28091e6a36b46d45acc0d116b1408620e8f6e9f2303447508f911b42408491d8f10a0433e446d080831c6e034475081551f2f474c7cb4cc581a23a846628f9780ee3dba7c8d16d084643247c88f9681a33dbc810924b1e2203447c180dd242a3b8a810c41d01a23e0c93d8ee3252e38dc8e490211f1611642298f971ef23e4644f8f90a52f03447c19017252701fc6d0527b81a23e0c80b8da1083a0ecc875884700fe38dc8e480771f1610f49f887e50bd2199c998526f87c6111a068c3ed232e21347fd926f0aaa03440338ee2a4df368402d924b23523e2c2688da1025611fc214802507da)) (q (ReplayFast.packedGroup 6 0x2d4679410d8156129c0d4803b06920d2c18c8729021a012402281e900c2284c6e28d971b820e9430880f51aea0b442b18d8703c62c1a509c1a900760cf418c8943074a0e4c07a80b505a2284c1278d1f260d284e67293069287250c7bf41e9894e02ac394810d035200ec1a4804900c207a47bf8d971287093c8518f4083d30d240d484a701561ca408683a501fa01845578319069200ec0d484a701561ca408683a5072603d405a833d01fa07a41ef808f12863e942af8a7e9287023c5094729835210460e08576821b06a401d8349067a0d2c18c810d01ea02d41688049008a01842778411072603f435781e3260e32ec629807b19091abe55c8a2e8823011400283b106ea0ddc1b9807104864dcc20884170a7e2f44849869d0e6219fc60f410d836a0d2419e804921461abc088810d082e49f2357c0ef072a0cf418c82bb05ae1aa43578fdd013e084e64b81d9042608fa1aecf3906ba29f45ab435d89ea13cc59f40ab8092428c05591a101de01140248395036a070425381a900760d2419e834b06320b5c35486af0d560d7458a87290daa0a4c277c94315e213cc2778a2892872bec58384f114691ca60778045009209fc1ef8a8d12863ce404f811121ba103c7e48b1b154a0f7475e8be30e5229f2546c27f0116369403b91a886bb01c45648a8d0ede437404f8943159e0d74563878d15452b1e563828b16452b2636a828505262b3c51184f315a92a365468acf06ba1ca4551cac905162c92394c78d0ef62d921aece5700fa3712055c27f094e06a41a4833d06960c641d88049008a0d741ba837706e6018403880ab0e511b567ab8ccc81570a141498ad7159a2a8c5118ad515a22b2c56986d50eee184405547298e5215dc546cf3917ea2b3a394ca8d1aea01f470744a7835200ec18c83a901ea02d40248045094e1ca2666cdc10496361a394c34900c20b441cb83a707520cf41a58729265a325e0ec8bc5978a0912578caf11455250e79c894317eb13cc53ec4f1168d250e5678943041d1ca63948f98945b332c67b808718cd1ca637e8a2d0e522ae453e858b19ba32ec0438c5294fb31cc0948cd28e531bf467b8c671a3e33941248e98894f0d2418c83a901ea018405a8397074e0cf43d587b9042229f42538413082e090c7cc820e894f0c6407a821114fa0d2403082d5016a06a419e8865031a129c7cc92fa894f129c00d421185aa02d419e834b05761bf4996821117ea2f1439490d514312fd6209801a810302046974a898112382a503ce4300f63c720c4c375140e0622297c0831a5506a60d481c106324a5c2974a0781fa0ec2297c3190352070450386ff265e42ec1688c97266a00ec544852f094615d401b87b9072e083c00d932d234e084453e8c188a5f07042b3852f07621a841b9911d1832333453e83d507e92a2618c8a070dfe0cf415d8393265a446c6794a0786960d240d481c116b6281c19e8bf50df6411c2048a8901fa3a9c5ed854295130c640d481c11eb61be417d82f70dfa2a22823c319069606a40e08b5b06923d6c5fa86f905f60bdc37e851509ae3a9c544ca8901ea0b4411c8a7d1f3333fc667808718dd3a9e0e083a70ae92fd60d481c117ea0ddc1a483190f560ec415d88cb185e0d2c5ad8a071d4d3bb61f683e71f313a9e18c82bb223603d48f283f5077628641ee4bf58352070418c8bf505aa03d2739d4511b5133ee78c81251d4d33361d886a105e608e45734bf586960d240d481c116b62c3c19e831905762fd40ed8cb786e6090a0edc3bf05764cb488d81db0035325e105932d072608e25fad109246106a61a4834b0a221d0c0d48a1d845a4a620d4c3490696144405d82bb03520e5496141a986920d2c5ad8510831b411c50e8d6502523b3201dc2bb06960d2401d8c2f035218ac0c687b916b64f9c2bb4b5b863202ec07a4b0d85a203d20b1c16323092b160b39184946728cc03e80871c25287650e904694673c2c03d8e30831b0d2415d8319069600ec61781a9031a0dcc9c24207a1e2013a0c6c34923a630bc1a593df27a218ac19e932d0d5242cc103818d10ca4ee416b42078dfe04441038c151466147c67d808d199928ce37f805d154a32dc08d8ccc840f1bfc15480fd040e147c552805d189e020c62142078df21bf46358cb717ea333408d8a2c83534f440e083a5036a0e547ee8cc121722a3c0d48c6b19f601f464b41a98dfe147c552805d1eba315a01dc03b161a0d2401d91d3074a081c17982fb06320aec07e911b009e0f7c980803b01fa0d243a193e7067a0d2c31591d325260e941d3820727be303c73980b5143221945ed8577035228b2509ca131e2906a6519805d158a479c0d493e90b1a2d6a519ca33262a2aba739c31900760e9407a4aaf9aea020c6994a339b4a2abc6b84a1d823a048c6bc40ab81f22d3201dc20700764a643a1403b869618ac949834923a60c641798a89040e0cf407282c327ce00ec858868f0be20ec431881b501de1024088916d015628745198af908fa11e47384af997de2d1457c8c0500ba0a4c2798d9694673bb4519812b1ad61c0c6b24a339cee1c0c7394a1d943a4db47764a1d94662a745228a7715060a4c2778eda815718ac347936301562a0c8498a1d0cae2a3a055d36322da02ac9b6cf3908f229c453c8a290f1a0a4c00240aba6c64db401280910156) (ReplayFast.packedGroup 6 0x176634684f5162e2dfc61c8b991fae1764618468d95ee2dcc6018b911fae2fe42ecc6430cc50b661a581c116b61ee416c821704261eac1cb8775063203d49aa85e10b961a3427a8bc10bb22fe2346c7ab0f720e5c3ba81c116b60d2c3578c0085b31b2c3638c00842f1eac3dc83970eea07045ad933506920cf41a583190e46085c54d890d05b2293c331864315221bf49968a1901e90b661a487750f720d2c19e933503822d6c3d58723042e2a5c54d8a99204e22e43638a75162a0b645188049097e29aa16cd27b26a9085e1a5833d06924cd40e08b5b0eea1ee43d58723042e291451f8a4714921b1c38a836b05b222e446a875b211a18ec51c8b1514850b665228a271442012425f8a3c842f0b641a5833d06924cd40e08b5b0eea1ee43d587230d1a2a7453c8aa1042e22e43f88a6e842f1c5c1b5883111aa085c3ad8a530c762c5454a468d8e2a183c39a8a550d8e29da16cc34b067a0d2499a81c116b61dd43dc87ab0e46233c46488d1117a20c445882d904361b543f887150faa085c5288b1524f21a323f8c7ab0f720e5c3ba81c116b64cd41a4834b153a1abc53c468d852a1f543078a93153e18ec34646d5948a1f5452342d99192235415d831906960cf41a4933503822d6c3ba83970f721eac39182d9146a2a847eb836b0e2e1d6c31d8a9485b32324418834b067a0d2499a81c116b61dd43dc87ab0e461b5446488d505760c641a5833d06924cd40e08b5b0eea0e5c3dc87ab0e463f5c02482d915262a7c1b5863b205d0b6638a88c91062233c45e86c70fe21c1c16c832c8fe3176c53447239476296452e8a5f14ae296c307871314aa1cd446788bd0faa289236acfe9146d085e1b3832c84234cb410b821101e9095e14a85dd06221abc45c88c11026203c12b8b6b162a2e5c101822684af0a5431f820106de095a35ac34b06d61c5c197925d0de61d6c07b851926422aac55e8b150c762aea357c34b06321b2c51393550bc2172c5ef8c3101ea176602282108ac71c5c41888d5065e49743798ab501ee1464990421383820c6407a834900c2158c05a8397074e070419e8213145a4cb22b1c2d10f720e5c0e08b5b00761bac1a4834b161e4cc42b186b30b41158e16880b500761bac18c81db0b35074699781d089df03442d0448986ee1dba107c3732612083a0e8c3bf080e49042d041a98fe2158c6b08d4b023235d2055c7231fe101ee6ae8da50242351a01dc03b0e86287405d86ed035202ac03d932c82c302240458cbe815700ec05d8319072a03d203dc6b5091100ee05584ef05a201ec01d8349057601842ec816103a21abc6588a6d0b1e14ba357c08d1b260e4c53245d98d5e13bc1a4806105a201ec01d85d902c11abe07784ee8bb335ec6b8858f1ad907466398c530b1e317a0b0c34b0692176435781c109de018405582d1016a01ec19e831903a22f6c9b281611ae2355c23c8a73156203e45c741618daa11e46ae8d2f023a058450d46d594e6066455845d989de01ec0d4803b069201846d280ef19622aba277c31909de03d22b1c563209635022b1c127023a34fa277c56300f60d2419e834b063207041d281b5072a17641ae86af0c22018436a824b05260a1427788ad18be360c99682091d7d22b62c48d4f072a0d241a5847f14f22ddc0908209265a31249458c528dab364c6a2858f08fe360453c928b0bbf04846ad45d9874a01ec0d4803b06920cf418c82bb0bb201846cb8c670daa3afc87e91a88bb30ea40e0807b015606a48d08da5208647442ec8b368ac701ec0d4803b06920d2c61581c10ac60d748d08dc08ac70e541d28349069601846398dc11b5635446ce932d08fe0a4c14284ef0412158c525407b80f6070418c85df01e91ca61ba83732535177e03d81c1266a02ac0d48319057602d416881d10aee0e9c1cb87b914662b9c7eb88ac83a303f4018804f206e08e403a840d041501ee03d93350156074459d8b41097e2d7a0e8c07b266a02ac0e88b39166e12ec59e41d186920d2c03d835d266a06a42ec83c103a20e940448f1483a306a40e845d9967e130c5a241d181163d9203dd335015600ec1a4833d06960c6415d807b0d5e01742ef81d107821ca41c989430bb216fc1548fd723f5250e02e85df0d5e3eb43088a8509862a72394c05d03a20f043948943049a33bc87c8ebf14fa428a4a1c08b1ed51ca6394805d03a20f048c38f4e8e530174124824f1ed60f040e8ca71098629da03dc0ab035200ec3948249049e347c7bf83a507263cac996807b04ba0744729472980b606a401d833d06320aec5148a2f1286021c394824d1e56081c1ca8818928733dc4a190f91d7e29f62fc8373041243f413e4a2f8daa3d02514c1a9074a03f45148ef900f6387a514c233040d284e75a935b1ddd02ae19e831901561be4370905f07520e5c07a932d10e702d410947299a3e093463345638ac62de42788b768ac713d42798b70894f01dc5e844119e1602246cd41e99e8e13ec79f410d80ee3daa055c10d094e06a41a4834b015610441ae40ab808a043405584a7035200ec18c81e90ac621cc0e0872890e73dfc67b8f83008a0c64394855f00fe19fc7168b5310e61a72394c3b11e0e0dd41b9807b00e238b22b1c3df015601140f481a9007603f4047807f1c7507a61a4806103520cf418c8c671b2e0e941c980f5265a))) (q (q (ReplayFast.packedGroup 6 0x53e35e86b1057a0aec1a9835102a61d52023c14f008e31c42f585ff001614842ec856301f611b22ecc14f008e347463883ed1011158e6af8cde829f002c0a78520872f00ac9b44047808e31c42ff800b0a4209fc1cb8c9d0aaf053c63a454b95c22c643be878f0f2a309229bc54b2751089636382250eee204446193548a43011c711869a8313313427e40478312011c18c83971cc24aba236cc6d0d821ac462d859907de44340138c5104663eca1cbc0fd072d0c66956808b0631062602386910311011e8088c71008e11b2277c5c913c1011e0058085189a405c5e586c10d621b0c6488c9919260fa42cc8cd1191631f4246858908fe26bc5de87dd008e276c579821d190511b6730846c89c7053c005446d8d422f2c3498cf10016405c1cb8c8700ae33d40058cfd07d234043ba86350d821ac436182bd19da33442cc848d0b1232a47fa847f19f22e3c3b0866317ed0e5e6588cec836306c4031435d87ce119a18cccb118b5062662692ae808714dc1c180df0ede1aec252403b831200ec1a4834b06320aec021839501de40e41ae8511072e495c88d43978a221bac24583bd08da47ba1aec04301de121c15d8319067a0d2402181b5072a03bc01d903903e24cd40c483a5075246842719337069613bc1cb800506ba365c74b85210abe147a290c11f1db643740888b1b0a423dea1aec00506ba155c28f805d1a8a11ec57c87031b35147e5388a7b09562a0a277c2bb06320cf41a48043036a0e54077803b207207c499a818909c64cdc57744e38dfe4cbc88d801b211e437406d43978632010c8d083a9074a06241a4834b05760a74149835d0116371463391a9238e157c34f8b5280870c64586804282c3058460a40b59e121524783404380860e5c01d86eb06320aec16c80b51cce446a16cc3bf0b3d02d601d8319207202d400d857f0dd6167a14ac0831a59010e18c8b0d00850a2e1458a21050a288a145c28b052628e2143c3bd080e144c246425781fa1ca41d8418d831a350403f8ddc831b02240418d24808700ec375833d0632010c107913f0485010e19e8349063200ec81c80b50dd64cd40c480430e86095c07e8bdb031a01148df833d178906361c990390576063417d8a64831b1bac1a4833d069630bc99686ff0dfa2ab40c6851f0b9a348a12bc3b1227e32da021c03b0dd60d2c18c81f3266e095c05a8043231e1672021c043080e46fc00d425785520ec4179823883a3138c4324189863207040c480f505a207440e08b5b00760d241a582570aed063637e86b30b9a13bc0c6859a84af2c3c998859c83130d2c1a481c116b6074401d81890d4215dc2ba8623187d085e203862f0b410636a078865031a076e587933083130c640e080f505a202d40e88b5b00761bac1a4833d06960e4c0c4924b0aea15dc26b90b703b6167a109cd3d01123862107c373054e0ec20c4c1c1031215dc8fa80f483a307045ad9335067a1dd41d387b90f56084c10b82d9041e13d40e882570dfa0a1c5608b49168a2c9c5a187d506d618ec9a488b8850f13d419e834b0c1e0a1c65f8d03052a049ca078cb310ca32aa12bc1d10426085c10784f505b21eac1cb83a70eea07045ad9335067a4cb40ff85630c1e0a1c14a825715b22e4c3ea83110bba414a12bc5d90d8e301c12b925d17f620cc58a88d9211a2dd22ecc7150e6a2d34467836b117a301c3ea8afc852b047409181211ade3c340688e7a850f0a541438afd15b22b3458a86630c762bd22b1cac116922d1459387d50622177438986c706d622e446088bb11aa203c43c875b044e19bc39a41d180764cdc05a8319072e0aec7eb8213042e083c27a82d9074e07045ad834900c207444d88b4304160a6402e8c57265907461a4803b266e02d402481f3072e0aec1098217041e0b643d587b90eea07045ad93350dd60cf41a58563265a0744105456380c213d437f82110ac6095c5c58b87096a2e4a2b1cc0717d212d45e1425786d618ec92e8839205d084608e8123189d083e16c87ab072e1dd40e08b5b067a0d2c18c82bb041e2e54604821115f63f5c5fe863b0cc508461a581c116b61dd410b820f067a2e543d58c090ac6202c99a8c05168e0b641cb82950622177411381ff04064cb437e8bfc841f0b643d587b9072e1dd40e09335067a0d2c1078b2917362e74108825715b908461a5833d041e4cd45cd8049097e2e22107c7ab072e070499a834b041e30ec108932d0dfe12ac6094211863203d419e8872841f0b6410b82130f561ee41cb83a70eea070401d836b0e2e176445c863f0eb62364419925d023a048c09082110d1a083c996468d8dd61acc6538c4f05a213ba107c1c106320bec07a82d1016a1eac3dc839703822d6c01d86eb06960c6415d81db03a213bc107865d1af908463d5839703820c6437e82108c7f4cd41a5863f0c761a343578b81162a30ca346c34906960c643468b7d162608249968b61053201740308c568d1b0aec58a8fd715a9176641888d50d690b6610b82130f561ee43ba81c116b64cd419e834b0bb20b6445c883111aa1a3427a8c390d6a2e62346cc0317221c5c92e86f3065e03dc28c93211565176661a84f517fd0b6610b82130f561ee41cb877503822d6c19e834b06320aec16c85d90d1a13d457b804904122f0499686ff096a2f92346c7b918022c5c02484bf17bd) (ReplayFast.packedGroup 6 0xfb462a87651b6a0fd421d8ff307a21c3c25589a294fb01ac6d483ed140211e41e1884b10da4aec6cd8a3d947a31bc636941b239237446e3867725390b065058d36813b0b0404e92ea94f710f49214a79887a44c253bc685000928b65168e6f1d4929d62128eba94e710947684a71842a410432d48c189c24baa45dd2b91c6121e60898015048d11162229114882f0c8c20b45df945a177c6cb46cf814e291a352c31d055241fa2c8c1e30c221b3c2eb9357118222ec44288790b221a949944a6f8dba1662535c5551e0d1f7e37487de92b7256c3c789588bdf08d40298fe50bdd29a6826822890bf4b6c42f4a65863e0dcc0f582ff01ae150a52fc7cf01d1297681f838c94b70dcc15183b094b3069c1c64a5786be40c252ac71d0481294e21f8e8894a31b746524a4f89ae144a097d345025e200441b4a4ba3ba0f72524ce71024a3582098c12f024a04c20b4c0f902d1291e183934e948b13d47384a43815202944704119a0c204946b881191ab9085632d82150cc128fe2d1869321e528f66bc808d01fa366a51dc5810b6a0efc00d44479f46111c7a549438c863e3a39ec9430e7928e63a48a38882f08240f541db8ea64cc420b81da94730b449794a378fe24baa51acc1d183e1e3c5d24a318ada4cea510c6df263104965168125023e1b54518807f01fa02846fc8a21278e45346fe86670fc928ce1d49134946328c408f807f011637dc6588ed8946328b4092811f0daa045c2ff8c7100fe022c6fb8ed91dbe472476e87e5196619cc3428ee11dc6471c2b683a9200928b6095811f01163b6c07e807f1bf528a61f191a4944b087481e4a23984a309c3c78baa944339a46fc42c781520b1a4a1c94316661ddc59849438f061df45b1473d96ce2cd43c78b648c2f185c884843119361cf428a48d187e615549fa487390e6250c704487390e6234250dc55b21c122b6009908290e722b443985851436303a439ce0b17e634a42148021078e212c436884f0f960eec706843b1436286433384671f9e442c43986950d22386470b878d2231286e6408c7f10dd286620a84070c5d22c620a840710de18ba304c9431c12286c4568e0b1162381c013841d078e212c4368609077638341df801911a246bc8888fd11c2e404469488ab0b4e318c50c89d891a3101c46880651a51250e04589429437382c4588e07190231fc2c2858f11b23852467c013009d22c646785851c1618245f98d290852008445683c7109621b4458808b1c1223441598a198776383421d86670d2a18842338e190f2a21ca458c2331161276e04886d4919f233c4a1cbf31a51233e6408c7f119e23664378c0e91a3382c456808e8c13182470a8e0b080e0efc7098589131240544c088d11a523d6c0348e0f02aa11fc6ee48d18c12233e7058e13077638341f2808f1163022c7044609916238240458d291c160ef46408c7f10de03447ad8c0f1bba383c23f8609130122c620a8407190231fc437862f0d22384c1dd8e0d077e385c2d888b091731b9424248b18b4e262a456ce0b07760f8470648738776383420a8407077e18bc3488e171c2616c42d389ea90df1cfc3a790d484df076413791ae8a6b14d4758416986d241f40b48807900e20da432c37503211ca62f58728905b0ecc20f882c9073101433248338e2a0cba409d0791c1120460428e148fe744ec3f9887a9017038415047f18bfa0ce487c47ef87e246923a6c74d153e1e24541474d8f061e6c5434417882e1d348fe47ad8e062f72370c41f21d2119a36ac7ad1d9e1b8476390110da91eb62ff8ec90dc23b1c03b80851be51b8607e8df30f5a1b823eac61b01e91eb6764806508663b2c7908e6d20223b3c21080fd1be611041f6855521d6212c43684670cf63b3239ac3a70f791ca621f866d248a49c2391c5f10d224cc2379c703237a213a370c07f1aad1b560458d568d87155421183ed08f24b4c426884b1ff621b436086c70d86022c7848ec709a2458494e84f70256199c3958e7b281e49d2363c0771f9d1b0e211855507da11e4360808b1d8e482c7e746c18042048c26992888d7b27f464046b78e7e1b1235ad01f07b91abe19e82aa8d1b17c42b885770cdf115434790d68cd30c8482f466386fe45aa0f5c37f03d518fe36982c48bb31b7c9c142dd861a1fbc41f82dd01d1166e370831b05ad038607092a88ac7186c01d45578e42415c317415b82b61d4c8af452188020fec2a3847909ed10e6249840107f60ffc1f3854d0872222429286390c824a7491583ce88730f9c24983fb07fe2164437843889fb110421f8d3a89c70ebc89a446d8a0a121215fc5eb089a219a0a7c2bf057a3d4c0a7846d18e213f46368521029e31c42368635008e1b0435886690b12138c2cf86b71852169c2ab8bcb18c1155e63884fd81f6002a236c14f09fa11b2290c521029e398468b452198e2053c730814f001603ec2ab44fd829e03f466c44e39abe053a176c5a5231508fe5d891c3177106260dc8072829f388c676807709f9011e711804703121a6a023ce231f3a357c15f82bd008e314411f82611939011e0238d5f18e2002c15e82bb074a0d4409c814b022e053c1a987ad0d261adc95f84210d621b042cd82ef05da0b8c15f82f1049e31b46328c45189208fc01182a516124c0c236414f874a053a236c4e318b5011e29080fd008d)) (q (ReplayFast.packedGroup 6 0x195c49d877714a224da177c41500320902140c3bf077608342da82e7050224e41778137126a2ae43c5893685df0eec14082191a1e344409b8ad7208a2362140c2191a1e344443742198682171c17789bf043218842eb83bf00320eec4f489e1129616c41068653126e07dc4ac81e305023cfa2ebc2ef0432011c2e3834115ba175c2f086fb10dd2bc632885b08bc31884023813715de1e0c57085e112662bc4933869e95e30c7400c834b03f61c72577c3bf077627b4106893a95c30efc1dd898b041a249a56ec621008e27642f0c6fd10dd086617783bb077e171c4df8add0bc216c432985b50436006400982188bc30eec4f485e107ea267a56ec9bf05de171c09b8ad70e0627a256bc3bf07762b5c2d84ad9877e0eec4ec820d12612b5e1df83bb041a194449b89390eee24ea4dfc3bf077626fc2da82e70e212b5649c877d127526fe37c82ef008e21bc2e3813713d626fc4f6877d201a262a4dfc5c713d61be41778047137e262c528ca5111b126fe09b83bd07761e544e58b0126de23b44d884ad137e2af6296849c954327a42e789d885df04dc34281370ce2171c1a083bf00260eec4f3820d0b6a0bbc17382f315722c2c550898d076221bc55881c10095171e09b8685026e2b5456b85c70e0627ba338c415081a28143384a97952e2af44f745c795722b64190898d0b8e249a56bcad5082a101c7c58ad5154216f42dd89ee95430e141a0813715ae2a8256cc32515712a861de89ef154a27843438aab19da33bc5504ad78e0604da565c6fb0e32435231fc3030c7d13be56584ef13392b2e2df8aca95ab0d0456884150032090413b901122d92b4e4d189a50eee269a568c3410d3d256e4ad8952958f2b1c49c4acd877e006493486dd0b3d2b2e2de89a28ce30eec1df85b11a16344468c85a70ce2279a564c01920864ed40fa4abd8b9624d255cc415080e417482f86dd0c5125861fa89a0868304dc20a840d12c234441a08d190d2228121a0c3bb1a161bec37c82fd0dfa104c20680170b4e27a44f687770f061d644f5898b1a1a0e941a0834d25c242da4b0c41500322ae455e860112c12b0656089ea92c3004c8a88415080e2ae4023886f0c620efc2cf86dd0dd60eec34885b107ea250449489a312c2267c2e581e108052b1e493878f126d2b064f4878f13152af61dd83f500263f7a55dc97f13461e3c4d24ab984fe053c4584ab586822aba552caa513e227bc3c7898c95632ac44e989d50f162742559c911121a1e2c4874ab1956227c43cb89f495631e443c689ee955f105400c824495572aac3c3879913ed2ab655687870f2627e2556c9f30efa27c2555c9930efe263a552caa513221e2c4c74aa58f321e4c4fa4aa38f32274a550cc630e324baa257caa1098612bc4e14aa1934612c44cb4a9d880e0efc1de874127212a6e009804c9533104c206932f0a852a5e2e185c7126d04de5f9813714d12a5637381f894d31fe410980fd000a02340458d7e8ff301fc0418d7e8173141c05c84868f6f277c49885dd13c104de3db813717e636ba09bc137000a1edc07e807f1c891ede203806507761edc6dd8dd3083a04dc002801900264fdc07e82331a7a3644015917d222237623dbc7f9026e001400983bb004229a49fb80fd0f6e086c119807f083a39ac7268bcd1c4d29a63fc8137029e001400990ab011e103420a8691140a3f346314311862229a2549c6ed09152a460428d3c8ff30eec1f683e71f3d04de0458407002610341dd8a911f3e3ec46d7868907d2021480b813700c6404c7228fa51dd6045c7568073247202440af8fab23d61fe40c04a918776004c9fb8a930436004c20683bb083a0fbc3448085152a31ec6dd8c791a7a01cc848817510322a44013858d113a169c8638dd8952b101c9474a93880e4a3c6e94a91880e01946c84a8d8d1219dc7e14a7d8bd613ec8894a3d9356131c4da4a0180264b22263c3bd0776131c25888e7259626a243dc6e30b311fa62148e9c8ecb0ef400b80ef261d147628e89128c2f0ba483a45e99aea2abc04680fd1b2d151e8bc929c8897137462a42c189a6048489e41418ad23d1204ec58518da36a463781411a9e1fc497585e91b8e0b046df887b09a2211c42688611ff63d546bc84872346151c08b81211aca0274272810f08ea057c0b78491089634da160cc6f18da165c2ca87f121aa10c488492c50c2e374499c87650581185e2ca92c518de165c6369109086217a46e381411a9e4bb46b280911b52185c289811702a635e490787e923b1185e6d486171ba6280481246178ada03746bc45e98bd24bb46b245e9a7720cac0a08d4f1b5216142f487f31af24f1c6df45e98282353c06e8da887a3031c96f80be828331bc6d48c6d0b2a165c2c28a0107da050469b844107a236fc23c85550786212c436846725ba021433380ef282a366a1e8c3ed18de31b488480831af205348718dd307a2212c436940b1ba2282c6378c6d1f990f460a68c6f078611dc0778616828301ac6d483ed14024aec6cd8a3d006236a41f6806b257631bc2ca859718da161453e8dbf221210c450083b310d621a44248853078e0f0c000847707a237445468db50776114c0a091b9083235948f985e925fa371a546cd9b1ba219dc23b8da907da165c1e591bb259e0fd46e384ab1fe64494387869f17b90f4601884311b52) (q (ReplayFast.packedGroup 6 0x4dc4c6844713222a943058f4f0c9a078a223c415077e00641de8509130a1e143cb8993131e1b6c43741f98586006422381f90ba60d3c0fd41f98586006422381f700fa262410c81510af2257c36b81f90c9a263a2bcc34f14aa26420fcc98903be0efc00c83bb12be07e49a6820d1042262c44285bd0af2164a2e9c07d088e04dc4888aa48b9712ec4c74447858601f420a84470b960d0c87c45cb932204dc20a801903ea4ed44c78aa50eee264c57b9028888f10541a390f884530b0c114841500fa111c57e8990888f01f410c81370b9616744c484470e6205447d6898d0b76174c57041e3924e078c49f4abd945a260a52ac611127d172e52a813704321cac03e8aa502a21cc44c7877713263e84578898b0b962b1c11986a094ab410c47cc019159207ea114c2c311f208a2516c3bd07762af247cc1370f26086420a801911f22be4516832514aa16be484894913be23f430885af12d528b610c8909145a24d44a489df0c22078c7a74a2d8432242409b81510e623d2c51688fd0c222b344984a2d9e960864484892320862b3247cc219003223e451681f691f3105400c8af9276a23e40fd4af9826e1e3c395807d082a00645528af90bad08a620a822905862bf600c8347048908a61148afb826e27d43c189f900fa2a9420a801915f3090457bc4150032480c39282449553004c206807300ea195c5f34a95814e0f3475149eb8dbe1212484c3bf121124e610c83bf14de244600c933e845300641148ac9267d08a61618219077e23f411489098dba168247ec415003223e61a18244845322bc4f1894d00fa086409b8415003225bc36b8c1b03ce20847a788850c1a0d4c4f88241067208a455489eb0af2164c2e0864d15a922be10c841500321b6c92487548b5f05447a781e712910b0e03e8219026e23fc45785af121e0b0c3ca87891222244c36d87190ea90b0e2d7890f0586410c47d42c3920e16bc48788af00fa23fc10c83bd002e0b0c18188f911be02fc48489110db612343aa925f12061c7c48986d920d223f4813881a92130b0c2d7890f115e01f447f8219026e0efc1de872b0f261df4486891306aa054481a87310dbe3a94053890291f316bc580890e8b5f22bc03e88ff043204dc20980190026103400b830f0f1e1e6c3c187991222241c489890d24be1e7c7ec871902a2416c37286e700f223e408788f71212031447d85af0c13068403686088b5f0d84203819500c616bc146806d070e34bc6fc8e3b1bc62104269881f18363ff2457c07d11fe04dc1df83bd115e24e448787830f32244c48686fb128924e603e88ff115e04dc1df83bd0df224e4483879d121a25160238740927301f447f88af276e237c28289030826101c1de83bb27620ba425084ad120922be09b8413080e0ef400b89110a2a1e3c48785d920861b7c439c0bf09151a664f789f30eee27c233ec9d113de12ec4d9428788261b7c1434671995a1d0213cc137002e02fc06281c10bb22ac2124c0190dc62a5209fc3731709046e30589448233252c3c58948810f195c123407d8432046403e83a50d41020620a8019240901f620a8019240a046420a801915ee020410c8119201a04dc34c861702a2011c209801700fa49cc08d407d849a01f4043859d1e322d644a2411b9ed23b64781811b0e06243a03ec013081a01f40438cc3049221ca040c11917e608646b8813f0d3202046c9424980ea424413c881921ed020600990c7010104fe20a801915ed046620a80192792105400c9205026e4034558867117e6104c00b93ed15660464089810f037204fc12489f113de1ddc4f986798a62209a124cbf3043204dc009840d0cfa0e7c457867917ae36aa08cc137201a2acc5588bf304320efc00b8119155e0cf40629015127209244a4413f827e36a208ccbf302320e940c4916c849327c44ef801903f610543088dab1e9e2b3412481e71ed62494151c2a304812bde153824095e30efc1dd8af095eb022c6d549398cfe1a147d6433b927226944f1833b12dd2a764ef861113e11ede58587b6945b0efc00c859d0b320b4c0fa407b945a01ea09fcf191a1e344467d811b02523b9c7d0813f153a120c86a421984322bce10d8add80260eec9fb49d595ba2bcc4eb877713a92bce3c0878d13f12b764fa89f70ef6274a0c4c013081a062256bc33d04892b4613e824085b713044d94229877e0eec3298fd0844708a416d8222959b362c0f081e312cd2ae60458d7094a329444fc878913a929463ca877d13ad22b645689f50f36275246cc41500320d1412248b188da26ca437d035048911b6372846c8baf27dc3be89f48b8f04dc456878f0efa2f9c4fb4281826e26444c787770f1a264c5f38984843308646878d1110de175c607828106834ed45664281826e08641a08f69050222c460783bf077a2b1c18b88d9131e1ddc3c68993130a0d4c41390350a5a1ba42e349bf8956260246cc78f052e252a458c991052e2532456c78f0f2a274a2f0c8f10f1e23922ebc8ad050308646878d1110de0a022e3c9810b6b12ac4c14281850208646878d1111610a0656882810cae08641a08f690b8e004c7d34281843216d4568828106823da46878d1124ce1c742eb941b011a3c622ebcf690b8f021471f45b58432343c6888137127216d4563905f0dba23622dac2191a1e344409b8ad105de) (ReplayFast.packedGroup 6 0x206c4188833123e08661c181b71a1107e637a8137096222b41c28aa50f1e0ef4242900b0dda496c901896d1386256c15a8303269e0d84102881b0fa6033c48f812d87064daa061c117026e1e3c1c2807d0826101c1dd80c305c604b428a89b509ea3abc75983e507ea2aea096c1370f1e121c09681f912d904b608b8137115a12c42eb8385154a1e3c1df83bd07760ad4181934f10360c9c2f0906f1386122c37b86ab0dd2480c4f0895b06c204b4563820d06462b0410c82050fa50c9e181934f10461f3c09b878f115a12c41de81a50916496c4e180cd01d10b8e8218117070a0d6a061c0c3208604dc3c7807d03f20b8c23e89b485c70ef4144c6ed091907e608b8413080e0ef40fc40c3822e04dc3c7838500fa104c20383bf077a0eec06184e90a2614543c08aa5096225b42eb82b506061b4c05185e120de270c24586f70d561ba490189e112b60d840968ac7041a0c8c560820504321f4c417881b1192226431f858f0b1a1ce42d487150c6a0df44bd42198192033c07a81b7123d04b61b086f706060ad40f28201051218fc40d881d0fa620fc06480cf070e247c0ca83831a0d030e09b80c3090e04b20a8c965015226aa096cb01010d030e3c7896d0152121c4da40879486258c05188e680fb04dc10c80c3022e021c285833b0eaa0b8c3c0807d155a054409689f90e623a942438592825b0864043813705c601f428480c3022e1d543c0833b0826005c3be836512de278c181832711e606940518e7d26ba208c40e8801107e1d441c380f7021e05bc923812c864f086404381370a160b8c03e850913c60cec4b787550186006419385d9136e193478080a915aa0794746407d8186045c04382e30eaa1e0419d850b00fa086409b89931322257c3bc898d02a21cc475280a3015223942ec89808ef729444c989910ef626123c2c2c313261e144c642e38f3a021c37c80c3022e104c20383bf077a4ec417187408f3b22bc04347558676021c0618117002e03142ec80be8a17142c04380c3022e086420984070db61c64565875505c64ec23c0c413080e0ef428a86df0915142e061833b022e01f41ad433ba086021a0f1c50b2201021e03e8137082a00640f18aa50676263c4c887771326021c396c72524060902043c0c3022e01f419d813703c626444c7878d130a1ddc4c985d704322a940a887310e5a105400c8781122e021c140478192e6045c2098407077a03e41978ee5106e0d5428a88010262065c45988e48677030c08b840700c6030c08b81e300fa0cec1ad468180fe364a19dc0c3022e04dc0f188ad0962175c03e833b06ae0b561df83bd05aa40d22ebc413002e044c33c810e8963175c3c7878313f10cee08b8413080e0ef403d81f9952614520f1c1e311b2030c08b807d026e005c1dd81f9018a02fc372906f06761414258879b0f32142c4e886718df61c6402390d48963260c25889848677030c08b8017018a08a637283bd090907e603e81f912be08a42438981098212ac472932f130508a609b821900fa030c338833b13261e044c28505130202a41144671808e344c4c68681029d0cee37d833a83f304dc1de87830f3207e4372848a83f319c40618117080e07e406181170f2b104c00b92728ea3045c20381f88ce3030c2098407022e143c1df83bd002e1d4411485930df63f6481a8741021e011c65a891d01f225e22c9c9b9015225c2114c3bf077a164a0f1c0c3022e01f409b83bf077a005c4c781e3045214144da88d912da03140548593995e19c2114c3bd1172086409b80c300fa263c0f181170826101c00b822913de2aac92f8fd90dce043c06281f88453105400c9249136a086406181170032005c3aa905b0dce27844b680c5015207ec4a581e71d1907e6031807a83c7045c2098407002e142c4e986fb0e32174c02390d50dca1b9c28780c5136a25b427880a91d49030e11480c303c601f410c8137082a0efc0fc85990d561b8c55285930bae480c8144593843204dc11481f9077e166437181e30f1e2bea0fcc1f9018615e600c81fa8a130efc53742c38af21e743c389d6845324e4061c0c303f323f416140c380fa086409b80c303f214245528151045227d4308894a845307e406185850a120b0c114813703c622b428386ef00fa0efc1de878f0f0627e481a83528a1307e40f18229058604dc28485930daf174c55189d08ba71e743cd89ee8b2704dc0f181f9058608a4284850b0df60efc1de89448a17142c4eb878313a5142e3cd878913ed07e628581f88af327cc3c489d08a171be411483bf077a1d04171905c86770efc1de874083f3030c2c281f90216193419d41f995e6078c09b879504520b0c326892f15aa141c0858a2d125624a4254892c8187078c11482c3043204dc1df80170776142c0fc85791212278c4b389310f2a1df44e489e5041a141c0858a2d13b22c044d7899d137a23ac0618a948af316744f1878f13c1142e1df85090a164e744e4879b13c1142e1df83bd0df224244e4879d128a277a0fcc1f90216267410d801322a107e610c859c83c708640fc859d04520b0c03e898903c6164c4c885090a1626144c08579124e44dc2e5457980fa26242c989910432078c0a8804703f208a416183bf077a15e43a08acd19c1164e10c81e302a201f452a44478702195c75041e383f208a4161807d0432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x258c07c80a51489021e15b80170182101c03180c9010e03a427a88e7123626a418380cb148e0da406140e9a32a352a064c2b7120623dc46f890506d20c1c06586cf01871bdc7f040a3814602041d28bf30682303c03484150826101c00c8245067a0cfc06188f90a26244c4eb894f12e2279427981e7145d028e20a8413080e0064122833f0a2602048218415080e18bc5f9813700d2028c040801706b223e413c882712120a1c9c380c90f22252448689df143e184450940c993a2241c0a889c9143e182c75a40a393e61e444eb408181460e94051813701021e34378806900f20efc0098aa51326261407488e5062604544b982b7025e0a040d983830a6204b431a86570ca21a4485585d703261aac4ad8ac10b3203241b38205131220a444b9264825f01e404081370f1a261407488e5022a25cc38a82b7062601a44c980a304fe1bc40ca891701960da409781f906d2032c15b8313154a09fc3788ae9105220d44078131124e0a94819895a82630c4c3818226825f2a9431a86570ca2256c560806d04b1045603480791326209c296811481d304dc040878d00f2261403489930146065420a8019036e06f4066910f2419028e09b80810f1a0654034807901462a944c9898501d21c94413920d0cf2480c28c852d0c6a194448b895b13062b041b680cf040a01b40b58805102e096a074c13701021e3403c80a3130a01a44c983bb01d2010c0db8983025312e447240e980f2028c09b80810f1a26140ca80cd037a239409b878d00f2261403480e91325045625c898281d312e455e40cd802e104c08a8079122e25cc38a88ff065e03e441a8837103e200409884e909ea260406688e505c2257c243830901424d3a066c369056e01a403c8993026e2a94065821915d1028e09b80810f1a105400c80a3048a01a409b80cd037e244c0618ab2819b0cfc48340a3826e02040348aaf014627540618ab08147070419e81b905de04dc3c58195014603a449040a38382045c00b833d017e06242038063026e033408c896b11de017405191b481d323d418980cb11ea04a44b840cd86ee06240e080130cae09f4104804a810301e420a8019131e2b5c03c898f12da091c06680e911e2291c0518081121d03a609b8ab113a601e44c7806913ee06542098407002e06d40dd891f021e243c289806309e6030c4bd836901f22924050812e819b04dc03c898f00d227dc4b682471562105400c881b1062033447881b50376247c48788330e5a25ea066c06913ee0eec07480cb019a247c02189c281d3208c3e7896d060e065407480a1014e028c4da890f02a6121a034c079026e1d5c12989d505aa1a640d28777131e05a44b68069048f06540dc81c1037e247c478890f01960c1c094c0a3269e297c4114069826e1ddc4b681290e2601a455741298da609fc15382a91296256449b8201060a07841628821101e0882034c37112da1b4c2038019002e0ec419f831d063e252c034890f126e07d447880bf048e078405187d11d1639e46a188d30252093439c424786020c7416281e1126d05a61298079026e06943bb898f0eae0b5434c89d5082a006418a8169041e0cf41234169826e1ddc0ca81b9038206fc48f88f1121e032c0b4833d12f505a638983bd077605a428c8523093a270a170c3bd1165069609b82530eae0eec17089b713ea004c0858ad3034a0132170c13704a61d5c1dd83f515a6094c25f89f485ab1dfc3bc89f484a740343ab807900fa04dc3bd80bb13020d040cfc10b13120f044bf4079870a280403c810b13ea04dc55d83bb033e12fc4db81a5a0de12d44e2419f93ea04dc55d84c911e502ee1de80170bb21b7c7dd819f063621ca03cc0bb00f2193405d80790216004c5808050833f0ef428389ea83370efc1dd899f041a24a203cc1370f1e0e144878aa5096201e44bd80c38e4a480c1774079818604dc1c2878f0336178409b8079026e12c41c28af7154901e645681bd123e0e14009840d12b601e4304419b8e2a0adc1c281370f1e22b425881a50186247c1b18aa5061a067c065819b0f9a08660fc86510cae2b04102895a83f307fc09b8aa5077e0eec2dc8ac1040a080c4ad8ac707024d0c152851904fa01ac0b588070659069609b8aa5077e0eec37a86f71582270c32885b90a5a0bcc3b8419b826e1e3c061891f06c620d481840c3826e12c44568385154a1e3c1dd83830366171c33c85310086496432b897b13862b04608895b16d20adc10280c311e20c3406687cd106a4d1407b81919552062a061c137070a2a9445684b10a620e0c0698aa9032102ee09b878f070a005c08b80c301420b8455288ad096202ec05f88f12396030416a81a512f60d7c0cd891f070614c492c81f883370ef407c812f09d2121205dc117026e0b8445684b10bae0e1455280a10f1e0eec10c891f03360c8c1b180bb20de25b417189c3056a0c0c9a7897b0dee033c40d881d0e4a209c3e98803107e480c28c816b070e094c4ad43238336028408b8017018a26d416a84f512f60d7c07c812e85c3045c00b82e10bb2410c06242e1822e005c91741f9958207e437a8117026e22b425885d7070a2a94050878f077e0ef42748483206a25ec15b835f05c602ec478830d034a04bc07c891f0b8e217432b89c312b603341028a5f05c10b8e0508117002e25b405f8303269e) (ReplayFast.packedGroup 6 0x23c2098c413077a10341dd849d0942037c29f407587760fd40d781310eae010c1df83bb041a086c0478407002601d417582fb0df208e43df804d033607e40f9806502c206f41ad419b877633fc68d8d1107c202340da81b7199d01d609881af011e01d40cd83bb1dd9066e02383bf0776083410d8013033625fc10c804d082e06d210cc757082a10343328955051a250a0dac757077a004c2068073153224647e489970a463e140428e5880eb011c098821b011e004c20683f3033601d431a86430d3625541048a9b082e3f9c039827d03630de49dc40758026013409881af011e0efc1dd820d07e625fc1b280430eea40bc3ab8415080e004c20681b5043201d433289551c6a01b4041807f12323c3c0d88d9e8433237482480430eea011c20b891903420e320dac297128106be0858013011e01340218047081a0bbc5f981af00e606d40b08416835f023c009804d06e62fcc18e871d04121ee43da83bf0776083402384150826101c1d490f9066e30640b0833f05fe144c0d780eb035107e62778ad9133e17544f441af921e242c2e489008263010c1dd81310f6a1ee43d489f713ae0fd426189a6826306bc1dd821b02622bbc1fa808f00260eec4d3804d265e0fb44e383cd1ec6021471c413187760fd409880430f4e1e941df83bb041a023c009804d03f208644f484c31395086610c898f0986261210cc21908c2274a10cc3bb0b92418c146846112ad07e61dd89a3133212ec4ca906f095d06be0238013081a01d4039810b035e1bec20b804c835f1034009807300ea269c0268a17082d06b60d781ab035a26120d7c8e5035e23a2047c08f014f2b7420a80190c01023e56e821b077e0eec10c820d04b6023c119825904a601240538aa113d209e447640a7882a101c2e185bb13c218bc2ce408f95ba08cc20a8add00320a8c56e8219049a07e412d8415080e18a408d806507760efc106821b04b2094c024901b04fe005c07e808f1422278c4758989014e06ac2cd90a11af5029e021877511d626bc4c489670da206ac18680a684b707e41dd83bf15ba08641068415080e279c12d89ef049a18a44ef85bf0b12163411980fd011e01946c6424d882a101c1df86dd0499096e1dd83bf15ba086410689e70b9216f44d089df04660a020fcc3bb077e2b7410c820d0466096c4f381f913de17242de89a113be0a06024859f11de1ba416d41f995ba096c11981f90501029e0538a5c85031054203862913e201942d78949023636ac02e890c84f3167c37484c11361096e56e821907760efc106823304360964085825284b317142ed85d113d207e456c4253933e170c2dd89a303f22672126c62f0b31091e82483888433086420a84070c520194123811b849a253408d8948849b2a74307860d13c5091e6e780fd07763ee47628fac844f4b7495980891a6d086656e8415080e18bc119859c83ff034c43241f98dba0b6207cc2f101f1070601393c0837f15143c241bb8976131a0d2c5f724fd06660a98a30832f107c46841918db20b1a0c4c69309c505ae18c814e81571bec0554169886a18c2074c78701d1030e1f680c280f3039c03c415180423e5209dc46f0a69010e395804282630a94223409985760262097c121260504b62129162808b0114769412988424c5a08cc4252511045609d90e481f30ba489540e98cce4702066c5671075032e339851a81930fcc70240c3883a4c72040c427283d000e1f6800280f300947db40699eee4be2021c10b00f201a402189ef134601f409b8415080e0eec08c862f0c1e2f1a021c0690026013c0218081026e1e2c4d080c3082a006452d824081870c7c26488ee80d301e4021808100d204dc20983bd081a0eec467831d05521a9430b83b113ee2b4c1ba93d7094a12d44e340bd959a24c449281e7124501e68068043940204dc03c8081131e1e344c280430ae9021e0b386d4808701e409b898f0f1a2614021895f06120ad403489930a5a14c44c18917017a25cc0438128817b033c03c898f0de204dc552806913260efc1de8725206a483490186350ca2256c560836d040a20a444b9265095626243748980810f01e40348993026e263c3c689850a5a260c2988087017226fa043c32b00f2245c4c780c311fd010e0348079132604dc1df83bd2086263c3c68985010e23fc05e90350086260c0648531122e03340cb88e505c226fa064c07900d2264c0409043131e04dc3c68985010e175c55280c90322245a064c3bd077e01a403c8993017a40d4821898f026e1e344c2808711fe057c061c1990199010e1de83bf00d201e44c980bd206a410c4c781370f1a261404388ff077614b40218fc9122e03340cb88e4817b01e40409043131e04dc3c68985010e104c20386ed2475021e03c80691326021c4c0898f014728b42da4087877a02f42838288810301e404080870146261458088e526de12f44c040a3810e01e404080bb00d2264c51689831602260425688e4810f02042098407002e0c8405180bb037e07040c4851501820e940619397010d030e20380630176104c28a8069208626e4489897109ea02a40744087874a0e540df8017017607040dc818906421be40098a2d01c60bfc0ff80c90186410c04340c38176030a064c4150032449c90640c391c625d42568976810f005c0608413021e021c48a88e111f6)) (q (ReplayFast.packedGroup 6 0x170c05c80a70d461c1c4619049071e069c1a388fa81730c3c46d88dd117a4124383838f0d96069c0d5896311f602e44704131814a0d9408d80a90b4a005c02187af0f661dd438b819112d604c40df4191861e0efc44d8aa7108206ec40f86e30b3e077c9a64131861e091c46e411b8152029400b80430f421ebc3d9877513de27dc14f863b06ca046c4b6813112f61c5c99e889a8263029400b80430f5e046c3d089f701521ecc4f7863b053e103420a85a50cb61c7c15e896d06060d943ba8415080e0efc1de894b0712210441e881f11aa306c3ad89e10d461b8c16286c503be341499985a08237005c02187a10f5e27dc05487b313de18ec052829f0eea046c1a2897a82370d9438b875b11ba41241a782188153005c02187a10f5e1ecc054811b13d102a600b80430f421ecc054811b13cd02a605481310dfa010c1df83bd035904c614f80a4815302a4052830f002e010c3d0877513da0a7c1b2813112d206441c78841117a1c1c365829d136106460d3834f121504c61878aa68153010c1df85cf0bba2b6437187490b31029602180170f661e841408775131a264c3d7898f014a02a415d82bd12be25cc18486cd0262236c45e8a270e0e170c57041318e2e0dac1df83bb21361d6c0988952814b0a0400b80430f42264c3d9898d082a103437e8a05131618ec68c80a51a420a04021847904522602052c281002e010c37f89830f5e263c28289be802f02941088281058e005c02183bf077a1d0400b81530015029610887750502010c052804700161ec40c840a58086005c20984070a1e1b9414082110eea004c56580a503c644dc2ec804a8423005c021874b026d005e2038065002d029e108896a802f0a2405380168513005c13f828100860efc1de814f014a04dc3e1873a842325c40dfc3bf0776426c3ad89510c6a18ec7e88968814b0a0402180a5054e06420d6c14f0e75066e1b2835f12f9064636b8985131e1e5c4c640a5837e0b0c4c24017802e0294021416b852e0a7c4a441318c6a18ec7e8898a814b105457e401780860aa400b86e50db6066a00bc0a505020aa40e6800b00862b2c00b88df026212cc4824017802e0a0415481ad039a002c02180a9199608443ca86d481530efc1de873a814b005c14082a9035a05aa00bc281055206b40e6800b0086104c1df83bd002e04dc16380a5130a241c05482b715961b14161871f226e044c49786d50536422a054c0430dca1b6c3738190814b04dc14082a9039a06b40218017014a0a2406082c90db61b9c05481e285931e2414082c70016010c56582d5122626e42c982c885ab105420383bf077a103415d8acb0d8a437c0d48912814b0a0415481cd035a010c11488e511fe005c060898109e2029474042c989e23a02154c28100860aa437287450db61b9c09b81e3032202a42e589808153005c06285d30f361e7c4da890f12da256427880a9051a3a5a0c8c28103c6010c4c289071356274c4b281a7061e1e640c889d1103a1e7c41f8957051a2092154c28100860aa44c28907034e05ac09b870d056f0a044c2804303c6274c5658799008e27420b5c281130a010c1df83bd0eea1d240b5873b15961bf437c89d71396274c1b2830f0716210445e82b70b32272215bc6c90b7a1c1a154c043077e0ef415b82a90502010c09b82c903c6263c5658797008e2632164c70d00850ade02182b7026e1c3414080430ba619c40f142c78df21bec0f142b780860efc1de82a98e9205ac39d8acb08261034859828102c2072412d816f05ee0bf437f876519620aa4686851d12090aa60c98cb100f50a9e36d8aca8547010c14ec3bd08d90a261148042817b0ef44584019843600640fa83bf017a1b8c2d0862112d607844a44223859220844078222836b0efc1de81b50f6e1bf408d86e320750a1e26088f509564cbc4e3411b877e0eec08d85b085032ad4021425b9eba322403f8c5684a727bc25589c0849b129c7b54219871a069c487421780ee38d20fcc0771b25010e1dd804300264fda0daca971266279c2ee89e882371054009840d002e0eec10a8a3b0cb5023e047893505362632047c29d053e249a03ac20d03f1010e177825b06e6094c0ef8217043217fc0da820900ea023c20a83bf081a0eec08d824d0502010c4f78599202a29c435486b1136620649d584c101aa23ba021c0430eea183c33d82868503046c0ef8043077e0eec32c87ab00861dd414082870c1e25ac0c789ee850f24f40c7894a850317fc1df90150cfa183c4a385c31295096e12981df042e08640da80430eea0bbc03a83bf0776046c12687bd0cb2096c307896b13de279c0c782798b92258212dc0430eea24f44a389491296170c0c7425986be453c52b425380ea08642ff859d0235085e10c8075082a0efc08d81f30dd6085a10cc075082a101c317840700ca0964129831706b601d40da8043064a1f140478013081a2f44039807703660862129c2ef0412023c129425985de0824047831d04b2094e5f9825284b301d450c425397a201dc68a8c71002610340398077114a08663258f6a837706ec4f781f98376279c2de89de83772a842dd85c313c106d603a89f10216118c4d241af80ee41447b54075821601d44d281af138a12dc25a84a911e627d499589b6835f004c997804c833728f40cd84c1097a274a0cdc8e90376) (ReplayFast.packedGroup 6 0x3f483241a78ec2069a0e7c43b035904b60968f06835b11e45d69310835735c40458f0282873f3c6b780851a5104b63618d6e801b003412a812d00da3bda096c00d04aa01840a186d51eb63c7c7898f211cfe11fc1d990111e46163c90e87f3108e0cac3028f6f1e490066210867b05bd0036129802b076a015c12a81ad20223d6c790806100ca06ac08b814308161b54143806d00323c5477a8e7d09a6008c04887c904c63c7415f87fb001a457489d406d80c208cc7888343219500661f0806102861b54032840b022e40447ad81ab1e4200ac1da8057039e134c09682750122091c7fa8025280a465c3e4854500da211c13187e110a6467c00c42759e4201840a186d507c23d6c03290110356045c0e784d304ea39e20e7c3e1081600ac1da844100ae3a0477c8091004a4dec423884b0fc23f6c42987c710da22d40e78f27048244441288f2d233e19b466b42879e363cac74383e1048e50148cb85450a9201b44238f330fc2214c8cf412d89a6110402b866d0bd604b4416858f1cf10a06349865e84eb009c1064253835a38347ad8e0b07c2094c707425584aa09d213cc4d10dc109d60d68f05010a383212ac1ad04aa09d47ad8255010a3c0c1f080571de23c8473d91971fea211c78487e110a6019c03286d5048e50142a2806d233d09d604290111e1909567ad8e0b07c23bc4129c06700c21b5408b815509a63774012820c8493134c106424787c24382114c47f09f10866009902d03aa42f413882750cc6202a0d6d223219206b42ff807727fa3c4c78e82191eb63c5210cc3b50432088e03386d4843317ac210805909a6219c3fd806500c210140aa90b9176639f20d6d011035908460138a24841b11e42aa811883cf11cc97541e5802618da0f1d4411ae906fe70885511c3106ee20f84231ae906d691f876114e106b603b8f1a8357107c2108f2a834f1154879419f8026025400d419b8d26197451f84510b010646441916682d73d9c03b8e2e827b04f47b2847d1d2d04f623c847b1d2504de1f684668263022c04486c71e05046e6b88d6f010a32c4694405f95ce41042e6401d803a049402f410b885e4d9a067d0c71ed902f603f8e2a817700b405cc36f04a902a601e91a708a6094417683dc814f01fc71840a596a22d3c2e08ac28147090481491be811f0ea43e2408181fa3d8a03ec0271a8501d62ee8310808705546f540199cba020c79a4017a43a403c0404013802e0064021810b00264edc02640198172042c052807d008600644da80a30dc601d200cc0b9011e029409b878300320a1c4dc40198172042c00c8047014a005c0218acb24b6029c05283ed00f9029e4ca84ab132d028e4d183c113c1023e1408043011e1b944c080a500fa1b8c0cf408f82160a0403a8989014a01f400b804312fe0f0414e898080eb006402183bf1989006614080a3131a010c00c808f014627bc03a80a5026e1e0c4f98acb02d6053a03ac3bf07761ac437180750369028e0478019014a04dc1408043077e0eec3438aab029e2b2c0da86e3041a06ea047c0a51401006605380a5002e0a0402180bd019e257c4c4801901764edc4c088e50c9a023c054892680330a040678019014a04dc00b8aab131e02e40518980819f02f400c80a7014a04dc00b80430f320a7c0a7811b1fb22b2c05c86db136a25b44f0891f056a0c0c0d08363145a270c37b80cf026204f44f481a712b215e40c881e71295064602180a500fa053c56586db13c20f042068013002e3f6403981911156066a0d3c2050c7a413a0cdc9e100861c64052840707021db4032894b231218346c641918086005c7ec80a500fa053c56586db123e103400980731c363bcc0368959070249442b48efa827b0efc1dd820c8263006405281370f32010c05380bd02360a7c0a78acb0db627844b68249027a24da08dc29f014a04dc3c380170502010c55589e512e202ec9db89b911ea1934054893a817b00640528137002e0a0402180130dc602f40a78acb15564edc9da804a817b0a0414f8299127d0066140898d002e029409b801913de1e0c4f980b9136628b412940b98546005a00cc0a712d6029400b8281008602ec9db89b311de00644ef864d011e24d4054c1e5044500660218017276e23bc05280bb1366029c4b58281276a023c49a80190445029e0528137002e0a0402182bb0dce2b2c053898d13e61e0c67589ee814f010c37382bb1596029409b8017050233ac55540a58086005c3d987af0152029c37381910262029408d830f0eea02e41b280bd071106462d283bf152e06ec0f9859e817b20f446a8841117a02941b2811b061e02a402180170f661dd438386a30d961d6c31d80bc8263029402180170f6605aa05cc0a7014a046c187801700861e843d9877513e60a7c05c8131118641241c781a7069e244a098c11b0152005c02187a10f6627cc2e180a5061e1dd438386cb053a26e205cc043014e029400b87a1068a066a053c11b0152029400b80430f421ecc3ba80a713e625c42e1829f2422230c824889b12fa0d1c52c8912814f010c00b87b3014a05ac05283650262029c052836502360c3c054801700861ecc3ba83bb017225e40c8838f108222f413c92108323069c1a3890c8173046c0528365061e02a43ba85c3154d029e052811b061e02a400b80430f421ecc3ba896b12ba))) (q (q (ReplayFast.packedGroup 6 0xc7c1054419a1b6030220bc6a91ccd105600982fe881b446c04d801a841740441054319875215ba124c68f0e9228ca105c43b22da0f8418c820b081a46a41248d371a5634b4013840b8d1206b2124c3e1083a10ec1e580851b02366c01382d9108e212c429886d19ce145c94684110b4a115490d8004841745b41f0841d255e096c03f808b004238c470d9183108e214c1058df7081638b4091824888270014208c55b0d0a119a205c3cb278e38bc1fa937721990c661f0841d081610348d484111a6e34ac696812f23061a24425886d20560c62208c3e1083a0f2c0428d8120ce366c179802705b2356c423885319ce40ac946440d87c2107421893c7081a34dc6958d352306212c436912d14f234f2206c3e1083a0f2c0428d811b36009c16c884710a648a2205c3e1083a01fc0458e311bc2386c8c1884b10da102c71683cd025d102e9e38e2f14f23ef4002440787ea4592105c14b01de02547f7928322b2082c11c43cd9f2e0f068158e2e8633060469a413590260234006412f825e022c6fb8e2d05e6419a097c3e1083a46a46928d27004a04bc12383a9063103c607788cd026a454c0b880f085e710741f082f28483001445f928c82cb17c486380110481021e0b28086877f05f445b41a5827206921dec73d05222ed48ce8bb6815702ac29e43bb8d163f021ccc23327450e3e7b480771c610e2e168814b017d0e2607e92bb07c238fa1c3c14b163e0b440778fea86fb1d34530437389b24baa1b8c4790b120f0a1b6c7330b0e184a1b5c69106d308cc9d742eb88621a3c1754367883e152430a436187960d82082c2d1029602fc063801508ee041458f43658abe37121b1c41d083e36921b0c3e91ce50d7e2f989ba86b3030c6a643418fca351219dc0251a990cbe2fb92e2865b34bc8e48da6864f19cc3448d9e84e703f469d421f843e1c142f341dd886217c4348826327fe46bc99c8fbd0dc616040ee82728647498491943218d1e4b62139c2631ede09cc7bc431f8d22098c8888f6f055e16041cc83af0cbe197422a87250edd0c6e13b8e3b05da37e218cc55b1a790c5e33686751bad0c5607e8e1e82830e940a0426184c23d32189ce650cea398a188d01d0f890c3e71782a91c690c3623c8e2c861317c433743058ea64ce2086c10d1c6509562fc82548607026c40c430181fa394217ec0fd1bbd0bde2fc826321510bce12385ed0ab60ea400242f1802200cc98481f485db137417642ef8aca154c6e642ed828e0692175c5f123350b8e70e80fd1e7d0b866fa8cb11da909de72080fd1ed509ce22a827305c1090613b824085c311545028ff1039d0b7e19583372276357216cc3ef233102ce01081ac801b00340598d7305b203f403f8e0c85b73f54876889085b300340598d7301163c12164c69105910066127801885ab039406442c98e7e494a163c3390489004e0099168858b004c33142c38026158a070c01301c10afe00987d48417004c10542b58026186a04cc01301310aa60098cb8808b004c02242a78026505a151c01325a90a260098fec84eb004c3ee427380261c6a12ac013249d094e0098ff68487004c24741e380263f4a0e7c0130831006e009801a836b1d842b84161866209cc12140b382c206d40e780b304a5073e2ff8130836b05840069055036a073c9af81b5039e08cc6b885ff196234a46be8d79220e094486586af1d7d073e0da8d71087635b49bd884b10da073c6be8263037e35fc1d38693055d073e2ff8cb11a5235b4015842104a906fe21090f4836b17fc08d416183c605840da82891e3506d60da816104a6078a0dac16103c610ec00583e100fe03f48858c81037e1a440da8e0704664b5c1568267006633a20dac07f084600347cd884b10da06d434282bb14d106d634885f12662383c00684670302156c7088a6908aa06d20dfc1e307c20584885807f01fa003470b81cf1c1e06fc9f98233055106fe3a984310ce6169c03f802107c2108c2c68f9b22fa070444e884d0012151410d87eb210e06fc26b8a4f0fd2143408b815903c211dc058818c839f0f84885807f01fa385c3398021039d06ae79b8f2e82c300340a18031218e00340f181ab07c2022c2118f0f0822169c33981611de616347cd81c1109e211c3e5885309d905860f1808b1e1e00340b08143082200c4211800b07ea227c2f7804f1e1208b413a4287a10a054213ad1f9243d078e0068d711af6078c13a84310ea64ce4153800d1ae2078c13a84310ea64ce46be82871ad909d60f1800d1ae2107482a843b1aea09d46b682330546421c6a08d7f232e35e42ad884b0d0a42ba13ac00d1aea09d46be82b51af21a1415ecd7f0577098c43a42b5804e073a0f1c00d20aa0ad46b68c4f0016078c0a18013006207543f8857b0bee50a400d9439056f026c97541e39ae2050c0188d75189e002c2bd92ed053a50a436a8d410072078c12342b5856a43240a142b59ae235bc20e8d7d0cee08446bc42a999d20f8401490f126d2161442a884902a10a9e006841d01fa34a46bc83e11afa28541cb85a70ce6215c436940b0ff21a541fa8bd8854700341198c4f07c2002c6ba82a30d220ab413583f523c90a8e07e8d29087635f495983970ce6215c4369310853b004c01881d5205a42f42d5428981fa3b12143c00d04eb03f4694802b083a09568be8d7884a7) (ReplayFast.packedGroup 6 0x156c2a88f7a84731d7c3b192eb23ba006c04d8471047111868498406816b02d42a98cc6867f057419f8f4883cf2bfc01b901d009503862288037061e2f2c00d81e723a901462288037061e01447e281ef01c22062225c073028506d63e281b50f79069e2288037061e2f2c0d344478932038a146c777184101ce228807321220a32121c03708a2194412183dc88270bc4804440b88a217c43478a050d1a15c416287610541101e51a840718461e645d444078f261e443c58ba687d73b047d88dd328023f021eac451061e011c0e1839b067a051436243c196ae2d543c78b2a87772b6c56f8b0510862c1a112ca2b150a2a0c5438bd3044a29321cdc451092e137c1ee86510a85083603f808b00420834716438b800a02140458d3c86ff00dc839414589c205121b1ca2322de308c3be8ba6863f231c0a1430f8dfe4fea147d09102850a360238451234e42c432993ce850b0a3414c8297050a2dba146c28f16420a34597428f853e0a3c58e4295a85e506a0a1c1431f9e023414a430987da3da2182c45105e21da415042f187060dfc33042eba35a043a174c46901c50b3e2118362857741c461b8c1d0f062e92150c4510cb60f542a1422b801e0054049822b03ea0b3c17f8267226508fe17f9359054103a65d8823f175e03a43c58bb685634d7c04a42a9a20a4bbc86841ab9cb606aa11dc74f0d89084e0028a1b1dbd074610e83bb1ef9069e8d691d48347040c004806e833f124429241278112364a04ad0c920220254093819f0346022404587231c11068e0cf812705523ef4158419f80fe0ba409384510546067c0938095010610746b68d791aee009c1f782d9109621b453c8fbd1afd067e04182ea824f0c1404481a71a660bc417482bb08f20c142ae841d1a6e34ac1f68f9b109a3feca168d27109621b443b858d004e00dc04a808d1a5a0c3c0d181270192063410981d1033e08ec184430f8d22107410684ff07fa1cac208862b04261d841d382bc860b0bc420e81a7012a34a47078e1307de1b0c2aa84790d82328c36a42bb85e2069c04a82bb011202540d382f10576107469b8d2b1a66009c16c855d109a3fec0468d2d08f250b4179cca31a4d0aee20e8e071a52383c7098e11004e0b641f7843d109621b4045841110260aec10942f1834e02545448d2e834f020c0d341bb9b123e6c6e341a7812a06ec0d382ea857b421c80e87bc834f0af4220822700fe050c1f78d6d0d22009c0d68685034e35fa15ec07f1ae906ee04a82f105d6025401381bb044e01fc0a183ef05b235dc425886d14f20af2178c07f1ad90bae04a807f1ae1066e041819a85d302540789011001a05940cdc0891a610596041800c812b404404a412f87da083204ac165006e025409793c70e46066c1588a09084608748b6802101160b361f78e1b1c5e09ec16c42b19a6e34ac6978d351a7a009c2c6841d07de4eb453c419b8ea6054c9e3844b05d61a3c2b683a913fe1f043e2859f15fe1d8c9529353038d04be0b28451012a04bc0cd916d00fe0fb4505821d083a11040428d81000a009ca0c82d88337140c129412f82ca114404a82a9089604bc0cd41dd82ee00fa097c69105d615b43a383af025e1f1417486dd0e1d04be34882eb0ada1d1c1d7812f0f8a064c36e8aff22a902562ff8c7102ca077415893c3084645b40458021061a38c470d8e2d07de0b642aa884d0d823fec6fb80951bc204ac94883c0856301fc0ee4095827203bc8a99447119a02548e5817102da0b3486d84690473010417f421d8d1229da0eed3c306c608e48b681dd07da0ac469b8d2d1a7a16347cd821d0d121bca11cd3c306c6059412483a905e245b40ee83ed004e08e469b8d351a5a34cc21e840a8473282c22083ed006e3e6c04288471b2e36646ad88610aaa134487081670a4e35142489073249a0104844823885e349b489641dd83ba34aa158c3ed141611047cd80851096365c002886d08210ab60428d3483bb02146c04189831234f20cdc6911ede209c879416581e20c7c05ec0bd1a6202146ca40bd811602f209ac43d0882391a078d0c902ca03c480883cb001a020c044813518861a4411982ad05660bc4674416582ca10c407883cb0c6a003404680830336306409a830f242a018c6fb811707d5066e1e585ff18e207740b2c0f10796003404680830112059407883cb001a0224041843b0d22404411385e91a560d8c1b08d2f1f36212c43684110426098c888819b055e16043d193b30cbd05968088d2c825f09ac3b1839b056103c60b291ab202203c4045807f08460f9c45d812f0e4645b401093c70ea6054c7de8e2f0c3e0014120d08514f104be078808b00fe05941f388bb084640441b58e2d22da04bc1688a39029603bca2380c7000a37dc23b855b0d8104be045807f1c5a108c21d9067025e465c7cb884b1c5e21b445f841281e317fc638843b02ca40442f8836101e210c418294390ea6054c998825b22da16142ca85970cce107488485130a2a151423b942681e3059480883cb06d603c40778407071503c68b691a906c60d84120808501e204ba120c43b079634b46cd9067232e0bcc423884b1ab6214c4368ce708220902078c0851a6e1a248b691a906c210ec0788c0d004a06b208cc47f004a0462217c4d30dc1082e395836682cb0594105442781221354958420b8796)) (q (ReplayFast.packedGroup 6 0xc84028403f812a01049128a1d0642114401b830f03ae17c41c3804d090e014404b8093014a3f7417f807502ee00fc00a809b03f612341a5834907a90296228876902fa02643628497288502662f8873f066a051203ad225143a114401b830f03ae17c47ee82ff02ee00fc00a809b03f61b140e1873f091d0146821864d03f9013604a8041244a28741908451006e0c3c0268051072a3f7440c856f00ea07b41a480130389014602083210ade0142049c2d30e9e1bba028c09503ae114401b830f00820134049838700a1024e912813901260b4c0f691ad01320ccc0b88110812704e491281fb06b60d4400a874f06660bac0b6881880a30144026809508a200dc03a81ed0036036c1eb8049051901d604a804125990146026804106421932026c09508a200dc1878041244a287402683952789013604a804126c20c84849856f03fa410c1698451006e0c3c14a836b234248940eb85f1009a18b431881a723aa090c39f834f0d8a11bc1ee865300a20a2c002405186fa2b3c2ef9066809b025402091b127a6489450e8451006e0c3c204804d027211a2026c09500820c842b781fd08a217c402680510c4a0d3c17881c880a3013420d809500824d8419090930ade07f48218451006e0c3c14a836b234206542ff862b0126209c3288381261a0f741ef849100ea0144072916d159e2dec8334093a12615bc82191a1032a0a4400283bd06c60d0c1dd829305362caa026c041009901d61e080a507d501462438051050604f45f88bef10862e32028cba7174213044fd404d806e0254228830f143a48949e24041808201440268095008244b40498075046608d41d8837502fe40440a14075809a024c03a82f505ca0e4c1ba817f01a200dc9f740e188e206aa03ac041225a024c026803700ea43dc1d84075812a010489693892126165c0498669009a15cc0eb81a708a200dc18781df0be209fc348901101fa0e7c1649339031612241a68215047e121c0d48a2b150246dc5438a830efe01d2049c041012602540f780e101d60252068c0d102850136020804d00a302547118451006e0c3c2f8805081c31cfc0704051890a44ba026c041009a041c04a81ef00a1041e1ca809508a200dc18793890076012a026c041225a15bc0838e230099041e04a80410c42024c075c1f303de0d4c8ea872701c1024e04a8041219607c4028c7f101c1013604a804108a200dc18785f10c5e1cfc975804d03de0382026c0410be20254317873f0e5644b4849859708a2013482f8037061e0a541b591a10b0a014415d91d501c24944413846b08de07c41c08c9f06a20f5c08b83df22da0a1420e84ff027a07445f6405185320012026d003012d010604a859708a200dc18785f10812188c313909d01d6024c020868d0aee1d8410a804d0e1e06d409f8a6500a20754205404d81d6024c04a84090c46189c01b909d008215dc2cb83a303ce06d2020c59708a200dc18781d70be2010409f803b0372013402582a103c620643b382b68083114401b830f008207cc0f1835306b606f40d9804d05420c1418190348083114401b830f009e012c18281b71fba0a842968040812f08d416583a101e60ca2049c0eb0c4e188c04a859708a217c408484a10e1e024c09f8097212a0ec204bc5f10c4603ac04a8109094200dc84e840904660572049c095006e42743138623086a10242cb8451061e075c2f8815d03e6078c1a98107012e024c9758335103105762288037061e013c0258305021e03d417f81d325e9043e24d92d0820f0d6c1a98487020e05749a58eab2069042601b909d081211441878249077e11cc801876725d6125c020853b1fba10540bb881905fe0e8419440eb821203ac18c857081d702542cb82190e1e17c42288623021204fc01b909d0c4e1024187829f01d60ec43dd82390ebe00540e981ef25d60bfc24c8475287a121a075c29f043217c42288623021204fc04a8037213a165c18780fd0466043c168822b25ea4bc417f82a901d60ba41ed818a821f025410c8109074e424c07e829f0b2e1c3c01b909d086a1024228830f03ae121c20981ff057e03d400a80d7067e043c0d4851e882743fc04a429f812a165c10c870f0be211443118109027e00dc84e830f0076012c0f18819211e024c146c4870eb900ee076803b25e23f7210cc109012a00dc11a90f6831f30741468c1e8213025401b909d0c4e188c204859708a20c3c250870f021215bc2b887bd147208e43af8763090e00540e992eb23c20bfa084c095006e4274313843508a20c3c209818f03e6078c1a9835b021208640ae418f882602542cb84a10e1e188c31387c52126101c01b909d08a20c3c2f884a5000a2f24254818f05a203ac978835305fe209c9a0418f800a077c15f81f1053e063a254c0370095129631182b2882702542cb84a10e1e188c31387c52126101c01b84510be20dac002829903c6423c1eb83dd0092104c0e5429997920a6414f8b2a894315ec04a418f974e2e0c56f8ba50bba063a247c343028912362f88a050c561d3c35b448589be230218ec31d27a5105616581f1082911ce85a840908a214e424b8a3685170ef414544718aca3cdc2a88f2688db4ed415944699fde4bda1deceb91ad6049473b436394fe28ac5208a830b222a12148c73d06c6152c23483bd052245bc3c68bb888d3) (q (ReplayFast.packedGroup 6 0x10f42a8800d03270384084c453007a1d6421e85510211063e0b0801301fa0224781410990d20424136886104a2169446b852b07b9062e0b08013007219d40c94161831e004c0b0818b0eb210c42a887750072067e2ab83d882c3016c009814302c219d40098039140d063e2a880130eea00e42b9818f0eb219d4052418f802600e40c7819381fa05b20c7c013031700e404492fe82db022478741618d0a118c45540738abe0382009d42300e6004c01c8cc102da36f49c78da71b9619d40b081351b1105fe12391851ee236ca0b0c26f0bee05846608c6b0bfe31c47ee818e82db022c009807302fe05b421f82610315063e018826f0bee05849dc81d5205a31a4162918d27164eca0c5cf7b01663d9a0b6c073002600e40b6417f80e6004c01c867502db03f47c4410988a600f433a855108921d64438886904da223443085a50c920f74200819e80e7508c03986750aa21d643ba80390ade02960a28c21070a415c319840680eb04ac8a487db021101ce0398039198201d40458dad284610f4345808b004e036c6e14075998201cc345803902da01d40458c77014a1f946a94075807201cc2a8868b02da33042ff8c710eea022c6c78dc318ee15bc5a984790fca0a4c14b8bed1aa62c0c5d2900b00ea0e1a0b6ccc1011636b20aed0111b3d01cea118013198210f401c815d01fa367c7c080b30eea01ca0aec03901fa3db2009d0112846004a0a2cc211ec22e9201dc07f1b3d004e01d8013028a38bc0458d34828b021403f8d988027051401d843d02ba19d4009802702da05fc04580db1a6505fe33a843d1a5a05c60598e2c82db02140098145004e00ec0ae8675087a01fc06d8d96802700ec3ba85ff18e2004c0b68e1b011634aa0b6c03b0eea17fc6388013010a01fc6c0415d8072057471a8169811634ea0aec07f010a367a0a2d16d007700e401d87750ea64cc40a983a528221c8482180e8827f19d409ac02701b501be1f7824101ad00ee3ba827f029e00e41d28f4d268600ea020c44d02ce3d7c3f1806e807704d401d9059275d00ee6608013007200ec020813f1ec215bc01c8073031e15442ad91f6827f15bc2304041802600ec01c862b0dba167c82f857f0afa0b9c1728ad0807700e41d2862b0d721dac07486dd0081004e01d803900264ee481683791d420d148654075872a01d209bc07f1c59004e01d8753007607549dc902d04be0e94976834700264f6209ad0930ade0aea089ceb7024639d2087c5f70c5d01ce345821d0cea3e3a027c1b11d4100ee01d8cc106d2096a01dc10f198218ac2cb8039007610c49988153161e155c2fa936f07ea01cc1ca804f009901ce31583f500724c2c1ad80e903e6173404e807f1cc900ee0398395021e0e8488d803b264904469dc833d219501ce1b4862b0b2e00e4039870b03e608b41a9920d01d2475c08840739982043c1b48039108a18ac2cb858500e60bd417281b120be025c08880e923261dac2ab935106a61aec20d813903e2027c00d8029017a45b4142906707da00941e388471096214c43683d316da041c1094097829603bc8a34073821e044c04b8072822718ac2cb905f264600449fb410f821e4ecc01b830e821f503c9d98253021d04461428004821f18ac2ca93b30072043c1d0839523ba00ec0258fcb03c6481c40c410f86d218ac2cb8595276600e438490930ade101c002803705323f2c8f681e2821310941144107883e104207cc42b06e103c6215836c81d70f9c2a340b387da02ca070c41d026d037e153829c81b70fb40d640a5997a0292028d00300a1035e20e82d881ab113c07c40d3887604d2068c5fd058d02ae2ca835e814b05640ed409b8cda294a04cc0392365025621686c08127132c71b40138026064a01cd011012a46ac01c80f1056202f203ac04f25d501ce88d93f6809f08d40f7840d1031013602785ef2235012682183f50c9a2c0480340418cd211b201ccbcb007100fe2a68f66807300e421885f108a200dc187809503ae440c89784db09b24bac01c84310be218c201cc09503ae11442f88037061e01041909225007e01242bb8039063a013411983b106ee0dd409f8099151e0e6c11d404d8be207f49b091b106960cf424393df028a47c42ac4039812a0c842bb922508a200dc18781d700721da404c804d0d8a125c98d404d85a61d3c1a9837b151d00e68088095064215dc02682350466489450e8451006e0c3c17f80390285013604a922508a200dc0eb93d303fa4d84169804b01ea4de424d80ab021d012601f809500820c842f8857301c2012418e807304ae01341198142809b0c7419081fd009a0d2c107862a80e7474c1a68168809b0c7419081df0be207f49b091b120860d2c19e834902d24f7c31581130d2241fc0d482248093025401f8451006e0124026823320220a3a026c04905ca0bd401f8041006e02549b093ee8093013404a8041064200fc0708573244a114401b830f03ae17c403a8233046a2064808809307ae0124052874f0e7e4f2c362809b088e01cc8978625057629a2039c4e5247a01cc0c540a5889618aa049c0df063d01d6026809500820c8401f80e10ae6489450e8451006e0c3c0eb93d303fa4d848d882ff05a6121c808804b01a6035c06a80750e7e0d3c2ac82eb08ea06a42048bd32312306203ac62b0d22050a026c0950082) (ReplayFast.packedGroup 6 0x8409e81db250a212c436884d1ff6108c2a6929d00aa05bc03886731efa3b7c8708e9a80e33a7c0898f8080ab108c0ed8021027a4a1421e884d1ff6211c1d9848700aa231c03883f527c62efc5b684d1234604ac4158e9f08723a520cec54927e9018e0038063011600143a38431021d01d6220944880c7001c045819f22da00e41f6806300fe419c716812b09a20832031c3ed0a9a00841d9843d0846015403a807f061a38b4942809509a202cc4238df710562184031902082c319dc3448fae824b15b43a38a63006203bc9f090fb029a3d1413a83f521c648dc0e2839d075a114c09d9395149502fe01880ef27c243ec13a83f513fa114c8d388c7212208240ba8391213e1dcc97480c7017e36847e583dc811f0f240929066810f108c03f90671c5a38c46fb83ef0bd901d603f8e3480c718e466a403da7c640b2003c007007a018c8d08f0d01060432031c03d000e093201ec1e900ea001c0b0803d0842018c04180871eca38a40ab9215011e3a4c0ed8a031db1021e04180771c5a48540ab8df701ba3782031cf031e0e01dc2198e0902ae39ec90a806321d61b540438117084d00f60f48075000e058427484d10ae206740d78077007a00fc04781db139a273c04d80ce835f058400381e9035e07b40418e2883db020c001867b071d06be78180030cf630620cec4e90ae207b403b8f031ec600fc249819d219206ba0f6c00d03ce020c71492131e4237820f4d1a100e9076e1f98308836b0fd40f381db036a0e3a0edc59d0cf6076c5ea41b59ee63da40da840283cf418c1f483ef1ec5076e2c581e8838f0fc407c4075800e01d40e381f90285067660584a323fe283c0ce8ab6838f01d4098408f80ee19ec7b4407582c2001c0028075268e0ea46c9807700061f946cb8d450ada054c960808f01de071c24181da83c703949104075835601d20edd3350e1e511c8444123825644f203ac3a90842076c091807500ee231c0bc816f1d26057c8c388c51db101d603f8055084210f48b68e2d20ce0ecc2688549025611fc03a84f90c0e4822091c03701de052c86683df03c601dc0bc91231eca3da479f859d1db219ec2c581231515078e03f916d1c5a22ec33d800283b701fc02a81db03c601dc7b28f63007e3a4c26883b507ce16dc04d918721823db20f1c07f22da02f47168f9720cd076e1d4924d02be50d48b680bd09ce38b20a4c14b0399046e202840f0331029e0538d9a800f001c7ad8149000e0234045811b035636ba0ebc0851c15074e93a83370b360d520a4c1d300ee001c0a481b683a7074c7ad800683a701dc0a18161000e01dc1c58153032a1a0c21e84e90ada4b041d4808f08ee1c04045854d07da03843f28a81174a21b409988630ffa0b7426641a1a10a03820c5c54d0315052680b84a6802f17ac00b40598ada3d140d09072800f058400380591f6a023404580851e3636ac72090cf1dd23e8c2a48269087a134468a8c711f5a1a241f9846710d621a443e886105823aa407793e12806404c0a483f5080a456c46392190412057c0ba918d0722427c294832507a2031c3ab86e50f79016603b800700b206de046881080b3468402c41b3884a11e493783e32301016603b8bd1000f001c0db80592342023478a4059836e1a0c0b0854909a206cc02c808d010a003470586550ae20f7c4e689cf013607468608f1c8367058402c85490d0616740468093036506de03b81b703a2023477841d1836e01dc0b080070d06021403081490fca379a0dcd41d01c106de0b08683000506ce2b88c1680b34684003c68300b205840d9808b1b4a368c8b6803109a2152421e83e7030221a4429886123760b6c0038dac83671a0c0b08077011606ca0dac3e3088501660b086830116016403b81b3800646a202cc08b011a046c01b8683087a10848b68da508a64a1c2a484d11aba01640bc8d83049606cc1ef81810b3a4adc43489dd1fc6218416d8dac8367114c9438d5d118e057c268930527c2221c2c18d4682f305e446341ad87ce0fcc6da411382264a420d5c56d02a60ea40478a21258103168c98354817f423c05f80c4811f15b43a5808e8353162c95e41a78246186205fd01f017d068601a8033213d05860b0816b00fe366404191a11e11067e03f8e2e82c3058404580852342063a0c9ca750c06217a0c7cda700ee34d20c5c3ed179d05860b0808d14cd058603b808d1e2d056e0ad808900fe03f470b415b9afa020c1394113828a044c6a94145824a370c0908d68814b40440a280a502b602240468d9882b7004c0a280a51aee022c7844145a02202940ad81450112056e00980a51aee01fc07e8e10828b020c07e8d34814b4044052801300720234345843d0aa200340a28ab90116064c6be414584fe050a052c01302c202940c5818f028a1dd42ba815a828b1dd401c8d9f1ade1d640a2418f81fa40440c580a502c2004c0c741458aea15443ba8144831f1dd42a8803925561d64218819e82db34bc0418d7082b710c40ad40a582c215440098775007215cc0c580a5031e03f40d0816d02b9068601c81a71e1d063e2a8877501fa364c7b684350eb2155c610416d8eb2051661081450ee20e0c0d08ab6814b15443ba816d0eb202920c5c01302c200e433a818b01fa05720c5c67502db40449554161802600e40b0818b031e03f40b68089034f))))) (q (q (q (ReplayFast.packedGroup 6 0xe48e480050cce022c9c7807302f2114c94380e90222353484c817f1ac504463f2807d01b503a646381750062114c8d389fd239203bca01820924d603a424f83dc81d316cc356814b07a101ce03891c900ee00e4045938f059e0014333804f0eea0fd49f08073030a01ee3f28d4f113e3522039d38f00f6372a038d17700e601c40458c0d004a021404580050cce34dc1f79197109621b40c08d3501d200e427e80da81d3013c34d88bf1a4e0ea47c8407180e60014045808500e2052402740718cce012469a80db0006009c5e88d2b1472013e35080390d3d00f600290c90d3500ee1f28210800b01c401e80050026113c151803d202200f40028013239200e4027803d000a004c8e480e9007200ec6c98d971b02367c27e813e807700f40028013239203a401c81110cea00ea088c005007a004c8e4916d01d2001401e8013239200e409b8105816610fc01d40e980e200f40028013089e0a8c01e9011000a00f400991c900720414027c775205a4ee40ea804f241a07d40288111068a03a2082c105087e1a2c8e485190116021419681299a5604d46994105a39202140b44071807a001400993c7000a00f401c8129002647240389011007619d405e843b22da041403f8170820b0f8420e803d00724724808803b000a365c447816f10d604148334071807a001400993c7007a001400991c9025200e480881e722da02f4167843b007619d4a05886b109201c403f830d273d01c60388d80807700ec71a4129807a001400993c7007a001400991c90072022c042812920220b3c8b680bd235234ec1f6816f111e3034435810581de21240824129807a4044094416f87c24b92094c08501160014345803d0026472401c916d09fa01c46954073811646a2031c43b06b90126220843d1a6900f68d0803d049a00f40318073000a19fc3ba81db1ed21c0c024868102f238a2039c063000a00f465880731a5a11041f681bf10d621c442487cb21d6351407783ed000a19fc3ba8d9b0b121c0c02485e7006e4312084c67f0e62228408340739962001403f855f07da008433f87751c62162438192b50092213c42580370a821f2c4368c690bce178c09487110436169402e8c1d009606f493c4063800a00f40318d9300fe38a401891c902d619fc21081db036a29ec08480ce80c7001433f803d1962018c6968d8107da157c22081b880c732c4002803d0cfe076c27d8151109e212c2a0886d00fe386c1fb8072807b00f457a84a7007b0014031808b007a1a2c3ba8da90e060fcc024808502f234ba024c3f517ba400c024403d800a022c031868b1b061dd46d4859d240200f2031ccb1011605bc01b8421000a1a2c3ba83ed010a34dc2af87030b12018c63487110a6630740c5818f0ad246a43988479186a2ffc6d0887a83174a743f28871181a1f2c118907280c734dc38187750b3a018c695416f800a0fb4345877507ea021499387ad1a6d018e299864d035100f638181a90c9a30b2002d1a100c647241c5816f00c6001401c91c922da062c01e844f1b360c9c151856b1b2e155423c8bed0292121a01ec063239205bc0c58d2d22da0fb400280bd005600e46cf841d07ea366c19385a722fa2f6401e8d808317018c8e4916d02de001401c807f1c6a10fc0c5844f1c6219cc05982a31c59062e8b680bd278e01fc1f68e2d061a155404a8df720320f34833416f80c64724045808522da001401c8d3b0cee13f40a48c0d004a036c9e391a882c30fb41f98fae800b018c8e48bd102de067c03191c91a5a11040b09067000a364c012934701b6062a0cfc063239205bc0b0807f20ce00148b690eb109a3fec0d782170cda10fc059819e835f472445f8df70582067e0d58e2c8243155423d84d302421b820b7c06323920e2c0b780632392022c0c5c1ab235105be03191c917a2018c8e4838b09d20584243868300c647242b5808522da2b8c2aa8bec82c3018c8e4838b029315ac1d48124828b05cc09c81c8824b03bc0a44063800e40440314113804a036a05fc54909a20f8408c407b9bb2354c6e88dc31b7215341f9849308f61a2420f84d103021b84075886d028a34ec43183a903c6448a038c02701b646a2031c063000e00e403880051b26366c6cf8d9903b61074193854d27ea1f944358d4510923e6c51c8d8080e3018c003803900e205846d7916d035636a41f98da70a9a36b49c782cf1b4a02fc8f1889f09a2368c3708453250e01ea038c063000e00e4038816f022606ac6e6411387da10740898a8d1bb2374c94e889f10d636ec42481791f363642089c3ed083a15b409281130cee1f9494e818b1a9e21ac1fa884902f23e6c6a1416fa71e05bc6e68dcb1b7a02fc33b81858676036a0b7d38f02de4f8405f83f5151a37140bc80db004e36420b7c3ed23c6121c08986770fca2f046a583f501b605e403e41139aa6374434487e480e3018c0038039271e2a4408982ad07da10742a6807110d621248758c0d0e8e15b40a6940d030a48da038c4670cee01c2089c063055a001c031803907da01c48d4841d0cee4a74435884910fa11e41b383c30e56450a038c0851a75018e031808b03560012031c0630062001c01c808b000a076c05f813d00aa00fc7b48f651f523d9c7b68e930ce6134409586e080ab04f40ed8021250a212c43680551f123dec0cb8f8480ab) (ReplayFast.packedGroup 6 0x44336867b0cfe04040bb82f71f8105de80b800505ee0712080cfbf202e3742008c00d029e04040088004820300340808177234236fa0bbc005028215a41fa9017000a2bac2ce8da91ce6353c5ea847d0d2e2ef43a590ad02a63e4a080c00d239210840bb81cb234204046c341cb828200120bbc00d2392001421081cb02ee4684080cda51b8634cc0808db082ef3d2c7ac83151ea205dc74741cb801a472480b856903964adc2ce8005215a054c1fa83f317aa1a5c960874b1f25072e6c18d8f1a5636146a18177804a4ad48bf8396809f11ec073804f0581003e1d2924d029603bc0be8ed7001e44e2008c2630bf21154951801081c70cc47b7401188aa0e942fc826322223dbc1558015002216040ec8331119619947ee817701c614b40e5403187e600c20f1c55506c9074e34983af0ec215ac19141c58cf619fc6e941bd8d2650c20dacdc90cf6371a0d8c4030cf636320b4c02b087e169c0b480c4817703f41e5800d044e022433980fd0796003404185611a560f2c0d680fd04fe10fc0068227010629b42d38c41187a10842f5858b00c621c4434888d0f96214c90b86450bca087c9b48201017502e621f812308f6100405880ad0572191c32283070171032e34a8a0d2466161410d80ca835f0b540e141a9822215ba0d1c3a52841067e33b86731e1506762d191cd232106662aa85611ae9064e2b085551c1d000e0018dbe80e301c40c040998bee02620c7c1530ea6504485687431991044608887490d2a0af491f418b8aaa11e420e83b3004e163c0c980da831315947c6410f8e8e1a540874185888210f40b5417f8cf61cc408383ff0c2505e62438bbc82eb379c0618e5682e336d40ce8db28293428c9cd90ca822b0e9408a411f9bf2047c6f1413f874a4e9201fc089007d04f618b8dd482770c4c33986851cd5029633380a50ce64c7a052c0a51ba504866e186731b7d04468c993510e920d5a086c2ef1aee15446bf41058a9a3722074c54d21310336274855d14d5001e333867f000d0316339839707d248b200cc01f049e19ac00c40a7866e17dc0d293a7048a103c09d801123d101c68358070811f107c44793f51ba501ce1c6872f0d4d01c621e85492751015639587310311013e3f69370808f392c01c8e48807f385401c8e16807b4d7c70e40318882048200bc54904f1001600b8031008e472401f803d1982364c21180391eda3d9c002804f1ed2076c066889f27ea3d8c435808f10fa01c2018c03d202200f401c8047239200c400b80050cce01cc0bc80c501d201540534073883a00f401c8047239200c400b83f527c2033402a8072819b0014027803d0072011c0b880c4814f0d046cc408fa34e05e4a0180e9041215b48e78f4480e7366c6cc8d9f113e3652038ce931eca04f40959160807b00f4023c017008e01c48d08d9280e3011c002804f002e199c20e807100e6405c6cd83ef02ea4f1c6c08d99010f09ec7cd407380e240440388039008e001402780170cce365c27e8073007213f451c8d81000a199c09a4071808e001402780170cce1a6c1d48071202e15b40a992c10e963d140e68d4526561f9439b87be80e3011c002804f002e199c8d08d2d1b3a365c220807100e7044c6a240718292000c6cc404780b645b402d8005009e005c333807100fe011c01c8171020a38b2023c01700b6029c0388021000a013c34d824d256a212c436804700fe016c05383ef000a013c1d486671c5a060471788bf010d01c602d8005009e005c047856d019a054c1d492c1027e11dc34d807300fe386c0868aed00e1033604780210852001402780170cce4b0403f8e31059a4f1c066869a811f008402d8005009e005c33383a9014e01fc1f78e1b1c5a035c425886d030238bc81580878292021a038c24f1e8a023a00bc111002e00c48638071000a013c0b8869a82eb00e40b8416f89aa059c0d1411180e2005c0028111009e011e0ea8047217e15ec32b816e80eb10f403a417188621d1c2b68047278e4b9c0cc92a12326136c26c93df0f7e1be4975416f84e2054c2b6874b07521efc37c82c503910446023804f0d3610c42fb902d013206c413e85970b2a0bec8848198817b02f46a940c5800a013c3a583a92582054c2b6804723923d140e6925701e64cac3a191c7018a1efa05ec7e51b95005e00b8031218e01c4002804f02221a6a03dc7e51b8d005e0389017002e45da01dcdcd0fca355200bc07100f6022c00b803b006e0014088804e807701c403d808b202e0014333841d010a02f46958d37007634ea00bd017000a199c34e92c108ee021469c8d2b002e34ea0b4c3fb088904fe01b811188621d1c2b681532876066496083a9082e27fc26c835b09164a9c05b801a80f701c480b9177000a199c03890170072013c2b6808b02a64b041d4874b1e8a0734606932b010a1efc3b087e5031d01ce26e85f9066e21e43a581d3212d01c68d0807300e2022c6d2407180e601c48e480050cce01ec8d38453118e4a1c08880391f5203a40458da91a8e357409bc3f3024104462298031086e1a6c329864f07ba04ec897407b80e601c403582cf2192022c1968dad1b46227c6d4407380e24724002866700ee00e4039807b01d2022c6a587e51b7901ee03880770072472403982cf000a199c088808b1b7a01ec6e14111a86a01c2039c07100ee)) (q (ReplayFast.packedGroup 6 0x1561f98f18806b02347b44015800a3c540468f64802300440368014806700cc1ef8061022e08cc07e8421006a157402a8067010637ac6ed8ae3285a220407c40558aba03f42109197023229cc041884b07fa1cc443684670cce19ec15983a71cc900d601983f5006e41dc07283df00c2045c07e8893006a3a146ee80670cf61554220842f0da900d6012919700ce213436a87eb23b500ce11985ef00a63f9479082be802b167401984fb002203f4005803500aa018408b8015004e02c403c80bb0142020c02140bb8aba018408b848707da11e455f80310c1e2d0203cc02700f102c6030811702aa009c2438893168215541f68abf0c1e00c203cc67b0063036c1fe812e802b03f4201867b00ce3c840188083002a0bf2018ce071cf200c436a405580c20554030811707da13ec24380551ff221343f58079112602c45a0407981fa019c0418de700f237ea058c3ed1ff2212c436884d0fd6213c3e5802701fa3ca470788931d0219ec22080670162038202ac31501063be201ad1a1002100ce008800b006a00cc8d0804b80ce08cc07e8f2100aa012c7058e3f1bc637e4073847b026e0b0421f887f1c86218c0de80c91c89015611986670cf619fca188fb08097012c04180551cf900ce07e8032809f020c78a4035802200d48d0802381fa012c33d80671e42008c73e80831bc5008e07e827f00aa382c1718df90046013a02ac441010604dc36a404b9c7e020c78c4035802203f400580339c76020c8d08f148023002c01a80110bd203f40cc8033044e08cc1f684210b1203e4427884b0a8221b40bf804b037a29a2025c0fd0842056c27e8efc806703f4210822707da19ec01980d5010602dc69583fd004e04bc08e82f2806703f4113867b07da10840ad84fd27ea02dc4358d2900ae13aa008c033089e00dc1878011008b3f7c83b8233074a43bc9638044802300d41f6800b0066113c01b830f001e121c8e88011076603f42108a110b3a012c4d6884f108e213442585411ff621b439480bb03a6078c0e2846707fa110402a84f6817713f46c78dd1004e19ec06d4033806a002c019404b9ff24a546a1403387da0e940ca827f029e0fd405691d1090e2e7c025823307324ebc7ef8fe5040e2b9401981f505a6166405d90d90d66099a05dc30b03be285434b8bbf04061dd4110880d0719012e508859d009502b6077814b001e459420c404ba3a205e2008c03501fa002c6998c670882003c1f68d4b21d6212c43681bf1b8a00440e98dc2802300d400583ed01fa34cc2208c67001e352c875884b10da06fc6e28011089e0e942b581451ac20244423848723a2015c1d99271099e3a4407e8d3300ae0ecc875884724e2133c425886d07da1104210866d08ce17ac0df884d0fd6213c3e58541004a36fc2c493e50c2610dc87381cf009608cc0a4404b9b7e319c0ca827f029e16746c38ba3043e02b412c8117171e3ffc11e92768023002c07e8d33032a09fc0088db104660e640de82511b7e441c6e14035801603f42108c5f1b4a05b46978441074a003c6a3803503a636a42aa91e31b5e07141f98467026e21b46ae8863027205cc0d74035801636946d6866d0037317c0078d4701fa34bc220902b1aba04dc6d4400f84fe053c007400b8036002c21982548017012c7ad800a802b0374170400b80364d7c00d803503ce284405d81e707da115401b830f01fa002c113867b01aa020c6958ff9109e328c3e582f722223dbc6938a69002a076419880dd0e0606342f381592506086c8ef40d581fa35b46948ff90882212c43682f7037e29a205dc1e701fa0034297800d01fa066c21d83e126f6212c43680bb0842062205dc2f714d1006e7ad803500360352025c035017600d402540d5809602ee03b8142809735c40a1808d03f1006e7ad803502b6006c05d8037089e0c3c119803501aa051c119804b0af603d206ac2f505f203542d1919103ed02ee01a80ba828f056486940bb81fa08cc3368421001a066c58881dd07ea06347f292f4803700d40ad803501fa05b427e8227142202ec01b844f061e051c21080fd0cda05b400d80b787de020c2b08d2b19c6038200dc15901fa05b41f7866d0bd6002c2108d6d1f36213c425854110da184c233940b0e5615145348511074e1204241835b06ae02dc19c91750035051e01a80fd02da089c1f78a110cda17ac26b8421031a072c01283c7109e213442585410f961fac436861308ce1cac2a285611ada157c23e8a69074e051c2888a4f06b64a0437682d7204641ec29d4147822e051c058c9db015b02c405681e1244d072e33684fb14fa072c40480251cf1079e07e816c83bb158403190851451072e7ba88a3109610841e388090106009417e40bb81fa089c00680bb010615840ad819b038234aa05dcda3017636b2079c03704fe053c1198c6920023d0a02fd145006e113c187827f029e444400a81d922523f740ee82fe806b00d4002827f029e072a01ac005006a4d7c0f3403580be00140f3823304fe053c2b4901727ee31bc01a83ab215a054c9d180f303d6072202fc00503ce08cc9fb803503d21a5c1fa805100bd07a600281e7046609fc0a7856909ae4e8c08d83f50a9e42cc02641e7800a09fc0ca84e90021072e0028037089e0c3c2b483a5215a054c07681c902ef05f459641018ad248d2008c00d000a) (q (ReplayFast.packedGroup 6 0x77c02d838927ee00a4005867b000a08cc2f585a7088a09449d1403381fa001409840198006022400c4023810238e200cc0150046006400fcf0301fa382a00cc003002a0b8c210800501fa2bb471f867b07e60064721845104c6007c71e929d10e21f2c0198e4522960a0410d91c480671c0c09f85e6803f19ec00280fd0006093c00f801500b60bdc722805f086e38ec14481090e6237e41ff81a680330fcc33d800501fa093c210843f0bd6042c00c854110e206fc0cb929d1c8a38ec71e83af0282040408f402380060054171824f001a001400a80fd1c720f9c2ce8aed07ea2cea00ac07f0005004611981d5112a052415a86bf0bf63b0c04f400b807a390a003c2651ab1000e00580111962000c00a8005000e008c0198c19010600d41f7808d017638b201ac42107de11744358849256a0094041808d02ae3782019c00b0022000c00a8cb11eb601e2011ccb1002a008c041808d02d5008e0028a66802b32c48d0801500c200d402180650866008c0418032806b008c03284330066154c03380830602058c6ff403380663c8474240339e52384c2a48ac50445008e79880831cb100568d08cb1002a01942198023006a3c84032843300663a040418de6806b10f41f7867b0842009495a8beb2719008e03284331e4200cc0114015a34232c400a80491eb63c8421e83ef0cf600d42a481b91cf2020c6ef40498cf61f9201ac43d07de19ec7478e810aa606e200ac67b234232c47ad8f210046018400a8117004a00c2011ce4f01063c9a00acde901063a0a001c0111962008c0088cb1029e01b40088cb1006a000c33d822680070044658800b009210841f6804b01d2119c435884900aa000c008884907da005411984210b120f0c0c191d080ab371c0e38dbc809700441f680351962002c024842100961534233886b1092089c00a8233002232c495a8025028e0632025cd35010635da01ac015046600d4333866d0cf63744637911f228203cc1fa4035802a08cc836803500220fb4658800b009210840278589009603a48e89426809f34dc03d80eb1a9e0dfc6da404b806a00441f68015046632c40058049084216249d78399012e1534233886b10920f1c1e1802508ee349462392c101d61a5c6a4826b01e500d600883ed1962002c0248421036a012c4358467006a03a2025c00b1b8e00541198011084221243f780971a9900d60058c6b002a08cc2a2855f1b9a01641d7839902a64b04856857b03921f7c50e81ea802b00446588015004709fc036401580222844658800b009210841f68015004603a401a884b10da119c33d81b11a6e36fc02b84d1031500d67fc83c308f2361a011c015002232c40368011142232c400580490046199c33d81c51a6e020c0d58d7880470fb42108023006a02dc1134035884215340c38d6c80470fb4210854d08ce21ac43888490f963fe41e383c30806009423b8d43222e03bc0a6821b1e7a179c3818d90802b00441f68cb1001601242108d35036a36646c480271ff2036c42580831b7a21b46bb8467037e15146e683af02a64b043a580d9215900460058011002a008c13f80050d0610840468085001a015478b8e0b118e4a740af8871111a3d6c78a8071092202a40e8402384fe00143418421011a021402a8f171e323bd40498e0b253a092c435908121924d9c78e4015802209fc002808d1ae100460058011002a3d6c01b84210046001405a80071ece3c0c0ed81851eca119c041887110d238a44468861118e057c29b84910152033a011cf5b01fa468401a804b004500d60278e3a802b364c07e8c5f002200dc0b680451b2603f4697808302da002c6d380151b4a13442108da907e619ec94e886b0fea420402b854d18b2317462f814f0b3a48041d280351b5a038c9cc91111ede1a4c0ec82df0ade3f74a268d46806b19ec21085eb07f2026c5ae80f107720edc0398986802b002c6d384211b520fcc33d929d10e222346c980fd18be004401b814f02da0054119907718d203b41cc93af04a2099c6d686972316046c96085a50d69005607e8d2f010605b4274800b1b4e10846d483f30cf64a7443488610fc221c43e5886b0fea42042a6843d18b2317462f8d832402087c1d281151aba13540b385270a52125400a832b02de03fc081825106de0244155813304361ffc2f282050f9900561d292a11ede1cac5ae8dac8023002c2108011002a03f47ad80d3006a38ec71e8e3f1c72155444f84d1092619ec1f98e4324aa4a743ab886910a60f3c03282630bf2169441c4035a342059200ac3f5029e108400380351ece33bc7b1889f01d63db422c8e28802310846c98da91b46369c07e867b01d634ba005c011002a01dc0058079014202c41f6808d00ee001460c8077017716242ae842101060c341e1884d1ff650b440a40a18016004400a8077014201e2058c015002201dc036407980f201b41f680b1000a30643418421010a064c23c80f9109a212c7fd886d08ce0ff445480608163001478383ed019a382478580f9088219ec0d040158022002c058808d016200540028d71001a113c05d920b21721b540af8f211cfa498c16040bb800a075a058c005002a3c0c6c980b11c52115c90590b91db2057c2698f211d26064416040b1800a020c78140a1811a020c7164079800a3bc2036c005028500d600280350019) (ReplayFast.packedGroup 6 0x31a4076803b06b2154453d886910c23d7c816825f04ba029c62440439aea371485380c31a9501069e380028057001c0018233210d009e003801b006e000c80880851ae2317c0228d92804b1a54919401b800e000c808806b0bfe31c401c800d00da08cc83681ad07ea4fdc1038fe500a600a404e81f50ce60b0c1cc93af210e0944311861d0c42002c00d93c72542116c01d8379039e0d6402684dd0aa20104625401b8ce636c40f18168801719cc6d78da30abe05a2003c08300fe001c00580032022005e00180391afa19cc6bc400b8016000c00290110cce17fc63880390bee005c07480a502420ebc91982af046e08bc12f802507da006c3398d8f1b9631dc01384d111963f7423c81b3025e29d46dc81170e56455c9d9862b169606747e3401b8036100a012c003007236b43398da88037000c0029011007202940908da91b8e0ebc2688027025e045c08840178006001480880390862043c052400b8016000c01c901118ee199c00b8dd90d0a374200bc003000a17fc6389172801719cc33a86670006001480885ff18e231bc8b98dd2800f002c0038003202235c420e8d6d1aee11042a683ed01c221ac4248f9b1af1001e22080032022001c00b80e9059e0fb4233886b10920094013801a804b000c0029011000e0b3c00b83ed088203a4233886b109206ec43e83b300ae361c012912101de468c23c8521022e0f0c39583a5039a1614453856e802f000c80880391b5a001c6d28da9032e21a44308da701d200ac22080171b5e3d7c0538d5c802f000c002901107e6369c6d28039075e044408b814b23c6005a003c003202200e40038dad1b1e372c6e8841d004e01bc6ec80138006001434a81aa800f000c002901100860fb420e843100d6043c00380270092012c009806f0aa229ec0278869054a21847af832f1ac9012e1f6841d010e374a024c3ed083a371c6e68f871f35001e0018431000a043c808804307da10746c48d91253a15343f2801310d2350c430906d1ebe0a940034043800600148088da907e6369c021929d07f6153462f84310bee043c6d7815328761d4c08a94111aba1bac7af80a30fee222a021c86910c2000c00290111b4e1534218810f1b5e3d7c1768d5c8057000c8088043059e00e40158dad1b1e370c6e58dd11c42338c0c0402b8006404402182cf00965144024802b1b6a36c47cd908502e100ae01383b300064044167844100ae00ac8be8dc71b7e1f642a484d10302005443588691a9e21244298861078a0f4c23b8641119a14a40b38d6480930b3c22084031b0a361c0248d8880970b3c2208da31b4a369c6d480498a920312021c043083a000c80880390092372c0758db88093010c02483f5000610c401c806b08b600148088253021e1364993849d009603bc0a69165098a1404060404b804e107401d835900de03ac6da40498086000c002901128a2107421884410072100c6c28d891b1e4c4c062885b0aa21f2c0658d908087000c01c806b08b640446d18da70006001480880391b5a10c46d483612626216c42c87cb1112094c06584dd1b5e35742a88f5e807b012400cd0110005002e00584410006006401e8043202201266b681351ae9010e0058019006900f6008800a806b000c8088d70803300dc227830f0882000c002901100220b3c00c83ed074a003c8e88025004e0f14425886d08ce15140f180338d2a48fc3a48311210d00966c381131a85006e7cd83c508f236fa00cc01100060014808801b1b4900468b88002801700340018005202211041fa81ad001610749e380ad090e47445e0869503c60384435884921d601f41e2400b800640440d680391b5a368c6d4931310ae21b40cb93c71b49000e001800b1962004413f8005036d004600880890022002c65880030032020c69c8f211bd9006600c800b1962000c012855d21c2020c53680671c0100960058cb10006020c69c8f5b1ca500661f6800a802300640058cb11cd200640058003002200cc7ad806723423c8403086d51e563a1c08b84d3004a04ba019c0031af6002c0018233012e354401293af0cce32c469c8441074a31cc63880db0fca11f48758dc11b9221340a98569028a1fac0e490ad1ace05f40728091015e3f72008c00b00060044232846300663d6c0338f2123423cac36a90e11d0d00ce00c801108c6119422f8667001632c420e800318e635ec69c8d8d074a009c0198dc108f20f14423884d10c23fec01a80ef001e0494926814b1b9215bc0af81b309a20d9c2948db70e561d5c01b873520e64cd480d80c6806b002c0018d8d004e10740088463003211946bd80331b8211e41e2884d1ff635448708d67000640ac0d1820b1b9100ce1d2866700064e640d5813c802300640058cb10006004470a8d7b1dfe11047ad802701b63caa008c00b1962000c8d08d390882002c0018d8d004e036c6e0803301c221ac42480d7002100ce0a9800318e60e946388545020a07247ff81770399006600180051e19005620e8be08023405c6e7400b8006002c6d5808b0006002c6d5807f04ed002e001800b04fe0014325400b800609dc8d0817a8007000c00580110262000c0058cb11cd1004607d80048017002c04580028017000c019801500062a2400c80151c52002c01b90a7002241da005c019002a000c0118089003e00141f380fd0466)))) (q (q (ReplayFast.packedGroup 5 0x1c07e83ed257619cc21f800b046641b4012800f087e001c05981748017000c808800701fa0fb495d8673087e004400b80b3192a002a00bc00702510046001901101fa10fc003800f0166379c06187e51cae393c2b583af0065003e0038d251a66429400a40098006404400383ed257619cc004800f0006001c07e90111a5210740088e11253a21ac42481510b0a2142008c00322e20032007c00701fa000c808800d257619cc20e800f1c0d00260018009046600948369011000e03f41f692bb0ce610740088021278e054c3a980170c3e3e1c6f84017800e030c3f28e5e8023001c69280c31a79002600880210006404400383ed2576107400480ef029a1d4ca26854519b6187a004c0032022001c07e83ed257619cc20e8009002e377c007cf9b109621b4a05929d001d005e33980c30fca003e001843101fa001c08791711cbd00260019011000e03f41f692bb001e37946ef80090381003e001841d001e4692008c0032022001c07e83ed257610746958f9b001f212c43693f5001315140c7400181fa10fc0038e3f1c1619cc0008e3b032e21ac43e80fd000e38ec00190111a5e323c0048de3001703bc0018039074a003c0a581a9289900260038003026e048c6fc84cf03490006000803701fa001c71f80030072002c6f180ef20e605040a683a51e7a070c3268e3d039a39145f387030eb200245b2400b800203f40038e3f07e60024001843109d2404407e80071a5e108c2ff810f1c8a502c43587d7003a03dc18d400981fa001c00190111a5e00e402e94230d2a45c41d281530ea60d6c9a88e45208638f43818759153d000607e80071c7e000c8088d2f084619cc64683f50046169c44f8e3d008238ec0cb886b10e221a443e87e7111a214c9b4802900020024017802d219a378c09580b8800f01fc04280032022000c01c800b1b3e4a7c0058003007200446e18555000e08cc6e88dad02c2110483680251aa6376434280148023002c001803900d64aac00180070466002c01c8dad20da009402080a50179002e041807f00d6000c808806d000e000c80880110882002c1f6801b001a005c6bc803708f24c4483b802b10da03946bf88630191006e001901107da08cc20f84e9004a41b40f191d1011e21ac436884910c6465c1e18d4f1aaa161406490f101ca41da005c003000e08cc808801109d235c48bd8da9004a41b48f183f3032e002c6d7886d006e218c16a9076802301ac001901100da001c00190110036009c01b8039046600ac0288043002200ec5348d791aee04342ba87030eb230949a18f61055500ee0018007202200dc0158039014a41dc1f6841d214e) (ReplayFast.packedGroup 4 0x4c0008007000600e409d8e6b0abe018a004c0090002002c04680fd000a000c01c90111af9002e00480fd0002000c01c815c8013000400380030072404469d40018002022c000808d0012000413f80050cee10fc0038003001a1af4005800f002216b41f681991aea005406f8d40801f001401e400b800209fc0028007001a1af400b800f08a6002a00bc009000209fc00286770022107400181e5202235dc1f68d79010e35b2008c00104fe0014007c007003234a2004c0010116000413f808d0011002e00185ff18e2075404c825301a20dca004c0050069000600080190112002c20e80010012076c0038d2d1b36315c2b093f510d621248758d450006037c00080190112002c20e800903b600046cd899b1b01002e00480010032049a004c0010012022407e800707da10740019011257615849fa886b109243ac005942b1a49002e1f680032022001c95d841d01fa15849fa886b10923e6c0448d2a8013000c80880fd0002001c0448d2e8003001c0018001000a076c0cf801f1e160024808812c8013001c0028e09197e000c0058ef301be001c0028e09003e000c73d87e50011002e0038005003e107470480031f36212c436929d001307947844001887e001c00180fd202200041f692bb0ce600240058d290166383a005c0032022)) (q (ReplayFast.packedGroup 3 0x3411993f7004a43c47358585050e041a006c001000e000c2ff8047087600e40058e551c860fbc00480211c4a035c425886d020e39ac0008007000617fc0238005007239546508e4307ea155423c80951c0601a46f78487025602fc5dd856b1cb9002e0038001000600242ff803f000e000400180391c860024002800b006e00341198041214e009472e8def02761f92006c007000600e47218021084638940098e6b00de4f1c72e400b800a000c2188007000200e465085ff18e2011c005823327ee285487883ab0156165c86191090c3a073c9e3845a8017001c00080030072390c00480210846389406b884b10da) (q (ReplayFast.packedGroup 2 0x17fc01f8001000e000c01c800b1caa00247218021000a003401b800f1c4a08cc85380251bde04ec0958030801f001c00180391c86008406b884b10da21347fd800507de108c2aa8479012a380c81580751cba041c8b08e6b022e0ebc088400d800a000400380030072002c72a8e4307de00242ff80470876) (ReplayFast.packedGroup 1 0x38003007200040048e6301fa00147c7808d1e7500260008009001603f40448005000600e40458f0e8017002400080070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32259 : (runProg 6 (evenMask 217) (s32259,get4 s32259 0) p32259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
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
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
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
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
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
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h40 h44 h66 h68 h85 h86 h94 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z941 27),Z5018,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),Z5812,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2754,Z7065,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z361 8),Z3746,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1202,Z5174,Z1202,Z1202⟩,⟨Z2150,Z6112,Z2150,Z2150⟩,⟨Z2874,Z7196,Z2874,Z2874⟩⟩,⟨⟨Z643,Z4152,Z643,Z643⟩,⟨Z1394,Z5394,Z1394,Z1394⟩,⟨Z2356,Z6482,Z2356,Z2356⟩,⟨Z3052,Z7409,Z3052,Z3052⟩⟩,⟨⟨Z764,Z4520,Z764,Z764⟩,⟨(R u91 Z1597 91),Z5584,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2529 121),Z6947,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3270,Z7676,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1010 u4 4),(R Z5073 u86 86),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u40 (R u37 Z1908 37) 40),Z5849,(R u40 (R u37 Z1908 37) 40),(R u40 (R u37 Z1908 37) 40)⟩,⟨Z2790,(R Z7091 u116 116),Z2790,Z2790⟩⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,⟨Z1223,Z5192,Z1223,Z1223⟩,⟨(R Z2220 u108 108),Z6164,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7237,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z678,Z4252,Z678,Z678⟩,⟨(R u91 Z1427 91),(R Z5427 u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,Z6668,Z2392,Z2392⟩,⟨(R u121 Z3142 121),(R Z7457 u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u8 Z785 8),Z4576,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1644 94),Z5718,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2592 u98 98),Z6981,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3293,(R (R Z7755 u98 98) u116 116),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z5095 u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u40 (R u37 Z1962 37) 40),Z6031,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2817,(R Z7134 u98 98),Z2817,Z2817⟩⟩,⟨⟨(R Z507 u66 66),Z3862,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5318 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2239 44),(R Z6310 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2943 121),(R Z7289 u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z704,(R Z4332 u86 86),Z704,Z704⟩,⟨(R u94 Z1530 94),(R Z5475 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2433,Z6902,Z2433,Z2433⟩,⟨(R u94 Z3194 94),Z7506,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z822,Z4636,Z822,Z822⟩,⟨Z1726,Z5757,Z1726,Z1726⟩,⟨Z2651,Z7024,Z2651,Z2651⟩,⟨Z3314,(R Z7839 u116 116),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),Z3665,(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86),(R (R (R (R Z294 u66 66) u69 69) u72 72) u86 86)⟩,⟨(R u85 Z1177 85),Z5141,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u40 (R u8 Z2029 8) 40),Z6066,(R u40 (R u8 Z2029 8) 40),(R u40 (R u8 Z2029 8) 40)⟩,⟨Z2856,(R Z7167 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z558 91),Z4072,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1377 27),Z5370,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2316 101),(R Z6364 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2976 121),Z7341,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z726,Z4432,Z726,Z726⟩,⟨(R u27 Z1558 27),(R Z5501 u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 (R u40 Z2453 40) 44),Z6926,(R u44 (R u40 Z2453 40) 44),(R u44 (R u40 Z2453 40) 44)⟩,⟨Z3245,(R Z7563 u116 116),Z3245,Z3245⟩⟩,⟨⟨Z894,Z4684,Z894,Z894⟩,⟨(R u40 Z1819 40),Z5785,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2667,Z7041,Z2667,Z2667⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z5029,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),Z5816,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2762,Z7070,Z2762,Z2762⟩⟩,⟨⟨(R u40 (R u8 Z368 8) 40),Z3754,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨Z1206,Z5178,Z1206,Z1206⟩,⟨(R Z2166 u108 108),Z6124,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u40 Z2878 40),Z7200,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨Z650,Z4168,Z650,Z650⟩,⟨(R u27 Z1398 27),Z5403,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2371,Z6492,Z2371,Z2371⟩,⟨(R (R Z3099 u108 108) u116 116),Z7429,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z771,Z4532,Z771,Z771⟩,⟨(R Z1628 u30 30),Z5670,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2553,Z6954,Z2553,Z2553⟩,⟨Z3274,Z7680,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨(R Z1015 u4 4),Z5079,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1912 37),Z5853,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2800,(R Z7108 u98 98),Z2800,Z2800⟩⟩,⟨⟨Z478,Z3820,Z478,Z478⟩,⟨Z1245,(R Z5221 u86 86),Z1245,Z1245⟩,⟨(R u44 Z2225 44),Z6186,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u121 Z2930 121),(R Z7254 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z686,Z4276,Z686,Z686⟩,⟨Z1446,(R Z5452 u86 86),Z1446,Z1446⟩,⟨Z2406,Z6886,Z2406,Z2406⟩,⟨Z3155,(R Z7475 u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u8 Z792 8),Z4592,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u94 Z1648 94),Z5736,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2616,(R (R Z6997 u98 98) u116 116),Z2616,Z2616⟩,⟨Z3299,(R Z7761 u98 98),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3633,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1107,(R Z5101 u86 86),Z1107,Z1107⟩,⟨(R u37 Z1972 37),Z6038,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2830,Z7142,Z2830,Z2830⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨Z1331,(R Z5325 u86 86),Z1331,Z1331⟩,⟨(R u44 Z2243 44),Z6326,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u57 Z2948 57),(R Z7297 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z708,(R Z4356 u86 86),Z708,Z708⟩,⟨(R u94 Z1538 94),(R Z5480 u86 86),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u40 Z2437 40),Z6908,(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨(R u94 Z3199 94),Z7510,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R Z827 u72 72),Z4652,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1737,Z5764,Z1737,Z1737⟩,⟨Z2655,Z7028,Z2655,Z2655⟩,Z3321⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3689,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨Z1182,Z5152,Z1182,Z1182⟩,⟨(R u121 Z2093 121),Z6082,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2860,Z7171,Z2860,Z2860⟩⟩,⟨⟨(R Z586 u4 4),Z4096,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1381 91),Z5377,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,(R Z6388 u116 116),Z2329,Z2329⟩,⟨(R u121 Z2980 121),(R Z7359 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z747,Z4452,Z747,Z747⟩,⟨(R u27 Z1565 27),Z5529,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2465,Z6930,Z2465,Z2465⟩,⟨Z3257,(R (R Z7648 u98 98) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z906,Z4700,Z906,Z906⟩,⟨(R u40 Z1824 40),Z5795,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2700,Z7048,Z2700,Z2700⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3515,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z5039,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1896 101),Z5829,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2771,Z7077,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z411 1),Z3763,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1212,Z5183,Z1212,Z1212⟩,⟨Z2170,Z6134,Z2170,Z2170⟩,⟨Z2889,(R Z7211 u116 116),Z2889,Z2889⟩⟩,⟨⟨(R Z668 u69 69),Z4184,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1403 27),Z5409,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2378,(R (R Z6556 u98 98) u116 116),Z2378,Z2378⟩,⟨(R (R Z3103 u108 108) u116 116),Z7433,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z775,Z4548,Z775,Z775⟩,⟨(R Z1632 u30 30),Z5676,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2563,Z6958,Z2563,Z2563⟩,⟨Z3278,(R Z7684 u116 116),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3589,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1026,Z5084,Z1026,Z1026⟩,⟨(R u101 Z1939 101),Z5864,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2804 u86 86),(R Z7114 u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z484,Z3829,Z484,Z484⟩,⟨(R Z1252 u72 72),Z5279,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2229 44),Z6234,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2934 121),Z7263,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z695 u30 30),Z4292,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z5461 u86 86),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2418,Z6892,Z2418,Z2418⟩,⟨Z3172,(R Z7479 u116 116),Z3172,Z3172⟩⟩,⟨⟨Z804,Z4604,Z804,Z804⟩,⟨Z1657,Z5748,Z1657,Z1657⟩,⟨(R Z2641 u116 116),Z7003,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3303,(R (R Z7765 u98 98) u116 116),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3641,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1148,Z5112,Z1148,Z1148⟩,⟨(R u101 Z1996 101),Z6046,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2837,(R Z7159 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z541 91),Z3877,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1350 94),Z5334,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u37 Z2278 37),Z6338,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2952 57),Z7305,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z712,Z4372,Z712,Z712⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5489 u86 86),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u40 Z2443 40),Z6914,(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨(R u94 Z3203 94),Z7533,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u1 Z833 1),Z4660,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1787,Z5771,Z1787,Z1787⟩,⟨Z2659,(R Z7032 u116 116),Z2659,Z2659⟩,Z3339⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z3694,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1187 85),Z5158,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2106 121),Z6090,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2864,Z7182,Z2864,Z2864⟩⟩,⟨⟨(R u68 Z605 68),Z4112,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1385 91),Z5383,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2342,Z6458,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7387,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z753,Z4468,Z753,Z753⟩,⟨(R u91 Z1580 91),Z5552,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6936 u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3262,Z7654,Z3262,Z3262⟩⟩,⟨⟨Z918,Z4716,Z918,Z918⟩,⟨(R u44 Z1832 44),Z5800,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u101 Z2729 101),Z7052,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z5066,Z985,Z985⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5841,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2777,Z7081,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z443 65),Z3792,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u8 Z1217 8),Z5188,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2211,(R Z6154 u116 116),Z2211,Z2211⟩,⟨(R Z2907 u116 116),Z7233,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z672,Z4216,Z672,Z672⟩,⟨(R u91 Z1423 91),Z5415,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,(R Z6564 u98 98),Z2382,Z2382⟩,⟨(R u121 Z3132 121),(R (R Z7449 u98 98) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z779 8),Z4564,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1640,Z5703,Z1640,Z1640⟩,⟨(R (R Z2588 u98 98) u116 116),Z6977,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3282,(R (R Z7737 u98 98) u116 116),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1037 u116 116),(R Z5088 u86 86),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1958,Z5871,Z1958,Z1958⟩,⟨Z2808,(R Z7128 u98 98),Z2808,Z2808⟩⟩,⟨⟨Z498,Z3858,Z498,Z498⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5296,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2233 44),Z6294,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2939 121),Z7282,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4308,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5466 u86 86),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2429,Z6898,Z2429,Z2429⟩,⟨(R Z3183 u30 30),(R Z7483 u116 116),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z813,Z4620,Z813,Z813⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5752,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2646,Z7007,Z2646,Z2646⟩,⟨Z3310,(R Z7791 u116 116),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3647,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1173,Z5134,Z1173,Z1173⟩,⟨(R u101 Z2000 101),(R Z6061 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2850,(R Z7163 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z550 91),Z3882,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1363 27),Z5354,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2307 101),Z6346,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2956 57),(R Z7333 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u94 Z716 94),Z4412,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5493 u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u44 Z2448 44),Z6918,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3219,Z7555,Z3219,Z3219⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4676,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1814,Z5779,Z1814,Z1814⟩,⟨Z2663,Z7036,Z2663,Z2663⟩,Z3375⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3729,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1193,Z5163,Z1193,Z1193⟩,⟨(R u44 Z2128 44),Z6098,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2870,Z7188,Z2870,Z2870⟩⟩,⟨⟨Z621,Z4136,Z621,Z621⟩,⟨(R u91 Z1390 91),Z5387,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2351,Z6474,Z2351,Z2351⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7405,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z758,Z4500,Z758,Z758⟩,⟨(R u91 Z1590 91),Z5570,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 Z2490 57),(R Z6942 u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3266,Z7659,Z3266,Z3266⟩⟩,⟨⟨(R Z933 u66 66),Z4732,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1875 37),Z5807,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7058 u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z945 27),Z5021,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1888 37),Z5813,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2755,Z7066,Z2755,Z2755⟩⟩,⟨⟨(R u40 (R u8 Z362 8) 40),Z3749,(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨Z1203,Z5175,Z1203,Z1203⟩,⟨Z2162,Z6114,Z2162,Z2162⟩,⟨(R u40 Z2875 40),Z7197,(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨Z644,Z4156,Z644,Z644⟩,⟨(R u27 Z1395 27),Z5399,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,Z6484,Z2362,Z2362⟩,⟨(R u44 Z3069 44),(R Z7424 u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z765,Z4524,Z765,Z765⟩,⟨(R u91 Z1598 91),Z5601,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2537,(R Z6949 u98 98),Z2537,Z2537⟩,⟨Z3271,Z7677,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1012 u4 4),Z5074,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u40 (R u37 Z1909 37) 40),Z5850,(R u40 (R u37 Z1909 37) 40),(R u40 (R u37 Z1909 37) 40)⟩,⟨Z2791,Z7092,Z2791,Z2791⟩⟩,⟨⟨Z471,Z3813,Z471,Z471⟩,⟨Z1232,Z5194,Z1232,Z1232⟩,⟨(R Z2221 u108 108),Z6168,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2915 57),(R Z7248 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z680,(R Z4256 u86 86),Z680,Z680⟩,⟨(R u91 Z1428 91),(R Z5428 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,(R Z6676 u116 116),Z2401,Z2401⟩,⟨(R u121 Z3143 121),Z7458,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u8 Z788 8),Z4580,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1645 94),Z5719,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6992 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3294,(R Z7756 u98 98),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3619,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z5097 u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u37 Z1969 37),Z6032,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2824,(R Z7135 u98 98),Z2824,Z2824⟩⟩,⟨⟨(R Z509 u66 66),Z3864,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1307,(R Z5320 u86 86),Z1307,Z1307⟩,⟨(R u44 Z2240 44),(R Z6312 u98 98),(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u121 Z2944 121),Z7290,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4344 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1532 94),(R Z5476 u86 86),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2434,Z6903,Z2434,Z2434⟩,⟨Z3196,Z7507,Z3196,Z3196⟩⟩,⟨⟨(R Z824 u72 72),Z4640,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1733,Z5760,Z1733,Z1733⟩,⟨Z2652,Z7025,Z2652,Z2652⟩,⟨Z3315,(R Z7851 u116 116),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3666,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1178 85),Z5148,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u40 (R u8 Z2030 8) 40),Z6068,(R u40 (R u8 Z2030 8) 40),(R u40 (R u8 Z2030 8) 40)⟩,⟨Z2857,(R Z7168 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z560,Z4076,Z560,Z560⟩,⟨(R u91 Z1378 91),Z5372,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2317 101),Z6368,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2977 121),Z7342,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z728,Z4436,Z728,Z728⟩,⟨(R u27 Z1559 27),(R Z5506 u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2454 44),Z6927,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3246,(R Z7643 u98 98),Z3246,Z3246⟩⟩,⟨⟨Z896,Z4688,Z896,Z896⟩,⟨(R u44 Z1820 44),Z5789,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2668,(R Z7043 u98 98),Z2668,Z2668⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3508,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z970 91),Z5033,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1892 101),Z5819,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2764,(R Z7072 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3755,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u8 Z1207 8),Z5179,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6130 u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u40 Z2879 40),Z7203,(R u40 Z2879 40),(R u40 Z2879 40)⟩⟩,⟨⟨Z656,Z4172,Z656,Z656⟩,⟨(R u27 Z1399 27),Z5404,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2374,(R Z6536 u98 98),Z2374,Z2374⟩,⟨(R Z3100 u116 116),(R Z7430 u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z772,Z4536,Z772,Z772⟩,⟨(R Z1629 u30 30),Z5672,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2554,(R Z6955 u116 116),Z2554,Z2554⟩,⟨Z3275,Z7681,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3577,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1016,Z5081,Z1016,Z1016⟩,⟨(R u37 Z1913 37),Z5854,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2801 u86 86),Z7109,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z480,Z3821,Z480,Z480⟩,⟨(R (R Z1248 u72 72) u86 86),Z5233,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u44 Z2226 44),Z6188,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2931 121),(R Z7255 u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z689,Z4280,Z689,Z689⟩,⟨Z1447,(R Z5457 u86 86),Z1447,Z1447⟩,⟨Z2407,Z6887,Z2407,Z2407⟩,⟨Z3158,Z7476,Z3158,Z3158⟩⟩,⟨⟨(R u8 Z794 8),Z4596,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1649,Z5737,Z1649,Z1649⟩,⟨Z2620,(R Z6998 u98 98),Z2620,Z2620⟩,⟨Z3300,(R Z7762 u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3635,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨Z1108,Z5106,Z1108,Z1108⟩,⟨(R u37 Z1973 37),Z6040,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2831,Z7143,Z2831,Z2831⟩⟩,⟨⟨(R u27 Z518 27),Z3874,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1344 94),Z5328,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u44 Z2245 44),Z6328,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 Z2949 57),Z7301,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4360 u86 86),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1539 94),(R Z5481 u86 86),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2439,Z6911,Z2439,Z2439⟩,⟨(R u94 Z3200 94),(R Z7525 u98 98),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R Z828 u72 72),Z4656,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1765,Z5765,Z1765,Z1765⟩,⟨Z2656,Z7029,Z2656,Z2656⟩,Z3326⟩⟩,⟨⟨⟨Z300,Z3690,Z300,Z300⟩,⟨Z1183,Z5153,Z1183,Z1183⟩,⟨(R u121 Z2096 121),Z6084,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2861,Z7172,Z2861,Z2861⟩⟩,⟨⟨(R u68 Z593 68),Z4100,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u91 Z1382 91),Z5378,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2332,Z6396,Z2332,Z2332⟩,⟨(R u121 Z2981 121),(R Z7361 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z749,Z4456,Z749,Z749⟩,⟨(R u27 Z1566 27),Z5530,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2471,Z6931,Z2471,Z2471⟩,⟨Z3258,(R Z7649 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z909,Z4704,Z909,Z909⟩,⟨(R u44 Z1826 44),Z5796,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u37 Z2703 37),(R Z7049 u116 116),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z5043,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1898 101),Z5837,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2774,(R Z7078 u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z434 65),Z3780,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1213 8),Z5184,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 Z2175 44),Z6146,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2894,(R Z7228 u98 98),Z2894,Z2894⟩⟩,⟨⟨(R Z669 u69 69),Z4188,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1404 27),Z5410,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2379,(R Z6558 u98 98),Z2379,Z2379⟩,⟨(R u57 Z3106 57),(R Z7444 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z776,Z4552,Z776,Z776⟩,⟨(R u94 Z1634 94),Z5677,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2565,(R Z6972 u98 98),Z2565,Z2565⟩,⟨Z3279,Z7685,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3591,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1027 68),Z5085,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1940 101),Z5866,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2805 u86 86),Z7115,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z485,Z3830,Z485,Z485⟩,⟨(R (R Z1253 u72 72) u86 86),Z5281,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u44 Z2230 44),Z6248,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2936 121),(R Z7279 u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z697 u30 30),Z4296,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 Z1476 94),(R Z5462 u86 86),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2420,Z6895,Z2420,Z2420⟩,⟨Z3175,Z7480,Z3175,Z3175⟩⟩,⟨⟨Z807,Z4608,Z807,Z807⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5749,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2642 u116 116),Z7004,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3304,(R Z7766 u98 98),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3642,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1154,Z5113,Z1154,Z1154⟩,⟨(R u101 Z1997 101),Z6048,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2839,Z7160,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z544 91),Z3879,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1351 94),Z5337,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u37 Z2285 37),Z6340,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2953 57),Z7308,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u94 Z713 94),Z4380,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5490 u86 86),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u40 Z2444 40),Z6915,(R u40 Z2444 40),(R u40 Z2444 40)⟩,⟨(R u94 Z3204 94),(R Z7535 u116 116),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u65 Z859 65),Z4664,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1788,Z5774,Z1788,Z1788⟩,⟨Z2660,(R Z7033 u116 116),Z2660,Z2660⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z3725,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1188 85),Z5159,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2109 121),Z6092,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u40 Z2865 40),(R Z7184 u116 116),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u68 Z608 68),Z4116,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1387 91),Z5384,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,Z6460,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7399,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z754,Z4472,Z754,Z754⟩,⟨(R u91 Z1584 91),Z5555,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2485 u104 104),Z6937,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3263,(R Z7656 u116 116),Z3263,Z3263⟩⟩,⟨⟨Z924,Z4720,Z924,Z924⟩,⟨(R u44 (R u40 Z1835 40) 44),Z5803,(R u44 (R u40 Z1835 40) 44),(R u44 (R u40 Z1835 40) 44)⟩,⟨(R u101 Z2732 101),Z7053,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3563,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z989,Z5067,Z989,Z989⟩,⟨Z1905,Z5843,Z1905,Z1905⟩,⟨Z2779,Z7083,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),Z3795,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u8 Z1218 8),Z5189,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2214,(R Z6156 u116 116),Z2214,Z2214⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7234 u116 116),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z673,Z4220,Z673,Z673⟩,⟨(R u91 Z1424 91),Z5417,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2383,(R Z6588 u116 116),Z2383,Z2383⟩,⟨(R u121 Z3136 121),(R Z7450 u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z780,Z4565,Z780,Z780⟩,⟨Z1641,Z5705,Z1641,Z1641⟩,⟨(R Z2589 u116 116),(R Z6978 u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3283,(R Z7738 u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1079 85),(R Z5090 u86 86),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z5872,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2811,(R Z7131 u98 98),Z2811,Z2811⟩⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5305,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2235 44),Z6296,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2940 121),Z7285,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z701,Z4312,Z701,Z701⟩,⟨(R u94 Z1483 94),(R Z5467 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2430,Z6899,Z2430,Z2430⟩,⟨(R u94 Z3188 94),(R Z7484 u116 116),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z815,Z4621,Z815,Z815⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5754,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2648,Z7008,Z2648,Z2648⟩,⟨Z3311,(R Z7792 u116 116),Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z247,Z3649,Z247,Z247⟩,⟨(R Z1174 u21 21),Z5135,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R Z2009 u104 104),(R Z6062 u98 98),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2853,Z7164,Z2853,Z2853⟩⟩,⟨⟨(R u91 Z554 91),Z3883,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1364 27),Z5356,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2310 101),Z6354,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2973 121),Z7337,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u94 Z717 94),Z4416,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5494 u86 86),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u40 Z2449 40),Z6920,(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3233,(R Z7557 u116 116),Z3233,Z3233⟩⟩,⟨⟨(R u65 Z872 65),Z4677,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1815,Z5780,Z1815,Z1815⟩,⟨Z2664,Z7037,Z2664,Z2664⟩,Z3376⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3742,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1194,Z5165,Z1194,Z1194⟩,⟨(R u44 Z2130 44),Z6100,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u40 Z2871 40),Z7190,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z639,Z4140,Z639,Z639⟩,⟨(R u91 Z1391 91),Z5388,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2353,Z6476,Z2353,Z2353⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7406,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z759,Z4504,Z759,Z759⟩,⟨(R u91 Z1591 91),Z5577,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2516 121),Z6943,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3267,Z7673,Z3267,Z3267⟩⟩,⟨⟨(R (R Z934 u66 66) u86 86),Z5005,(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,⟨(R u37 Z1876 37),Z5808,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7062,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u27 Z954 27),Z5022,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),Z5814,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2758,Z7067,Z2758,Z2758⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z3750,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u8 Z1204 8),Z5176,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6116,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u40 Z2876 40),(R Z7198 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z645,Z4160,Z645,Z645⟩,⟨(R u27 Z1396 27),Z5400,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2367,Z6488,Z2367,Z2367⟩,⟨(R u44 Z3072 44),Z7425,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z768,Z4528,Z768,Z768⟩,⟨Z1606,Z5618,Z1606,Z1606⟩,⟨Z2541,Z6950,Z2541,Z2541⟩,⟨Z3272,(R Z7678 u116 116),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1013 u4 4),Z5076,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1910 37),Z5851,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2793,Z7093,Z2793,Z2793⟩⟩,⟨⟨Z472,Z3816,Z472,Z472⟩,⟨Z1234,(R Z5214 u86 86),Z1234,Z1234⟩,⟨Z2222,Z6174,Z2222,Z2222⟩,⟨(R u57 Z2923 57),(R Z7251 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z682,Z4264,Z682,Z682⟩,⟨(R u91 Z1429 91),(R Z5429 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,Z6884,Z2403,Z2403⟩,⟨(R u121 Z3144 121),Z7459,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z789,Z4584,Z789,Z789⟩,⟨(R u94 Z1646 94),Z5734,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2594,(R Z6995 u98 98),Z2594,Z2594⟩,⟨Z3295,(R Z7758 u98 98),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3620,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z5099 u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u37 Z1970 37),Z6034,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2827,(R Z7136 u98 98),Z2827,Z2827⟩⟩,⟨⟨(R Z510 u66 66),Z3866,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R Z1329 u30 30),(R Z5321 u86 86),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u44 Z2241 44),Z6314,(R u44 Z2241 44),(R u44 Z2241 44)⟩,⟨(R u121 Z2945 121),Z7293,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z706,(R Z4348 u86 86),Z706,Z706⟩,⟨(R u94 Z1533 94),(R Z5478 u86 86),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2435,Z6905,Z2435,Z2435⟩,⟨(R u94 Z3197 94),(R Z7508 u116 116),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R Z825 u72 72),Z4644,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1734,Z5761,Z1734,Z1734⟩,⟨Z2653,Z7026,Z2653,Z2653⟩,Z3316⟩⟩,⟨⟨⟨(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),Z3668,(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86),(R (R (R (R Z296 u66 66) u69 69) u72 72) u86 86)⟩,⟨Z1180,Z5150,Z1180,Z1180⟩,⟨(R u40 (R u8 Z2031 8) 40),Z6078,(R u40 (R u8 Z2031 8) 40),(R u40 (R u8 Z2031 8) 40)⟩,⟨Z2858,(R Z7169 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,⟨(R u91 Z1379 91),Z5373,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2320 101),Z6380,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2978 121),(R Z7356 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z733,Z4444,Z733,Z733⟩,⟨(R u27 Z1560 27),(R Z5507 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u40 Z2455 40),(R Z6928 u116 116),(R u40 Z2455 40),(R u40 Z2455 40)⟩,⟨Z3247,(R Z7646 u98 98),Z3247,Z3247⟩⟩,⟨⟨Z898,Z4692,Z898,Z898⟩,⟨Z1821,Z5792,Z1821,Z1821⟩,⟨Z2670,Z7044,Z2670,Z2670⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3510,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z971 91),Z5037,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1894 101),Z5820,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2766,Z7073,Z2766,Z2766⟩⟩,⟨⟨(R u40 (R u8 Z373 8) 40),Z3756,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R u8 Z1209 8),Z5180,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2168 u98 98),(R Z6131 u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2881,(R Z7205 u98 98),Z2881,Z2881⟩⟩,⟨⟨(R Z665 u69 69),Z4176,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1400 27),Z5405,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,(R Z6552 u98 98),Z2376,Z2376⟩,⟨(R Z3101 u108 108),Z7431,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z773,Z4540,Z773,Z773⟩,⟨(R Z1630 u30 30),Z5673,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2557,Z6956,Z2557,Z2557⟩,⟨Z3276,(R Z7682 u116 116),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3578,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u68 Z1018 68),Z5082,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1914 37),Z5857,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2802 u86 86),Z7112,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,⟨(R (R Z1250 u72 72) u86 86),Z5273,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨(R u44 Z2227 44),(R Z6194 u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2932 121),(R Z7256 u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z692 u30 30),Z4284,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5458 u86 86),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2414,Z6889,Z2414,Z2414⟩,⟨Z3160,Z7477,Z3160,Z3160⟩⟩,⟨⟨(R u8 Z795 8),Z4597,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1651,Z5743,Z1651,Z1651⟩,⟨Z2632,(R Z6999 u98 98),Z2632,Z2632⟩,⟨Z3301,(R (R Z7763 u98 98) u116 116),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3637,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1111,Z5108,Z1111,Z1111⟩,⟨(R u37 Z1974 37),Z6042,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2834,Z7144,Z2834,Z2834⟩⟩,⟨⟨(R u27 Z522 27),Z3875,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1345 94),Z5331,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u44 Z2249 44),Z6332,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u57 Z2950 57),(R Z7303 u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z710,(R Z4364 u86 86),Z710,Z710⟩,⟨(R u94 Z1542 94),(R Z5487 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u44 (R u40 Z2440 40) 44),Z6912,(R u44 (R u40 Z2440 40) 44),(R u44 (R u40 Z2440 40) 44)⟩,⟨Z3201,(R (R Z7527 u98 98) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R Z829 u72 72),Z4657,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1773,Z5768,Z1773,Z1773⟩,⟨Z2657,Z7030,Z2657,Z2657⟩,Z3327⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3691,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1184,Z5154,Z1184,Z1184⟩,⟨(R u121 Z2100 121),(R Z6086 u116 116),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u40 Z2862 40),Z7173,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u68 Z596 68),Z4104,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1383 91),Z5379,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2335,(R Z6454 u98 98),Z2335,Z2335⟩,⟨(R u121 Z2982 121),(R Z7384 u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z751,Z4460,Z751,Z751⟩,⟨(R u27 Z1570 27),Z5535,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2477,Z6932,Z2477,Z2477⟩,⟨Z3259,(R Z7650 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z911,Z4708,Z911,Z911⟩,⟨(R u44 (R u40 Z1829 40) 44),Z5798,(R u44 (R u40 Z1829 40) 44),(R u44 (R u40 Z1829 40) 44)⟩,⟨(R u37 Z2706 37),Z7050,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3539,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z5047,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1899 101),Z5838,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2775,Z7079,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z437 65),Z3786,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1214,Z5185,Z1214,Z1214⟩,⟨(R u44 Z2177 44),Z6148,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2900,Z7229,Z2900,Z2900⟩⟩,⟨⟨(R Z670 u69 69),Z4204,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1421 91),Z5412,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2380,(R Z6560 u98 98),Z2380,Z2380⟩,⟨(R u57 Z3112 57),(R Z7447 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z777,Z4556,Z777,Z777⟩,⟨(R u94 Z1635 94),Z5678,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2574,Z6973,Z2574,Z2574⟩,⟨Z3280,Z7686,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3593,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1029 68),Z5086,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1941 101),Z5869,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2806,Z7116,Z2806,Z2806⟩⟩,⟨⟨Z488,Z3841,Z488,Z488⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5283,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2231 44),(R Z6254 u98 98),(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u121 Z2937 121),Z7280,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z698,Z4300,Z698,Z698⟩,⟨(R u94 Z1477 94),(R Z5463 u86 86),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2421,Z6896,Z2421,Z2421⟩,⟨(R Z3180 u30 30),Z7481,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z809,Z4612,Z809,Z809⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5750,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2644 u116 116),(R Z7005 u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3308,(R Z7767 u98 98),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3644,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1169 u21 21),Z5128,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1998 101),Z6054,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2840,Z7161,Z2840,Z2840⟩⟩,⟨⟨(R u91 Z546 91),Z3880,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1352 94),Z5338,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u37 Z2291 37),Z6342,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2954 57),(R Z7310 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u94 Z714 94),Z4384,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1549 94),(R Z5491 u86 86),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u44 (R u40 Z2446 40) 44),Z6916,(R u44 (R u40 Z2446 40) 44),(R u44 (R u40 Z2446 40) 44)⟩,⟨Z3205,(R Z7553 u116 116),Z3205,Z3205⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4668,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1799,Z5775,Z1799,Z1799⟩,⟨Z2661,Z7034,Z2661,Z2661⟩,Z3372⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z3726,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1189 85),Z5161,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2112,Z6094,Z2112,Z2112⟩,⟨(R u40 Z2867 40),Z7186,(R u40 Z2867 40),(R u40 Z2867 40)⟩⟩,⟨⟨(R Z614 u108 108),Z4120,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1388 91),Z5385,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,Z6470,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7401 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z755,Z4480,Z755,Z755⟩,⟨(R u91 Z1585 91),Z5556,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6940,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3264,Z7657,Z3264,Z3264⟩⟩,⟨⟨(R (R Z930 u66 66) u86 86),Z4724,(R (R Z930 u66 66) u86 86),(R (R Z930 u66 66) u86 86)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z5805,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u101 Z2734 101),Z7054,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3564,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1002,Z5070,Z1002,Z1002⟩,⟨(R u40 (R u37 Z1906 37) 40),Z5847,(R u40 (R u37 Z1906 37) 40),(R u40 (R u37 Z1906 37) 40)⟩,⟨Z2780,(R Z7085 u98 98),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z450 65),Z3799,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u8 Z1220 8),Z5190,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2217 u108 108),Z6158,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z2909 u104 104),Z7235,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z675,Z4240,Z675,Z675⟩,⟨(R u91 Z1425 91),(R Z5420 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R Z6660 u116 116),Z2388,Z2388⟩,⟨(R u121 Z3137 121),(R Z7451 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u8 Z782 8),Z4568,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1642,Z5707,Z1642,Z1642⟩,⟨(R (R Z2590 u98 98) u116 116),Z6979,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3284,(R Z7739 u98 98),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1083 85),(R Z5092 u86 86),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u40 (R u37 Z1960 37) 40),Z6029,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2813,(R Z7132 u98 98),Z2813,Z2813⟩⟩,⟨⟨Z504,Z3860,Z504,Z504⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5308,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2236 44),Z6302,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2941 121),Z7286,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z702,(R Z4320 u86 86),Z702,Z702⟩,⟨(R u94 Z1527 94),(R Z5470 u86 86),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2431,Z6900,Z2431,Z2431⟩,⟨Z3192,Z7486,Z3192,Z3192⟩⟩,⟨⟨Z816,Z4628,Z816,Z816⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5755,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2649,Z7022,Z2649,Z2649⟩,⟨Z3312,Z7836,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3661,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u85 Z1175 85),Z5136,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u40 (R u8 Z2018 8) 40),(R Z6063 u98 98),(R u40 (R u8 Z2018 8) 40),(R u40 (R u8 Z2018 8) 40)⟩,⟨Z2854,Z7165,Z2854,Z2854⟩⟩,⟨⟨(R u91 Z555 91),Z3886,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1365 27),Z5361,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2311 101),Z6356,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2974 121),Z7338,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z719,Z4424,Z719,Z719⟩,⟨Z1553,(R Z5495 u86 86),Z1553,Z1553⟩,⟨(R u40 Z2450 40),(R Z6922 u98 98),(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3234,(R Z7561 u116 116),Z3234,Z3234⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4679,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1817,Z5783,Z1817,Z1817⟩,⟨Z2665,Z7038,Z2665,Z2665⟩,Z3378⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3743,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1199,Z5171,Z1199,Z1199⟩,⟨(R u44 Z2132 44),Z6102,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨Z2872,(R Z7192 u98 98),Z2872,Z2872⟩⟩,⟨⟨Z640,Z4144,Z640,Z640⟩,⟨(R u91 Z1392 91),Z5389,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2354,(R Z6478 u116 116),Z2354,Z2354⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7407 u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z760,Z4512,Z760,Z760⟩,⟨(R u91 Z1592 91),Z5579,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2519 121),Z6944,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3268,(R Z7674 u116 116),Z3268,Z3268⟩⟩,⟨⟨(R (R Z935 u66 66) u86 86),Z5013,(R (R Z935 u66 66) u86 86),(R (R Z935 u66 66) u86 86)⟩,⟨(R u37 Z1879 37),Z5809,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7063,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z964 91),Z5026,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1890 101),Z5815,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2760,Z7068,Z2760,Z2760⟩⟩,⟨⟨(R u8 Z367 8),Z3752,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1205,Z5177,Z1205,Z1205⟩,⟨(R (R Z2165 u98 98) u108 108),Z6122,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨Z2877,Z7199,Z2877,Z2877⟩⟩,⟨⟨Z647,Z4164,Z647,Z647⟩,⟨(R u27 Z1397 27),Z5401,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2368,Z6490,Z2368,Z2368⟩,⟨Z3074,Z7428,Z3074,Z3074⟩⟩,⟨⟨Z770,Z4531,Z770,Z770⟩,⟨(R Z1627 u30 30),Z5663,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2552,Z6953,Z2552,Z2552⟩,⟨Z3273,Z7679,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1014 u4 4),Z5078,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1911 37),Z5852,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2796,Z7094,Z2796,Z2796⟩⟩,⟨⟨Z475,Z3817,Z475,Z475⟩,⟨Z1236,(R Z5215 u86 86),Z1236,Z1236⟩,⟨(R u44 Z2224 44),Z6176,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2929 57),(R (R Z7253 u98 98) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z684,Z4272,Z684,Z684⟩,⟨(R u91 Z1430 91),(R Z5445 u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,Z6885,Z2404,Z2404⟩,⟨(R u121 Z3150 121),Z7474,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u8 Z791 8),Z4588,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u94 Z1647 94),Z5735,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2600,(R Z6996 u98 98),Z2600,Z2600⟩,⟨Z3298,(R Z7760 u98 98),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3632,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5100 u86 86),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1971 37),Z6036,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2829,Z7140,Z2829,Z2829⟩⟩,⟨⟨(R Z511 u66 66),Z3868,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R Z1330 u30 30),(R Z5324 u86 86),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u44 Z2242 44),Z6316,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2947 57),Z7295,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4352 u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1536 94),(R Z5479 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u44 Z2436 44),(R Z6907 u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3198,Z7509,Z3198,Z3198⟩⟩,⟨⟨Z826,Z4648,Z826,Z826⟩,⟨Z1735,Z5762,Z1735,Z1735⟩,⟨Z2654,(R Z7027 u116 116),Z2654,Z2654⟩,Z3317⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),Z3670,(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨Z1181,Z5151,Z1181,Z1181⟩,⟨(R u40 Z2032 40),Z6080,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2859,Z7170,Z2859,Z2859⟩⟩,⟨⟨(R u44 Z578 44),Z4088,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1380 91),Z5376,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2322 101),(R Z6386 u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2979 121),(R (R Z7358 u98 98) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z739,Z4448,Z739,Z739⟩,⟨(R u27 Z1564 27),(R Z5508 u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2464,Z6929,Z2464,Z2464⟩,⟨Z3251,(R Z7647 u98 98),Z3251,Z3251⟩⟩,⟨⟨Z901,Z4696,Z901,Z901⟩,⟨(R u44 (R u40 Z1823 40) 44),Z5793,(R u44 (R u40 Z1823 40) 44),(R u44 (R u40 Z1823 40) 44)⟩,⟨Z2673,Z7047,Z2673,Z2673⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z5038,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1895 101),Z5821,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2768,Z7076,Z2768,Z2768⟩⟩,⟨⟨Z406,Z3757,Z406,Z406⟩,⟨(R u8 Z1211 8),Z5181,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6132 u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨Z2887,Z7209,Z2887,Z2887⟩⟩,⟨⟨(R Z666 u69 69),Z4180,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1401 27),Z5408,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,(R (R Z6554 u98 98) u116 116),Z2377,Z2377⟩,⟨(R (R Z3102 u108 108) u116 116),Z7432,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z774,Z4544,Z774,Z774⟩,⟨Z1631,Z5674,Z1631,Z1631⟩,⟨Z2560,Z6957,Z2560,Z2560⟩,⟨Z3277,(R Z7683 u116 116),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u68 Z1021 68),Z5083,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1915 37),Z5863,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2803 u86 86),Z7113,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z483,Z3824,Z483,Z483⟩,⟨(R (R Z1251 u72 72) u86 86),Z5278,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨(R u44 Z2228 44),(R Z6196 u98 98),(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u121 Z2933 121),Z7259,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z694 u30 30),Z4288,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1470 u30 30),(R Z5460 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2415,(R Z6891 u98 98),Z2415,Z2415⟩,⟨Z3166,Z7478,Z3166,Z3166⟩⟩,⟨⟨(R u8 Z797 8),Z4600,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1652,Z5747,Z1652,Z1652⟩,⟨Z2639,(R Z7000 u98 98),Z2639,Z2639⟩,⟨Z3302,(R (R Z7764 u98 98) u116 116),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3639,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1114,Z5111,Z1114,Z1114⟩,⟨(R u101 Z1995 101),Z6044,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2836,Z7158,Z2836,Z2836⟩⟩,⟨⟨(R u27 Z531 27),Z3876,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1347,Z5333,Z1347,Z1347⟩,⟨Z2276,(R Z6336 u116 116),Z2276,Z2276⟩,⟨(R u57 Z2951 57),Z7304,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4368 u86 86),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1545 94),(R Z5488 u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u44 Z2442 44),(R Z6913 u116 116),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u94 Z3202 94),(R Z7528 u98 98),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z830,Z4659,Z830,Z830⟩,⟨Z1786,Z5770,Z1786,Z1786⟩,⟨Z2658,(R Z7031 u116 116),Z2658,Z2658⟩,Z3337⟩⟩,⟨⟨⟨Z326,Z3692,Z326,Z326⟩,⟨(R u85 Z1186 85),Z5155,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2102 121),(R Z6088 u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2863,(R Z7178 u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u68 Z602 68),Z4108,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1384 91),Z5382,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2341,(R Z6456 u98 98),Z2341,Z2341⟩,⟨Z2998,Z7385,Z2998,Z2998⟩⟩,⟨⟨Z752,Z4464,Z752,Z752⟩,⟨(R u27 Z1571 27),Z5538,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6934,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3260,(R Z7651 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z913,Z4712,Z913,Z913⟩,⟨(R u40 Z1830 40),Z5799,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u37 Z2708 37),Z7051,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z5065,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1901 101),Z5839,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2776,Z7080,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z441 65),Z3789,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1215 8),Z5187,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2207,Z6152,Z2207,Z2207⟩,⟨(R (R Z2906 u104 104) u116 116),Z7232,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z671,Z4212,Z671,Z671⟩,⟨(R u91 Z1422 91),Z5413,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2381,(R Z6562 u98 98),Z2381,Z2381⟩,⟨(R u57 Z3118 57),(R Z7448 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z778,Z4560,Z778,Z778⟩,⟨(R u94 Z1636 94),Z5700,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2585,Z6976,Z2585,Z2585⟩,⟨Z3281,Z7687,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3595,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1032 68),Z5087,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5870,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2807,Z7117,Z2807,Z2807⟩⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5294,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2232 44),Z6276,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u121 Z2938 121),Z7281,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z699,Z4304,Z699,Z699⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5464 u86 86),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2427,(R Z6897 u116 116),Z2427,Z2427⟩,⟨(R Z3181 u30 30),Z7482,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z810,Z4616,Z810,Z810⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5751,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2645 u116 116),Z7006,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3309,Z7789,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3645,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1170 u21 21),Z5129,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1999 101),Z6056,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2841,Z7162,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1357,Z5339,Z1357,Z1357⟩,⟨(R u101 Z2304 101),Z6344,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2955 57),(R Z7316 u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z715,Z4396,Z715,Z715⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5492 u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u44 Z2447 44),Z6917,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3211,Z7554,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z866 65),Z4672,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1813,Z5776,Z1813,Z1813⟩,⟨Z2662,Z7035,Z2662,Z2662⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z3727,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1190 85),Z5162,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2117,Z6096,Z2117,Z2117⟩,⟨(R u40 Z2869 40),Z7187,(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,⟨(R u91 Z1389 91),Z5386,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2350,Z6472,Z2350,Z2350⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7402,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z757,Z4484,Z757,Z757⟩,⟨(R u91 Z1586 91),Z5557,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6941,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3265,Z7658,Z3265,Z3265⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),Z4728,(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨(R u37 Z1873 37),Z5806,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7056,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3566,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,Z5072,Z1004,Z1004⟩,⟨(R u40 (R u37 Z1907 37) 40),Z5848,(R u40 (R u37 Z1907 37) 40),(R u40 (R u37 Z1907 37) 40)⟩,⟨Z2781,Z7089,Z2781,Z2781⟩⟩,⟨⟨Z455,Z3810,Z455,Z455⟩,⟨(R u8 Z1221 8),Z5191,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2219 u108 108),Z6160,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7236,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z676,Z4244,Z676,Z676⟩,⟨(R u91 Z1426 91),(R Z5424 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,Z6664,Z2389,Z2389⟩,⟨(R u121 Z3138 121),Z7455,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z783,Z4572,Z783,Z783⟩,⟨(R u94 Z1643 94),Z5708,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6980,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3292,(R Z7740 u98 98),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z5093 u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u40 (R u37 Z1961 37) 40),Z6030,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2815,(R (R Z7133 u98 98) u116 116),Z2815,Z2815⟩⟩,⟨⟨(R Z506 u66 66),Z3861,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5312,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2237 44),Z6304,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u121 Z2942 121),(R Z7288 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4328 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1529 94),(R Z5474 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2432,Z6901,Z2432,Z2432⟩,⟨(R u94 Z3193 94),(R Z7502 u98 98),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z819,Z4632,Z819,Z819⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5756,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2650,(R Z7023 u116 116),Z2650,Z2650⟩,⟨Z3313,(R Z7838 u116 116),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z272,Z3663,Z272,Z272⟩,⟨(R u85 Z1176 85),Z5137,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u40 (R u8 Z2021 8) 40),(R Z6064 u98 98),(R u40 (R u8 Z2021 8) 40),(R u40 (R u8 Z2021 8) 40)⟩,⟨Z2855,Z7166,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z557 91),Z4052,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1372 27),Z5366,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2313 101),(R Z6362 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2975 121),(R Z7339 u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z724,Z4428,Z724,Z724⟩,⟨(R u27 Z1554 27),(R Z5496 u86 86),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 (R u40 Z2452 40) 44),Z6923,(R u44 (R u40 Z2452 40) 44),(R u44 (R u40 Z2452 40) 44)⟩,⟨Z3239,(R Z7562 u116 116),Z3239,Z3239⟩⟩,⟨⟨Z883,Z4680,Z883,Z883⟩,⟨Z1818,Z5784,Z1818,Z1818⟩,⟨Z2666,Z7039,Z2666,Z2666⟩,Z3380⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),Z3745,(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1201,Z5172,Z1201,Z1201⟩,⟨Z2135,Z6110,Z2135,Z2135⟩,⟨(R u40 Z2873 40),Z7193,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z642,Z4148,Z642,Z642⟩,⟨(R u91 Z1393 91),Z5390,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2355,(R Z6480 u116 116),Z2355,Z2355⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7408,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z761,Z4516,Z761,Z761⟩,⟨(R u91 Z1596 91),Z5582,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2523 121),Z6945,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3269,Z7675,Z3269,Z3269⟩⟩,⟨⟨Z936,Z5014,Z936,Z936⟩,⟨(R u37 Z1880 37),Z5811,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R Z7064 u116 116),Z2753,Z2753⟩,Z3454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32259 ok32259)
