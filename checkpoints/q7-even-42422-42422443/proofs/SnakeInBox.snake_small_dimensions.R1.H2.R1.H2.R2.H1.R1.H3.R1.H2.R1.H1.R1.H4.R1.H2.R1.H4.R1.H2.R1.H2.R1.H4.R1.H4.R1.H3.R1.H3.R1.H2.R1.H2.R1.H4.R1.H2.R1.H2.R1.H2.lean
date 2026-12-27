import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s25754 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135019264605519916) (lf 90117) (lf 90117)) (node (lf 7046766629) (lf 1022413882368851988) (lf 7046766629) (lf 7046766629)) (node (lf 14161584277) (lf 8560289127390813863950) (lf 14161584277) (lf 14161584277)) (node (lf 14020088513050138345532) (lf 828759094633889840) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1384601) (lf 1117019163103002726) (lf 1384601) (lf 1384601)) (node (lf 93091568025198314593337364) (lf 1022425978875985968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140752388292816) (lf 8191048005539336503318) (lf 140752388292816) (lf 140752388292816)) (node (lf 3326265) (lf 1153035866970128452) (lf 3326265) (lf 3326265))) (node (node (lf 10134659219) (lf 1035947773545726042) (lf 10134659219) (lf 10134659219)) (node (lf 13356277955) (lf 6051207673089068548108) (lf 13356277955) (lf 13356277955)) (node (lf 1049465172316979368) (lf 7231844337501482516506) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473785)) (node (node (lf 103364831690900) (lf 1144039664308224090) (lf 103364831690900) (lf 103364831690900)) (node (lf 8043708269824413548682) (lf 6936651389728249266190) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 7969840204539308245024) (lf 2056419) (lf 2056419)) (lf 139651668041804))) (node (node (node (lf 1204359) (lf 1135032458745249836) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 1022425977131155478) (lf 11745452171) (lf 11745452171)) (node (lf 103367511432038389123694614) (lf 6051252713483388846100) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249067257) (lf 936845485690978352) (lf 17249067257) (lf 17249067257))) (node (node (lf 13624369291) (lf 9150503893848021368884) (lf 13624369291) (lf 13624369291)) (node (lf 16577405079) (lf 1022435875286089788) (lf 16577405079) (lf 16577405079)) (node (lf 130307766132933) (lf 7674584207470803320854) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490125) (lf 8191327260602071187536) (lf 3490125) (lf 3490125))) (node (node (lf 1220755) (lf 17047175280) (lf 1220755) (lf 1220755)) (node (lf 15369609413) (lf 8560009903114404757516) (lf 15369609413) (lf 15369609413)) (node (lf 1958091) (lf 1153018271965249562) (lf 1958091) (lf 1958091)) (lf 9060614188)) (node (node (lf 6375563287) (lf 1135033558256975974) (lf 6375563287) (lf 6375563287)) (node (lf 1062962225558880396) (lf 6125039686479826386958) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040053) (lf 936836689597956128) (lf 2040053) (lf 2040053)) (lf 119855828041818))) (node (node (node (lf 1351813) (lf 139650057748532) (lf 1351813) (lf 1351813)) (node (lf 8781442908838841073806) (lf 1044959918455324698) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 104576584816600607743361050) (lf 7305703368091958116372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 7674737348549831868472) (lf 3195149) (lf 3195149))) (node (node (lf 113811198697611) (lf 9150611980239078457396) (lf 113811198697611) (lf 113811198697611)) (node (lf 136901614280857) (lf 124808529150032) (lf 136901614280857) (lf 136901614280857)) (node (lf 108203214782563297027211302) (lf 7231952421693516349462) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359067)) (node (node (lf 5972893717) (lf 9150611993433217990732) (lf 5972893717) (lf 5972893717)) (node (lf 5436416071) (lf 8560117989505461846028) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 6493992592248802672672) (lf 8389500973) (lf 8389500973)) (lf 11678031984)) (node (node (lf 55528357404707) (lf 1022418279878557708) (lf 55528357404707) (lf 55528357404707)) (node (lf 131406606491791) (lf 1153012773601722382) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023655) (lf 8560081973902582349860) (lf 2023655) (lf 2023655)) (lf 1135033558995271782))) (node (node (node (lf 598033) (lf 1117005968963469390) (lf 598033) (lf 598033)) (node (lf 1482931) (lf 1022418281489170468) (lf 1482931) (lf 1482931)) (node (lf 6376054863) (lf 8560181044298291658772) (lf 6376054863) (lf 6376054863)) (node (lf 3178789) (lf 8191246184813662093372) (lf 3178789) (lf 3178789))) (node (node (lf 5436219409) (lf 1117004870257147980) (lf 5436219409) (lf 5436219409)) (node (lf 16980091067) (lf 6051171644292049518604) (lf 16980091067) (lf 16980091067)) (node (lf 62129454243913) (lf 8560181045397803286550) (lf 62129454243913) (lf 62129454243913)) (lf 3457383)) (node (node (lf 14698111123) (lf 1026933972255146062) (lf 14698111123) (lf 14698111123)) (node (lf 14564335817) (lf 1153049057351761932) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510992464) (lf 7969786161343779700768) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 113262181015630)) (node (node (lf 1324080283297005574) (lf 1022413881966198798) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14027448525) (lf 1153024868229808142) (lf 14027448525) (lf 14027448525)) (node (lf 136904835801273) (lf 7674674288259443916838) (lf 136904835801273) (lf 136904835801273)) (lf 11677646892)))) (node (node (node (node (lf 155655) (lf 139651801792556) (lf 155655) (lf 155655)) (node (lf 11342766245) (lf 1022425976996937748) (lf 11342766245) (lf 11342766245)) (node (lf 16443285653) (lf 6493929535256949604372) (lf 16443285653) (lf 16443285653)) (node (lf 9445872513900345131196) (lf 7674692308155511570480) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1138699) (lf 17047076976) (lf 1138699) (lf 1138699)) (node (lf 103915996995749) (lf 140752723509296) (lf 103915996995749) (lf 103915996995749)) (node (lf 140751985574048) (lf 6493974572352735019030) (lf 140751985574048) (lf 140751985574048)) (node (lf 3178821) (lf 7969930297422576746566) (lf 3178821) (lf 3178821))) (node (node (lf 14161207443) (lf 139652607983706) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 7674521151578461880332) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 8560009910810986151962) (lf 909421) (lf 909421)) (lf 3391869)) (node (node (lf 2214813719) (lf 1144050659424665690) (lf 2214813719) (lf 2214813719)) (node (lf 51132727140365) (lf 8191029986742780477454) (lf 51132727140365) (lf 51132727140365)) (node (lf 1859763) (lf 7674728328156437577760) (lf 1859763) (lf 1859763)) (lf 113258758275150))) (node (node (node (lf 1335435) (lf 139653412601900) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 1022439171270885398) (lf 33538393350181) (lf 33538393350181)) (node (lf 12691900403601495359512) (lf 7674566191972782178324) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3227907) (lf 1153040263674527792) (lf 3227907) (lf 3227907))) (node (node (lf 9887797105876965343236) (lf 8486430114392524308532) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135252279705766) (lf 1022431477776384068) (lf 135252279705766) (lf 135252279705766)) (node (lf 128108474179749) (lf 8191102048734865047574) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211601) (lf 1044949469739319376) (lf 3211601) (lf 3211601))) (node (node (lf 12147957909) (lf 8043708269816829296716) (lf 12147957909) (lf 12147957909)) (node (lf 98530627489893313900199942) (lf 8560036924712169029644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056363) (lf 1153024869035114522) (lf 2056363) (lf 2056363)) (lf 17046757420)) (node (node (lf 188431) (lf 1144052859253260390) (lf 188431) (lf 188431)) (node (lf 44535523106831) (lf 7674566188674247294990) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549813) (lf 8560262115688654241824) (lf 16980549813) (lf 16980549813)) (lf 139652607565914))) (node (node (node (lf 188423) (lf 119859251101786) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 1022413883174158368) (lf 1450033) (lf 1450033)) (node (lf 1126021967331868826) (lf 8191147083631627206676) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326221) (lf 936849883737489464) (lf 3326221) (lf 3326221))) (node (node (lf 927837190414786694) (lf 9150620987438333214772) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1126003273486450858) (lf 1022439175700070488) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 131407143297191) (lf 8191183113528157863958) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 10268893333) (lf 9150621000632472748108) (lf 10268893333) (lf 10268893333)) (node (lf 5973286981) (lf 8191246158425383026700) (lf 5973286981) (lf 5973286981)) (node (lf 138554371768524) (lf 8560027928508030550048) (lf 138554371768524) (lf 138554371768524)) (lf 17047076997)) (node (node (lf 88255274414891845003001860) (lf 1022431474018287628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781650092566125297806) (lf 7969786151448175050766) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13872496543863466164280) (lf 1153022670682914852) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 17046741104))) (node (node (node (lf 79791760605869320014184452) (lf 136351119769686) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1532083) (lf 124805576359972) (lf 1532083) (lf 1532083)) (node (lf 140202699612367) (lf 8560226080294565445652) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309861) (lf 8191291220809935880252) (lf 3309861) (lf 3309861))) (node (node (lf 14026940559) (lf 1026933977221201998) (lf 14026940559) (lf 14026940559)) (node (lf 499761) (lf 1152999579327774732) (lf 499761) (lf 499761)) (node (lf 62129454227497) (lf 8191291199919214952470) (lf 62129454227497) (lf 62129454227497)) (lf 3359083)) (node (node (lf 981886983751221386) (lf 1117005965339525198) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 6107537483) (lf 6493920524759159963662) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488242360368) (lf 1153018272367902752) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 125356808921188)) (node (node (lf 11745419427) (lf 1022425976594284558) (lf 11745419427) (lf 11745419427)) (node (lf 14027432137) (lf 8191246159524894654478) (lf 14027432137) (lf 14027432137)) (node (lf 9187586568371679461560) (lf 8191246172719034187814) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 136351119769644)))) (node (node (node (node (lf 286731) (lf 17046356012) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 140752723279892) (lf 11879653541) (lf 11879653541)) (node (lf 1098997070428668052) (lf 8191029990041315360788) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141304358953199) (lf 7674728336952530599984) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 9597722763) (lf 1026922981702271028) (lf 9597722763) (lf 9597722763)) (node (lf 6936804533563976614036) (lf 1130517868027969592) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1892579) (lf 7305631311597431685142) (lf 1892579) (lf 1892579)) (node (lf 3293509) (lf 1153035867104346182) (lf 3293509) (lf 3293509))) (node (node (lf 1220629) (lf 1135032462906196068) (lf 1220629) (lf 1220629)) (node (lf 11953940559313576148996) (lf 6493947545257412608012) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 614443) (lf 1153011674895384602) (lf 614443) (lf 614443)) (lf 3506557)) (node (node (lf 2214780943) (lf 9298194966416557129828) (lf 2214780943) (lf 2214780943)) (node (lf 112713566560397) (lf 6051225688587089690638) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389599349) (lf 1153029267484344352) (lf 8389599349) (lf 8389599349)) (lf 139651802259534))) (node (node (node (lf 1597603) (lf 102266662404148) (lf 1597603) (lf 1597603)) (node (lf 90671650296583557193433100) (lf 1022408385213284378) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1777817) (lf 1153009475469443092) (lf 1777817) (lf 1777817)) (node (lf 3383707) (lf 8560289146082511536176) (lf 3383707) (lf 3383707))) (node (node (lf 9731940491) (lf 1144027567130001460) (lf 9731940491) (lf 9731940491)) (node (lf 135251876954262) (lf 140752723673156) (lf 135251876954262) (lf 135251876954262)) (node (lf 8707908163813707907236) (lf 7305703369191469744150) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3424599) (lf 1153049061915164752) (lf 3424599) (lf 3424599))) (node (node (lf 83573018345606) (lf 112157702930508) (lf 83573018345606) (lf 83573018345606)) (node (lf 127007486173379) (lf 7969786150348663422988) (lf 127007486173379) (lf 127007486173379)) (node (lf 7584194661) (lf 8191291202118238208026) (lf 7584194661) (lf 7584194661)) (lf 112161864065100)) (node (node (lf 1318945) (lf 1022395190134030348) (lf 1318945) (lf 1318945)) (node (lf 100949364644899552838074382) (lf 8560009904213916385294) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147495) (lf 140748226527264) (lf 8121147495) (lf 8121147495)) (lf 125353386180708))) (node (node (node (lf 1237127) (lf 136351925518456) (lf 1237127) (lf 1237127)) (node (lf 7583703081) (lf 1022425977802244128) (lf 7583703081) (lf 7583703081)) (node (lf 68725718605901) (lf 8560117993903508357140) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195157) (lf 8191327247407931654200) (lf 3195157) (lf 3195157))) (node (node (lf 2214731791) (lf 139650057240628) (lf 2214731791) (lf 2214731791)) (node (lf 1126002723126591642) (lf 127558583386204) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8781695141208057757862) (lf 7674692293861860409366) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375461)) (node (node (lf 10805780629) (lf 1144052857508429900) (lf 10805780629) (lf 10805780629)) (node (lf 7047159881) (lf 8191291194421656813580) (lf 7047159881) (lf 7047159881)) (node (lf 7449927759) (lf 7305658338692754096160) (lf 7449927759) (lf 7449927759)) (lf 1026919677798285319)) (node (node (lf 125906229436579) (lf 1044959917515800588) (lf 125906229436579) (lf 125906229436579)) (node (lf 62127843434573) (lf 1153018271159943182) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303956299961) (lf 8191291207615796346916) (lf 141303956299961) (lf 141303956299961)) (lf 139654620708871))) (node (node (node (lf 1646727) (lf 1117012566033236058) (lf 1646727) (lf 1646727)) (node (lf 12550824083) (lf 1022413883576811558) (lf 12550824083) (lf 12550824083)) (node (lf 14967054497) (lf 1153040261795479572) (lf 14967054497) (lf 14967054497)) (node (lf 3326247) (lf 8560262131081817030716) (lf 3326247) (lf 3326247))) (node (node (lf 11879587985) (lf 1135020368278290510) (lf 11879587985) (lf 11879587985)) (node (lf 401441) (lf 6493920523659648335884) (lf 401441) (lf 401441)) (node (lf 108807751488355205487591464) (lf 1153040261929697302) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457393)) (node (node (lf 10403094669) (lf 1035953265466703958) (lf 10403094669) (lf 10403094669)) (node (lf 13758980291) (lf 8191020979543525720078) (lf 13758980291) (lf 13758980291)) (node (lf 111830139851395718072385586) (lf 7674674284960909033504) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 136351925198968)) (node (node (lf 8486285992611741450374) (lf 1044959917650018318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107619411) (lf 936826793993306126) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 8560262118987189125158) (lf 1007707) (lf 1007707)) (lf 1026919677798285356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139652607197228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 1022407285433204758) (lf 15637815465) (lf 15637815465)) (node (lf 52232775720983) (lf 6493947549655459119124) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153061709118619886) (lf 7674737344151785357360) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10403045515) (lf 1135009372759359540) (lf 10403045515) (lf 10403045515)) (node (lf 9002857884217955877012) (lf 140752723574840) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 57731139018789) (lf 8191075027137100775446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 999907975236386886) (lf 3227975) (lf 3227975))) (node (node (lf 1243022085866012676) (lf 1135033562417823846) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 15369543875) (lf 7674566187574735667212) (lf 15369543875) (lf 15369543875)) (node (lf 2056429) (lf 7674638252865355120666) (lf 2056429) (lf 2056429)) (lf 11678048300)) (node (node (lf 6375612431) (lf 139653278466148) (lf 6375612431) (lf 6375612431)) (node (lf 130305886822541) (lf 7969687072256372719630) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566517) (lf 8191246169420499304480) (lf 8389566517) (lf 8389566517)) (lf 138547525812310))) (node (node (node (lf 303109) (lf 1035926882019491892) (lf 303109) (lf 303109)) (node (lf 97318524477583) (lf 1022424877887946778) (lf 97318524477583) (lf 97318524477583)) (node (lf 52233044189211) (lf 6494001592850987663380) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260681) (lf 8560136028093227171896) (lf 3260681) (lf 3260681))) (node (node (lf 1171471) (lf 9150566944242804670516) (lf 1171471) (lf 1171471)) (node (lf 11511308765289616048152) (lf 1022439174492110918) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 57731273252903) (lf 8191147084731138834454) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211609) (lf 1153049062854688862) (lf 3211609) (lf 3211609))) (node (node (lf 3825410071) (lf 8486484170782192386124) (lf 3825410071) (lf 3825410071)) (node (lf 1035941177416278150) (lf 1153018271025725452) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8389501029) (lf 1153040262198132762) (lf 8389501029) (lf 8389501029)) (lf 119858445475930)) (node (node (lf 11208532131) (lf 1022405085738827788) (lf 11208532131) (lf 11208532131)) (node (lf 122609573945487) (lf 1153011674090078222) (lf 122609573945487) (lf 122609573945487)) (node (lf 16712130791) (lf 6789194542823244169252) (lf 16712130791) (lf 16712130791)) (lf 139653278654564))) (node (node (node (lf 204807) (lf 112161863893068) (lf 204807) (lf 204807)) (node (lf 11879694480) (lf 1044959918857977888) (lf 11879694480) (lf 11879694480)) (node (lf 1826911) (lf 1153024868632461332) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 1153043562746331192) (lf 3326229) (lf 3326229))) (node (node (lf 3288473613) (lf 112162668986444) (lf 3288473613) (lf 3288473613)) (node (lf 8389107757) (lf 140753059471464) (lf 8389107757) (lf 8389107757)) (node (lf 62129454243941) (lf 1153024868766679062) (lf 62129454243941) (lf 62129454243941)) (lf 3506533)) (node (node (lf 14563942553) (lf 139651801858126) (lf 14563942553) (lf 14563942553)) (node (lf 15638012103) (lf 1153040261258608652) (lf 15638012103) (lf 15638012103)) (node (lf 17114718415) (lf 6936768493214165762080) (lf 17114718415) (lf 17114718415)) (lf 1135006071204577332)) (node (node (lf 8412526037914533249156) (lf 1022401787338113038) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12396576851988690042896) (lf 8560117990604973473806) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303956283577) (lf 1153049058962374692) (lf 141303956283577) (lf 141303956283577)) (lf 98967723868204))) (node (node (node (lf 1646725) (lf 1117018063591374948) (lf 1646725) (lf 1646725)) (node (lf 33538930286613) (lf 140752723427366) (lf 33538930286613) (lf 33538930286613)) (node (lf 17248755921) (lf 5903651740395191353366) (lf 17248755921) (lf 17248755921)) (node (lf 3473717) (lf 1153043563014766652) (lf 3473717) (lf 3473717))) (node (node (lf 1204243) (lf 12483166294) (lf 1204243) (lf 1204243)) (node (lf 3825606689) (lf 8191020978444014092300) (lf 3825606689) (lf 3825606689)) (node (lf 136904835899593) (lf 1153043560464629782) (lf 136904835899593) (lf 136904835899593)) (lf 3375481)) (node (node (lf 12684894357) (lf 1117019159478976598) (lf 12684894357) (lf 12684894357)) (node (lf 14698537163) (lf 5903633721598635327502) (lf 14698537163) (lf 14698537163)) (node (lf 2007219) (lf 8560118000500578123808) (lf 2007219) (lf 2007219)) (lf 1035940073541779532)) (node (node (lf 3825541159) (lf 1022401787740766228) (lf 3825541159) (lf 3825541159)) (node (lf 14698569923) (lf 8191327224318187470862) (lf 14698569923) (lf 14698569923)) (node (lf 2056379) (lf 6936804530807277813808) (lf 2056379) (lf 2056379)) (lf 126456320278572))))) (node (node (node (node (node (lf 155653) (lf 139651667558444) (lf 155653) (lf 155653)) (node (lf 3825606697) (lf 1022418280415428628) (lf 3825606697) (lf 3825606697)) (node (lf 16443449541) (lf 1153043559927758862) (lf 16443449541) (lf 16443449541)) (node (lf 114852565098911132447113276) (lf 8191183127821809025072) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1646745) (lf 1135033561612517478) (lf 1646745) (lf 1646745)) (node (lf 93091568025198314593222676) (lf 1022431476434206768) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122060287901856) (lf 8559982887014198624278) (lf 122060287901856) (lf 122060287901856)) (node (lf 3350935) (lf 140750642446404) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 119859250593882) (lf 10403094675) (lf 10403094675)) (node (lf 13624713411) (lf 6493929530858903093260) (lf 13624713411) (lf 13624713411)) (node (lf 9150634525732254580904) (lf 7674566195271317061658) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3187075)) (node (node (lf 103364831690892) (lf 1144040763819868250) (lf 103364831690892) (lf 103364831690892)) (node (lf 1679437) (lf 7305586271203111387150) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 8191201133424225517600) (lf 2056403) (lf 2056403)) (lf 113258758062158))) (node (node (node (lf 1335431) (lf 139653278367788) (lf 1335431) (lf 1335431)) (node (lf 12550758563) (lf 1022431474689376278) (lf 12550758563) (lf 12550758563)) (node (lf 1777753) (lf 6493974571253223391252) (lf 1777753) (lf 1777753)) (node (lf 17249050873) (lf 8191291214212866113584) (lf 17249050873) (lf 17249050873))) (node (node (lf 7453250302387237781643) (lf 9298077846437966217268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12013854871) (lf 124807186972732) (lf 12013854871) (lf 12013854871)) (node (lf 130307766132901) (lf 738672808435154966) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440975) (lf 8560262142076933308496) (lf 3440975) (lf 3440975))) (node (node (lf 12147925139) (lf 1135043458022473848) (lf 12147925139) (lf 12147925139)) (node (lf 8412634141899923931268) (lf 1153009474932572172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958059) (lf 7674674281662374150170) (lf 1958059) (lf 1958059)) (lf 136347495268357)) (node (node (lf 221199) (lf 139653412683878) (lf 221199) (lf 221199)) (node (lf 1062963875027648652) (lf 6493974567954688507918) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712114357) (lf 8191291205416773091360) (lf 16712114357) (lf 16712114357)) (lf 1117012563415990362))) (node (node (node (lf 1613957) (lf 112162669707340) (lf 1613957) (lf 1613957)) (node (lf 1071953480082866318) (lf 140752723329050) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 104576584825607806998102042) (lf 7674638249566820237332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244301) (lf 7969885253729721565240) (lf 3244301) (lf 3244301))) (node (node (lf 783705509597364358) (lf 9298185932829023305780) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1116994424494424216) (lf 1022439175163199568) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 131407277777095) (lf 7674674279463350894614) (lf 131407277777095) (lf 131407277777095)) (lf 3391835)) (node (node (lf 3825475609) (lf 9298185946023162839116) (lf 3825475609) (lf 3825475609)) (node (lf 5973286983) (lf 1153022669072302092) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 7305649331493499338784) (lf 16980484325) (lf 16980484325)) (lf 11678048368)) (node (node (lf 55528894341157) (lf 1022420478901846028) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781650092566125297862) (lf 6789194530728616263694) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2039929) (lf 1153018272636338212) (lf 2039929) (lf 2039929)) (lf 139653412855910))) (node (node (node (lf 335897) (lf 1135020367472984142) (lf 335897) (lf 335897)) (node (lf 12550840499) (lf 1022420480512458788) (lf 12550840499) (lf 12550840499)) (node (lf 14967070927) (lf 1153030366190682132) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 8560181066288524214332) (lf 3195173) (lf 3195173))) (node (node (lf 9731956877) (lf 139651668459596) (lf 9731956877) (lf 9731956877)) (node (lf 16980091061) (lf 6493893502061884063756) (lf 16980091061) (lf 16980091061)) (node (lf 62129454243881) (lf 1153030366324899862) (lf 62129454243881) (lf 62129454243881)) (lf 3506535)) (node (node (lf 12550627467) (lf 9150611994532729618510) (lf 12550627467) (lf 12550627467)) (node (lf 15638077641) (lf 5534689832924518449166) (lf 15638077641) (lf 15638077641)) (node (lf 13577312605488510992432) (lf 792721501521838112) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 12482953221)) (node (node (lf 10847144904496058220550) (lf 1022418280012775438) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912858316945) (lf 1153029266276384782) (lf 114912858316945) (lf 114912858316945)) (node (lf 9445854497302812360920) (lf 8560118003799113007142) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 119858445107244)))) (node (node (node (node (lf 286727) (lf 125351037157420) (lf 286727) (lf 286727)) (node (lf 11879653543) (lf 1022431474555158548) (lf 11879653543) (lf 11879653543)) (node (lf 134154915823812) (lf 6789077440436839301140) (lf 134154915823812) (lf 134154915823812)) (node (lf 1153060609606975676) (lf 846773493143404592) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1006739467) (lf 1135043457217167480) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447589) (lf 140754334122032) (lf 103916265447589) (lf 103916265447589)) (node (lf 827491) (lf 6789122477532624715798) (lf 827491) (lf 827491)) (node (lf 3195205) (lf 936857580318883910) (lf 3195205) (lf 3195205))) (node (node (lf 12013756563) (lf 1035953271103864932) (lf 12013756563) (lf 12013756563)) (node (lf 8338874188302428700867) (lf 8191029985643268849676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 1153009475872096282) (lf 892971) (lf 892971)) (lf 3416479)) (node (node (lf 2214813711) (lf 1144052858447954010) (lf 2214813711) (lf 2214813711)) (node (lf 51132458639373) (lf 8559964868217642598414) (lf 51132458639373) (lf 51132458639373)) (node (lf 1728691) (lf 882793494069411872) (lf 1728691) (lf 1728691)) (lf 1117005966346223694))) (node (node (node (lf 1597579) (lf 17046569004) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1044959918186889238) (lf 26941055082509) (lf 26941055082509)) (node (lf 1549304248486395928) (lf 7969714097152671875092) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3416479) (lf 999895880608481328) (lf 3416479) (lf 3416479))) (node (node (lf 81000834017446539126980612) (lf 927840486801653812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135252279705750) (lf 124807723843652) (lf 135252279705750) (lf 135252279705750)) (node (lf 130307497435301) (lf 1153012774138593302) (lf 130307497435301) (lf 130307497435301)) (node (lf 3244369) (lf 140751447752784) (lf 3244369) (lf 3244369))) (node (node (lf 1482901) (lf 8486430127586663841868) (lf 1482901) (lf 1482901)) (node (lf 98531217785703672605851654) (lf 6789194529629104635916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1663147) (lf 8191246166121964421146) (lf 1663147) (lf 1663147)) (lf 98967724531764)) (node (node (lf 6375530511) (lf 1135043453861691504) (lf 6375530511) (lf 6375530511)) (node (lf 52232238784527) (lf 7969714093854136991758) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007269) (lf 1153040262600785952) (lf 2007269) (lf 2007269)) (lf 1035953267547095140))) (node (node (node (lf 319495) (lf 125356809240676) (lf 319495) (lf 319495)) (node (lf 62125695672361) (lf 1022418281220735008) (lf 62125695672361) (lf 62125695672361)) (node (lf 1126021967331803290) (lf 8560081965106489327636) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162383) (lf 8191291218610912624696) (lf 3162383) (lf 3162383))) (node (node (lf 927837190347636870) (lf 1144040761269731380) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1126003273486450842) (lf 1044959922616074328) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 135805189808295) (lf 8560117995003019984918) (lf 135805189808295) (lf 135805189808295)) (lf 3342685)) (node (node (lf 10805780631) (lf 1144040762880344140) (lf 10805780631) (lf 10805780631)) (node (lf 7047028805) (lf 8560181039900245147660) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 1153011675298037792) (lf 1957999) (lf 1957999)) (lf 17047076999)) (node (node (lf 88255274414894044026257412) (lf 1022435872064864268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8781650092566125265038) (lf 792711605917188110) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13872496543863466033208) (lf 1153024869706203172) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 17046757488))) (node (node (node (lf 1187975) (lf 138550143058006) (lf 1187975) (lf 1187975)) (node (lf 1466531) (lf 1044959919126413348) (lf 1466531) (lf 1466531)) (node (lf 139652943790286) (lf 1153035863748902932) (lf 139652943790286) (lf 139652943790286)) (node (lf 3162407) (lf 8560226102284798001212) (lf 3162407) (lf 3162407))) (node (node (lf 10805715085) (lf 1035941176475959374) (lf 10805715085) (lf 10805715085)) (node (lf 499745) (lf 5534689831825006821388) (lf 499745) (lf 499745)) (node (lf 66527500738601) (lf 8560226081394077073430) (lf 66527500738601) (lf 66527500738601)) (lf 3285391)) (node (node (lf 10805797013) (lf 139651802071118) (lf 10805797013) (lf 10805797013)) (node (lf 6107553867) (lf 7231790287708884205582) (lf 6107553867) (lf 6107553867)) (node (lf 13577312604388730732592) (lf 6936804522011184791584) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 126456320532582)) (node (node (lf 127005338427555) (lf 1022431474152505358) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027432081) (lf 8560181040999756775438) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302006923448) (lf 8191291208715307974694) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 138550143057964)))) (node (node (node (node (lf 548875) (lf 1026940568519524396) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 140754333892628) (lf 12416524453) (lf 12416524453)) (node (lf 134154513055892) (lf 8559964871516177481748) (lf 134154513055892) (lf 134154513055892)) (node (lf 141304358953183) (lf 882802290162434096) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10403029131) (lf 1035930180957028404) (lf 10403029131) (lf 10403029131)) (node (lf 9002857885867424759972) (lf 1022435875017654328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1859779) (lf 7674566193072293806102) (lf 1859779) (lf 1859779)) (node (lf 3342661) (lf 8191327255104513048646) (lf 3342661) (lf 3342661))) (node (node (lf 10182836929063844724740) (lf 139653279072356) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11953940561512800755716) (lf 6493974566855176880140) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 109412288176133264657432618) (lf 6494001596149522546714) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539325)) (node (node (lf 270359) (lf 1144040764490956900) (lf 270359) (lf 270359)) (node (lf 130306155323589) (lf 6493947546356924235790) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121131109) (lf 7674737335355692335136) (lf 8121131109) (lf 8121131109)) (lf 126452897726550))) (node (node (node (lf 7158066364012550996100) (lf 927840490962403380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 1022413882771505178) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16711885001) (lf 7674584206371291693076) (lf 16711885001) (lf 16711885001)) (node (lf 3178761) (lf 1153043562209460272) (lf 3178761) (lf 3178761))) (node (node (lf 13758472331) (lf 98963563397172) (lf 13758472331) (lf 13758472331)) (node (lf 1515577) (lf 1022431477910601798) (lf 1515577) (lf 1515577)) (node (lf 9003056068993060733092) (lf 7674638250666331865110) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473751) (lf 1153049062452035672) (lf 3473751) (lf 3473751))) (node (node (lf 1253401) (lf 1117004865827684428) (lf 1253401) (lf 1253401)) (node (lf 927851487757353094) (lf 792710506405560332) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8389533805) (lf 8560226083593100328986) (lf 8389533805) (lf 8389533805)) (lf 113261375692878)) (node (node (lf 1319065) (lf 1022398488668962828) (lf 1319065) (lf 1319065)) (node (lf 122609573945543) (lf 1153009475066789902) (lf 122609573945543) (lf 122609573945543)) (node (lf 8121147479) (lf 8560289137286418513952) (lf 8121147479) (lf 8121147479)) (lf 1117018059967332359))) (node (node (node (lf 1368199) (lf 138550948774012) (lf 1368199) (lf 1368199)) (node (lf 7583703057) (lf 1022431475360464928) (lf 7583703057) (lf 7583703057)) (node (lf 191321265094732) (lf 1153022669609173012) (lf 191321265094732) (lf 191321265094732)) (node (lf 3227925) (lf 1153040264211398712) (lf 3227925) (lf 3227925))) (node (node (lf 3288473615) (lf 9298276004821570879540) (lf 3288473615) (lf 3288473615)) (node (lf 1548349) (lf 17181728860) (lf 1548349) (lf 1548349)) (node (lf 9076843046387410583718) (lf 7969840199041750106134) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391845)) (node (node (lf 12416393365) (lf 1026933971449725006) (lf 12416393365) (lf 12416393365)) (node (lf 13490512069) (lf 8560226075896518934540) (lf 13490512069) (lf 13490512069)) (node (lf 17114718439) (lf 8560036935707285307424) (lf 17114718439) (lf 17114718439)) (lf 1035926879402246196)) (node (node (lf 125906229469349) (lf 140752723214348) (lf 125906229469349) (lf 125906229469349)) (node (lf 62127843434569) (lf 6936804512115580141582) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905775456473) (lf 8560226089090658467876) (lf 136905775456473) (lf 136905775456473)) (lf 139654620831864))) (node (node (node (lf 1187973) (lf 139652607885402) (lf 1187973) (lf 1187973)) (node (lf 1482805) (lf 1022425978204897318) (lf 1482805) (lf 1482805)) (node (lf 17248805073) (lf 1044916484390486036) (lf 17248805073) (lf 17248805073)) (node (lf 3457325) (lf 1153040264479834172) (lf 3457325) (lf 3457325))) (node (node (lf 14027071633) (lf 139651802677326) (lf 14027071633) (lf 14027071633)) (node (lf 4094107697) (lf 7305577262904345001996) (lf 4094107697) (lf 4094107697)) (node (lf 136904835916005) (lf 999881586957320214) (lf 136904835916005) (lf 136904835916005)) (lf 3482023)) (node (node (lf 12684845205) (lf 1117018059967332438) (lf 12684845205) (lf 12684845205)) (node (lf 14698520779) (lf 8559955861018387841038) (lf 14698520779) (lf 14698520779)) (node (lf 2023669) (lf 7969822190140798730272) (lf 2023669) (lf 2023669)) (lf 138550948454524)) (node (node (lf 1384489) (lf 140752723230734) (lf 1384489) (lf 1384489)) (node (lf 1794259) (lf 8191291195521168441358) (lf 1794259) (lf 1794259)) (node (lf 2072827) (lf 1153040263003439142) (lf 2072827) (lf 2072827)) (lf 1116991671687872556)))) (node (node (node (node (lf 1138821) (lf 1035953265466703916) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 1022413882503069718) (lf 15637881001) (lf 15637881001)) (node (lf 48934106488855) (lf 7674539170375017906196) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153061709118619870) (lf 8191246178216592326704) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 11476787339) (lf 139650460450868) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424645268) (lf 140754334187576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 107598678076773038304280644) (lf 8560009908611962896406) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260743) (lf 8560289158177139441734) (lf 3260743) (lf 3260743))) (node (node (lf 1243022086067363844) (lf 139653413290086) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 13758963909) (lf 7969714092754625363980) (lf 13758963909) (lf 13758963909)) (node (lf 1941707) (lf 7969786158045244817434) (lf 1941707) (lf 1941707)) (lf 12483354668)) (node (node (lf 778273) (lf 9298276031209849946212) (lf 778273) (lf 778273)) (node (lf 1062963875027697860) (lf 8191048001141289992206) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7852564533) (lf 8560181050895361425440) (lf 7852564533) (lf 7852564533)) (lf 17046741078))) (node (node (node (lf 565253) (lf 98967724359732) (lf 565253) (lf 565253)) (node (lf 131403519221903) (lf 1022425977399590938) (lf 131403519221903) (lf 131403519221903)) (node (lf 104576584825608357357961290) (lf 8560036929110215540756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293449) (lf 1153024871048380472) (lf 3293449) (lf 3293449))) (node (node (lf 9961593089371192508422) (lf 1144034164199866420) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416622761) (lf 1044959921408114758) (lf 12416622761) (lf 12416622761)) (node (lf 108203214782563847118798918) (lf 8560081966206000955414) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227993)) (node (node (lf 5972893719) (lf 981896876469731404) (lf 5972893719) (lf 5972893719)) (node (lf 1035941177349128326) (lf 6936804511016068513804) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693645) (lf 8560289133987883630618) (lf 7315693645) (lf 7315693645)) (lf 125356003598436)) (node (node (lf 11476967587) (lf 1022407284762116108) (lf 11476967587) (lf 11476967587)) (node (lf 113813078204559) (lf 7305658328797149446158) (lf 113813078204559) (lf 113813078204559)) (node (lf 2040055) (lf 6936768495413189017636) (lf 2040055) (lf 2040055)) (lf 126451354222599))) (node (node (node (lf 335879) (lf 139651668361292) (lf 335879) (lf 335879)) (node (lf 97318457376912) (lf 140752723378208) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232909938767) (lf 7674737328758622568468) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 882808887232200764) (lf 3162391) (lf 3162391))) (node (node (lf 5435957261) (lf 981896881435787340) (lf 5435957261) (lf 5435957261)) (node (lf 68723570810925) (lf 5460875833932270125068) (lf 68723570810925) (lf 68723570810925)) (node (lf 66527500755045) (lf 7674737329858134196246) (lf 66527500755045) (lf 66527500755045)) (lf 3359079)) (node (node (lf 14564139161) (lf 8486484171881704013902) (lf 14564139161) (lf 14564139161)) (node (lf 14027399365) (lf 140746884349964) (lf 14027399365) (lf 14027399365)) (node (lf 17114718383) (lf 7231916398394055458848) (lf 17114718383) (lf 17114718383)) (lf 139650057412660)) (node (node (lf 1026919682161262724) (lf 1022405085873045518) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 101553901283135817486237712) (lf 1153022669206519822) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303956185305) (lf 6789194543922755797030) (lf 141303956185305) (lf 141303956185305)) (lf 12483674156))) (node (node (node (lf 1253521) (lf 1135032462100889700) (lf 1253521) (lf 1253521)) (node (lf 31339638464533) (lf 140754334040102) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564335777) (lf 6493947550754970746902) (lf 14564335777) (lf 14564335777)) (node (lf 3178809) (lf 1153049060572987452) (lf 3178809) (lf 3178809))) (node (node (lf 1543675923) (lf 136351925076054) (lf 1543675923) (lf 1543675923)) (node (lf 1441184869865881632) (lf 8559955859918876213260) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 136904835899561) (lf 1153049058022850582) (lf 136904835899561) (lf 136904835899561)) (lf 3408249)) (node (node (lf 12684894349) (lf 136347495825494) (lf 12684894349) (lf 12684894349)) (node (lf 13893197963) (lf 6051207674188580175886) (lf 13893197963) (lf 13893197963)) (node (lf 2023651) (lf 1153022670414479392) (lf 2023651) (lf 2023651)) (lf 112159246647372)) (node (node (lf 7046766631) (lf 1022405086275698708) (lf 7046766631) (lf 7046766631)) (node (lf 14698569875) (lf 1153040261392826382) (lf 14698569875) (lf 14698569875)) (node (lf 2072701) (lf 7231952435987167510576) (lf 2072701) (lf 2072701)) (lf 12483166252))))) (node (node (node (node (node (lf 548869) (lf 1026933971449659436) (lf 548869) (lf 548869)) (node (lf 7046832169) (lf 1022420479438716948) (lf 7046832169) (lf 7046832169)) (node (lf 14564237461) (lf 1153049057485979662) (lf 14564237461) (lf 14564237461)) (node (lf 141304224653501) (lf 8560118009296671146032) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1646761) (lf 136351119769712) (lf 1646761) (lf 1646761)) (node (lf 103916265447603) (lf 124806381666352) (lf 103916265447603) (lf 103916265447603)) (node (lf 140752388292768) (lf 1153006177068728342) (lf 140752388292768) (lf 140752388292768)) (node (lf 3440961) (lf 1153043563551637572) (lf 3440961) (lf 3440961))) (node (node (lf 10403111059) (lf 1117012566838542426) (lf 10403111059) (lf 10403111059)) (node (lf 14161584323) (lf 6789077436038792790028) (lf 14161584323) (lf 14161584323)) (node (lf 1117020816129196200) (lf 7969714100451206758426) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3219847)) (node (node (lf 103364428988556) (lf 1117012562409291866) (lf 103364428988556) (lf 103364428988556)) (node (lf 51132727140421) (lf 7674521152677973508110) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056371) (lf 8560136014899087638560) (lf 2056371) (lf 2056371)) (lf 1035941173053407310))) (node (node (node (lf 1597575) (lf 126451354222636) (lf 1597575) (lf 1597575)) (node (lf 12550758539) (lf 1022435872735952918) (lf 12550758539) (lf 12550758539)) (node (lf 1549287205854838808) (lf 6789122476433113088020) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 141304291885304) (lf 8560226095687728234544) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 1155085) (lf 1144026467618357300) (lf 1155085) (lf 1155085)) (node (lf 16577257623) (lf 1044959920737026108) (lf 16577257623) (lf 16577257623)) (node (lf 134705812644037) (lf 8560027923010472411158) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457359) (lf 1153040265822011472) (lf 3457359) (lf 3457359))) (node (node (lf 12147957909) (lf 139654621249656) (lf 12147957909) (lf 12147957909)) (node (lf 1630279) (lf 8560027917512914272268) (lf 1630279) (lf 1630279)) (node (lf 1859787) (lf 8560117997202043240474) (lf 1859787) (lf 1859787)) (lf 136347495268359)) (node (node (lf 6375563279) (lf 9298276032309361573990) (lf 6375563279) (lf 6375563279)) (node (lf 1695823) (lf 6789122473134578204686) (lf 1695823) (lf 1695823)) (node (lf 16980549861) (lf 8560226086891635212320) (lf 16980549861) (lf 16980549861)) (lf 1135026961925505114))) (node (node (node (lf 1105927) (lf 113262181335118) (lf 1105927) (lf 1105927)) (node (lf 1071953480082833550) (lf 1022407286104293408) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122610245001371) (lf 7969786154746709934100) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 8191246182614638837816) (lf 3260685) (lf 3260685))) (node (node (lf 927820697673220230) (lf 1144039661758087220) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103916399648923) (lf 1044959922079203408) (lf 103916399648923) (lf 103916399648923)) (node (lf 131407277777063) (lf 7969822184643240591382) (lf 131407277777063) (lf 131407277777063)) (lf 3440987)) (node (node (lf 5972959257) (lf 1144039663368699980) (lf 5972959257) (lf 5972959257)) (node (lf 7047028807) (lf 1153024868095590412) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 7674584212968361459744) (lf 15906676941) (lf 15906676941)) (lf 136351119876216)) (node (node (lf 88253503491431971867082756) (lf 1022424876948422668) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8191291231262545068174) (lf 7305703364793423233038) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66527500640313) (lf 7674674287159932289060) (lf 66527500640313) (lf 66527500640313)) (lf 139653412872294))) (node (node (node (lf 598041) (lf 126455514972246) (lf 598041) (lf 598041)) (node (lf 12148170915) (lf 1022425978070679588) (lf 12148170915) (lf 12148170915)) (node (lf 17114587355) (lf 7969930269934786052116) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 1153030368875036732) (lf 3227941) (lf 3227941))) (node (node (lf 10805715087) (lf 113262180614222) (lf 10805715087) (lf 10805715087)) (node (lf 138551150198964) (lf 7674485122781442850828) (lf 138551150198964) (lf 138551150198964)) (node (lf 66528037642341) (lf 7969930271034297679894) (lf 66528037642341) (lf 66528037642341)) (lf 3228009)) (node (node (lf 14698111115) (lf 1144039663502917710) (lf 14698111115) (lf 14698111115)) (node (lf 15638143177) (lf 5903624714399380570126) (lf 15638143177) (lf 15638143177)) (node (lf 111225344864161882050265136) (lf 8191147090228696973344) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 12483354710)) (node (node (lf 1324114368224616454) (lf 1022420479036063758) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 14027448521) (lf 7674737325460087685134) (lf 14027448521) (lf 14027448521)) (node (lf 9445854497302812360888) (lf 1153022670817132582) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 125356003328044)))) (node (node (node (node (lf 548871) (lf 7516897324) (lf 548871) (lf 548871)) (node (lf 12416524455) (lf 124804502618132) (lf 12416524455) (lf 12416524455)) (node (lf 118761350267028) (lf 7674521155976508391444) (lf 118761350267028) (lf 118761350267028)) (node (lf 1153060609606910140) (lf 8560136023695180660784) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1812045835) (lf 139654889586812) (lf 1812045835) (lf 1812045835)) (node (lf 101716973625493) (lf 1022420481854636088) (lf 101716973625493) (lf 101716973625493)) (node (lf 843875) (lf 6936696430122569564182) (lf 843875) (lf 843875)) (node (lf 3227973) (lf 8191291226307494019142) (lf 3227973) (lf 3227973))) (node (node (lf 14161240211) (lf 125356808732772) (lf 14161240211) (lf 14161240211)) (node (lf 1613893) (lf 8559964867118130970636) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 6493992588950267789338) (lf 909387) (lf 909387)) (lf 3441021)) (node (node (lf 270363) (lf 1035953266137808996) (lf 270363) (lf 270363)) (node (lf 100344827885064449117683724) (lf 1153003977508569102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224480056518695862450) (lf 8191237162221244547104) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1135020364855738446))) (node (node (node (lf 1335443) (lf 139654620708908) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 1022405086678351898) (lf 33538393350157) (lf 33538393350157)) (node (lf 1777865) (lf 8191075026037589147668) (lf 1777865) (lf 1777865)) (node (lf 3514795) (lf 1044931877553274928) (lf 3514795) (lf 3514795))) (node (node (lf 9887797121270128132100) (lf 9150512901047276126260) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1107986675349635222) (lf 1022439174357893188) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9003074085041039229124) (lf 6789194535126662774806) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260753) (lf 8560289163674697580624) (lf 3260753) (lf 3260753))) (node (node (lf 1237015) (lf 927853680941187148) (lf 1237015) (lf 1237015)) (node (lf 98531217821732469624815622) (lf 7231916387398939181068) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023323630321834) (lf 1153030366593335322) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 12483674245)) (node (node (lf 778263) (lf 139654620708976) (lf 778263) (lf 778263)) (node (lf 52232104501263) (lf 720654011879129102) (lf 52232104501263) (lf 52232104501263)) (node (lf 16443547829) (lf 999887084515459104) (lf 16443547829) (lf 16443547829)) (lf 1035953267681312868))) (node (node (node (lf 581639) (lf 126456320868454) (lf 581639) (lf 581639)) (node (lf 7583703085) (lf 1022420480244023328) (lf 7583703085) (lf 7583703085)) (node (lf 1126020317460381850) (lf 1153018271562596372) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 8560226100085774745656) (lf 3211535) (lf 3211535))) (node (node (lf 1187857) (lf 1116991671688364084) (lf 1187857) (lf 1187857)) (node (lf 1126003273486385306) (lf 140752723837016) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 9076870068535266394310) (lf 1153022669743390742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)) (node (node (lf 12416393367) (lf 139651667853388) (lf 12416393367) (lf 12416393367)) (node (lf 5973352521) (lf 1153030365653811212) (lf 5973352521) (lf 5973352521)) (node (lf 7584211047) (lf 6494001599448057430048) (lf 7584211047) (lf 7584211047)) (lf 927840488345157684)) (node (node (lf 88255274414894044227608580) (lf 124803965747212) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8781650092016033906830) (lf 8191147080333092323342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872496542763149099064) (lf 882795693092667428) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 1135043454599921784))) (node (node (node (lf 1253511) (lf 17047076950) (lf 1253511) (lf 1253511)) (node (lf 1466515) (lf 140752723410980) (lf 1466515) (lf 1466515)) (node (lf 14967054545) (lf 8191327227616722354196) (lf 14967054545) (lf 14967054545)) (node (lf 3227943) (lf 1153035866433257532) (lf 3227943) (lf 3227943))) (node (node (lf 11879456909) (lf 113262180827214) (lf 11879456909) (lf 11879456909)) (node (lf 466993) (lf 5903624713299868942348) (lf 466993) (lf 466993)) (node (lf 66528037642313) (lf 1153035863883120662) (lf 66528037642313) (lf 66528037642313)) (lf 3408241)) (node (node (lf 10805797005) (lf 1144050658619359310) (lf 10805797005) (lf 10805797005)) (node (lf 6107521035) (lf 7305577264003856629774) (lf 6107521035) (lf 6107521035)) (node (lf 974931) (lf 7231952427191074488352) (lf 974931) (lf 974931)) (lf 126456320548966)) (node (node (lf 15503515811) (lf 1022435872199081998) (lf 15503515811) (lf 15503515811)) (node (lf 941365585509941392) (lf 1153030365788028942) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854496202495295672) (lf 8560226090190170095654) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 17047076908)))) (node (node (node (node (lf 286739) (lf 119854284357676) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 1022401787874983958) (lf 15637749925) (lf 15637749925)) (node (lf 134154915709076) (lf 1153003977911222292) (lf 134154915709076) (lf 134154915709076)) (node (lf 141304358887647) (lf 8560172052492199690288) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11476770955) (lf 102266661896244) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 124806918537272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1859747) (lf 7969714098252183502870) (lf 1859747) (lf 1859747)) (node (lf 3162439) (lf 8560262136579375169606) (lf 3162439) (lf 3162439))) (node (node (lf 1243006692703223812) (lf 126456320360550) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 13490495683) (lf 6789122472035066576908) (lf 13490495683) (lf 13490495683)) (node (lf 1958125) (lf 6789194537325686030362) (lf 1958125) (lf 1958125)) (lf 3383707)) (node (node (lf 6375612439) (lf 1117018059967430756) (lf 6375612439) (lf 6375612439)) (node (lf 114912724033677) (lf 6789095451536813932558) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121131061) (lf 7969885240535582031904) (lf 8121131061) (lf 8121131061)) (lf 9060614230))) (node (node (node (lf 106501) (lf 98967724146740) (lf 106501) (lf 106501)) (node (lf 90673421238059478307602444) (lf 1022418280818081818) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16711884953) (lf 8560027921910960783380) (lf 16711884953) (lf 16711884953)) (node (lf 3211529) (lf 1153049059767681072) (lf 3211529) (lf 3211529))) (node (node (lf 13758505101) (lf 1116991671688151092) (lf 13758505101) (lf 13758505101)) (node (lf 3825639449) (lf 1022435875957178438) (lf 3825639449) (lf 3825639449)) (node (lf 9003074083391570215076) (lf 7969786155846221561878) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490135) (lf 140752387293276) (lf 3490135) (lf 3490135))) (node (node (lf 1677910037) (lf 1135019264605601868) (lf 1677910037) (lf 1677910037)) (node (lf 8486430125394151096454) (lf 8191147079233580695564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194637) (lf 1153035864151556122) (lf 7584194637) (lf 7584194637)) (lf 113261375709262)) (node (node (lf 1319057) (lf 1022399588180606988) (lf 1319057) (lf 1319057)) (node (lf 131405666967751) (lf 6789140487533087719438) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986798679) (lf 1153043561135718432) (lf 7986798679) (lf 7986798679)) (lf 1117018060974129252))) (node (node (node (lf 1630343) (lf 17047175342) (lf 1630343) (lf 1630343)) (node (lf 97318457376912) (lf 1022435873407041568) (lf 97318457376912) (lf 97318457376912)) (node (lf 191323345494106) (lf 7674692292762348781588) (lf 191323345494106) (lf 191323345494106)) (node (lf 3277077) (lf 1044936275599786040) (lf 3277077) (lf 3277077))) (node (node (lf 5435957263) (lf 1144050656874528820) (lf 5435957263) (lf 5435957263)) (node (lf 4094074925) (lf 1044959923018727518) (lf 4094074925) (lf 4094074925)) (node (lf 9076870067985174806694) (lf 8191201127926667378710) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 14563877013) (lf 1035941170838683726) (lf 14563877013) (lf 14563877013)) (node (lf 14027399367) (lf 1153035863212032012) (lf 14027399367) (lf 14027399367)) (node (lf 16040911055) (lf 1153012774809681952) (lf 16040911055) (lf 16040911055)) (lf 1116991671687872519)) (node (node (lf 810740302977712260) (lf 1022398488803180558) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 62127843418185) (lf 7674674275065304383502) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905775325369) (lf 1153035864822644772) (lf 136905775325369) (lf 136905775325369)) (lf 139654889250940))) (node (node (node (lf 1253509) (lf 1035953270298558564) (lf 1253509) (lf 1253509)) (node (lf 31339638579237) (lf 1022431475763118118) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966988961) (lf 8560289130689348747284) (lf 14966988961) (lf 14966988961)) (node (lf 3375413) (lf 140750105575484) (lf 3375413) (lf 3375413))) (node (node (lf 14027202705) (lf 119859250413654) (lf 14027202705) (lf 14027202705)) (node (lf 4094107681) (lf 7674512144379207122956) (lf 4094107681) (lf 4094107681)) (node (lf 128108608659657) (lf 1044917583902113814) (lf 128108608659657) (lf 128108608659657)) (lf 3424627)) (node (node (lf 12684845197) (lf 1135032458745249878) (lf 12684845197) (lf 12684845197)) (node (lf 13758980235) (lf 1153002877996924942) (lf 13758980235) (lf 13758980235)) (node (lf 2007267) (lf 828750298540867616) (lf 2007267) (lf 2007267)) (lf 17047175303)) (node (node (lf 2751782949) (lf 140754333843470) (lf 2751782949) (lf 2751782949)) (node (lf 1728707) (lf 8560226076996030562318) (lf 1728707) (lf 1728707)) (node (lf 2089211) (lf 1044926379995136038) (lf 2089211) (lf 2089211)) (lf 139650056749100)))) (node (node (node (node (lf 1204357) (lf 125351842578476) (lf 1204357) (lf 1204357)) (node (lf 11745452195) (lf 1022420479572934678) (lf 11745452195) (lf 11745452195)) (node (lf 52232641372183) (lf 8559982885914686996500) (lf 52232641372183) (lf 52232641372183)) (node (lf 1148555360443678942) (lf 1153030368069730352) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 13624270987) (lf 918833285802065972) (lf 13624270987) (lf 13624270987)) (node (lf 12416606359) (lf 1022425979681292348) (lf 12416606359) (lf 12416606359)) (node (lf 107598678076773038304280612) (lf 1153009475603660822) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293511) (lf 1153043563685855302) (lf 3293511) (lf 3293511))) (node (node (lf 10268876947) (lf 136351925076080) (lf 10268876947) (lf 10268876947)) (node (lf 125907840344261) (lf 720652912367501324) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941675) (lf 792718202986954778) (lf 1941675) (lf 1941675)) (lf 9060401196)) (node (node (lf 1812127759) (lf 1144050660095754340) (lf 1812127759) (lf 1812127759)) (node (lf 936861435992506508) (lf 1153006176531857422) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980582645) (lf 1153030366995988512) (lf 16980582645) (lf 16980582645)) (lf 17046757462))) (node (node (node (lf 1155205) (lf 1116991675312308276) (lf 1155205) (lf 1155205)) (node (lf 792729753094504590) (lf 1022431474957811738) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 104576584825608357357961242) (lf 1153012774004375572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 7674728341350577111096) (lf 3326217) (lf 3326217))) (node (node (lf 96216999387275) (lf 8486529193584326639668) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416622745) (lf 140752723689542) (lf 12416622745) (lf 12416622745)) (node (lf 108203214782563847118798886) (lf 1153018271696814102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277145)) (node (node (lf 2214797333) (lf 8486529206778466173004) (lf 2214797333) (lf 2214797333)) (node (lf 1646665) (lf 7231952416195958210572) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 1153049058291286042) (lf 7315693613) (lf 7315693613)) (lf 125356003614820)) (node (node (lf 8338730055520019054755) (lf 1022408384273760268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 122609439694991) (lf 7674593210272011567118) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114783975) (lf 7674638258362913259556) (lf 17114783975) (lf 17114783975)) (lf 126452897808486))) (node (node (node (lf 204817) (lf 1035941175670653006) (lf 204817) (lf 204817)) (node (lf 11879645328) (lf 140754333990944) (lf 11879645328) (lf 11879645328)) (node (lf 6376087639) (lf 7969885233938512265236) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 1153029269363392572) (lf 3211543) (lf 3211543))) (node (node (lf 3288604689) (lf 1035940076964331596) (lf 3288604689) (lf 3288604689)) (node (lf 12685107381) (lf 5534662810227242549260) (lf 12685107381) (lf 12685107381)) (node (lf 57731273498665) (lf 891795195766030358) (lf 57731273498665) (lf 57731273498665)) (lf 3408231)) (node (node (lf 1269787) (lf 1144034165944696910) (lf 1269787) (lf 1269787)) (node (lf 14564270277) (lf 8560289126291302236172) (lf 14564270277) (lf 14564270277)) (node (lf 16040714415) (lf 7305703374689027883040) (lf 16040714415) (lf 16040714415)) (lf 139650057429044)) (node (node (lf 1026919682362613892) (lf 1022407284896333838) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12396716465226540187664) (lf 8191201123528620867598) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303956185273) (lf 8560081975002093977638) (lf 141303956185273) (lf 141303956185273)) (lf 112161863598124))) (node (node (node (lf 1384593) (lf 139653278974052) (lf 1384593) (lf 1384593)) (node (lf 33538661720085) (lf 1022418282294476848) (lf 33538661720085) (lf 33538661720085)) (node (lf 17248755873) (lf 6789095455934860443670) (lf 17248755873) (lf 17248755873)) (node (lf 3277113) (lf 8560181070686570725444) (lf 3277113) (lf 3277113))) (node (node (lf 1812111379) (lf 138550948364374) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 1153002877862707212) (lf 1597507) (lf 1597507)) (node (lf 1117020816129425608) (lf 6493974574551758274586) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3424633)) (node (node (lf 12684796045) (lf 17046569046) (lf 12684796045) (lf 12684796045)) (node (lf 14698504387) (lf 6493929531958414721038) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 7231970441589584003104) (lf 2023635) (lf 2023635)) (lf 1117004866834595916)) (node (node (lf 3288670245) (lf 1022407285298987028) (lf 3288670245) (lf 3288670245)) (node (lf 14564352197) (lf 999877188910809102) (lf 14564352197) (lf 14564352197)) (node (lf 14020088513050675347548) (lf 7674674293757002055728) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 138550948364332))))) (node (node (node (node (node (lf 90119) (lf 113257214492716) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 1022424877485293588) (lf 7046897705) (lf 7046897705)) (node (lf 16443449493) (lf 5903633724897170210836) (lf 16443449493) (lf 16443449493)) (node (lf 1153060609606975724) (lf 1153022671488221232) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7379454317793767374980) (lf 138550143058032) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101716973740197) (lf 1044959919931719728) (lf 101716973740197) (lf 101716973740197)) (node (lf 140752388227232) (lf 6051252714582900473878) (lf 140752388227232) (lf 140752388227232)) (node (lf 3522881) (lf 1153049061109858372) (lf 3522881) (lf 3522881))) (node (node (lf 12013723795) (lf 1135026965348057178) (lf 12013723795) (lf 12013723795)) (node (lf 13624729795) (lf 7305586270103599759372) (lf 13624729795) (lf 13624729795)) (node (lf 1117020815994978472) (lf 8191075029336124031002) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375485)) (node (node (lf 103364831641740) (lf 139652607377498) (lf 103364831641740) (lf 103364831641740)) (node (lf 44535388872717) (lf 675618015605342222) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 1153024869437767712) (lf 1859795) (lf 1859795)) (lf 113258624057422))) (node (node (node (lf 1204363) (lf 1117019159478976556) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 124804636835862) (lf 26941055131661) (lf 26941055131661)) (node (lf 12691900403601495359512) (lf 7305631310497920057364) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162371) (lf 1153035865627951152) (lf 3162371) (lf 3162371))) (node (node (lf 9887652990688889487364) (lf 8412643138097551884340) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101167016493206) (lf 140754334220348) (lf 101167016493206) (lf 101167016493206)) (node (lf 134705812644005) (lf 1153011674626949142) (lf 134705812644005) (lf 134705812644005)) (node (lf 3490127) (lf 999913472794525776) (lf 3490127) (lf 3490127))) (node (node (lf 1253525) (lf 139654889685116) (lf 1253525) (lf 1253525)) (node (lf 56630687948871) (lf 1153011673955860492) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859755) (lf 1153022670011826202) (lf 1859755) (lf 1859755)) (lf 17046741036)) (node (node (lf 778267) (lf 1144050660229972070) (lf 778267) (lf 778267)) (node (lf 52232238784583) (lf 6936696425724523053070) (lf 52232238784583) (lf 52232238784583)) (node (lf 2072821) (lf 1153035864554209312) (lf 2072821) (lf 2072821)) (lf 139652607549530))) (node (node (node (lf 122887) (lf 12483674198) (lf 122887) (lf 122887)) (node (lf 1071952929991475342) (lf 1022408385615937568) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1126021967331868874) (lf 792714904452071444) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293453) (lf 7969930289725995352120) (lf 3293453) (lf 3293453))) (node (node (lf 7600842263877932630150) (lf 1035926877858742324) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399583387) (lf 140752723771472) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108608413863) (lf 828744800982728726) (lf 128108608413863) (lf 128108608413863)) (lf 3473755)) (node (node (lf 5973155865) (lf 1035940071998275660) (lf 5973155865) (lf 5973155865)) (node (lf 5436416069) (lf 1153029266142167052) (lf 5436416069) (lf 5436416069)) (node (lf 16980484301) (lf 7969732118148251156512) (lf 16980484301) (lf 16980484301)) (lf 138550143131772)) (node (node (lf 88255274378863047984037892) (lf 1022425976460066828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781587041621250719886) (lf 7674638246268285353998) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13872496543863466164312) (lf 8560118002699601379364) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 138547525812336))) (node (node (node (lf 598057) (lf 11677859926) (lf 598057) (lf 598057)) (node (lf 12148170899) (lf 1022431475628900388) (lf 12148170899) (lf 12148170899)) (node (lf 17114587343) (lf 8191291198819703324692) (lf 17114587343) (lf 17114587343)) (node (lf 3260709) (lf 7969930291925018607676) (lf 3260709) (lf 3260709))) (node (node (lf 11879456911) (lf 981897980947415118) (lf 11879456911) (lf 11879456911)) (node (lf 499769) (lf 8190993956846249820172) (lf 499769) (lf 499769)) (node (lf 62129454227529) (lf 936831192039817238) (lf 62129454227529) (lf 62129454227529)) (lf 3309929)) (node (node (lf 14698373275) (lf 1144040763014561870) (lf 14698373275) (lf 14698373275)) (node (lf 5302231115) (lf 6051198666989325418510) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488510795824) (lf 8560081971703559094304) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 119859250782298)) (node (node (lf 15503532199) (lf 1022424877082640398) (lf 15503532199) (lf 15503532199)) (node (lf 14027448465) (lf 891790797719519246) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812229816) (lf 1153024869840420902) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 126455514972204)))) (node (node (node (node (lf 155659) (lf 136347495612460) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 1044959918052671508) (lf 15637749927) (lf 15637749927)) (node (lf 134154915823764) (lf 7969669061156398088212) (lf 134154915823764) (lf 134154915823764)) (node (lf 1139548161054703804) (lf 1153024870511509552) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1812062219) (lf 927843789899939892) (lf 1812062219) (lf 1812062219)) (node (lf 103915996881045) (lf 1022431476971077688) (lf 103915996881045) (lf 103915996881045)) (node (lf 1876195) (lf 7231844335302459260950) (lf 1876195) (lf 1876195)) (node (lf 3260741) (lf 8560226107782356140102) (lf 3260741) (lf 3260741))) (node (node (lf 7748434236364146507923) (lf 1117018064396681316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953832472922519257092) (lf 1153003977374351372) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909355) (lf 8560027925209495666714) (lf 909355) (lf 909355)) (lf 3473789)) (node (node (lf 6375612443) (lf 9150621013826612281444) (lf 6375612443) (lf 6375612443)) (node (lf 114912724082829) (lf 5903651735997144842254) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 8560172043696106668064) (lf 2007157) (lf 2007157)) (lf 139651802243150))) (node (node (node (lf 1597587) (lf 139654889177132) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 1022407285701640218) (lf 33538124849165) (lf 33538124849165)) (node (lf 2040025) (lf 8560009907512451268628) (lf 2040025) (lf 2040025)) (node (lf 3547567) (lf 140749300269104) (lf 3547567) (lf 3547567))) (node (node (lf 9887797121270329483268) (lf 9298086853637220974644) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 135252279607446) (lf 1044959921273897028) (lf 135252279607446) (lf 135252279607446)) (node (lf 9003074085041039229092) (lf 7231916392896497319958) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342673) (lf 1153043564356943952) (lf 3342673) (lf 3342673))) (node (node (lf 10256777027746147745798) (lf 1035940071327055948) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 98531217821735768226848774) (lf 7674638245168773726220) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 7969930273233320935450) (lf 1941613) (lf 1941613)) (lf 12483674247)) (node (node (lf 778255) (lf 139654889177200) (lf 778255) (lf 778255)) (node (lf 100949364644900102929465414) (lf 8191075022739054264334) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007221) (lf 1044923081460252704) (lf 2007221) (lf 2007221)) (lf 125351842578439))) (node (node (node (lf 1171591) (lf 12483674224) (lf 1171591) (lf 1171591)) (node (lf 62125695672337) (lf 1022424878290599968) (lf 62125695672337) (lf 62125695672337)) (node (lf 9224371956382669815962) (lf 7674674278363839266836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 1153035866164822072) (lf 3178773) (lf 3178773))) (node (node (lf 1140973581) (lf 1135006070466281524) (lf 1140973581) (lf 1140973581)) (node (lf 9224218816401005428890) (lf 124809468690524) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870068535266394278) (lf 7305757412386998288406) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795)) (node (node (lf 14563877015) (lf 1144050658485141580) (lf 14563877015) (lf 14563877015)) (node (lf 7047094345) (lf 7969930265536739541004) (lf 7047094345) (lf 7047094345)) (node (lf 7584211023) (lf 6789149504627947126816) (lf 7584211023) (lf 7584211023)) (lf 98965106901044)) (node (node (lf 99517145063587) (lf 1022439170599796748) (lf 99517145063587) (lf 99517145063587)) (node (lf 1712209) (lf 8560081961807954444302) (lf 1712209) (lf 1712209)) (node (lf 141303956300009) (lf 7969930278730879074340) (lf 141303956300009) (lf 141303956300009)) (lf 139654620815480))) (node (node (node (lf 1384583) (lf 119858445287514) (lf 1384583) (lf 1384583)) (node (lf 12550824099) (lf 140754334023716) (lf 12550824099) (lf 12550824099)) (node (lf 17248805081) (lf 8560262109091584475156) (lf 17248805081) (lf 17248805081)) (node (lf 3309863) (lf 8191327249606954909756) (lf 3309863) (lf 3309863))) (node (node (lf 14026940557) (lf 1117005969768775758) (lf 14026940557) (lf 14026940557)) (node (lf 466977) (lf 6051198665889813790732) (lf 466977) (lf 466977)) (node (lf 66528037642281) (lf 8560262110191096102934) (lf 66528037642281) (lf 66528037642281)) (lf 3441009)) (node (node (lf 12684894363) (lf 139652607197270) (lf 12684894363) (lf 12684894363)) (node (lf 13893214411) (lf 7969660050658608447502) (lf 13893214411) (lf 13893214411)) (node (lf 974899) (lf 7305739403486046912544) (lf 974899) (lf 974899)) (lf 12483354736)) (node (node (lf 15503581351) (lf 124804099964942) (lf 15503581351) (lf 15503581351)) (node (lf 1728595) (lf 7969930266636251168782) (lf 1728595) (lf 1728595)) (node (lf 1024123) (lf 1153035864956862502) (lf 1024123) (lf 1024123)) (lf 102266661404716)))) (node (node (node (node (lf 548883) (lf 1117012562409111596) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 1022405086409916438) (lf 12416589993) (lf 12416589993)) (node (lf 52232775721031) (lf 5903651739295679725588) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445881521099734106334) (lf 1153029268558086192) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 13624254603) (lf 1116994974249844788) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 1044959920468590648) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876069) (lf 720658409925640214) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 1153040265150922822) (lf 3211591) (lf 3211591))) (node (node (lf 10182836929063844724740) (lf 1117019163908309094) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13758931139) (lf 7231844329804901122060) (lf 13758931139) (lf 13758931139)) (node (lf 1941731) (lf 7231916395095520575514) (lf 1941731) (lf 1941731)) (lf 11678031916)) (node (node (lf 270351) (lf 1135032458745348196) (lf 270351) (lf 270351)) (node (lf 130306155323533) (lf 7674539167076483022862) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389566565) (lf 891800693324169248) (lf 8389566565) (lf 8389566565)) (lf 136348502523990))) (node (node (node (lf 172037) (lf 1026919682764734516) (lf 172037) (lf 172037)) (node (lf 97318524510351) (lf 1022420479841370138) (lf 97318524510351) (lf 97318524510351)) (node (lf 1794139) (lf 1153011674492731412) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 7674692312553558081592) (lf 3227913) (lf 3227913))) (node (node (lf 918813498284261508) (lf 981883682330198068) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8120639541) (lf 124807858061382) (lf 8120639541) (lf 8120639541)) (node (lf 1892455) (lf 792716003963699222) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 140753058463836) (lf 3178841) (lf 3178841))) (node (node (lf 2214797335) (lf 139651667640396) (lf 2214797335) (lf 2214797335)) (node (lf 1035937878814244998) (lf 8560081960708442816524) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194605) (lf 8560262112390119358490) (lf 7584194605) (lf 7584194605)) (lf 11678048342)) (node (node (lf 2617548835) (lf 1022401787203895308) (lf 2617548835) (lf 2617548835)) (node (lf 114912858267791) (lf 8560027918612425900046) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114800375) (lf 1153049058693939232) (lf 17114800375) (lf 17114800375)) (lf 139653278638180))) (node (node (node (lf 139271) (lf 112161863680076) (lf 139271) (lf 139271)) (node (lf 11879694504) (lf 124805307924512) (lf 11879694504) (lf 11879694504)) (node (lf 191323345494092) (lf 8560136008302017871892) (lf 191323345494092) (lf 191323345494092)) (node (lf 3293461) (lf 8560289150480558047288) (lf 3293461) (lf 3293461))) (node (node (lf 2214731789) (lf 1144052855897817140) (lf 2214731789) (lf 2214731789)) (node (lf 8389107765) (lf 140752723886174) (lf 8389107765) (lf 8389107765)) (node (lf 1908841) (lf 8560136009401529499670) (lf 1908841) (lf 1908841)) (lf 3457381)) (node (node (lf 12416458905) (lf 1117005965339312206) (lf 12416458905) (lf 12416458905)) (node (lf 14564270279) (lf 8560262104693537964044) (lf 14564270279) (lf 14564270279)) (node (lf 16040911023) (lf 6789194540624220913696) (lf 16040911023) (lf 16040911023)) (lf 1116991672695062580)) (node (node (lf 1026913085091496068) (lf 1022399588314824718) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62127843418129) (lf 8191183109130111352846) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303956283625) (lf 140748494962724) (lf 141303956283625) (lf 141303956283625)) (lf 139654889267324))) (node (node (node (lf 1384581) (lf 125356003426404) (lf 1384581) (lf 1384581)) (node (lf 33538930286629) (lf 1044959919260631078) (lf 33538930286629) (lf 33538930286629)) (node (lf 17248805025) (lf 1153049057888632852) (lf 17248805025) (lf 17248805025)) (node (lf 3424565) (lf 8560289152679581302844) (lf 3424565) (lf 3424565))) (node (node (lf 7674638256168252850316) (lf 126456320278614) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094042145) (lf 7969660049559096819724) (lf 4094042145) (lf 4094042145)) (node (lf 128108608659625) (lf 8560289131788860375062) (lf 128108608659625) (lf 128108608659625)) (lf 3252619)) (node (node (lf 10805747853) (lf 126451354222678) (lf 10805747853) (lf 10805747853)) (node (lf 13893198019) (lf 5682272792713718054926) (lf 13893198019) (lf 13893198019)) (node (lf 2007251) (lf 8191183119025716002848) (lf 2007251) (lf 2007251)) (lf 927853682484691020)) (node (node (lf 3288670247) (lf 1022399588717477908) (lf 3288670247) (lf 3288670247)) (node (lf 1728659) (lf 1153035863346249742) (lf 1728659) (lf 1728659)) (node (lf 2056411) (lf 1153049059096592422) (lf 2056411) (lf 2056411)) (lf 125356808634412)))) (node (node (node (node (lf 1138823) (lf 1117018059967332396) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 1022424877619511318) (lf 12550791339) (lf 12550791339)) (node (lf 103367511432038939215151174) (lf 1153006176934510612) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249067261) (lf 7969930285327948841008) (lf 17249067261) (lf 17249067261))) (node (node (lf 11476885643) (lf 8412634130898297126964) (lf 11476885643) (lf 11476885643)) (node (lf 12416508055) (lf 1022431477239513148) (lf 12416508055) (lf 12416508055)) (node (lf 107598678076771388835266596) (lf 6789140491931134230550) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342663) (lf 1153049061244076102) (lf 3342663) (lf 3342663))) (node (node (lf 12147925139) (lf 138550948364400) (lf 12147925139) (lf 12147925139)) (node (lf 15369576645) (lf 8191075021639542636556) (lf 15369576645) (lf 15369576645)) (node (lf 1958115) (lf 8560081968405024210970) (lf 1958115) (lf 1958115)) (lf 7516553223)) (node (node (lf 221207) (lf 1117019159479058534) (lf 221207) (lf 221207)) (node (lf 1062963875027697804) (lf 6051252710184853962766) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16712114405) (lf 7969930276531855818784) (lf 16712114405) (lf 16712114405)) (lf 1035947770123173978))) (node (node (node (lf 1220741) (lf 1135006073821823028) (lf 1220741) (lf 1220741)) (node (lf 1071953480082866342) (lf 1022435873004388378) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 104576584825608357357895706) (lf 6789194534027151147028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 8560172056890246201400) (lf 3178765) (lf 3178765))) (node (node (lf 113811198713999) (lf 1026919678603984948) (lf 113811198713999) (lf 113811198713999)) (node (lf 16711622837) (lf 1022435876628267088) (lf 16711622837) (lf 16711622837)) (node (lf 108202919607636519910162470) (lf 6936804516513626652694) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3342681)) (node (node (lf 3825410069) (lf 1026932872743518284) (lf 3825410069) (lf 3825410069)) (node (lf 4899528773) (lf 7674674273965792755724) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 6125057710773940551712) (lf 8389501005) (lf 8389501005)) (lf 126455515226214)) (node (node (lf 1351717) (lf 1022413881831981068) (lf 1351717) (lf 1351717)) (node (lf 122609439662223) (lf 8191102044336818536462) (lf 122609439662223) (lf 122609439662223)) (node (lf 2089207) (lf 792723700545093668) (lf 2089207) (lf 2089207)) (lf 1117019160485757030))) (node (node (node (lf 335889) (lf 113261375520846) (lf 335889) (lf 335889)) (node (lf 1466419) (lf 1022408385884373028) (lf 1466419) (lf 1466419)) (node (lf 6376087631) (lf 8191246162823429537812) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 7969885255928744820796) (lf 3277079) (lf 3277079))) (node (node (lf 5436088337) (lf 112162669199436) (lf 5436088337) (lf 5436088337)) (node (lf 139100906021045) (lf 5903597691702104670220) (lf 139100906021045) (lf 139100906021045)) (node (lf 66528037642343) (lf 8191246163922941165590) (lf 66528037642343) (lf 66528037642343)) (lf 3424615)) (node (node (lf 12550627475) (lf 8486529207877977800782) (lf 12550627475) (lf 12550627475)) (node (lf 15638012101) (lf 1153043559793541132) (lf 15638012101) (lf 15638012101)) (node (lf 62129454063665) (lf 7674638256163890004000) (lf 62129454063665) (lf 62129454063665)) (lf 112162669387852)) (node (node (lf 1368103) (lf 1022408384407977998) (lf 1368103) (lf 1368103)) (node (lf 12396716465226405969936) (lf 8560136005003482988558) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303956054201) (lf 1153018272770555942) (lf 141303956054201) (lf 141303956054201)) (lf 113261375242284))) (node (node (node (lf 1646737) (lf 126455515054182) (lf 1646737) (lf 1646737)) (node (lf 93091568025198314593337380) (lf 1022420481317765168) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17248690337) (lf 7674539171474529533974) (lf 17248690337) (lf 17248690337)) (node (lf 3309881) (lf 8560226106682844512324) (lf 3309881) (lf 3309881))) (node (node (lf 1812127763) (lf 17047175254) (lf 1812127763) (lf 1812127763)) (node (lf 4765294659) (lf 5903633720499123699724) (lf 4765294659) (lf 4765294659)) (node (lf 1117020816129425576) (lf 6789122479731647971354) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3449251)) (node (node (lf 87971266199692) (lf 8486529214475047567450) (lf 87971266199692) (lf 87971266199692)) (node (lf 14698504331) (lf 6789077437138304417806) (lf 14698504331) (lf 14698504331)) (node (lf 2023603) (lf 7674692299359418548256) (lf 2023603) (lf 2023603)) (lf 139651668025420)) (node (node (lf 3825541157) (lf 1022408384810631188) (lf 3825541157) (lf 3825541157)) (node (lf 14564352149) (lf 140747018567694) (lf 14564352149) (lf 14564352149)) (node (lf 14020088513050675347516) (lf 7969822198936891752496) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 17047175212))))))
set_option maxRecDepth 524288 in
private def p25754 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ca269c49109a5134624884d0899f124426744cd892213320eac04103a9077602081dc83b301040ec41db8082076a191c04306450b262fc82c8859717e416542cd8bf20b32167c5f9059d3b4e2f78ed28963123c25844b5891e12d2307c5f30c1d18362f9860c8c0f17cc3034ec18bee3b027c0c0411f0118c602986309f2708b41148b268c4f189c00c4df781ba03846b8409d8186026c04e852c822701a408986510c6937be6fb855f1bdd3e46602818b1a793e3e71a8e290b8a381a3f5c887049a1faa7c6c33709260c242c64f8b8a4e14940518f229f13061c0c08093016d3e1e2ba857b0bc53e1604e80c48bdb013c02982408bd717ac2b985ec9f0716841f9858c9f0301bc01181d89eff165c29c85ff8bde17fa339c6f30ce53df601f8043085e1032352c6f30d491b5e2c584128cf300fc020826305ba0a6213fc27f0dae1bcc33c4f7b869a1bd27bcc1f514ed1bd637a80689eef01a437a80ae9eeb0fcc20946df885e178a351c6df0dfe1a8a7b9c26905513dc637986d68c6f1bdc31b80689e7b3cf4034466380d2198c0e24f6f8b2e14e42458297052a06fc169849d0bfe3db636a86ff0e193dae0a680868d6f1adc32dc7030cb518e631c80689ed31ae4328c7050ca13d9e1a4842a8deb190431a46bb80a2014c15845718b361bfc37a85708d671bdc35d464b8e06192a20fc5b5083e1acc25d4f658d52190638286409ec7056407880869ec3053c1564f5f81e6021a448c2d711213d7603481c70cc7198c31a46398c72045437586549e1301a478486bc9e7b3cf431b4f478d763cf637b86aa8ccb1bdc3324f378f6e1ee40434f3381d2021a797c15b010d3b162f98ec49e430ac41548105029a04c220ac1fd03891036206857708293c56184830108153c362fa855b0c3123362fa85bd0aa61862360c5f71e1914662f98f0c889f3c5444b844f1e5e234a227cf470fe60b4c7ac88b90be2225c46a8f3d1e2a14bc28c8515119a113c22888a10a8a3c8423388c10e1e22b4379824d0a9e1bc42b184d9119216f430c444f9e8e0b4c7ac88b90be2225c46a8f3d0a5e180438387150d82113c1b58f32889f3d6445c85f1112e113c79b4f47912e235478a851d0a3214547a386188d631bfc3584f599eb2225a799c46711591a9e36786a68dc31bcc3704f159e2a2352792c51b0a323d1278acf15112d3c7628c85151d753c5629785170a2a3cf47ad8f590c26234c45c85ef1e2a1144450854508ce1fcc46088cd115a0b642a78f210e1e1bcc3788f1d09ae13647994f158a3a146478a815d1e493c567ac88b9116a0fc47ad88d30bde113c297843d0d821c5478a4f5b91aa187c7974f5991aa119479e4f158e0e3c52788c48d1e213d5e0f782409eab039c0624f53864e12ea7a8c31700653d3e27f8f4d842e0b0a794c36f07353b0e1af80869d830dcc76042718bf23afc1678ec304de09c47944f4b9e1201a275fc5f90a56088c1128ebe9e930854282467f8d9a19fa7a3c57f05913d161f984468e1317e40b3844b089214ac2c582d08c5718ac3844f4387a2159a79bcf3708753d0610f852c9e7b3cf446a4f3f86420e6a79ec5f9107a156c75d4f3b8af2162c2074f398bf2087c2ad82c90afe187279bc3f111693cd62fd86249e67232441e81ef099d3cc638a86c09e5f0b842fc8f2d8b4e182a795c5a7081d09661fa83f70065095e12c807d04ad113e45a844f1e5a22e41bc8f2a9e5b117445a444f916a113c22e88b8889f11642fc844f1e5a235422c85f90afa1872796c8b511aa1564795c4611159113e0b3844e9e2b3c5430046e986f60ddc01944c1891a1302364c20f041212ba318c491092a07c2289c6310dd2144a316c62d0d911b0e38586c29e530dfc1be803286e30dd41b880329e4f09342b14f2584d20b42791c493092a00ca790c5470a8a234c46085970bfd3c7e384870b0dd93c762b1824d0fe53c6e12685669e33123c2d28543095d3c5e10f82429e2b0b643f94f138dfe1b7a788c32709811ace37086f30d653c3e26c88cc9e1b169c3034f0b8d821c54383402781960324013807b026119f6034867d1e131bac31c4f0784da163408482aa9e0b0c0419a429b808208240dc81d885230a442bc829a9e07098c1644ebd8b823af2780cf011aae081c6b34f01840608146bc4eff9dfe36a41a78d9e9dff0d441a68da49dfb00fc0a980869df71244264852c9df306e40eb4ef78b5e0a526c7cef51b1e0d1c6d24ef5869e0d2c6c44ef386a60d541cd4001802600041874d3f9a7e354c0fa8d489a7f07ec1008d3e9de307dc1028d529ddf08141008d409ddb014c10680869dd701541ac80869dd336dc472c55f1b4d0cc619888e49dcf12442fa85bd0b193b960bb817b05313b8e1b185dd0a09198e38286629dc308241078dc68d2b1c0c34a4edf87d2021a304c5f30a8616943044edd86c6021a76bc3f30bee118c76b4edb8aba0f32767c48b0b3614f47674ed984c60a62256c48f09591a1e09581808c5f18bc3434ed786f2111a76ac48f064212d2769c5990a820b6c2ff4ed18bf209a41644ecf8386127a766c35f0a093b2e2c8853f0bfd3b262d98595056e172a763c54105b21802762c5a70c1d3b0e226858b059d3b061f9844c9d7f11341fc83fb00653af6248855703de135275dc5bf0c3913fe03d808104b913f627e808509fd) (q (ReplayFast.packedGroup 6 0x1bfc759500d8102403283ecffb04ad41ee12680a6a0f315cc2be840ea0ef1454290839ea0eb1a4c32c50738282410a838c4d912f1186e2df861a9ebb00e427084d91eb941be2f08504a0db0d1431b506b8a66166416b85fea0d3098481850678b82155c0f784cea0cb16a430742af83fe00e402481391e950a9e157857f054d418e10d83650bc2141a830c14101f6106c09746698b8a0ae202ec1b700ba017c335867f0cd2078c15c84db0391417e1fe84030b19417601580b6a0b718ec0f1502f81c640ba085c10b0b19416607d81148ba7174c2835057894e076282ac4a90a0d191e032806100ce071433486570c8e412e08b800f014d0056032806100220054825505385420a742c6505185461632827c6690c8d413632180a6a097029c824d00f0229411e1db8332a08b13dc37e504381fa0452820c3b3066540fe04580baa07b024407180c4a07716242bd82aca07308440ec50378b5e04ac81ac295053240ce10981d6a06316ec1544ec380863b0a034cf4b00d2197c345812f002e0ca23fec2d50ff940be04880b69edb3db424d502d81a603446af502b81be03545d150298b821352813c34d158940960db81e2a04719a431a46fd86a61bf2810c1b703891fbe16c82d70fdd407e19284208c031504300501d84d2402a80dc0e50191197608b86510cb90a0633b8280a03309a4155501784023d2a80ac21f1e1a15fc168501384d2400c30c501184d20b2a807c6450ca9403603d825aa017087c16850099e96402235bc6b7084d402635e8426a00f07bc15840ab81b60f7c7b280aaa00b14fc3004fab857e3eaa30cc5bf0c31400e29182d0a00309a42c64fff86ca141a7fec1c30b3612727d5c2611f553fee2df8f0c9ff3035c05746df8b6e1b7a7fbc55b0c393c0e16e8f029fdf0b747f74ff582563bda7f9c09100653fc62dc84d49fdf098c1654fed86d60da44964feb8b5e3fa6095840e9fcf103c20685ab06453f9613182949fc7194431942df85be183a138c16704e13cf62ae852c87b7098c2c640cb9e7a0f6a04dc09b01953f86111822504b13f7e095840c9fbb0dcc7a2470589e61c127edc5bd0aa6185a7ecc54105b217fa7ebc16b081d1a6634c86aa9fab3dc424d4fd389ae0c942664fd18846171a7e7c3f308153f3607482429f9715242964fc986020cca7a8c12b04ca3d442094fc78aa616f426a84cd041e141a7e2c221017a090a7e1c10502613f0634683129f7f0c3c34980689f7b1bac2e386f98daa1be218ec545063a12b27ddc099018510ce2d084330bcd3ee631586fa9f6f16747b74fb5843614027d9c59309b61722371c21b0a091ad616e82ce8d4f10bc2d085e287630dac1f886dd0dc61b0c35386b508860ec40ce84208c07087c164443f8c0610fa7d8cda9032633ba7d7c09901951c162a287048c073c2c3014fad87e60c842054fab8b460a527d4c3e11f4f0dbc79fc5451e7d3e9604c8f2c9f4702640624fa18ab616dc30b4f9f885e17aa7cec373088d3e6e29f85fc8e1715143854f998a8e14627cbc5430a313e562c88f858a7e11447a98f0b0bf93e0e07480c89eef151c3064f6f8a8e181a7a9c3f108a23c861b4843a9d8f156423386169d2f2ecc0c98b8c9be708440ee471584321402385c5ab0e0b0c8425647038b6e156430b43c58a420f1237fcdf309723a5a37ec301066d1bde01a8f768de717bc7b7409d809e027220fc48d083d1bc635d8f208dd716d47a946e78bee3e0a20ac03908291b962f78ec6804f014401346db81da097225fc48d097d126e245849a8977123425d41cb8072072a0e3c039038d072601c81c8838b00e40e2430f80760c3a188c03b062102ae01a80aa815b00d405640a7806a029a054c035015102be01a80ae825f01240974117806e045a05dc0470175078e02581e283c3012c0f0411b806e046a189c03b0625073601c81cc83cb012c0f24119806e046208ac03702290cae026832a865b01341964329809a0ca2197c04d065d12f624684bc8da71c2c36946d58e2a1b6a347c6eb0d1d199e37586668c8b1bac32246ad8dd61ab234dc6eb0d35006637b80188d9f1bdc372468d8dee1a32336c6f70cd9194e37b86528d331bdc34c46b58d9e1ad2350c6cf0d411b3637986f08d971bfc37e46778dfe19da35fc6ff0da91a0e34186ca8d271a0c34946af8d061afa34fc6830d5d1a2e341869e8cdf1b34373466b8d9a19ba334c6cd0cd118f6382868a8c4f1c0c313463b8e0619aa034c63d00d118d631d80688c6718d403446298c6601a200cc629003117f62f785fc8c0717bc30146018bde1802765c5ef1d9510fe2f8843e888717c4221443b8be210ea21ec5f1087911062f88440893b122c24e449f8916127a7aac04f1f093cb60278f548be717cc79646c9891e1b22782c0551e093c0e2fc8f029df3082477c4ee1841a3b82771c21b1dc507c602981f0866f015419b433b80aa0cea19ac05506690cce02a83328673015419c461b8bea186a30cc5f50c31185e2fa86168c3b17d430e4ebb8bea3aea0ebc04103ad112e2fb844a889317dc22442d18bf20b42223c5f7088d11362fb844c9e8b17dc7a2460b8be6182a0dec49503790c2e249830a818f013c06340cb809e032a26ac49109a904c602881308193013c06440c3809e030a062c04f018902de01e80b6895f123c25744b3891e) (ReplayFast.packedGroup 6 0x44e610d82c2a26f0ffc2039052a26b0e2c18780130151007600e8021010d006e00d801f010d44ce1a083a707b1005e00b800f07161a4c0545131871602a2897c3030645199602682ff1f7d071e033822b002a071c33286670c861954053800f022944b610d8502a2570c0437e8333225315542674097827a410a04ac095012e14b2893c63700120452892c4a90645448e10490d08c7300dc31c5121806e05041a68638a23f0bfc25c832aa23b053c7e1511b807a03ac043511981ea097234bc63d0d2d445e2ac861ca1db0f141b783c320ee157487651158b2217fa11dc237047614b2827c0fd2119142e056904f204108d60408083098e1412118c2310a1608d282ac35f20a9129e253829aa22706dc33581e08c6b012c1a284b90c6a444633581e2a21f00e409d804906a2405a886c0fd2217050408a8f690849442608481309eab0ef47aa5107877e0cca882c1f5036e072234dc3bf1f45001634d8f4b000a0ca2881c353077e3f2276ec0f51db9440601d83491e952cee17782eb167543fe87f8a7f05f22a3287fc2f505ee29f287ec0991e4543ee15f8750a0770144029903aa1d343a45308a8d04fa280a87cc0d113d543de2af8a52a1eb0e1c06d80aea1e712e445450e784f204fc08b494989b22522460c48f092222f446084df117d3de617a8a02955f439c55783471589297e52f8f7914d543c613e9020a1df038c876c091018543ae04680a6a073123c24a9038a0e3123c248897b20e225ca787cf0f119143a68748a0504ee27f2874c27904f6298a52fc20103f6297a873c34f06962aa2331c1b70cc5439606b80df1391412e31b86330c86194482550e3851a1d42870c091018d29de5388a8703ee29da538c20503f629c286fc3570fa1437603e807b058525e60418085058525de247849112e225e42728976a1b322fc26d88c6a1af1abc2154751891e12543a850d5946a28bc13d89f8a1a701340248a20a0a32b6456685c515313c262478495042a0762564c3b9207928a624784911f6a1c5433f466f8cde18d23e8c49109260cda3d9c35b0645175601f85d48eab2a5c17c8a868ea3084c0ec46b79496291413d89fa8cff296c54c82f9151119a655c8ac9083628a22eac10301263c8a0b2c5a50c1d05860b281610065132616185c30d6e04ba151c04905462e32219cf0908490a8e026804b17da2f0421984c70992132c3a882a30bc617542f242a393e627d40258bc1009a2fb421984cb0ea2131c334867f0eaa2fec15181e720be4344259475580962f0414f8bdb0866233486a467f8cd2012c5e0829f17b627cc4fa804d17da10cc2658751098e301414d8bb90cfe2fec3d985c50eaa09ec5ba840120a119fe0258bc10cd20a6c5dc89f313ea01345f6843309961d442638c050546163482f83ff0cfd1d460268bed00962f0421984c7180a132c33489f513e615e42d5829f05362f6c5dc87d117f6417c203867f97c643645ba44338cd2012c5e08051054a0a8c14f8bdb00962f040268bed0dfa2f8c21985a10b560a6c5dc90d3180a1f4424c8bfb0ea2101c33f50d3841e434a219c04d17da1bf45ed804b178227d47c6808506ae0d642198bfb21a21ece6028be3177212cc3d950d386b2140a3e8c5ab0b421ecc2e28be30eaa102433fc27b16e919a62d7804b178201345f689f513e619a433f814d029e434c5ed8bfb098e1714602467f8b5e012c5e089f513e60a9414f8f07026119a633f86690b5e012c5e0804d17da01444fa82a505463e3446687d08cff19a42d7804b178201345f689f521ad19a6095804d17da0d64602835717f609cc0258bc10012016402d8b75022e195c33f829f0cd22f6a3d9c5c509321eca86dc68f0d79436613d84990ea1435e02882a505460a7c2f284c71f1943560258bc1009a2fb42638c050b8a1f42869c083066e0c241529050a1a306e40ea50cf84de088c16450cd896a0854256509b8b26426a865c5d10bb21632864c0e51f75431e1f884428dd7084c0ee448d891a1baa785c14b026111067858440a18b3f6478f8f26a18717f47dc85c6a18316fc80046618402198285fcd5f05da35c27dec54f091a137c7de46d58daa1c1a85ec70f0d9a158285dc62b0bfd42e62dd9000a16f13942e350018bf2400276ac5ab1da942d626c854d1e4d42ce2e386f9097542c62e490af8d961bba793c5371e4d42b62328616a15715f41fa85e321530d7c19150a78bea16fc852c2610b19428e26b870a9e530f8479450a18642151425a828f0825427e147840c8da71b4c376509d89ca127484c85c8a137139424d50998da61bea7eacfd50e01047e133811f052913ee2a2839b074212b407784fb09f2021a84bc3f31fd542562be85e8a127059c76050858642104a0e2c27b038917562f085d5053e133a083c109020e1632314d0850c5142460a781309fe303ec08b43a38a023fc4283439d8746146c1ce508f84de088c167508d867e0bfc08a9075061d422e25c81e2a11300a405b508781be1aac1ec83a520791a2e06b8035027a046c32a86451e9619c600380a8865f12e40f1832f0d1619c2842c63b03c1420e25083930645420606b8035009203ec31c506f86ca41ba83fc2ff061d0f2e0888410878b0f141e54f5d8aa61872330c04b007206dc7ae81e30c76198431484e7038d416e82d86608d270c3c34986488dff))) (q (ReplayFast.packedGroup 6 0xa0438652258aee111a7e9c3670ac23f4c1d7522389be12ea910c49109fa2b6213ac49d04ea172290fcea1219e07c28dbc181030e024c0b451b583aa46d48db521d81ca03128f2c26b23c9486e7398e7b0b8a38ea144c2890b194866020803f05313c6e29b8f1a9e8317d42ad8f40a42f098c16e8602a42b207426d8824a4270b84750427f856e09fa908c261024a0af414a520f8aa613328d4c54d09be16c48d4520d8086010425a427f85aa09fa905c5c51b09482632986aaa40f3cbc2c65205825a077c1585201869e48022d1c5bb0b460afc2f4463d8c7a1aa2700d1eb1c01480e01e803f02fd480606d91ff9eca02a284ac57721291ad613186b4a3fb13fc7e151fb90461364414467d8cfa0ae28fcc4d720cd47de029805509a9470e2a691c2a3eb057480e4f659eca0f628f9c1b903e112f62a684df0b6212f28f8c21d037947be26f85b10b9112c62a284b0a00709a48018ebaa3db153c2b143fb84d60fea8f5c2ef1ac5479e29e8f710ce6479c11991e9861a02941ce51e78a7a126a8f2c26d006546a68d48f26a3c744ac26951e18b82134a8efc54f23b942762a390648adf0bcc17c8d8484ff14dc0e184e5213a12742b7827ea3bb0f442b0423d841a08f28edc5530b7a133a4d0c5591341476631b908687630c9c1d8848ca3af16f48eac467222d26861b789a0a3a740f40c141eb843a07ac0de51d18ab63aea4a1c5350a62250a8e7c3e106de0e7a8e6c02f02d1472e08581689b0703b405b4ba7974e32340d58d8297030bdc5c04dad841a0b0a5d6cbad192e06ac6d64bdd85ea2e065ee8cd503322e025eec19503222f728e4cbd71aee322c0d58ba497af2f5c664819916fd471e6038c2d03562d9258fcb1f15be06ac57f51c586d6110a7a1c54f1e85470e26f856293430f841e442cd843e0b324cbc9ab132e136c4d0439989ca26921c8c391073214b284ec53121391b4e29884e521361b4c2b151c1830e03b47c451bf8d3e0f62803d0070fd936ee16a8dbaa37b08340f851bb8a62136485a86d31ff9401e12688889c8717048034dff9bfe0bb41778d60998b3944662841d1c85264e26f89929bff37fc1788d72a37300ac06251b78a0a12ba8dad1a5010a0d7c0ea84aea3673b448d8c5231d7546be2d8854d09be12f437c85c8a35b14dc11944c18aa20c9c1d884c08d931b242578ecd096946ae1778c22a35342bc2e351a781ce09728d2c4b5219a0752225c1ef23360ac4154802f0893053409843fb843a07a40de416187f20584224844b07f60dfc01951a383da06f21fcc3f906fa111a76fc3eb1dbd468629884e51ee21b3484d83850ac1467e10d8506a33b18642918ed0a3373af4833918186b20cca21fc36908a210fa858d0b10ac513ee2cf84fa80070d0c001511383fe444a332c33f0cc9142e0fa850a8c6b07ec31a50ab87fa42aa7dec5b51f79174e1ae85d28763117c1d84f8d80aa3e328adc35123012576299895ca26b07ec8ad50a181ae44d2840c137210116b62d690a0a0df086c837516186a245828bfc13f22fd45f61ad917c9ebf01447af511f8696447a262c20f098944ae1a9912aa1e307d48785199827a04528cbc34320fd465609d8ff0a11707ec84541c583fe07127d9c5b11f651b7e31086de880303b42005183842a460a841c36321050ed61ac83b487270d6c1c9506585c6419282bc21520ad464e0a4913ca0ab085482a512586be4492810c1f52041426e298909aa0d30afc834448d8aa2123281fc0cf207d464610881d6a05b0354816502b81c240aa382c59f0e093eb62d58faca31f085c36d4fb78c463eda151c0470545438607190e09ebb16f47ae517b8a8e3b127e4c3531f9141761a98f049df3010477c4bd7832206545eb4f2f84ce45ea32fc2171e5d102682e83228803084412e40698b5612ca002c40108121632001c04d083601a400280030cbd4636024813b0c6d462e03f825ca31303a41dc8fa2a30f146c1e451858aba0f1a8c1c4a903b1460610381470c6d45860a391608c8f00ec3468637001a0c3a00ac0150c8d45fe13d811a838f3f1c27e406580ca01840e3517d808603bc1ca8087004a0c8a76ec2191db90286050809f0a590ed626183b5066944a60779128a2f7099401951798456191a1c9c39309560c8a8bbc095016d3d7e0a58f5ea1b70d1c1c290db061d0f6e2fc83daa2eb0b5c15b8f7f1f723eca4b7c16302be3c8a4aec24d1fb23c7c2b3495986aa0cd2122c24512b2117c4b7424588c211744ae423d848a148c11e44f389e6419a8b9c8551d7a246a0b2c54302c93a8613486029d2703947d14bf997f23a841d48e92a2e3145430e4dbb838636ea8b7c32709b6107a82cc13520b145b6320914ca2530e5405b432f818a0e94197410d866644a419b410b821a042a8b5c38922d3022c8b44ed58a8a3b528b4c0cf0151197e32f812ea2cf06dc0f0516586ae021a8b1c383229945862e2842aa2bf0d54823515d877e40f28adc4b903c91a4e1c3869322a545660ac911a898b131428250dba1b6109234bc697062141061aa9040a2af056c89c515586b20cda253c5af094d454e06d8387015145461c480a8a29f036c1c4914d811a02a28a5c21b010d45261f9844ca28f146c1e65145820e04c28a1c2ef1bf145060ad8eeca27f0e14187513d820204c289ac6410c7a44d289dc3f30891) (q (ReplayFast.packedGroup 6 0x1dc61b1923a8edf0d8479947679c4e37541158b548ecb14548c34761849a1d02381c5b70c4242b220fc53f0b22137c85e8f9a80b3107c02c8055009e169c3818761078a11e4303875f8a2a451a381c41f00e21d9402c806b00aa013c1d287031f323c941f6876708b63372381c41f0c3e1dd220fc76f009e015402c87030ebe1d843b984230eca2dac3b3845b085e1dc420f8b6d9d4e2ff41d48e9896d701647ee87028edf013c02a80590e061d7c3b0876f08c21d923b7c479079e013c02c805116d91d7e1f083c48e071dd43b9876f0ebe01ac0388423135a0a545b587030ec20fb41e88cf90c421dc42c88fbd0ec933e602a804f19cf2fdc1d68e908e0726b414a876f0ebe016402a804f08460f144b484790ece1c0c22887710bfb16442fe4b6b935a0a543b7875f00b201ac02a8053009e01bc0388b6b0ec20f144b484790ece114475a4b6b874a0f441f68e8d1bd63abc25c862116d533767578e9d0752300a5b6ccf912312dae2828eac92d30de48fa4769935a0a5202cc0590ece11943ba472f89b20a5202cc9690ec21cbc237845900b113460e182b71b910166217877100aa014c037807108461d941f8841f0ee63e5c28c87690a0e145402c84d10529107e1f884510ebe1dd44d68295064e154402c841f21461da24d6c5530b7a47da4b4c72f08de11c42368021003e118c3b38169085e25a414a804f00de01c43b8876f0a0a137c7c88db692d301540278555078e25a428d875f0a3211443b9472f8e5e1d8423387748e5f11b44d6847100aa014c0278b6b17ce1d9419382950e5e40a25b5c1911b2e0ea46d049ad80aa013c0288cdd19ce0ea45c3472f8aae1cba4d5cb6d1e0a2daa3c3c7890f0e00ca4cfc5211e8926562dd86e6930b01548b2497b829a3f0a4b4c36f07c20f1a442c885135924762288f9a910b16fc8ea898512d21b1c4bd86e1123a26540ef8f11133e07bc44249958b7e261431687110bea09a415482b10de20534809901105a204c430f82d30a4e041c4d58f7f1329481e2328160932b16ac4ca51f58ab20f324c2c91d135a22147fb91f508b211948ea897b130a25a48e2c3f123893c462da8f108bef16bc2fb852506fe481a929c553249f07b4814523b8922123c28152058a6617fa8eec4d5099e0c1c8c0426f842a075a111c26f04460b428e5ccd903222f825e9cbd3032232fa8b7c31908253c462a88f10a187024c01950b78b5e010401f82968dab3be426a86d5099d01662a8916e8033194c00c8059022d42ce5ed8ccd032235ea331c04b0cc5266e2d983270aa2266a48dc54f123541de1698ea09fb3094c3194f9d8a560e6a7a9ce170932370a4cdc4db2165246e27291dc9233246423c847b1b692466757847d1b450eee29583bb048d108690284208cbb03ec09a865c922f136424643b18b6a0ec248ac45d1ea51b561ac82150a0d17f62d8853309be430a25ec533097a1b542fe490b89be13644cd4901885e16842f3466f8cde13c247bc357066d23ae89d8f4502e648ea2a3c5a70a8e45ec209817d07412376186840a912702848e5484d81e209723fcd00f20b11db604c81688ed7049c2064295909a0a5448c861f12350a564268295122e188448d4295922a0a544808ed711d6153c1f985fb109a170c2c886251f3a23741e8895d0ff10a5614a845d11ed0a56426891b0c42245c14a88dd1f2a23da14ac84d1236188448b92530df63f643768591122a14cc14a8893056e493c2e485b311ed0a563838f310e1e19cc4268621122e10dc48a876b0eda04ac2d788f707e216cc85b858b0afa0fdc14a82d30ff2093483b890b014a05fc92c815d079e110c2868566921708cc118850f037e158c76a84e5121549660bf839d02ba0ff492c8482a0ef11dc23f817b20ee187214ac5af02560a6414a91b7042611f40d981b5010e0c6c2064fd9922e16447ec52538b22494a92dc5ab06420e748668edea4b31164798925908860fc447b525986d649628a5c363229533e6601819119f1496648d846711d5213648d8ffb1099495e15b85950b913c967928518a4ab09347a150b78e1e1c347b886cb216d494e3158fd99fb21fe2928c45b1f0948de2d584aea16f42dc91b890aa49f135c272870b1215198e0fa8662a49b0d74021804f01ce197a7eacfb309b63f52089c14101fa044a925c5af0531492622e8f84a48f036c890524585ba04ac7f2c5af1fc93cf610f8f3ca13f3b54190909ea48710341fa8322a48303ec31c4f199e32448c267505b83ea416a910c48f2441250e2998942a34709ac8d14ffd8a7a3ff236fc5a10dbd489630f92248c53012c31444c9827613227a8c5791ea10cbe0fd832e893b136c24e8fb2a13314f426d8ffd21323eca91fc13d0c714896232923f0c0e48942b98521215948fe23285150a3642b42be8446a41f16f49074f9d88ca3e7245fc4df09b622fa2d4c2e30b5148362a1920c9e8714d47a1523d9e8a48ee28d8ec4893b426424e523986020c8a91bc5ab0e160c8426b8fd1081548be2d7840b081e0c6c9175235881e104c2168322a467102c186849e8b5316a430550b7a13642dc1868423081542de2c990b6a4630d74209522f8252021a29dc30d082512762c9853b093948b62958240a457137c246505b836e416c0e4437581660dd41cf5225a44a181a914c5330bf9489e10b8efc8503) (ReplayFast.packedGroup 6 0x11341d08a39059e47d44e28ab108ee2ab421c88da9b5b36b41584ff3809e3fca92fc4b9052949760809090a4b3013c08150c3892a124c01e90c2a467082c11c8630a423023406c80a6a3f7022c05351f588fe2ac28d0c389015d1dc6088894a8bc3086c2f08770a333012c0fd8632a3170044053516582d604048b251878a4a145c1cd902ea2cb01447c55155845e4082535ca9714d609dc55246818a3e149c121868093c3034406e89e0951b0bac1778a8c85bf00fc16f4891867a145c28c88850b0e123c2ba840b06b62b6487e890b112202aa8a3c03f1ff943f626d84d9110942de0c889d89e3f06240c589d694ff158c78f920494c742dc3ad4103807e12542498099020600ca055caa51546298c53f89c3153e0e24115855f015542f687b8ab2a04f42f45284abfa04e0d441a78abea04f409c56550fb868a0d0c56550f7958a12e453a50bd948e12e452c4a7995b229e425c8abca16b0e2c37b4f699ed210aa856c217223129b656c8ab1093229b2753c9991d4e234233dc5270b1219ea554c365043248ea4e2c9c507122aa2281c48f0922086c2815099891e124427e450386be140a808c5871fd53fa64dc8a49045629127deca33146a0be45164fb38b6245d27cdc7ef124d3e360bc840e9423276c4f182f513c926a60778086932705cc80e82e492cf0e54191494b8b0e15d420948dd8af616242c084910aea0d547c648cb8b0e15d420746d38b0e15d47a6815b02a6103a33dc96f059d151e2bd858905550b7e0bb816b1f15078616882e48383123c24881c103c213f47da85e106be0ae62c3857508150a4e28b85750c0d07860e081e1057e0a4c2bd84910aea0ae42a385e30c4619ec26c88cb13520b5c835870d0cee0afc24884d91196166c15985870aea103c08882df050519ee2ba857b0572151c2f186230a620afc2c384910da6232c4d4859b0cf51b4e2a685750af60ae42a385e30c4614c415f85870da6158c37786bf11ba235c2cd90ac91bb1bbc35f85870aea165c85646d38aea15ec15c85470bc6188c15f824d105e1fd42cd85310b0e15d433dd06b217a1c3a2f2c0e3010d151e2ef85e515b10ae6217848f0f721edc2c385270b1215d420781211e46244c0b182d083c30704149848f0a2e078415c86250a8e208c1268a8720ca3d3a2a3c6d30b260a4c29882b90c4a07840e082b30a4a161c2488ad111ba3d3c543824d105215347d98fd50e020c3436691a10a8e19ea46ec51720c91b4e14982b90c4a123c28b8491133a269c41691bb20ca23522f2c1e121f629b415f849109b2232c16fc1c321ed07060e082df0bca1b4a3baca6d153209ec50846d38922124c24784fd0af615d42f391550da6147c29285870cfe11c422383c3048a2b5a369c48f092213f42bd85750bce0d9423d8a288d03083c318467b929642d440145e58382124424784fd0bb6161c2ba840b091e124427e85db0af6161c2c4857506be103c280820f23260ab225fc3e120b90b7e248848f038208648c5871483830a4c2bd85750382179415cd22103c312447de41c185260b7c2c38517092215d484c896713263e6c0e0860f081e1d540bc8a5883830924149909912ce264c2c384910aea070441486d31059070684c849105261dd44b389931f362a5c565814714d607fc0e181c111ba269c15c854d216a19ec34086ef0c761abc78981e108560d0c25f48dd8eea1244149909912ce264c7cd8a6b038609242c3857511ba3fa446548dda1320a4c2ba89671326161c369c54d11ba1b4a4c9c587091e15d44ce8993152e0adc7f488c492cf4264149851f0a4a123c211847d08f211bc87e90110792259c4c98965158a2b541d589f092cf147c29283c909223e6c5628ad513e20eac4b3880912da164c8d450fd892214f487e8f9b0ea943f64c98754a1ef123c24891faa1330a4c31182dea023365c12b4ffd82e604840be8f8a85bf0b7c2bd84910aea179456c8fbd93263e6e27284d9134d264e2478491132626723bac48f092a1dd40ed42df85be18927c8c0e71d33096c6cbc57b0b1208e41544775891e12540eb85890aea1dd408f92110af6082409882ac8eeb0a4c24784910eea2dac56c8a89049a47ea5b5c48f092a46423bac2df1f3514f652c90f714910b7e2bd85751f790a4e2bd85170aea248429e88d116d60a4c3ba8d971d3217a416f86249d33145c2ba82df2021365e7c882928eeb15ec24784910aea365c27e82150ee90a4e5b5853d11a224842c4857505ba0a4a5b5c53d11a2248424789990922268c28b8575057e221426d82df1d3114f61398b6b0ea214f424789991056070c536453d96d60acc7fe85df0a793ff624789990922268c4429099105514f61398b6b0ea2123c4cc859b1242161c2ba882b0a7a0b540e18a6305c226bc2ff870f1ee248ca5b5c48f1332166c490857b0aea2dac87e89af0c4a404429c82d70bfe17a438784d71ee23ff441550fd84e6123c4cc84951056076c16a81c305c2298a5b5c57b0b12365c5b582a8a17b3dc4856c8dd0935404621786249f7b10bc2f44f9b85c618926cbc48f133212444d1857b0aea365a7c8c48f092a09ba799ca6909322aaa792c5870aea3c161ae840e9d6b003c8cc4ea7838620aa74cc6252441372608290fc9b2f17944428cf989b62b625b5c57b091e12442ba84fd041e1dd62f383650a01)))) (q (q (ReplayFast.packedGroup 6 0x3e44748a550cde170c31c87bb21fa1eba337c35d14a62924070853d14b20d3c0218491114e10d437e808714a2082402690270cdd23a65258a590af615d421185c50bd2229a456c891149629643a8857b0aea101452a85e90b8a2dac453c53d1109224624784952065179602780430a4a123c28b849306ba056c19185e5073d1d4602780430b0e123c249835b01d20c8c44882130ea2021c0ad922e912312442268a51068a259c4dc8035091e1254525889116d6076c77c8a4904e6291c06c822d149a0a3c4fd813f023619448cc48919496081c248844d14a20d14026848f09260d6c191838312ce26e4056840513f62dac09f8a4910bb036437b40ad891e124c1ad83230706259c4dc85870aea29542079259145a023405686430d664582065c0b90196296a367c6450d79071620289fb091e124c19183831372010c36786550c8a199c05780ad01b2004452481c5249a292a367c9fb009e416450b8dc902fd1a0610d8efc89e3259c1ad871504de26e452480d9091e124c1918383080a17844fd8a4b027e02bc3218653023609cc78486b684df123c24a826f1fd10c961c18a5314b20d3c247849101c208141ef86ab0ca61b3c08c8115026604fc0438a4b0fa208341099027148a263427881c32429032e08180cb08f60c92226c3b720b90c962028a4f0a3e149428b8491073e11c437e83c30649032e08180cb089a18fe1af82de8197040c06589f31f0e0b7c042901112f23e1c8288885158e2b642af8f911511185e2488f0f11810b7e2928587091e145c249857505bd032e7c381030196161c24785170922124c2ba835b12ce0c8c20791cf08ea41748c9866912a6255467c89568197032c2bd851f08ea185c0e0444d86b62a8a065c3a50a4a145c0658405149e0e7c192d03d13e5032e1d285250b0e123c28b84930aea032c16fc323081e05dc1cf40cb93e606d481e80c501120d7c7c3833d010a01c40da82930086123c24884951e4a05e4095867b03b225e412e9051015622443f789a48173040c0658325020602e416f864d0b0e15d42078491074a4174226847113cd137656283a915750b7e2c385751e0a040c4b380b900864594081840509220e9482e835b017211d4334847f15460b7c0298a790f250c9624883a520ba29441d48a53091e124c1ad83230706259c4dc91690c86194c2c38575064a27ec207817f20b2447450b432592ce0d6c2028a55025619b44dc80cf006a02e4247849503b6289c5228a590e2a1a045248a4703fa459a065c103064a032c167ca1f14a1032e081848f0926032c1ad896706460e0c16789c70172161c2ba84dd1442014416f8f0489bb45a43218653033a416451d816b14110b3e247849306b60c8c24884be819702e408185870aea18fc08180cb0172149428f83c7091e149c2c484950aea193451c8a0904de05b40bd8a651dca2a741678aac819702e4326885d0172147c29285270b12123c24888a7078e2aec5048a37149e0e0c0b6817b14760b3c4748295006e0d3c06a804709b213740658141156a06942388ab89153191405348a78b0e15d486f840e90bb02e42c38575156618fe86f864d081d0c9605c8103141a29a431f83250c9b05dc51c43258c9a18fc29283250a3e02e41e385270922229c45490bd048e2172454c29f0352288a453c525064a147c05c83c7151e229c1768a82914f2a3c5058ac5008615ec2c4848f092215d45b58a67052e09ec45488a70e9a43dc26d820b115a17a41ae8f628c7f2a7c247849306b618fc1914f0588f6103a558c13524812a7e4b38a9f136e069423a89ce953f161c2ba847b1fad1936192835f0c9a033c0698a9f12ce1c544df464d891e124c1af832307060c94326864322d22a8c54fc0b9153d1936329848f064a02e42c384950aea1934007808b011e2a7c4b389b702d605bc20789b30bc2046413790e88c9b02e4192848f09260d7c19183830176193432080a9153e2a8e2bd848f092215d423f847b09fa3ed42f34a9f8a3e14941e389c90a4e162424784950aea05b40bd817704de0b3c14c8a9f14162ab45334715891e124438a4a69891e124c529835b12ce0c8c4dc863f8706022c06780a90c7e192c05d4a27868a19b402385870aea108c8ad840f1496438c5228201231a285c14f9135148d28365138a57144e040c29283250a3e02e41e783c7141a28e251bc0b9147128362938589091e12542ba816d02f605dc1678aa3141a40d4247849503b62ab45344a278a4a0c9428f80b9079e0f1c1a081030a4e162424784950346289c51c816d02f605dc1678a3713f240dc0ed8a2f155b09f44474aab840218e2527c587091e124c2ba8f05064528e6292848f0a2e124c1cf832300e23c9416fc12105bd289e5168a2701aa26e4045838923fd289e46d81a9142d287e24886fc92cf123c249835b12cd281e5678ab7083a289a4f3cac307522ae2334c66913ce105c20c8a2093cf2ad420e8a24938b052c7e148db80a2041486147718bb613f2226c3ab075a2aca081c771140e113451c810302d6293a081c8db155a040c0cc89e691b7113451c810313ce0ae4238911d149e064450f444d8572113408189e7034a2ab2226c46f1561040e46d8a1f009e1dc45038103147206242268a4e91b71dc4503925d057111365558771140e14942c385270b12145c0bb816b02f2) (q (ReplayFast.packedGroup 6 0x464c05685870aea103c09081271fd6123c24a81c103b602ac068849102061bf4314861721a6259c1ba82df13a2272c4da89c71376106c100843285bf040c4b3837501560344247849306b60c8c1c180430a3e12548b486430c6e07cc52f82df00a600cc04380f51f8907062488103015a1bf42c38575081e04840938feb12ce02ac24784950a7a49640ed81c08a7b02ac08189670b0e15d420784910dfa18a431a8043091e14f40e08f811f1514f605580d7006a1244081835b0dfa434c247849306460e0c4b38043092a013c0748033010e02240f9853c8c6b26c44da925903b118c606e80d7137d14f630b853c8c5343ec55a83511575185e0a28137144914f63198641015226d40ecc189136d07061ba90d313e227b44ee89b113ae27a41a881450402035c065c41b086502b605581b10206032c0e0848903b202b4192c19313ad02b62c38051015a3fac192897883b3065c05541c5809a012c53941c18156032c08181c5009e02b40e0862103b1140e8ea903c89e3164c7ea41d98b0e3fac4bc41c583621222065c103065e076406581c4865f021403780ac83b3161c24784951fd607620e2c8cb015606c40e2832f142205cc4ec432fa3263c7a0e2c8cb0156045c2788abf008e0cbc28181c5147e2904517820700723d2c35e9160838b2afc05584f1022e232c1978503038a011c0b9817114d60dd41038f4b0d7a0bd48b08aa08a07011c5478a95152e28d4530820102e200e431989c10c8245aa278c14502862a4a0e2c8cb0156045c2bd85750bd22afc08180430a3e1494247851709260cbc0e2817120220e7c191807106a625bc1e3888f023a13721bac039006a26ea197c18b01550b7e0f9863114bd07160238a41146a07145178207007219f208bc0df21f1040601b803913f9032e081804f015a3c942bd858923260aaa05cca8305f22a3a056c0430b0e123c28b84930aea0c8c207837502423c8a055c1030922032c05680b9022e11f4055832f06a6113416f40ab809e039423e810102f205dc871847f05be02ac042825c8157010c33d849509262afc09581210066022427887ef015513c628b85750c1e14f42788503123d14f628b8525073e15d43078ad1154a2b1454389d1071208b4400450389221cba278c48f12210cbe23e832f08fe0b7a197c4f1092a013c23e810102f205dc247901103b615ec2ba85e9008619ec28b860f09260cf41ad832f14d6048423b80332326022433480ab20e225dc3f784db12e913c623e847f05be03940428e98865f15ec2ba85e9157e04745658ad1152e2a9455d8ac5150e27440a38203009a038411683890ded0b3e5158345144109be04880990309071651f8a410b8a28d208ec4911182185c87e84e5118d045e05680cb0206040423f864c820311f446540b9819602b423e8103015a18fc056847f019502b606580b90206161c2ba89db015a040408e811709e2103a08ec5dd0a05045e08180cb0172276c08080ad06be161c2ba81172476176c2074117949627ec09f8493091e0d7c191804f0086149428b8495041e08545238a450d6e0e7c048803301f2045c88986568203123c24980ad06be0c8c02780430a4a145c24a840514aa0714529839f069a038c0488033020204740918a171d863c2409d81f3041e08645228a47149200e40db80e10c510716249848f015a101452a835f06460e0c2488967089a3b8c38a89b90a0229445258a4904de07cc0268343028e2172056c04f059e0d6c07481c5065e489c2028a55092211340e29233204e19bc5228a590af6123c2ba8a4b0bd21714056898f038604ac464432f859e161c2ba8479081d07161ad89670cde29142c385751fd20cbc0e2840e865f259c4dc8a4901b219bc7f48a5909221134247849306b60c8c1c180e9148a0804021840524b202b45168a4b011a054c0548eed0c86291c813866d20490b3e52c866f148a080401c804f00861244529834f059e101452a832f149214f447480e10c6a463450b81011e4602447f48825053e123c28b8493204e0d4c1ba83228c6b038402780430d56295c09083df1e460e2404889b8865f0b3c529804f00861254249863501b626e404880330202151c167804f092612540218a530c6a036c4dc80910066040450b840514aa19bc5229233148e06dc0738a59069e085c77e835314a2106c19746358cde48cc07382cf009e291c025840514aa2964529834f148a080401c86d31e961af431a9161149518d652c8a45148e00e436981b7042e3bf41a9863514a11b4e2028a55028e292c09586d3064b18840e042cf94b2294c1a789fb059e26e406d83250e3e04fc0a08a4b249a295238fc66f148a48cc52381b714b2080401c92330c52291a192ca53059e26e406d89fb14b20d3c3378a450402013c021853d1fd21c7c0bf8dc91562285a167c9fb009e010c24784950926038c048803301f20b3c09f8141149629541ae924d0646292429e8324859f013c24984950086024401980f913f6294c52c866f148a1d440708a492466291c0db87af022e193c31d908b059d1ebe8c786b68ea329643378a450402294c1a78751009e124c24a8043012200cc07c863913f51d4602682ce8cdf296402780430a4a123c28b8491092a124c3a88a53069e22445258207115a27ec5b58a4f006e04fc524853d073e038407180910066) (ReplayFast.packedGroup 6 0x178423c8ad881eb190432886168173003c08180ad080a293c2928517073e03d4080824301722b1454384bf04062a5a05cc243001e02e408e8207040a29f205cc243069e02e208ec2430a3e145c0078103015a10145278525073e02ac0d884910cfe0474026804708de1bf41e1903d13d1047602e8103015a03d405582430a2e10145278525073e04f40078383036204742fd8ab1089a19347de42438a2e040407a8103015a10145278525073e0b3c121863f097f12fc02683410cad090e00780ad0206147c2938491092a07cc53b85e5048607c232bc0ab00ba04f42fd8ab11482236c515463f859e18fc1a0804d015a056c28b800f020203d40818405149e14941cf80ab00ba04f41c1835d008602d477686350bf62ac42268a330c9b236c50d463f859e02b40ad8517001e040407a8103080a293c292839f0156017409e838306ba010c24884bf016a3bb4538844d0dfa2a0225fc103015a0d743e88aba889b00dc1a7855f07be1aac3299126859f02b40ad8517001e04040818405149e14941cf835d008612445418ac5040a02d47768a75009604741a286fd156504760558103015a101407a8517149e14941cf805d027a17ec5588a3d11b6288a080c103015a02ac1ae81b1091e124427e85db145102e6055800f017103d600780ab01be03745414097a1be02b202ec103015a1014055800f05e22802007c103015a1014527835d0086149428b805d073e03d438a800f141e025c10381fb140645044ff40978156003c08180ad080a025c1778a02812f02ac02e8103015a101400789b301ae00d41ae8517149e14941cf8715141e03d41c18043249a197c4ea8051008a01548b489f71412190c09b906c801f040c056835d080a017438a80ab0b1215d400780d701a227444d8924d16d60a5c4e089bb04f610bc08e400f801e190c32980ab027a046c13990390a2e040c0568405149e149402e839f08f210c42178f4d0ee9003e28b8103015a1014527852500ba0e7c248864d0c7e003c25f89c6801f193431f8101015604f408180ad06ba145c2028a4f0a4a01741cf87150706010c04b916901520224003800f0c72195c0ca82cf00a21f44791810514750b3e24882cf089a275a32bc0ad0206124433e844d0cae28ea33ed0df13d1195e248844d23122ae2326c103015a0d7428b8405149e149402e839f0e2a0e0c055804313a2025c8b48a4113e2013c8c48dc915aa0654515463f809a02ac09e80370a2e040c0568405149e149402e839f01ea0e0c1ae8043068a040455886330c721944007811b015209cc4da903900a226ec32f917f1381040628b8103015a1014527852500ba0e7c07a835d0086081c10081fb020227048a089bc8203040c056835d080a293c38a838322d22dac52f923313b9025e06b80970187403c8a6405d8c7e05d40768495091e46440818967015a10141ae80ab0086161c2c480c301be045c5058a67147a013c0489233249a025c7918a75151e195c087827b029e021c10c805d1589030e31f8175020602b420280ab018627e4080818b13a9040624a848f2322040c0568405018627f44b38a0b0202293c1c1835d015648cc92689ff1406012c0fa81430fa228241a091d8818703b408180ad0c9a02449268d970185193631f817501da125424791910206259c056835d0156010c326865f0cfa1b3c0c58a15092a123c8c88103015a1014076804306ba197c31f817521aa259c51e85890aea0a5c28f85250922053c3e88087078e08641058a31147629041d490f28d9f02ac09e8103015a0d744f189d913d627740ff87d113d201341a085fa8cfb02ac096867c8c9b02ac028864d0cfb3c7c85b464d8156275c0c58a148c7f03b424a848f2322040c4b380ad06ba1014021851f0a4a16242ba82990c7e1934926865f00a2014c02a83c70cfa1b3c51089d7143228741d4827d0e991b3e0558103015a1014527838320b2195432c81910cce1a0c4f789dd13be279487886b785b2115a33ec0ab0cdf27ac0c88a228cdb0d047a54669868a3d2a326ca8d015518fe08180ad080a03b41ae80ab0086281431f80510cbe3de231fc0ab020602b42028a0513ee3de40558103015a1014926819113a918d60f9848f092a075c52f4629a2da18ca30bceb5015107160e2829f21a517ee07e86388a7b086c76143758a3e149c2488495041a07c477680f51f990cbe20d842485bf0d341ec8f47084902b6081848f092202b41af82df12ce0cbc28042df815a161c7f58575081e0b7c1ba810306be123c2488fb502060d7c28b848f09260c8c292839f0e2a2a14055863102420e0c0218495207600cc04480a90c921a0c22b85fb21fe264c7fe91cf1f050dd62c38575081e464c08180ad06be123c24983230b0e15d42078feb1e12145c292839f0c520b7c05587150c620dd41c184910c2e1bf429e863505f22a4a31ac4911dc62b32314c48f092207cc280453da1a618a41158a190a7a2992314d0d30dee0d0c510818914760bdc0c8925902e6279216fc0ab015a040c1af8517091e124c1918525073e1c5431885871fd63c241ba8575081e049c24889cb137e26ec0a281fd05be26d437e8049138e14f61a180ca85bf040c1af8715137e02ac02882df228e0bdc4e142df8156040c1af8715137e03a4761821b05f227020e0c6cf084902b62c38575081e))) (q (q (ReplayFast.packedGroup 6 0x424224471585c20592369c3a919211b3e0cb81a919251a8e07d813521191a7658e8da1070e362a34bc54320c91a4602a8051032219fe66f83a919d10f0602a804f1b462ebc1d48d98877b0f041de852c80eb00f402a83330dd201d214bc5af052d19f60a6910920a519e611692108cd700f48a5465f868a0882314c0350c51195e5a18b610b8a2d62188c2ff067e0c42326c2ff227d18fe1db80c48c6301fc03e8504897716cc2a7832709be0ebe25d86a3075d185e01e84ff1db9049609281b302fd15b62d0840e8a1708bc28544bf868e0d3c73e42cf806e00d457642b98a9e1b3435283d11fa50a661b3854f075d096e17882ed1af5088601c9016818316bc13382988147088406080a280ef167426b84d90bc616e414a40758666043419b84c3079101ce01e80511ed5010e01d8387068e3efa020c467066500f6020803d0e59010615c8631008200f43984041807a1c5c03a84d7059e00f4039807704b6185c02080430e821cec3b084e51ea618843a24075807a15b425f80750e8e1d0439985990a9e431438b46318ada18c401e87328c6300f43a0854f097e01d43a3859907a2257438b456d8ada185e01e87488bf7065c0d48c888adb01d42b6803d0e8d15b62e3856c8bcb09ec6a045c78b6e1884763456d807a1d0425f8599007a41ac38686cb0e8a0adc8f791d70e7d13462df91d4897f00f439544b18b7e3dca194ce0f167208bc6e140759efa00f403a861f0e9101d6194803d00ea010403b85a905861cec3a2872b09a21c5a21dc59d0c46182a1bac3891c210c962d78ed8859f010402184b0857316bc33c407980922ac201fd01d04d207bc2e086f0807b010403b8079097e3df43e787c90bf60ae43bf8ed50a0e00fc01e8043081a0e7423c846d07c23f743d383751d710ae625f8f7d0f9e0ae419487b70b261f24167827f0e4d0b3e25f875b064a0ae625f803f00860b3c3ad85af05723dd43d342b9859e12fc3e48f7d0f9e1f542c885fb00ea01cc03b807906d2114448e870d0e0e1b2c79885c70ada0ae421d45c78eb616bc01f80430b8e172421182b30822162c53142cf897e1f247be87cf0faa16442fd807500e601dc03c85e50f4e0da4228891d0e1a1c1c3658f31059e16ac15c87b70a0e10ec833856d22ea1f0a2fdc07500e60104021807700f2135c27280691e6d0b3e25f8f7d0f9e164403a8073007e010c03b8079057210ec1f7856d059d179625f8f7d007e010c1f985e50b56104a2f2c7cf0faa16443e485e524521c3c36685350f6e246c76b878e8bcb0fcc1c187c90f9e01cc01f803d008601dc03c84130b563b5c3db85070f1e0fb427283d11cfe0e2c5a94571891615c22f0c46723a114fe23291d0887f14fc21f45cd834a067464c4547975e06845bc44bf807e010c20684bf1e1a11bc7fb44bf807e010c226c5730afa104a1e5c201069642021bccfb90b990dd63cd845b0f1d0b3e7e8841085730ae4043845923a20b3c3c784610f350b3e76b82ce86531694906432585c616bc1309218859f0ae4043845923a21e9c22e879a857311648e8804f00aa0ae43c88edb06f21ea422e879c857311648e881d88487014c028858b0afa0ac20ecc4610f3907168b483a91ec905261a99238823b10b4243817f240626a208bc3ff080e1632081c121007a12542498ff28203149428b83a08173003c18682b8815b003c186894a812f003c18685870aea11ec205405d81ae034405c90e5136201744da81d9231206544e7405d81ae02e402e90e5012e274406889b1246626f405689c70972040c0278dc90201040e007848f092201043d584991375040606b80b9031a26da05cc0b9022e003c18691868173125402e848f23220344007857b0aea025c05c89f113ba126446e89e9023a04044f68149064a0a7c2f489e3020617144b1832712e5052606880b9020223744f4800f00ba025c4f88495091e46444ee849913be12e4856810393da27c42bd848f092215d42f489e30b8a263a080c0d1017223744f4800f00ba025c4f88495091e46444ee8499007a033424883610292040c4ef84b90f5a04020a4c361001e034405c88dd13d20bfc02e809713e21254247919113ba126401e8061019a01440a780870416277c25c81490d220c420a4c1b700be444208ec00f01a202e446e89e905fe017404b89f1092a123c8c889dd093200f403080cd074a0474028814906c2053c043831104161a244ef8695223d052601e80b9092a0174247919101a2277446e811d00a20e944f4800f012e27c403080cd061a161c2ba83e5038a277c105808702920f2c4ea41c5801e0bfc24c8697223d04761d280d113d20f9406889d7001e0bfc02e809713e21264030811d13da106c34b8328823b0344007805d00be033408189df223e12e434e866b2049040e02981018cbe151a056c3b7015902e6048805d01563cb2056c49109262562055c3e1205d025e1b1871480bb18c44f0804f007a0244791800f061a161c2ba81210825003e0558103015a101405c8967001e18c402e8a4f0706025c07a82f1137d025e055805d027a040c05680b912ce003c31880970202135c01b835d008604740ad837514ee0714319834508f22af208ec0b9015a02ac0d8800f08f219fa080c0ab015a003c0d8848f0922040408e87710cfd047608080ab001e1d52080c0ad0172) (ReplayFast.packedGroup 6 0x35fa4eec6bd027e09cc08d86590d5e047c8b086550c8a0be42af812b13ba27847f5840d1636162c1fa835b01b20a5c4f1832303a209340538089011609640278baa93c703641c1824d015d278609f811b0caa191410284791646036412680a70112001c04588ad17660d141bd8d9c93bb09cc08d86590d06081409585af13b60b8c0ba89dd0b06162c2be83f5052e277c6d88dab1a1611b41fe80fd1232364421c834b08a60e0c81782a31766034c31c49df81de14ec23c840d0bd20e541c986250faa15648bb49dd825616bc7f5841308f211b41ca8db51a1640bc0d28bb293b704ac2d78ff50302162c04991290825276684e81650811275e03781d68e4b16bc29d872c8d7b0be408f855f025616bc4eb90790bd21c8c12986bc8e47275c6158c7108fe319235ec205028e0d442e291610d7a093439187251e95275e4eb847b08fa31aa4ebcc2908f230c242ecafd15ea11e457b411f823e0bb41788d78823f04ac139811f00a60bb462889d502f605bc5a08d251caa036407e808d0232195432290eb229a44c411583891c7e3b8472680f306b621724eac2611fe927460d0847718e9272e09585af0016272a4e7cb0d2422320a4e5d1591fd5047e124811f05da04b413082ad1fea15f40b78feb1a4a11ec0d084711325271e23e8fea823f04ac4e38c1304c240c4154811f18ed271e13982ed138d0aa62df82610551271e12682e904a638e40bd816f1682349487580fd1387190c3298118823f1894171811f1e1527066178079193526fe1c2904e937b0d1c17f86929377012c0238ba0937301340258d50936f26dc4dc820503ee378a4dcc9b71bb607ec70249b783f2081c1018ddc936b37940fb8e06936707ec1038d4e9363354c0fc8d7893530d1c0458692934b12ac8bb44458a5a1114449499fa0ea0c424cdc14f0f6d264e7018e4b0abe395a1bcc59105ae0adc1bc9114931b068c0c6819f16f117362a385cd0312063c5c44547931a17342a3498d971e31e40d58d068ff31fe40534985827e18e24bbc977130a2d6c1c28b46930b0e1c1c48e8292ef3a045aa838b1d5525d666e83ab074e2fb24b9c1ff0406370a3a2c34700850ca61948f930e8925be1798e6c92d32dd460f819d1829259e18b803289670c6425949598b5e12442e090a492af1214240895582ae03cc335443d87e2117421e42898b5e0a22214c13b083610a201ec04f0079072e39886550c8a199c0e681cb00be462a4a9c351040e17148044001870a0d1c06d83d90d561aa43468641000244c24a5c5790b16102a1e3c5250a3e0f1a48dc037209524460729107077e46e2474c4a91df1236e1998fc907ea1042465c1071e15232680e82690b7e1bc22e6c18b0b99208e5c98cfd032231ea410cd8907162c62360c6c10a36452240fc34d0855207607380869037206c57a80d91885206e06d80e115e1204e0288053054d202e029820f010d2016117849906fd1fde6908d350abe34f23f2cc8103222e6a3b8c1670ee20b421bfc7e510450df61be837f00651fc613281d68fcb1f9440e87f71036188440f84df0c3e20842c885bf23aa20143f891ef0e021b84246880a8fe316fc3f286210fe2207a3fbcf5d08ca1fdc40947f185660adc3f8826102560aa477c829691830fcc39647e59ff61f923fbc8230b7a1fdc8ea88048fef208c4608821074a1fdc40548c18c3e23323fbc7e507e220141b5845f1182110c0ae901d0fed2306460881f0b2218b4388881d240a41dc3fb48c18c423fea00cc58d08160c34007400d842a086c14b400ba462103a004c00d001600240038019209922b601a80d91e95229e06d914c90b3093442c486588ba229c22c91d110c911061b4891d08a21102453c4591eb9224610491f2911f1144802449f8a72127a42ec1b3010d179e2d0842f0c4216dc2f3480181de0fb23eac35b07d917de1fc85f68fa30c9c2308e9c8e0711944cf87028f9f48b48c2449f8b2e127a3e4c03103760e4419147c38dea48423b7d0f104fa199c32a8730807b00f43b747bb807a481a2fbc03d0bed1ede01e89848f5f00f492d47ab807a47923d3c03d23811e9601e8ede82c300f40b04271807a09c23cdc03d1ebd1e6601e8f2e8f1f00f476e478d807a3f8227dc03d09f51dfe01e8f508eeb00f47c44771807a3afa374c03d0dd10dc601e837084b300f412c4761807a3c8a3adc03d1dd91d5601e8eea806700f40194087807a021a3a8c13b01950dd63a883751c420e1c709437587160dd23a8cb33165e0e1459647498f4a1e643c683b10f811d1e11586628e8b2d141158dca8a77161c29d800e8cf700f433d83da83e3156c2a981f08e833a5c0d4819719390b7e09d841b07520b7a00cc037003119b6026866c8d23066434840f581ae03d2331c0390cc51cfe2c9899a8cbf013432f429987a20a6239dc5f91e79140e30985028e6714848ee43bb8aba0eea1d8c551076112f62c884bc8e6304d47f8463f81fa439a1bdc0e90c7d028e1bd80a28e5f07d48b3446988d225a21edc5af07b5047e2d7811e8e5b16bc853472b8b5e415a225c5c108951bce2d786f284ff165413f472785da47aa001c13b0005199601d86648aef15dc8554043870e191c32180a9000e004c021466d81be19b238fc71f1b6a06bc5d9471f8336065c60147179b0e0bbc71d45278a4e0b42084c2b10552)) (q (ReplayFast.packedGroup 6 0x4dc115866093cb0f941f3815b07c202dc15d801a9327246464e81ab17650ece08e83e507c23b5c1f3800905120a1414582dd025616bc1398feb081a0fd41fb8323092e12bc28e84cb132605fc4f283b3006e2804501805f13f5280e4f3811b0caa199c00a8205140601e41a88b1b00ca351a501caff190e08ac0e64a0181ba280a1d9c3b3059e30846038c2b15da30bc100822b039a01241a8813b01b2408a4f2c04f0132096450681bc8767279406e8a010766282c1028a17009206445b78adb16e20d4401a84190865282e609819116e5264e004811d07ce0f947f584cb05120a2c2d7812b081a0f841fa8323095e146c28a849720f20e941398175016e40bc04489931432279c08d86550cce286c1028a0b01a6093c0e68b9e9417282c1d98546943b2eac5bc910f173d286e6848c9b033a2ec250cc0dd027a046c12682510c9e19543258667017607345c8818916f5264e4c98c31182e11cc2e6499387ca0f9c4c9912b141b0af43ad4993879a11cc4c9412f81f604ba1f4c4e700c904761f4811d06c211e423683ed01d21c7a00acd4919362c840fe822b002a01e208ec11d07d20024144828b05ba04ac13990971fd610341fa83f706b63f243ea8323019a03a4077849702fe280450189e7023619545058d4919362c8411581ca9417279c01b8205023e36544fc8c90940704f408d824d04a219540b486450cce02240e680a7160206445704a01879e280410289e1140628342398c1518e2318c5058c36941b27944f08205142e2834636819916dd28360248a0d006a1d44219841918bd285e608819916c528365778af315d6282e01c8750823b0fa40048289050a04ac028814d14160d8423c846d07da01f414f82a10de20472505c14d13ff44247f543e980120a2414583cf025616bc13983830e160fac1f489ff0996282c211847902b61d6c184885d141a284406c8b22942334fc5088d9d193a28561a28078942334fc4e08d491642354c0db9178941b037409e8a110236093432a8b610c8a3fe242ec85d18610c267e483330612104a42ec0dd18ee318c60a8c3710ba30f41a281370e8d282e00483eb07d204ac4ff84cb0e160e0c2d78289051609cc46d8a0b04a600dc50682051422279c08d8655023e3654648910f1a8528461028037027a046c126865506fe191408f84e71ff201e45834a0d9422352464d8d9b1b5207f45064a11827a046c12682510caa19147fc8a0f96ae2d2c5868a0d868601e2505ca0b01ba03645764a0b9402278410283cf05e2280a504c0350ea1281600d816894070b3c3918c07184e1d460248750940330bc6098c6f15f6318461a80dd13ca012401a8343083607f421949ff87d20fac0048289050a0a2c09585af01660e54206841308f2056c236875b0e3e031e02780c723e209624feccfb032230124fdc06100ae27a24fcc35100f127de0cc819119ed27ce3cc80330372492a4f6c199032230424f5c08b0332064458549e993ce046c32a8f4b115a034c56f49e7828204d464a49e5826e051460749e186a20d1462e467b82d2433c12c867a93bf3bc46d48d9b068627024c9cc1503222dd24b7cbb101a62702144c12b00120a2435e818501e6055c23d89c520f23fac206858b06b61d6c1584719849a1c6235ec0f302ae11ec0958feb081a162c1ad924b042619a600d91288513002414481e302b604ac0c380ef06c21d6c23684cb0cd21af4102824d04a625bc6c38d55193a1dbc03c8d4b068a084c3db8d9c92df0bdc48dccd9101f065473c46bd9b6e0bdc73d466982560a2461882f718b1132e15d8072851311e40f1c12b030e060404991290819047e0268668801316bc095853b0d7a047c2af8249101e39247278a910012271c23b858b0afa264c7fa88cb02de330c0d08d22801304ac08f855f0d7a313c5488e4f040a09241398d711bee04f408d864f0caa18ec3228667049a0bdc71b896f167e00247fc80a712360e2c0088351068a138471e841503c6391c72083fd1b8a378437e84cb051125be171812b0b5e05d4691818b031e2f544c9850308de189483c85e8901f16bc095853b0d7a047c407847f08f611d454d8c5320f2394c72c88cb06a23334454c0fb0832442a407c6bd101e0bc46bd480f8d7a047c4b789df025616bc102827308f211cc84b90790bd209344f089e5101e35cc40bc14106a2046c48d8655000e22a2407c009027a246c1a884ed1ca2203c22e881693cb0bc461249e185e22c524efc0dd01b22c524b7c96f02ea276c6bd8d2703162f6c81783e12079276e171812b0b5e11e483c8feb0b06162c1fa89df052d25be09589db030d1c962af824916aa39b433c87f68d7b1c9435e813f04e6046c32a8645023e157c12489e513ce27a45aa80d912de05bc4f087f692df157c4b749e9827e09cc08d86590d5e458432a86450abe271c23e858b169e3fd406c816f13c234ba4f3c11f0d7a1c944f2855f02f63fd42c589c712dd279609f82730236196435791610caa191423f847b1fd6162c7fa817b02de2d6469c80d913c3093487549dd869601e2472c4e703991c9635e813f04e6046c32c86830d5e195432282f9023e08142af812b22c227746cf88e51b4210bc237891913c20b8c4f186251632036439283fd1dea362445680072261278e0ba8d030872114c1c1902f034a2ea24f0c55f05e6) (ReplayFast.packedGroup 6 0x1e4890866386823a5220ac3e901c2320c67780fd19c2013420a43e980aa0d4c0434315839a04ac60989d118390a2600880c7001204ac1398d3318d203f408c86550c8a0a245a980d90cf243ac735822b0516374a144c253018e002400a81cd19d605ec075815708fa04ac6348feb20f21034751858b24960a2403c81f71bda06e63ad81b9063e40da144c33d06861d6c8958e8e839b11f4057c15713fd0046004801502ae031c095816f02da0044057855f040a31ac5aa8e6d01b208b44e28ced00f21fe419e834509ce022c748806517ee01546ea80e50426021a057c27316c231dc06c8eb11d6e39ec1c4822d015e190c3298731138a33ea008c01508fa0734008855f002a27140b6816f018e04ac7f59079081a0fd41fb8253040a09cc14482f720b201e432a8351068a19145a78e89014e0154895808913e50bde672881716110a26102828900f20d44733822d169d0a26584822d19a1073600882050abe00544e2816d02de031c124812b18aa2bd4116847d025605b457a8035181a206c0b78feb20f2103463283f507ee0d448c68643014e0224144912b0cc5004600a847d0012031c00a801101c207344e2816d02de04ac1398feb13260fd41fb86550c8a0bdc02480fb062a0fa45ab841584a244821f4c0e10ff202bc044838907aa0a2403c81f71be90c56070824b22422d5c1168e7085ef038466b8b0d045a25ba008c1cd02da05bc0ab812b0b5e09cc5a98e6b1d52271406c822d19d641643fc86550112004404586450cce10545fa80af1ba6013c072838b0426021c73f833d00160c5403c83f713e607dc6f641cd82da05bc124812b10362bec6398c5718d208b41c480af0c861924359869f138a304c23e812b081a31bc09d834d084a0f6420d83a51f92318200ac0c7002a0bc4774411d849a073200ac12b002a05fc00a811d018e04ac17b82f107d2157c6148c9320b21964341846f0d0e24644f18da087d30bc417b8015023a326c684846f034236ca17bc015023a00242ef812b0b5e14ec0c082e3050a18942fa81cb8b5e0a7c150810920a5005608e80c7001204ac17b911d039609cc0c3828b002a157c1028b191852324c6a280d907d201e20e5c009018e047417b911d02561d1c102855f01ba09cc0c3828b08de26e409e811b049a1954322866713b201e40ca84e716a2072c6e849d9961232840538011082926e62af8c0d032a319a3a3c0dd05ee0474063812b04e611bc88e874710ba04f408d824d04a21954322896f00f206541ea8ff916b925be58691a119e92176609819518e91d1e756819519d50bde17b874702ea031c2af82e91afd1d1e0ba8746904f084c925474785d2361217bc175023a031c3a3855f104e11bc17b8cd1032a39a2413c97b00111d1e0ba811d001225ec23782f719ae065473b444986a2420200ac747002a30ba127c25300f1047684b80c700120924095827320f23fac20683f507ee04742af8205089225ec127818705ba1db407b8827141a44ac331803705e23bfc4dc89e88cc727843314827840a0924139833d06a6198c01b82f1192601244f4466390362bd46328c0d1412316a224cfeb07ee04ac20684830892081433182f119263bfc6cf8d0300f24434069841b1752440c6c94663983630a40c48c0c849f05d4049897b051244ac331824f040a037417b8e6713f23342331cc2905ee3152127cc931b263bfc6cf80fb0836442a08ecfeb07ee04ac06390970012093c0c3817f05ba0a2c4bd876d0239093e06387471fd60fdc1fa812b081a41e40048273049e0a2c3438093051244ac4bd89df0cc600dc4c9813d0caa094417b8e6b0cda398a331c2f718ad0b0614585830b5e04ac29d806d00f60b0412c89d90c4a074430a87c88513014c4f9424f818e3fac2c58583025610342d7853b0912120c004924b05c6093c03f831f063615248bb86150511093e7f5812b018e1d1c1fb840d20f2002415e824f026244ac331474781ba03846d2466385e2277a144c2bf0c49093e0958009018e0af43ad80e3053e04761788eff1a9207f44b740c7823a11ec144811d1fd604ac83c840d01e600240ab835b0eb644ac265816f02f606c4142828b079e16bc139847f08ea178c331824f0ebe19543228253040a0d6c3ad912b09a6132c1fa85af0e461d1c02780c707c20c8c257851d037a0964044907a8ebf046c398814119e11d1e1ad87470faa0c8c3af84ae8e8f1c2c3a3822b06fe139426c88268e8f329c5dc819d1a211c8e5878a151699093e1ad875b099609cc4c986550cce1c8c06c824f164a4084594472384e60d6c26589930caa191401b85af0eb644ac1fa8723009e021c0f98747018e0f8419184af0a3a06f412c8089014e08ac6ec40c787da031c1c1808901511d1e5868b5716961d1c3a8472393261954333885d07061c8c19181fd092e0734882822b1651264e08d8731028233ba42ec6550c8a1c8c42e81fd141d217611580ae8e8f2d5c1a18b4a8e472edc652819d1a1d198e33189e10e46305461b8afd187a04ec06c87468cc7304c6378afb186a30ec630813b01b208ac1a186628cc309341bf43e5808e2e0a1d9cb2101b2005208ec11d00120a2414583cf025609cc1f383e50766108c23c815b08da1d6c26589e50cc20bc44c983b704a62842330c3cf1862217406e83b714162bf460a8c37187a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f542aa889322ee05fa08ec0c7023a055c004812b0b5e3fac20982ad0e3206d429e411d825600247f580c720c6125c837800b0b5e09cc209905512b2284c52e8a6f027a07f408d86550cce0472156c009018e41bc2ab824912b207bc294823e8453015475e40c7845210bc063858b001204ac006857d04520d9428282ad02b213160da8087082b092c38c42ad8256031c2c582970012003411483650a0e074425185050b0e15f42c183a30e320964156817f012a02c42628f61010d0ab61b2911d0142131415643a38b0e15f42c1855704960964197c095014205fa18acf7f0b2e3db217bc24d0fd10a2612687de802304ac2d78011082504960358798818f04ac0048229024a031a142c0af205d093e7428e9d18063abc5af82ff1351092e2ab91f6824b04ac2d7842f002b41542094011a0aa031a005c009049204ac2d780110016177410d801505c60b741428625024a0d94837815b08fa11e4773806502fe03dc1fb83f30ed9049609580090016177400a82e30c4a0a1414582dd0436004484b8feb081a41e41f7835f1d9a467c76a84a104961fac127812502fe06d4032424f82ba09343f487dd0fc61644220424b8aa626b42d7812b0a7617d40f5889304b204940bf8161836a006a00ac011025601d40048015001501d623e8186802b1774089400b8022002426b8249025616bc4ea82e304520d942ed862508fa11e423785f50a7605fc00580750b160a5c00680150a0a128c0e889ad0aa6028412c407593aa0b8c00482290bb604ac2d7853b0e5a1892005c5af02560b8c29d86250bea49142ad800b0b1615f41f98297001a224c251850680170b8c312855b0b5e04ac29d85f5248a002c20982970afe099c1328075041e224c0b08f450a5617b2107c4a10a9101d62d68fdd062e141c0e38169041e026403a42419852063460d422993aa0b8c00484d7049204ac83c8feb081a162c1fa83f706be0a5c00684a91df2075c28081bb002a155c12083a32206411c2418f0b0559004600480110bba08a41718625045641bc2378f5c845717d42d7812b0a7605ec10d8feb081a0d7c766919f135a154c84f84a122ee025407782590906493c2338fc8845300240608010839b01fc03580b1233e074412c41b981a62ea2060c5dd0256044c831906f0182002c0e8857d08f211f4343809304b201ac8fb87750a423cfa060c12b0b5e492c0608ed50b16099420989c706320604049803300d61dd2089c12b1fd610342c590552495031e1308296815f099c2c580b30efd019628289ad010d0046004812b0b5e0044171853b04c20a5c006800b0b06019420683650bb6189428385050aa6074425189ad012a0962032c00d052e135c254835f03ae14043e48557002b1fac3798660802300240958ff50522162c005c12b0b5e3fac20985db20a90026124812b04e60024063801100ca1fdc00580150abe31ac5aa80fd01b2046432a86450e4a43ac1458766802b09cc5b08c7701b203f408c86550c8a43ac33c822b1bb20a2c73d400b818e004412480650fee002400a8157025609cc0bd80eb0372157c1028c6b006e03f408c86550cce02bc67681350226002c10987b70e8e3a42005ce6d18d616bc925800b1ba9044e0dc855f025601940638c6b015e33b40248037040a004412487f704e63a941a88253022502be13981b90abe04ac03280c718d6004412487f701fa046432a8667002a05ec075800900a202bc0e682131336272c7f78e910afa0a7c6f784d324bd07367368c6b049e37520dcc01501d605ec0638011049201943fb800902ae04ac1398c7701fa046432a86670d1e06e40e68eb101c23adc67d822904261edc74f83410c9a01e474381f706ba092a114ce7b18ee16bc9258dd90017162c11490f10016092e3ad8dee839b06e4139812b018e019463b801104921fdc07e81190caa1a3c333801501d605ec0048051039a3adc1258289042645644cd835d1d3e193474342899cf631dc6ec824f845243c414f8dee84970cf426541cd818e019475841b984e604ac063806518ee004412487f701fa046432c86af002a03ac0bd800902ae3fac206858b2496084c1f481b91d623acc74f8cfb02820d3419741b9802a0c547f54065839a06e400a80090022031c0958273030a0a2c4e3831508fa08142af824b0512093c1a884e7169e01946e7428980920814124881b18362bd46328c33006a0d4409d822b0f85092e1028c0d1612328406c822b05ed073600a847d0256005400481cd01d605ec0dc82050abe00440ab80c71fd610342c5924b04260fa41258289006e04d482c8655082a3a243a3c253023d105682c86590d5e04d41a88477084a106c20c8e8c851304ac60d84770342319a125c009002a055c075812b081a05ec7f5858b2496084c1f482050abe00440638c0d18fe339466d803702820d44839804d0ca23f620dcc1b9051200540048011025609cc0c2828b138e0c5423e80e1082a264c32a86450e8e1fe403c81fd0496343c9088b248ff30d341ea8b57114e34da3a3c9cf161a08ac652441581c22bec6398c13186a31bc1c4804903fa08ac09d834d0ded0c561fb8f0a8373005423e8009002a00441448315039a03ac0bd80e102ae04ac7f5840d0b16492c10983e9082a1d1c03381f70ff206e46f847f981f611dc885841b08323a6a3a3c0fb0092) (q (ReplayFast.packedGroup 6 0x4ac84b80090c4a086c0bf876d02560024008809f1fd6162c0e682e30c4a086c0bf81e305ba0b4c0f9808107ee0fd42c1840d212e16bc29d813102d2093c24182bb079e189414b81d3072602842a5855b05be214a127c47308ce3f2412782ad988e310c57883890581093e1278eff174632248168078849f17ec5e78bc915c611245be421b8256103410d8503012244a4241421b9fd6162c0e681750256078c04083f70262090a0f1c211042e0a5a0e6c12b104e3fd204fc1cd013e3fac1fb812b081a425c004848903c6002c16e817f22323f0c3b680bc839b027c7f583f7212e0044004812b04e607340c3817f05ba13fc3b681331c52313471a80bd06a2046c0a686591f1e435a0e6c12b081a00240e6817509fe07c624491290122028a0e6c07b1fd6162c0088009025609cc0f18ff524961dd40a68401070635a47148c4d1c6a389c05e83510ebe194c843409f9fd60fdc095840d212e004400481cd05c60b74312821b057a093c0bf876d02560024008840d1fd60fdc0e682e30c4a086c15e824f02fe0b741fa858b0b0641e484b85af0a7604c40b4809f03e2120c07b8615088a006c18f831b0a9107c600f80290c4a16bc239835b0f4a006c19180cd03e20a2c78e84ae83e316bc14b8393112607c415684a30bf62df4261c1951799128e01b89bb1ac232246b38d571aca279c20c8952859f31245b483ad1881093e0ba800b090604c4127400b86b6002a15ec2dd025610341868feb07ee162c83c90970b5e09cc88c825d01ce120c03f80cd01da04c4233817f11b605a4907808905560a2c15e8eff059e128c4f3811b0c9e195432584c3143a2ec2261c0bb03521b4c36742bd857a04f408d8655032e064c5bd8b8b0cbe2e0a15ec19716e62dbc5b389ab16c6278401c82bc8957046c32f8654894730bc6108c2b180e309c15ec2010ea1086e15e821a865f2e8c64481ab1ac90b7e29985670dda18ac7bf92050b22243a160cc451886206c6048b6905be310210dc12b0022073410d817f00da020c171862505ba3fac1fb83f50b16160c83c840d212e16bc29d829705820c8c25581d1006602840f886f085831c2c0eb802902d10ab68d58c3e843713fc1718625002200240ba821b029a0ab48178242855b13fc312812b081a00241ca8483049f140c121c98d1045086e03d8feb0b16160c095840d0b5e14ec4ed8297090618541548ef90e1626920e6cfeb0b1604ac20681870302492c04981cd0456086c03f831b0ee908ae095802300d640dc385877484370fd40438259016a074419141cd825606040c380931fd6162c9258ff503c6103404182c10905004600682bf0021044e8828dde802300342178010812b345468d8d131832346463d8b11009607e407d9246802b06cc0da8086802304ac006840d1fd6162c14b84a91df241a2006c00d002a055c008857d0b06025412b812b036a044c0b784c3081a090c29e4113801a00540ab821b036a1d542d7812b0a7600442c58583039607342be809504ae002408983fd08f6130c238816d21922f4465e81ab049d073610d8157025606d423e840d02260d7c17180650c4900560e6800d002a0a2c095822b0022025412b800904e60ab483183fd092e35a46268dc3027a046c32a86670d1e385c88283111bbe131c70e42ad85ba04ac11583f504361034244835f2106141c84f82ac839b04ac00681cd0457086c8378ecd0819073600a82e30c4a154c0e6846f1d75073600a82e30c4a154c16e801107e615f42c1800d043616bc095853b081a08ac1af817f0a0e128444940c18ad614242b440158022162c04a8257001a086c09580090226492c0c3836502b603040e684cb02c2021a008c09504ae00342d7812b0a7600247f5906320de1a5c39689590c4a2a2a006c0950b5e04ac29d800904e6005417182570022160c2c5857d07ea0fdc006829720aa10341b285070a0a125c25181d1065e05bc261c5af025614ec004847108fa10564658228865f10543128e07189a385c09f811b0caa1a3c1888e1d00aa130c1974415935a154c197c32f00650f9e430886910e20ec444043a38a66164453f41eb9c0e0bbc6b44161809e02f65e88d69032232f204ac12b0b5e02541b283e70b1615f41fe800d0a0e14142ab824b02c212d414b81eb0a3a056c12c8087017a07bc12341618afa092c095858b001a0d9425181d1074609640ac816087cf02541b285af025614ec139841320aa00448cf86e3092e1a5c25b872d12b207bc3128a7b20b629ba114cd21197a031e0d08e3281472f446b4818b1a41005609585af1fea0a442c58014812b16bc095853b1fd610342c1858b07ea0d7c82a800d0a0e141411484a103d6155c12c80950142028c8cd4009818e0afc004411d849a1f8a005c0ef0cd1002600480c7043604742be83e706ca41bc0ad84c5023a0f9c1fe8009018e418c0ad836520de15f410d800b049204ac2d784d30516105425a80870a3a468c12c80b102fe026407b846d0e3d134e08e83e70012031c831815b06ca41bc2c5821b0256492c0c384a303a207341d180650e96021a1f3c11d0afa0024063821b0256103476683e702ae10540da8ec287cf04ac2068009018e0d7c8cf84a10226427c16e821b1d9a047400582ad825610341f985870afa160c2d7848509120ab407783e702fe11ac2a98892855b) (ReplayFast.packedGroup 6 0x10520f1cc1918120684624416196222cd40d08b02824b04ac05181e2815f02bc13081cc815f07cc04e803d002216bc095853b001209cc0b780af1fd6103483c85830b160fd40f188cb022604943fb8c4d01fa046432a8645045504960f981e3022602141398477050a049407e81190caa19140e783830646074c15d82968227058457840af807a05bc04e801102560024139847d08e202bc089422b97a2389c8b58e2e815f07cc2d7853b04e6084410b820b03c616142bf858b1196104c8958969045602bc07e81190c9e192c1548b8d0342300a154d03f034a3372115cb5515d22d8406a872282271fdc6268e2717a22ce471780fd138645aa057cd111a4e34b469e80af0225073e8b488a7178d05865718b37165e2c0c06a8444824b2e4c68f8c7b1a322c440678444822704fc25540af819e036c5cb409d807a05ec04e86bd1fea028e23d858b1fd50276048803d01d605ec008812b0366028c7f5840d0b160272051c03d03662134075816d0012027e23e8471085a021c0288228813b026418f831b211240da04cc0870036008c05b870b206d024601e80eb02da05ec0088009025616bc139808500de07342c580af0826102424b81d30522083410b89c70fee313407e81190caa199c089403d8022002409585af04e6027c01e808503e602440c3817f05c6027404c911d014605848c48479039e08ac0928037027a046c32a82a901ae0b040ca8cbb023e32c2160ce31023e386a154cb03032a2cd2115c3b70611073e0048d6882c3004401e812b0122061c171809d02fe0264051809f223a07cc00480e302c2073c626416181c604ac0bf911d08de0584261819b032632e2071c0e301ae037c59740e39626036c6af40a380de16bc095853b04ae08440f185850b16099c3bf8799082612cc181854904750276095809102fe027c88e809f0012027423c853d08da038a04ec12b0122061c01e8011001208ac200809d03e609cc05181cf895e130a051c09d042e112204ec09d039e028a115c03d03e6027c0088009025611bc115821704360b040b0422b813e11bc09582a904550b0607b84c28553024404f846f002209cc16f809d039e246464981ab175107c63678ba8839f036c06a8ade81472c640678ba8813b035c06f80d115c9024601e807d00de021409585af014602440f8809d055244a420982590996073c14b42a9825600f405181f103c640bc1c184d302ea027c008800904e60aa43fb8c4d01fa04643298d691c6a389c1a79086855304ac26982e3085e189415d829704120aa210ec2ef1bf9043e21c8452813b04ac01e80a303e240bc04884d302ea01f403785af0a76043c0e78297041a06f428e85290a46087404e410f84b2104c0878966814700f42698175013e14f400480a305c602042d7812b0a7610bc15d82c08a7b00f4095850984c2078a281cd0b1766067464e450196ca30b40d28c1689a701f4037812b039a02bc3ba44c59c4a047c70c44c39abe359c6448445869e01e216fc0bb05be2c7c5d691c9027e046c32a864522d6324c0d58da281ef03dc0c884c281ef2df40cc8cb881cf0bbc70240bd85de32b201ec12b017a061c16e82e302fe027c0088009085a10c407b804f223a00f404380cd01ce11146268d69095f09cc09e811b0caa04f47138e35167232f41a78049210208841038dc30516381a222c12b085e061c171846f0c4a17d4095818702fe16fc04c804f05ba16bc095853b021605a41f985f7088d058661181259892065460440f7886210b4092844501ee021c0288161085a10c407b801d003610bc31285af0a7623040b444a398462da40cc8c48888b10bc139825704ba03341e9911d0802112414582a3088a32746db8da71a9604d407d834f15551116151813d023627f432a8645088a0d3c1108b27177245ac6eb44498546112464e8db71b4e35ec09a80fb040e0d3c31c4449854600dc09e811b216627f432a82071e960d3c222cbf7032233b2200cb751862064460a43d388de474431242df806e2e945d48b79176204fc0248731040e0d3c7f140bb806e04f408d91c90c9e195432580bb05be10040ca8ae717fa0f4c600440195ba2e1c5c583d38712081c1a7868a85bf2e140ca8bf28177011c4fb89eb0332064410380bb19d20f4c7a5422ba38e27b45b1819516e1072e0a181371815049623c846d2232038e6b48bd1033238ca05ec6db013e0044004842d0862038c09281cb017a05d405140bd8012004404f8125039610c421680e30db604ac0c0911d0179072e217843104c210b407186db0b5e04ac29d846f04560b8c0ba86250bea072c15e422b88de10bc2188261085a16bc095853b0456021c05a82df0c4a1cb48d9839387ee0fcc8db42df84c204ac92585af02ca40dc77c8031246a15f4158812b223a0602092c09f085a10c4071842f0db600442d7812b0a76002409282e302ea028c160c46f05821892071c04f01c6021a160c265057b1734411428598322da40d28c4884cb17d409885bf1e0d0496095818101260492127c0d117ed086e816902b178d07c60278284824b04ac2d782911fea162c132841303ae1c2c18c81250ee9027e00885a3013d044e0898dc2813f04ac7f5858b013e078c0e68081081a002410d8489090a07c40bf91891f8602f20f8c17503e1086e7f5858b013e073416e82e307ee))) (q (ReplayFast.packedGroup 6 0x44a058c40307fa101421780b108de187c186800f00060b3c0c981cb0f4e0bc405e41cba05e000c0ba81cd01db472417c8242816f04f40e540b188060d741fe8405085e03b423c846f0c3e0c340078003059e0ad405b807d00d602c43188507055a3b9a05bd02f016e024c2a342cfa1ba16fc80082e50ee90ad681780f504923c047ae86fd037306e46c98c93185228546d242ad86321eaa0dcc55f056903d607081b881db0d74202842f000603d40f9843108f20b0c03180ed055a355c82a81ff1a81018e0f9806500c50ab602f8d670226448c77740f5880610142178003055a10c423c861f01ea308c6448d5f0986416403c9055227219541a08d411aae199c6ae827b02921bf424b84c7220a353207ac0ed01e90ab623c8403080a187c15680cd000603d607a87748583191c160803a855308140fe82030552371a14bc55f168100f62af8e3e807700ec31b8643071644c40098fbe800f00f40248007160632cc65d8125195d00f614b803c836b050c1ba82cf0076191c7df8643002606d40548b2e836b050c02181b516210b3e59686291a2d02765898d5b1912363c04e8d5e8583190c33842bb85520a2a15ac9c10682366a157c3cf01b6130a156d02f04350aa60f990d1136d0a5e1a3834f1c290a2e0ff82071b81099e1798d7c849f308c2af8c2e848f355c2af8d78846f0bd417c8e088457357c7808c93185236946a2827b22fe1954129824d0cce239415742298ade0bd47064221998638dc7268e3d1b8a2cfc7248049026e08bc1a5820101ae42d2105ccc3189e393471e8dc507962cfa104c307066503d607a81cc83a704e415a81d283c707fc1038d4883a70f3c1ce8c9715fe326c6438c8f0712126444f40f58a7617d40ba8257205e0b942ad823720160e4436b405b80b60d3c0e9827b199606445ec405b81ea016c0f182091996080464f4209a0b219540c88bd904422ed20f1c1ff040e074e6528191176d03d601b807901ea09ec6638b7f160a45ac02386f481eb01e401b8b0116f6328c1c4804701ea18ca0e7cbdd17ad027e0c98b7e80c707cc031809e839b095c36d82e50ab6082c10f8246836b2c4c0c48b0282c32f44690819d197904fe7e18d20824b0e1c8a980430c8613a47e0411981b6033c5fb4113984635346b381fb098502be06f824e814f0d1c34940a3827e04f409a8c8a813f26cc4d84011988638947088dfd002232ca04ec1390085026627784e909c6263a04acb5523f62fda045d0f5014e022c5f14091809e207200dc01b016d018e0298086807b38941a58e108023081c4ee4009931a065c0c98b768007004401e8003009e16bc095853b0012018c7f5840d20f2160c2c5835b08fe11d400a88cb024a07340b7822880c7004423d803c802300f400180e5009e00442d7812b0a76002404e8113212e3fac20690790b060fdc03185a90366120404888cb1eaa2ce404c8087063e0c6c2a4809521923a4c39d876c812b09cc62682a90caa191404a8b38813309cc004812b0022313415486550c8a3fac2c581cd02de025604f87f680c7044c7f583f70b16160c0959079081a425c04e803d0006039402780110b5e14ec00481b308ee232c0488099010e0fa419e831f00c609bc33d818480c709cc0b7816103c6028c15486550c8a025414581cf229a04640da838900b6018c71682211b7d025613982a90caa191414b8ef9136e025403c81d3229902662d7812b0a763fac2c1907911960fd42c5840d0022002413981f3039a05bc0b081e3055219543228099041a084c89580a3039e453405781d3836a32ca0e7cd0d1a3e31ec8878d1a836b02bc1c48cb6813309cc15486550c8a021414b820903a6025419180a322c502460898feb0b1604ac206803d00060394008817b205e024418d8098823338946de8cb3221e387a051c0db01463462089c03d000603940278159022610b40434113813a000c027803d001204ac048847d08e22ce4089826f030a07343cc826704c60fe40b4411382560024008809d189a00f4139816f0fee03f408c86550c8a027a057c037026a01e41ea84c48147036c65981a11c45027e713914f1c5d027601e800301ca04ac284825c8007027401e812b0146213404f80030f360d6c1b0840c800703cc0088009025609cc23d840d06b602bc0d9847f08ea00541f48053022631146048c4b16d2310461c82cf019e07ec00141138552193c32d8e29197a418470e40af801211fc59c409f807a028c426809d0022002409585af04e6027c0c281b5138a044c0e782ad0552195432c86450d5e0aec0578477045502be0578cb30356388a156c1cf081a31146218c4716d20ab41a6838922d60d4c46d8649074a46fa15dcbc9178e2f3c5be834d028201e4277881e82272bc459b8b2f1662044c154834f028213bc7b441b58256027404f8185007a028c426800900ea271462681b51671073e06780db178d06d611586430ca6416465e40afa2d632dc0d58e2a813f00f4051884d013a16bc095853b001209cc0b781b3036a027c7f5840d20f2160c1f488cb055a0aa432a864502c202bc5c98bc717960e240e740af815e34640ce8cb282c32ce423b81608553416408d8141196902be32a864522d632dc0ce8d1c814700f405782a901460732154c03d015e04942d7812b0a7600240b7847f08f611d47f590790b06) (q (ReplayFast.packedGroup 6 0x347cb81e106ca3ffc0e3807d066600ac062818a801b119c217800703c20d940068219043601f4064901505c9086e46685048433001c23881070417464c0c541e1800e11b423881e084132ce45b0855f16a9078e1058c4c820f078c2d38471015a001c233810702fe40f40c541e184120782105cc770abe31aa0f1c003000e078a104c18d0fed062e281818b173a0644642418b831606245c641e3a0260b920f0cee91ad1074e649819f1a05073676a8f3f22461cca0dec5170a4a0e6a0dcc2ed1ab106d60da8ef681ef0dc44b380f6836b1fc4148403d809200f20a7c2f11c01041e0a78106831f050c3324091843202420add0df078d039e0738266822f0e1c72d41078bea04c42df810681270964049411389ca137c49e40e38bea476c90782091df502f61c2866481470bb41778d64800f11f400340938b5645bc019401d803a2812023c24d0fb1010e45f84e51179001e00180a3000e177c14f814f1e9a17d42118479085a11bc30f90dd22ae0b0c14e85bf23a23aec8ed81f30426445c28a85210a3e0ce47a2905f022e01a41cd80430262447406480f900c6011c120809304a618e409e8919035e2ea2023c943008e0f9c0718379017903de01982590615028e23780a281cf0bbc1758e36813342fc178821c808f40ac04c855f050a0ad409e8639009a011c5e240a381460484848800681c7222c431887b10d61cfc44140a38146113430e8523039e001c001861f223a07840c040bd87ce20dc41988390e7e20d205dcc230bca355a05bd1431ab1028e003830d001e100c0a78264813b242c1cc89908127357c0c68d1880eb16649024063809a012c0238bba800f000c217800700c6056c10982c2805300a40894063800e000c89182a680b70d947a4400788de001a021c1e304863a3c19f8e7e807b01341f2401185e2039a003c0070022000c217815b21ba3d342df91d12366445c064861f01ee1fac3f781b88023000c217815b12f243742df875b056209a4160400780c610bc001807508f23d7427e81cd017a00f4051806308f202f40e68075085e3d7427e809d01c6001c0b98297089a004488b8faf00b5001e031842f1eba000c021821b09fa024c071818f000d028e0318479017a073403a842f1eba13f400182bd007b06f41548043007a08dc110404389fa06d201ec0e3008608a401e87451681010e071834f0abe0bbc021409d89fa000c11582af014602746c78173041602ec2af8247059e2c840e980b6817b073403a842f1eba13f423c8063080a1bf405e42bb861a003c8978fca855304dc0a18b05193e33046658805197d0a5e79c8ff702e61132133cd7105ce35fa0dac2a90132099c7024093836a024a021cdfb00862caa133c2a90575063e0f1818e836b04dc0a18cad0abe332a003c007007a010c14b8b2a800f0be40718007036906f6157809d1b1e099c0de8da484cf3c041838247059e157c02481d304ce00ec59042c18c3e0b92105cd011b1a068464740bb9232340c0d08c92816f0e2c160401180220be4105405b816e016c251855f10b9016e071805b0175038e06e80e2855f038c07080d9163108ae15783030abe08ac6b84309806e00e401a8aee860735246bc8d67185e09ec1d942c5805647320decd7f1b122c644028d44813b3c04071809d1aad063e0de8189031e33da0decc83032a34ea03ac5ab00ea101478e84b483730bc45d340758b5601d425a844d22e101d6031817f00ea187c2168f5d1daa16ac247842f0bea0ff418c86fd057a1c240b1815f058e0b142c686110372083c28286c90a5a01bc0de86e9070106e623c8303017b02f412981b8817b0abc0c980bc8373094417881b886070f4c12b42bd8c3e000c17242af9e02072c6af82af162503de07b832e849f2ec40d48c9a84870d0425f41e389ce13b4270898e8013002412741cf8af21b5a089c02d02d103b628e8f9c814713f40f180991af1024e09b81431985018e237842f0006024c4bc815b21ba1d6c7a691570586476c0f984790612090c19c806302e205d408980031e9a2e0407b4063885e000c049900300c6187c23c815b058601bc2df8f4d0bea0b940518181080e0ffc09080ed01661d842c6826b0c3a0dc428a839a81db0b948178b810579028e8e890ef0a8d024e04980b501da028c8e88fba814705d40e7817502e20e0c00191c9175a2e9c8e382790146046c32c868308ae1fbc79c8257060503b60768309a3a243ba0e6d1d104ad03b600185470c3e03b40e681ce812740bc049421b843606240c78ce8807b00f46fd43079912322c1798c8c859f358c2af8dae81270b3c0ba81cf059e05d404991c9174e0c0e179832e85bf06645bb42cf812603b42a342b599fa2e8c0d28d64855b1b3c5c242438ab20f241e28377066d024e0018092843734c40ca8c7e8127360c049861f039a073c2a3406388de018a058c0dd0435018e0588317016602d41ae842f0006018c0ad824280c702c40318395016a3d7437e82ad001205d40e742ada1da40f2031c46f00c5093e4c68b8f035231e20e5c24f1851018e058831701660e5405a832106ba101421780030862187c7ae86fd09fa090c03190ed207a072c8e491c7174e46cc13c87ef1131090e161875b0b7e0ac403787aa8397000c0ba81cd0a0203d40dc84c281eb03d410d41138226094c10d41138372) (ReplayFast.packedGroup 6 0x19bc5294101809e01541e3800f061a06f42518453158a27c41c284dd0eed017600c804f00aa0f1c02884ab159e281c110878280331604080829300ba11e400c405d82020a4c2ba85170c1e003c1868587091e124c0de80b908de040c02e8113060e05f491a405d8946124424784fd001e0c3455781bd0a3e149452c8ac500ba056c86f83c282b712442498285001e0e142518491091e13f42434103852611bc007830d037a128c248848f0aea13f428b860f0b0e124c5608acf15a2044c1c389cd205e27bc0ad83ab02063ccc0ed92348207128c247849112be258c26f8960820302e417c847914b60cac25780b905f2003c18685250a2e124424981031e520cd408183eb001e0c34080838308f211b42928587088e0d842478491015a10c42ea87a503e6063c871875b15ae29e45218a6d0965040e23c846d0a4a161c1b0800f091e124c2ba9235096a0e2c4e988010206080225ac4a3022648820c7c05d001e2af40c78a98895f02e417c847915a50be605c8491092623dc19582f9001e0c340de84af14b2294c1c28113894612442478113127e43f44a344af86560be4007830d037a02e42c3848f092615d425792350862017400784b5060e0e142ea8a3d031244f451144b58a4a147c1e18587088e003c1868aaf037a128c2478491090e2b145618113126224b422d893a890f128c007848f0922121c0898abb15aa0bfc899863d061d12ce21c897e895f017419582f9001e02e423782cf001e0c3455781bd0946123c2488ad9158e044c243c4a3001e123c2488385092a24fc4a386ab21fa1a3483f8aba8657128c84c42f9817212442498a5700ba0be4255848711ee2b3c292851f156e0f0c56083a715a20cac251800d0c490cae00782ff0946123c442832b09b62582255c46f15a50be6251848f09222aa41b28a85225a0be454a4495870a0f7a167c385158d0a3e007830d091e124453682ce83b7123c24a828f03b5128e21780b889331fbc3fe889888af15743e7445380e201bc91d43dda32a41d48cb425984b2103a1bcc37913690d2e1a58197031a2e720cfc3dd033e064c67f43dd9916063463e43b7876e0aaa195c34106561a641ee444997a635aa222c34f069a198a208c25908210cd67798334828b05040a28c22823f07ec08f4411864216ac208444185ee2212110c221074e0eac5f34235846a131c31844339ac217146b3442989be139443a4421869a10ca023c0471075107e1f9840e882b39bc20d8cd488274364442409d89ae027218ec59f09f20c72205c417083a334a13acf7104e9101e17b909b0cc1100e15882ab12f21d6a04ec70b01390f4e13483d287cb0c9c38783e50e191006217848287ff09d492b90a310950ff613f896487f31be48f7409d813a265a1e9cebd07a6390a1f3ce611cbe106466742758d96165429884e504ea15c21f2c6e10d620f921e5c54507950f962108f1085330c9c14c43d58c5a1c4480243cb86420f2a1e9c12d203d0f2e2d591a4876f46f415843b39ce6336420c8e78875f155c15cc53505710a76193829c803315ec00c439b9efe17fc2a0837e8733137c1d14391879e030212ac21f04a90e062c883f108810dde19084fa85170ddc2c485268403147c46e83cc83fb0a2c1008dc703fa38121bec0371fc618fa1bcc1f90406377a0ddc1bb0e55034e10180d313090dde2d090b906bb09a41ae423586b208d44054201840a08021aec78d05a10d6e9218f2a803315d42c4858700310cde10981d483a70cdc0e94333891e16ac08542e785ce2e920d1c3331a0a068c5d5408f811a023c574410d8eb604321abc35f10150d4e1308ef680570dec015915e8697342c0d18bb285cf068c67f41b985ce06e46b54337831a064c63f4333831a065c5cc432f860a1eca18cc0fb247d0c5e2be840a862b175c2e7858c86171fec16d889485d306445f742e785d20b9c6ab414f8e4e053c6ba4307801e0e2c1c289c88607338c67d84b919550b7e027805507890b3e53c87ac83332eb40cc8cf303222ff214dc29b033e068c5c6429b973a06a46424195859e151c3f2819505bd08061008207136e0a6c6dc42eda0b2193c32d812e8213162c08441c586820712175c0db23410b3e0ae85cc858314e418a42bd868610a215ac5b509810abe23389a0825f04d409742a98b7e4062145c20305150a762a883ae838b036c0e242978a9a107a148cd21034e38ca12dc5fb16fa064c5d14199832a06645c341eb84b607aa142c3570669099e66f8cf7097232a2061c0db018508de2d590848147028c70182f11aed044e089823684cb41140a4421984321a7211fc5150a3a08fa10cc2191041094e7348e4b05ea368a108c24d0fc106d610881b4848f0df48a44243870a0e2458b82ef16790906298853706fd06d60da81dc846f25244a0422184423a2a115c97519ce3372114c0d501c22f4206cc0d901b6389a006c007001a186a110c3ad17e108766b38cbb03222f3a10dc22f070e373210cc389070a2c5a0e3d1cb1b0d003600681c7000e119c7fd8fae83c3064c65e41c788e2001c006911d0e81060e06880d715d1041e8c98008818b031471a40f599f632f42af8cec818b377c25c8e1c816302c407a400d801a11c423381810306464c81e8007031501f65fb8d35033a33b2006c00d000e41f2006c107232611c4233842f000e)))) (q (q (ReplayFast.packedGroup 6 0x8fc81e915d0e5e07941678dc303760312015c001197a25ec00ace07002a41cc6908313023609e40b78e0e802b0c4c70380151672196435791611c6a19543338001197a052c075802b01120d8c3cd880b03e608546ef8dc3009609ec8829101092e385c1ca8408811300ac0008cbd1c0e005459c86590d5e458471a86550d5a00dc2118a8b1c4e12041a689c51e163484017808905463d2c1bc8973094e0a940c740899c5e40f48ae817b074a387470783d9009a26fc1be83831c2e44944b9402b9c0e005459c80eb000232f40a58e2f0cb21abc8b08e350d06193c31d811108462714690802b1c4e1204114915d1c3a3c2c0bd89bf005a0d4c70b918306ae370c3978dde805738bc23a8e33021e0e0c81781a517a1005632c86af22c21a0c32a86670c8a004c00a806101ae033c2128d6917a211d40158e33082e387200ace3506c638bc0528001197a07846b4814b08ea03cc3cd8015101638cc10a8d211bbe10e46e1810f21d6115413d9105071608bc160401586c6052c079879b101608546ef8dc304f640840b783288027195432284231c5e000465e8e2709120e240a588a7027d0006189837b002a313400080d9012900061bd80011c5e031c7148481002a313404b80131c2e389c1a681511a42022470e80a702ee2ce401a808d038a02a45e886430c92013c07286b3231a1a7c15e81f307be13bc7618e34814f0e2404a408986f6000471780c70902389c09680a702c20efc8ae921d167202248a840a786f6000471780c71c52120400a8c4d012e389c1a6813b0381004e713834d027604b486d842500260bfc0b086b91c3a45743208b3901b244c204bce27069a04ec690841b1c3a05dc59c80d9011a0e2405486490d3e05641ec83df1c2e0e94053809705fa460471a409582ee2ce200ac0011a4238bc09a80ff06f6389c08a86550c8a031c7148481069a442c20d8e1d02b2385c1c288a7167203ac8ae8229002a02520acd103033a2f42063c0011a4211c40634001800205ac62640019c5e0dec713800117a204d407d83b480030dec713816d1d262ce41d2816b01b2313409a80fb000238741a08e2f07120f649048114800303940b58c4d01f604d41bd816d16723a4c1cc80011c2e01241df82eb01b2389c24081590f6e04540f982650caa3d2c1a78e3485d72ce471383831c5e045432a865902de19143418e0f0d6e0baa000c16b189a03ec09a837b1c4e0f0c0b68b39000238ba1e1c3a51d262f4471783b5876a0eee824916a86f711d423d8e331c520dec70b834907750ed60b68b3886f711d4719847b1c522a2c1e18301078e31340d088a91a420d4471a9083076a02840d5837b17a10f1e1e1830122be2f440b5819d1a410f0e23a8e3308f638a470e8343077722a462681a102d63482189cd6903c30c4c0f04399806e00d4626817116710dd6180904086270c4c098814d036207aa189c105031a348208cd1931899005603680810106005204ac13501f601e408a81f30caa19643aa83e90d1e1abc71a8e17062613ac7b3408b8232025408c808a85d30f1c66242db8cfe2e2215fc2e919c90a06001888484a71e2c3cb83b10f45091662f8af918ce07145b8424388ca0b14020421989be136448741498a9a0e6208bc937029224d430f811682932364498893704320524499421980062274835870d0d96086415b91ef125e00fc42b4219926e16442cc8933113a0afc2f341498c42045e7fd885681cf166476982db050102fe2a085fe80bb0f9c30f805d017e0b8449040bf80ba0f9c30f89211d8a1474768405d87ce187c02e87ff24261fb202ec00307ce187c23e846f08f210b4218842f0846017402c889b124a23fc15b859504fe16cc8d485cb12260a5438086cd01ce23cc2aa811709ee021c42a80bf22e60f240f783ba822f170478c40e7849a14dc92a91ed2146238a02ec24d00060b8438a917b1d8a48f41fc805d07d60f441228e231e9a094a02ec51b0a2a1d941e1902f029208641ba8f4d1be6039c59d824300ba045a1fcc8a5128a09fc4a743eb91620ff44b643e78b4e181c30582e10b523e5c21785150c3224844898925113609fc3ff43db8a2a150c30286d524950f5e11480db21de2ce21e6c3cd21fa21fc2728880879b21e42148876878f106c20c8e44877b0b747f2411d823a21ba1b0c8590fb90c561f3840b08290a762da829c801f003c18a4335801e432a196c00f22890cae00788ca860f003c8bb42f9801e19f2167c00f07790a5e00791368527003c4ca428f801e224a050c00f01410a160078f40800b003c002423b801e0f6a10dc00f0475042e007810a8403003c39641db801e42e20e6c00f20bd06f600786e6831f003c783415b85fe0cb2092c00f2181044e2c892290e1a1b2c38786cd0a6617f425e8297238647bc02581f707ae044a084c3f90b620422089c147084104262a692228207137c414410191e60f4447140b98afa0422056cfa70399025e1a3812480bb0e2410d40198a8a1eba007c019001e025c02e80ad0171017602e80b8812f0064007830d012e06f2056c47d08f60b3c25a405d803211f4569401989460064029805508a6017405c8479015a04041c18a5b0c6a063c871828e8203017400c80b90a3e01ac02a8525009e11b41e6807107d9017600c800f061a06f405c8051009e01740808113070a) (q (ReplayFast.packedGroup 6 0x1940278055078a031c06581ab00b2013c02a83c5018e11840278055078a0164063806d00d601bc038862100ca033c1d38beb0f2a137c3cb40cf80aa014c02780cf177a12e45f240cb80aa014c027805104ce032c1d683a71709032e02a804f00a2336c1d58b82818f01b4035806f00e2188403289ad00aa01443c287890f16137c00180070f061d3416182b705d2332a02cc79d00b2032c3eb8055021e013c028845b05b602f422887cb00061d7431282d7085e100418a8bf90836031a02cc7a92276059c02c811987e644ec7ee802500e2120c0b58fe6821f013c02a83c50f210436029804f09722efc1d48dea820f01540278e9b18020ea475640ff8b72092a079c5430b4a008c037804b2369033e02a804f1d1e0eb45fa404b8046009403882e30d2e04ac02581cf206d032e311861f00ba013c02a83c50906032c0ec879081971e743e5804f00aa0f143c8806b00aa013c028806f00e202f45fc82db08363a341e880c702ca141c74d855f04ba386a063c0551d1a013c5f4813b02f605e41228b4901f60eea062c5a711d6107a05ec22116d902be12b9007000102a62ca85930006230a053c2570001029629a9257215e477a04ac1070301022e44b844f01160294469809511a90296170860c812b022c04a88b9012f119430d40958116467416988b5012a023e48a845107a9022e3f98885011e022c04b861f11a60b6412686e50e0e3cc405282571c15029644b8f5911720b3445a815d0879025e047844f1d8a1892047c89705c2189404582d311a618043838f31112e3d6445c808f1142245445a408b912e3d6445c808b0c3e234c22880959142023e2278757107a232480e828503d2057c1b8408b8c4a3d6c44b408988621daa02fc1f103260ab2025d17b02ca0c8a01cc3891e4100ae03d8fa2803715cc18b400b801601443a0400b80aa2fb40058be102de2e740288b8d02f22dd40d08c0308ea11c45fb8bfb0682106c886400b80720b6400d800b176600ac0b6806b00de1c6c35a8255043e000438c87208073002c5d9802b003616a40b6806b00de1dcc35a8255043e00de3f580008037002c5d9802b02ee2dd40298bc100a22e34011806f00361dbc04b401b80162ecc015817716ea0b4c0258bdb00da01ac011806f00e20cdc00d8bb91eee09f416c87588057002c5d9805517da014c5e08051171a008c03782a315d200d4015816b173a2ffc04780ff006e2f8c19f82ff071600e418786890c4e06dc04b403995d2002c5d9802b17fe00dc5f1838b02d62e74047804b17b6014c5e08273051a142c5dc4037805604ac0288b8d00162ecc015816b173a03fc0258bdb00aa2fb4036806f014e10145fd841b099100ae57482d300aa2fb40298bc100a22e340118b75006e2ee401580391f02460c3048c05097247843a982d70f8100e60288b8d00a62f045ba80371772008c03781d716ea01445c682730e6219540298bc1006e2ee409a800b176601545f6806f054612a460281fb068a22b44268000805701445c6805317822ba401b800b176601ac037802b04e600e4116825d000100ae0288b8d00a62f0401b8bb900563e0201cc05517da2f8c19f8051171a04d4574804b0e62193c32a86590d2a191434786af011611ec5fd841b07ba109c0ad849d062100de117876e80572f8c0288b8d026a03ec02a8bed002b125c4cf81148017008c037802b012e01445c6813700aa2fb40298bc100da01bc01c81f5006e2f8c02f808916ea005432a800b0cda2fda044c051171a05c4044405f806e2f8c0298bc103ea00e40288b8d026e01545f682a315d2060c117876f16ea029c20280cb17f500de0298bc103ea01445c6813700aa2fb4151833f006e2ba40c1822f0dee0e2c5ff40378362014401b8b7502e2062a01bc051171a01545f6806d00d601bc038801b07061a8a015c05517da01445c6806d00d601bc038812b16ea00ac0c180af0016006c1c186a317c500ae1398051171a04ac5ba87310caa1a3c3288037026e012c5ed805517da014c5e080230546047c602805f17720a1c04a863303ee00040528be30056008c4eb40a58952464204ac05517da01bc4fa833f06862f8c5fd84a90ba6073202fc27300a22e340958b750e6219543338037026e01545f68053178201b403782a303ea06dc8aa81c90cda3d2c574849717ee0cfc8be8be2809701445c6805f012a02940258b74814f0cfc1a18be3080a2fea052c12b012a017c3a74095804601bc1398095012f07545dc409580a22e3413d827716ea2f840bc8173176602260c48b9c80bf01445c6805517da1074601841b17f6014c5e081f902720a8c02f8bf7068211c45ff8bb3015e0c645ba8405017a2f8a02fc051171a01545f6841d1806106c2368bfa80971974097402b892e0c4200ac27d0e61004e06780351ef645aa000c001197a004c09980151c52050489e8c4c802b004c00a8d690286381c0008cbd027a3134545829680270c4c0098e29002b11c40008cbd138a0a42009c001197a046418980150846000465e8051002638cc24089571c6a0d440798001197a2714690910d082e38741aa814d1e1600bc150810c8027000465e8015006e2a2c23a82f91c4e0d340158d2120e603f43278651002618ec59c8f0b005a0a7c6ef804b00be18e48cc81f51c6a1cac6e1405f9bbe2a2c02f83d70452) (ReplayFast.packedGroup 6 0x18e410181ff025e383c6e58e5d002a06d2046c15b1a5203f409f80eb005a38ec0a3814b22ba047c151863903e6081c3aa8e7a804700b471d8e73028e056c694813f0296008c732811f0262464c01780f918b2410473680c3070e3974096812f0c71008e0168e3b1ce6051c1a18035009a008c7a5865502b634a4821919318b1008e0ad8d29011a00b471d813f0296080c103812f1c1e39ec0ac80231cd905a606a816188ea39b20adc9c5027d00b609f8aa705f216bc4e28d291e16464c0168c59053e379c2388e7320e6193c31d872f066e372a0acc9bd1cb9050e88e8d29028306346c3413f9b0e1c5c4bd818d1a5104be71d81ff025e372a09ec0df01ae03447368b4515922f8208fc34d023e04e68208e6c825f38ec0fc82071bce23a473d412d809a0a8c8818e64823f0d0c1a48e6506023972061c0c32085046e1b183e300150466291830682270b9c0c681971729043e7cb837e821309fc4c340c580ba0312037c06f024903064688dbb133100e629a85c921621c0437d850f0ce61b34361823300720302052cffb0c3e18840524107a36e042c0c040ff881e15dc20640f789b6137c48640a5814a043429f855b01fe03dc47a88f90212247414a870f0b7a47444328ebd20ce0ae41988359008103de29f810d01fe4744233846f020e03da086c5990b220a04045410991ea1d8c47c84510225041e92489030196239a07fc8fb24922412052c92311fa1784478891f0a7e241c22d85b306d2000c1e8889909760a548fc80a481ef0a54225919b1d7a15e478a40f3816a002a071c84f000620c442a80e31092213c07b861f10a603cc42383f10be216cc16b906b011e1c3c38688431ee21b2c1ff40e381e6215491288530932119441888470b663b5c7a28fdd108a146c29588431d961c34365925709ae213c06584e5052a212c07185ab063e12b2053c24d014d03de3ed8257003a213a079c85110aa03cc2e3884481e71b7c26b86210e06212442383b1119a0a52021c0430115033e15b88b6819714cc2c8922b064e1b7478981090c561bbc90282f32385031e1a683511d1d02f6218800a800f001c4aa4093800e1042043c00704b101c6003837680df001c1ae406d800e0a2a035c007048d0196003809280b3001c07b4055800e1dc2029c0070c2d0146003866a809f001c340404b800e1eea00cc0070031011600387a48067001c1384025800e446a011c0070f1d0086003878c803f001c1b84013800e00ca005c007010d00260b9841e800f001c0278051001611cc23f800900260662004c0090016001c239801f0012001c3e583e10f22153c005847908e60f3c001875d00423edc3eb859912ba1ca2010c79d08b61f4c3ae805500a21e74036806f05860adc02240138012002c003847300aa014423c879d00da01ac037878100421ea422887d70c46012c3e987cb0eba0b0c12e82b705d2004a010c00700d601c476b83ec803f3f743d440098016001c239806b00aa013c038800908d23f741f6400980160024003847308fe008400f804f00a205a40ca400b804601ac037825d1ff601943a14007800e002c011c7cb00d601bc12e8729003b0934000400b800e007405e80090015007602c8021003e008c0128787001a26b402c8785004a008c00f80210f0e00743c584df00de01c4282878300aa014c0288e9f0dfe106c181401d80b200747fd8734803b002400e8768817b0154027822a803b002400e80bd0e6d0076004801d017b002c7d0401d8b6e1d0c006801d07621ce4232848080fb0b8421d40098b7e0022032c7190001007626b84d90bc6167c39e400b809e002c036806b00aa0144037807108ca007403e83a919c60674696405988ce0b7a004c2690d75001e004800708b2016431086230f961f5c00185330f3a1d7483585990e1e1a9437086cd017a1ee403284d70e161e047c287a908c60a643c84065a0d61c3c36686e10a66153402a8053009e123403240bd8a9a0154029804f122e1364032c74b0f22158c124845680b3001c00484b700b201943e587d7009603cc394875d23761ee2032c4b70c3e119c23287cd0f8e137c3a4405980de002425b800700e2141423b846f009e014479a846708ca01643c5888504a6017c87e83d10f6a1c2c3be405980de12dc03885050042007c01180250b2201643c387a10f2a49441d8877b21fa1c2c3d840598b22153426f805900aa013c0288fb1049e065c5c5841b17d50166862871c80130024003805500a601644d687910aaa40a202cc78508ce1f12004c00700ca1f14310800900b101960378065135a189405e80710a0e01b434b82c3102502f602a805323c101964d680ff0e9501664d68792802701443ae8729056e0934656400988ee1164036806b009e01440378071135a187c23280650f821ef43df879f0bde16cc004836b1f2a0fc40ae8779218e000c38586c70d8a1d4c13a87ac800f01b402a804f00a201bc1e28059135a188406380130f7a1efc001800702321e4c16187530f3e0adc22d804585d23322009c04f00aa0f1402c80c700da01ac03780710c42019402980450196033c083810d17d237a474681fb021e2fe409d8191033a0f04695816d017a004c5a4410f809e01541e28059018e01b4035806f00e2188403280cf020e04345f4847d0d223662067c06d00d601bc02c80710c42))) (q (q (ReplayFast.packedGroup 6 0x15431084d104d216fc08685ff0e1e1c1c3668f310056005401681491e86256a016c055019e004a00ac1171252005449c402b887e110c1b58fed029224aa012c4d100260acc15480170c2a09240139193077a0094023402784d2402c78b802b1f8500960098621056e110200bd003236605bc8e882570c3e004c15980d100aa005a011c0230881004e0098477200605bc8d940238fd600b408e838106c1004e00991d100261c2430f80270046095c00bc0dd023a1fac06e814f0146114422f8361055e0a2442f401380264074013861500263c5c27f80230049004e3108023004e11bc2398615007a119c0248d75174a35c46b980d503520d346458fc32326020c040807b026612c46128013162a0e241dd81c5002e35bc0208d6c8093027c7e1900d032e0bc45e1404186020102009c269232605d405590cf243e1dd400980ec807b009c0118112804f008c01e804908ce009c7d7819e80930344801403da3a2008c80e84671f4601ec012cfc30551008e059862121ba09a4268802301923e8c8054023816618847a780d70c2a11cc26882690b7e43744bc85f51e2e00f416882230596089401180490806054c0bf802501da3f241e58fc68093053414f80cd23b5008e16983370a3a18847a7847308de16fc86e89790c3e17d43718339076e46f417c814d00e6464c031858f026207cc0bf80f9004a03b418680d30346008c02487eb240a1c3c7b88093080d01260588145009218e40e54049832e06345c9403d816618847a780d70c2a3c5c232847308de187c26882690b7e43744bc897b0de2100c10691230266054c20680a1243e1b8c04e82d302ea0c240548fc901620e0c190825b110a00f43f5802d008e017c024810d073616cc1ef870d0d561b2c31b820524ad02860f680138b7e17d47e48fc7241e128425280a1024a042c1828012813b02cc31085bf04d2035c4bd86f1041a077c0ae8f4f0c2a3c5c232847308b2187c26889790bea487c37182d3058e05d404e80a98152096c08e87eb011e00b204ec39d06420272054c36104b5027618682bb0482036c05491af01be17fc04e87eb0439037e38787071ee23cc484d897f12be47144b840a9821a02a206dc44104b5035e0598621200646cc169815d0b7e134413490dd12f21c240ba8fa301ae448c10980730561035e3108f4f1d76152c29085151eba474430f80d701b6037606e81af03362e8a06ecbcd032e359206dc11d05ee1fac2c88533240a1c3c38686cd0d9647bc432843f06c20e7c1d08321079e0f342b040d78c423aec28a89791eba1b8c8e880d38c42221430f883b10fe221c91b8fb310ed03468e884d11f5d02ce05982dd02560c9204fc197013d02ce13185af01663b9c0108f028167485c44880b30c2602e411d40b3a3623c0a02cc0b300b103362ee9138818f046c79f40c3831a0bea055c2d102ea0b22007c5a1066a16ec00785e881230b0c7a6823c811b16a44bc80719f2e3e641ad406788ee11d42f5865704122212030c32f0819010e021841280af482c6c0405584d20152026c81908ba2042024ceff0046111415f403b86e601c421a8fac806f3fec12b8036806b0b9424c8006805f13548c084ce805b084443340258a3a0462011c343018d00562da83e480170c8479f8545219a0112003c01519b2001c0058d87027a203a005c007019a008c739801519b200941d9841b1cca00b45f0869b22ba002a016c023002a00941d98169000d002e0058184800f001c012c01519b2002c1768c58800f008c739801519b2002c62c80fb026a01241d9841b1cca045432a8007224244040308e6c800f005466c800b18b203ec09a81150cb21abc32a86ad004639cc20d8e650766019c21585c3005a361c0038e3b243607e411a8de6800f019c0f98157000e39ec10284ef1c1e03c41f484751cba39b424a8e74800f055c00a8cd90016316407d8135000e0d647368911004a2f845a283bb1ce9008e0118d87005b00540c98cd88047005466c8471035a39e2005c023005e008c0058e6d002a33640d084751cf1002e011801519b200ec694800b01ca06745f0400b8016008c238801519b200ec69481a11cf1002e739834d002a336409d803b1a52008c0a880491cea00b45a280350712036c8a686430c921acc31b869f03e60f7c00584250856106c2778e6506b239ea01dc16b004500be0b58d28805b05dc011c023002a33646c38137009200b473a802f168a015c202846d1cba25dc73683470076428435483d907be06240e383a504a2013469440579b0e005466c848900ae46240c48d2880c30dd472e4057802a071a017c141005d01367d28e0e805f05c469440239b0e246c00ac0150046050a016c0df1cda035c068802d168a02ac5f0401580460054242402d954e037406b80d11c1e2d145f0902f21c20e3c1cb821a8047005473c89c5034e34a200ac13f08e204fc00a8023168a036c0b04023802a00b40118e64805b04fc0a5915d02622f8401780d50271008e0118e5d027e00b471d815b02ee34a462c8e731cea051c4df8160804704fc0168e3b02b600540bb8d2918b203f473980231c1e41cc32c86af029611d473680d522c22f8473d835f0121008e62c805700c2034c0708be11cda09bc1dc921c802b39cc09f8023168a05dc0ad8d2918b203f40168e3b028e0234732804d0686) (ReplayFast.packedGroup 6 0x5cc0b1804b017100c62d081db04d200c403680b90fda05cc0b1804b83d2021a018c7ff0c061fb2017c037000a009c00180370ff500a629f85bf009611940028ec700623f6c19d87df0fc21f443f34021800a008200ec2d9003a0b5c3fa80031055007601b805105b20072006c0051ff6003402b80e2801b0014268800d005e00a41a58741000a25ec7e1900d03d500a600285bf005a233401b8059138a00a40b783b7000e09840284059800a003401b85bf09a200bc2fa829b065616bc01340378b7e00147638f0d04d24674809803702de095c3a0897b03d5015e2df80051e1a3b1c016805704d2404c37881df10ce217c43782b510fd015e00288cc806f00dc7d782d080ab1b34339824d0a2214341b5836d235a3c6c9008f2680a7238c01fc0051ff6038a00ac5e9002a178a01ac90910e63a8416e88bb1032014c38786cd007e260c01a8541203a09a402a9123130e09348e189890b761bc202acea1007e260c16e88bb00aa20644c091bb130d01561fd8ea1203a057c0b1817300c9014e7698034806f087c04d4015802a177c84b4009801200da028c009093101260048f9a80270024009404780122232021c009124d01060048950807b00244d74039801220ba01ac009131500ce00488d6802b00cc2ec85df083e05cc00a4033800a17642ef85d1037a107c088803304be0acc00489270ffe039c44d402f9f06406c244402d800a025a015c003004f002401a40258d9a0e448f340219ff6008200ec0030ff50056149826d04d601aa004c009002a186400a85150a310026004801d004e009400a805d0be6169c7cc848909020b847c6802b036605ec88483f5081a01c404690a9010a0cf40ee884d03fa019c49081e301ea036403c40098b4e00547b7802500ba0024030840e8013017400a860b001210dc0bc8485005a0ee4235402d802a182c0bc81730415007601280150b3a3edc02e80ff00560074244402b802a05e42f9401d802a00b401c802b003a043a015c039079e00bc004802b06d2005428c852f00ba17c4245859b007a16e400d830d00fa01dc14a849b0a9a1b4436c86bf0a261a84377838d0aca089c3ff403d802a14640168fb700ba00942ce80ff0a3a145448086a702a60d8c0288fb501d201f47ab80e2807301f4490402f802a17cc7db805d004a167407f802700fa05e424488950fea0934000802d80a642b47cf402b9f6e01f44714009801224240048025002a01f42d489811176262408488188013005402e85f30b4e00243604027802a16a2012c0151f2d008612b811d00010056002802b124200ac013800500ba169c001889b0ffe0adc2ca82d504fe09344898543002a24240129079081e10341f788ff064216cc22e88e30072135c26f923700420a52012c02b000a005448487ff004e000c44d827f122605942a18111024e05f400c88e311fe0da412682d50b2a0adc2d983f108ba00e426b9237037e0a0c33a86771e621a140618442802b001401587ff004e000c44d827f122605942d3805d1dae107c06280150202049c090817902e611cc012402b804e001431182e10e2a0174762852f0056000c13192451fbe3fac095899905660c342be84f107b6268a015c2e10e2a00ac75087ec805700ac46882b705aa3a8480382571bf21bac060402b9d42210413f887c804f00143118885004e20b412682e100061c54762808b133a14548dd89a71d42170412b86d51b75009e31180051249009609881d28047070c76791e90461008689191e2802f049c022401580ba169c20f8ec102e645ea009c0050c4900462a78f1a800b004400291d101c50016008861f0c4211bc23b84670c2a11940028013040202e40ef82010d0e000c09583f705a6247c47c890311da05fc206808f056a3f2446f829524a60162009c6210c3e004423784770c2a00142338012800b119c232801500520b140ae85bf0bea0b9401085ab07960a3c0838499024e00148cd802f03ce095c01182c3016d001623285f50b7e0ccc3b69193093200a41e580051296083c00b844901c60bbc052805711c1005e04880e2800b464c3788017000a0aac89186e300d100862338465002a0b942df85f5004a0a5427e802101ee00ac013840d2326049c6d682aa804f00140c391b7207a0414013402b852a008407b84fd002a09b479d876d2326009e24c824f032e2f7a012c465058a119c2df8027002e252c18d8024804f090c7e340259f9242a42664021910a24144778219076223ea00bc07f01063f0c201401588b2080405c81df000604ac442891f11f2240c4768393081a3e5415a8fc911be0a5484f831b1f8d004e17291d30129004600982b309620aa4310861f09a200447ae81ef08de11dc12b9193077a448c00a8017011637fc2e28021107600941d1883e804b153c419402185660b4c17a81b8802f0acc015401588820adc0234011804a1884268801305660aa400b8615004e095c8c983bd002a11dc237802109fa0acc15b843300860042010c013056612c41de91230c420084045402784d2402c8fe802680430acc12b802a802b009400982b3096209a4154801723260ef4891847708e6116431085bf0bea3b542d58125065a1b2403783ef004213fc297815d05920b4c00a808b00570bbc05d401580260acc1de861f09a2005415b88cf115e228c1e88098802b)) (q (ReplayFast.packedGroup 5 0x124002889b20d61c3c366800711e6002492a80148013006c00c89130036001c479906b0e1e1b343398f71002a093400883cf0045001e835870f0ce63dc476b8035000e006c7d483e1002a244c1268022800f023c47f4005800a00061348037000e007400a8001002609342fc842f00960a4c007803507de002400d801f00a21c3c383871300aa3cc431780210566425426b801710f9008617d819b031a110a004c08f10d9001e01b80070026012c023400780720024000c001000d006600c801f863a3b543858321042a00ba002c0050085006e00d800d0081006e00d800d10b6002c00f80130096014a00fc00d003a001c00088028037000c0054009803a00cc16a8038800b00140044001804e0934053800109fe40740b9816f00363d3c10b91a70e820134884856c803713fc7e182a704721d0200cc0130055005e126801d1efe1c3c2cb80250a1e4312005c00b007e2482005c00b0256005c16e80208017002c44a803711a1002e0058005006e009a005c017003200f400f89210e1e1c347b886cb12fa023c0058423085e3b24442400b807a253400d800b1d4e127c444830d203a00c47504021800e3eac009401f803200f47bf888f003725340058998803300640108986803300b449082690526004c0b3901d015d005e00e803c8017005c0058ed50e160854190844d081a10bc218805b008a02b200bc01706de3b543858215024e031a00bced50e16085400581d5007a007c442859109ae005c041842d06c613d400c817102fa05dc847848906161fec05f870f0dc223e40028056802f3b5438582150642141400b801b02aa00a200bced50e16085400b80ac803f00f400e870b00761c1426b801f102a209440383b11019007e005870b00761c1426b801f116622dc46383b11155007e01e8541007a0c74382870b09ae007c36e804f0bce25f402bc96b091a268a027c70b009e054c05a8018803f166485d400b9daa07443858215064215140058237081a0fdc1b2801f1e7e0e8407780bc80173b540e885ab024604a400f800a807b003401e404ba03a3a840b985a1085e012c20740519efe01d4462404d8e8244741a5402f811200a60798018802b00bc014882b002a16ec00a802f0052204476b8809105a032c2e08828802b00bc0148ed710120134401881108c21fb41e88367003a00544168ecb01961c3c1d78828802b204476b88090b4210bc7e78015061a135c160829d06fe13cc414404d805e00a484987fe806305cc206402f805e00d4017804d10220fc441580030fea41ac38686b10d961ffc018882d002616cc92b80af07a6040a018c02f085e00c2025d01d1d42) (ReplayFast.packedGroup 0 0x2c001800d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25754 : (runProg 6 (evenMask 217) (s25754,get4 s25754 0) p25754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h64 h78 h86 h91 h96 h106 h107 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25754 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5136 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),Z6122,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2171 106),Z7034,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3182 u64 64),(R Z7639 u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u68 Z171 68),(R Z5304 u23 23),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1311,Z6466,Z1311,Z1311⟩,⟨(R u112 (R Z2501 u110 110) 112),Z7185,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3587,(R Z7807 u64 64),Z3587,Z3587⟩⟩,⟨⟨(R u65 Z415 65),(R Z5561 u29 29),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1689 65),Z6750,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2715 u120 120),Z7299,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3862⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5827 u63 63),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1919,Z6907,Z1919,Z1919⟩,⟨(R u121 Z2939 121),Z7448,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4512 u63 63)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5181 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),Z6206,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2215,Z7068,Z2215,Z2215⟩,⟨(R u112 Z3296 112),(R Z7674 u110 110),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u65 Z219 65),Z5360,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1377 91),Z6550,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2598,Z7209,Z2598,Z2598⟩,⟨Z3677,Z7834,Z3677,Z3677⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R (R Z5583 u29 29) u63 63) u120 120),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u106 Z1755 106),Z6791,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2744 117),(R Z7342 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z4176 u86 86) u120 120)⟩,⟨⟨(R u15 Z718 15),(R Z5864 u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1975 u110 110),Z6933,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7475 u110 110),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5207 u23 23) u63 63),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1178,Z6286,Z1178,Z1178⟩,⟨Z2320,Z7111,Z2320,Z2320⟩,⟨Z3373,Z7712,Z3373,Z3373⟩⟩,⟨⟨Z323,Z5405,Z323,Z323⟩,⟨Z1436,(R Z6658 u110 110),Z1436,Z1436⟩,⟨Z2639,Z7240,Z2639,Z2639⟩,Z3733⟩,⟨⟨(R u4 Z561 4),Z5695,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1825 4),Z6837,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),Z7399,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4238 u23 23) u120 120)⟩,⟨⟨Z871,Z5986,Z871,Z871⟩,⟨Z2023,(R Z6970 u64 64),Z2023,Z2023⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7510,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z4704⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5265 u23 23),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6358,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u15 Z2419 15),Z7156,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3488,Z7751,Z3488,Z3488⟩⟩,⟨⟨(R u4 Z353 4),(R Z5529 u29 29),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u78 Z1536 78),Z6717,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2672,Z7276,Z2672,Z2672⟩,Z3789⟩,⟨⟨(R u78 Z632 78),(R Z5739 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u68 Z1862 68),(R Z6883 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2880 u64 64),Z7429,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4380 u29 29)⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z6054,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u112 Z2058 112),(R Z7000 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3098,Z7582,Z3098,Z3098⟩,(R (R (R Z5064 u23 23) u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5147 u63 63) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z999 68),Z6142,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2182 106),Z7041,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3206,Z7646,Z3206,Z3206⟩⟩,⟨⟨Z175,(R (R (R Z5309 u23 23) u63 63) u120 120),Z175,Z175⟩,⟨Z1319,(R Z6490 u64 64),Z1319,Z1319⟩,⟨(R u112 (R Z2506 u110 110) 112),Z7190,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3632,Z7818,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5565 u29 29) u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),Z6758,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),Z7305,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3874⟩,⟨⟨(R u15 Z706 15),(R Z5836 u63 63),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1939,Z6914,Z1939,Z1939⟩,⟨(R u121 Z2943 121),Z7462,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5186 u63 63) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,Z6222,Z1087,Z1087⟩,⟨(R Z2267 u48 48),Z7076,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3321,(R Z7681 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z250 u14 14),Z5368,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R u91 Z1389 91) u95 95),Z6606,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2602,Z7224,Z2602,Z2602⟩,⟨Z3690,(R Z7838 u110 110),Z3690,Z3690⟩⟩,⟨⟨(R u106 Z482 106),Z5655,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1787,Z6816,Z1787,Z1787⟩,⟨(R u117 Z2750 117),(R Z7361 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R (R Z4188 u63 63) u86 86)⟩,⟨⟨(R u31 (R u15 Z722 15) 31),(R Z5868 u63 63),(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨Z1984,Z6940,Z1984,Z1984⟩,⟨(R u121 Z2979 121),Z7481,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4648 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5227 u23 23) u29 29),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,Z6302,Z1182,Z1182⟩,⟨(R Z2344 u110 110),Z7115,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3380,(R Z7719 u110 110),Z3380,Z3380⟩⟩,⟨⟨(R Z332 u79 79),Z5409,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1495 u95 95),Z6678,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2658,Z7245,Z2658,Z2658⟩,Z3739⟩,⟨⟨(R u68 Z574 68),Z5699,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1833 4),Z6866,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7409,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,(R (R Z4250 u23 23) u63 63)⟩,⟨⟨Z888,Z6006,Z888,Z888⟩,⟨Z2027,Z6977,Z2027,Z2027⟩,⟨(R Z3074 u64 64),(R Z7521 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R Z4718 u63 63) u120 120)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5282 u23 23) u107 107),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6386 u110 110),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2441,Z7161,Z2441,Z2441⟩,⟨Z3495,Z7756,Z3495,Z3495⟩⟩,⟨⟨(R u68 Z367 68),(R Z5536 u29 29),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 (R u31 Z1608 31) 32),(R Z6730 u64 64),(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,⟨Z2679,Z7280,Z2679,Z2679⟩,Z3801⟩,⟨⟨(R Z651 u79 79),(R Z5747 u120 120),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u53 Z1879 53),Z6889,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2884 u64 64),(R Z7433 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z4400 u29 29)⟩,⟨⟨(R u91 Z954 91),Z6074,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u112 Z2067 112),Z7019,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3102,Z7615,Z3102,Z3102⟩,(R (R Z5070 u23 23) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5164 u63 63) u86 86) u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R Z6166 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2186 106),Z7050,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3242,Z7661,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z202 65),(R Z5334 u29 29),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1335,Z6512,Z1335,Z1335⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7195,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3639,(R Z7822 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z440,(R Z5575 u29 29),Z440,Z440⟩,⟨(R Z1736 u42 42),Z6767,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2735 53),(R Z7319 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3878⟩,⟨⟨(R u15 Z710 15),Z5855,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1957,Z6918,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z7467 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4552 u63 63)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5194 u23 23) u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1097,Z6242,Z1097,Z1097⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z7081 u64 64),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3341,Z7685,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z256 78),(R Z5372 u63 63),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z6626 u64 64),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2609,Z7231,Z2609,Z2609⟩,⟨Z3719,(R Z7842 u64 64),Z3719,Z3719⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z5676 u107 107) u120 120),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1803,Z6824,Z1803,Z1803⟩,⟨(R u53 Z2754 53),Z7385,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4206 u23 23)⟩,⟨⟨Z758,Z5954,Z758,Z758⟩,⟨Z2003,Z6944,Z2003,Z2003⟩,⟨(R u57 Z3001 57),(R (R Z7485 u64 64) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4680 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5232 u23 23) u29 29),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1200 32),Z6322,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2356,Z7126,Z2356,Z2356⟩,⟨Z3413,Z7724,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z5414 u63 63) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1499 u95 95),(R Z6694 u110 110),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2662,Z7251,Z2662,Z2662⟩,Z3775⟩,⟨⟨(R u68 Z583 68),(R Z5707 u63 63),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1838 4),Z6871,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2818 53),Z7416,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4291⟩,⟨⟨Z899,Z6022,Z899,Z899⟩,⟨Z2033,(R Z6981 u64 64),Z2033,Z2033⟩,⟨Z3085,Z7554,Z3085,Z3085⟩,(R Z4727 u63 63)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5289 u23 23),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1280 121),Z6402,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2487 112),(R Z7166 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3506,Z7761,Z3506,Z3506⟩⟩,⟨⟨(R u68 Z377 68),(R Z5540 u29 29),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 (R u31 Z1614 31) 32),Z6736,(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2691,(R Z7286 u64 64),Z2691,Z2691⟩,Z3829⟩,⟨⟨(R u78 Z683 78),(R Z5802 u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u117 Z1903 117),Z6898,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2929 57),Z7438,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4412 u29 29)⟩,⟨⟨Z966,Z6094,Z966,Z966⟩,⟨(R u57 Z2095 57),(R Z7023 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7625,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z5082 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5171 u63 63) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),Z6178,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2196,Z7056,Z2196,Z2196⟩,⟨(R Z3259 u95 95),Z7667,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u65 Z212 65),(R Z5338 u29 29),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1339,(R Z6530 u64 64),Z1339,Z1339⟩,⟨Z2576,Z7199,Z2576,Z2576⟩,⟨Z3645,(R Z7827 u110 110),Z3645,Z3645⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z5579 u29 29),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u106 Z1746 106),Z6787,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2739 117),Z7337,(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R (R Z4124 u23 23) u86 86)⟩,⟨⟨(R u15 Z714 15),(R (R Z5859 u63 63) u120 120),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1969,Z6927,Z1969,Z1969⟩,⟨(R u57 Z2953 57),Z7471,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5203 u23 23),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1161,Z6262,Z1161,Z1161⟩,⟨Z2299,Z7095,Z2299,Z2299⟩,⟨Z3355,Z7695,Z3355,Z3355⟩⟩,⟨⟨Z281,Z5394,Z281,Z281⟩,⟨(R Z1418 u27 27),Z6642,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2623,Z7235,Z2623,Z2623⟩,⟨Z3726,(R Z7852 u64 64),Z3726,Z3726⟩⟩,⟨⟨(R u4 Z554 4),Z5682,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1816 u107 107),(R Z6828 u64 64),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u53 Z2758 53),(R Z7391 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4224 u23 23)⟩,⟨⟨(R u65 Z840 65),Z5970,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2012,(R Z6958 u64 64),Z2012,Z2012⟩,⟨(R u121 Z3027 121),Z7501,(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4692 u63 63)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5254 u23 23) u120 120),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z6342,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2401,(R Z7136 u64 64),Z2401,Z2401⟩,⟨Z3420,(R Z7731 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z5523 u29 29) u107 107),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1515 32),(R Z6710 u64 64),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2667,(R Z7256 u64 64),Z2667,Z2667⟩,Z3782⟩,⟨⟨(R u68 Z590 68),(R (R Z5724 u63 63) u107 107),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1854 68),(R Z6877 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2846 117),Z7424,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4308⟩,⟨⟨Z914,Z6038,Z914,Z914⟩,⟨(R Z2052 u48 48),Z6990,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3091,(R Z7566 u64 64),Z3091,Z3091⟩,(R (R Z5057 u23 23) u86 86)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5300 u23 23),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1300,(R Z6446 u64 64),Z1300,Z1300⟩,⟨(R u112 Z2497 112),Z7173,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3568,(R Z7767 u64 64),Z3568,Z3568⟩⟩,⟨⟨Z387,(R (R (R Z5555 u29 29) u107 107) u120 120),Z387,Z387⟩,⟨(R u32 Z1623 32),Z6745,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2706,(R Z7291 u64 64),Z2706,Z2706⟩,Z3858⟩,⟨⟨(R u78 Z690 78),(R Z5808 u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u117 Z1911 117),Z6902,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2934 121),Z7442,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4496⟩,⟨⟨(R u4 Z978 4),Z6106,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2126 121),Z7028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7633,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R (R Z5110 u29 29) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5137 u63 63) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),Z6126,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2176 106),(R Z7035 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3183,Z7640,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z172 68),(R Z5305 u23 23),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1314,Z6470,Z1314,Z1314⟩,⟨(R u112 (R Z2502 u110 110) 112),Z7186,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3613,(R (R Z7814 u64 64) u110 110),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5562 u29 29) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1692 65),Z6752,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2716,Z7301,Z2716,Z2716⟩,Z3866⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5831 u63 63),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1924,Z6910,Z1924,Z1924⟩,⟨(R u121 Z2940 121),Z7450,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4520 u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5182 u63 63) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),Z6210,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2242,Z7070,Z2242,Z2242⟩,⟨(R u112 Z3302 112),Z7675,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨Z225,Z5361,Z225,Z225⟩,⟨(R u91 Z1381 91),(R Z6554 u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2599,(R Z7211 u110 110),Z2599,Z2599⟩,⟨Z3683,Z7835,Z3683,Z3683⟩⟩,⟨⟨(R u106 Z476 106),(R Z5584 u29 29),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1761,(R Z6792 u64 64),Z1761,Z1761⟩,⟨(R u117 Z2745 117),Z7347,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4177 u86 86)⟩,⟨⟨(R u31 (R u15 Z719 15) 31),(R (R Z5865 u63 63) u120 120),(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨(R Z1976 u110 110),Z6934,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2976 121),Z7476,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4640⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5223 u23 23) u29 29),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1179 u95 95),(R Z6290 u64 64),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2321,Z7112,Z2321,Z2321⟩,⟨Z3375,Z7713,Z3375,Z3375⟩⟩,⟨⟨(R Z328 u79 79),Z5406,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1446 u96 96),Z6662,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2645,Z7242,Z2645,Z2645⟩,Z3735⟩,⟨⟨(R u4 Z563 4),Z5696,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1827 4),(R Z6838 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),Z7404,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z4240 u23 23) u120 120)⟩,⟨⟨Z882,Z5990,Z882,Z882⟩,⟨Z2024,Z6971,Z2024,Z2024⟩,⟨Z3052,(R Z7511 u64 64),Z3052,Z3052⟩,(R Z4706 u63 63)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5266 u23 23),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1268 121),Z6362,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2429 112),(R Z7157 u64 64),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3489,Z7752,Z3489,Z3489⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z5531 u29 29) u63 63),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u78 Z1545 78),Z6719,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2673,(R Z7277 u64 64),Z2673,Z2673⟩,Z3791⟩,⟨⟨(R u78 Z633 78),Z5740,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u68 Z1863 68),Z6884,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2881 u64 64),(R Z7430 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4385 u29 29) u107 107)⟩,⟨⟨(R Z941 u27 27),Z6058,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2060,(R Z7015 u64 64),Z2060,Z2060⟩,⟨Z3099,Z7586,Z3099,Z3099⟩,(R (R Z5065 u23 23) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5159 u86 86) u107 107),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1002 68),Z6146,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u106 Z2183 106) u110 110),Z7042,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3207 u110 110),(R Z7648 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u1 Z176 1),(R Z5310 u23 23),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1325,(R Z6492 u64 64),Z1325,Z1325⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7191,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3633,(R Z7819 u110 110),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z430 65),(R Z5572 u29 29),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1706,Z6761,Z1706,Z1706⟩,⟨(R u53 Z2725 53),(R Z7306 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3875⟩,⟨⟨(R u15 Z707 15),(R Z5837 u63 63),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1942,Z6915,Z1942,Z1942⟩,⟨(R u121 Z2944 121),(R Z7464 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4544⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5189 u63 63) u86 86) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z6226,Z1088,Z1088⟩,⟨(R (R Z2268 u42 42) u48 48),Z7077,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3331,(R Z7682 u110 110),Z3331,Z3331⟩⟩,⟨⟨Z251,(R Z5369 u120 120),Z251,Z251⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z6614 u110 110),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2605,(R Z7226 u64 64),Z2605,Z2605⟩,⟨Z3691,(R (R Z7839 u64 64) u110 110),Z3691,Z3691⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z5658,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1788,Z6818,Z1788,Z1788⟩,⟨(R u117 Z2751 117),Z7380,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4190 u23 23)⟩,⟨⟨(R u15 Z723 15),(R Z5869 u120 120),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1986,Z6941,Z1986,Z1986⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7482 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,Z4674⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5229 u23 23) u29 29),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1195,Z6306,Z1195,Z1195⟩,⟨(R Z2345 u110 110),Z7116,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3382,Z7720,Z3382,Z3382⟩⟩,⟨⟨(R Z333 u79 79),(R Z5411 u63 63),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1496 u95 95),Z6682,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2659,Z7246,Z2659,Z2659⟩,Z3749⟩,⟨⟨(R u68 Z577 68),(R Z5701 u63 63),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1834 4),Z6867,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2806,(R Z7410 u64 64),Z2806,Z2806⟩,(R (R Z4252 u23 23) u63 63)⟩,⟨⟨Z889,Z6010,Z889,Z889⟩,⟨Z2028,(R Z6978 u110 110),Z2028,Z2028⟩,⟨(R Z3075 u64 64),(R Z7530 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4720 u63 63) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5283 u23 23) u107 107),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6394,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z7162 u64 64),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3498,Z7757,Z3498,Z3498⟩⟩,⟨⟨(R u68 Z371 68),(R Z5537 u29 29),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 (R u31 Z1609 31) 32),Z6731,(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,⟨Z2681,Z7281,Z2681,Z2681⟩,Z3823⟩,⟨⟨(R u78 Z679 78),(R (R Z5749 u63 63) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u53 Z1885 53),Z6893,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2885 u64 64),Z7434,(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z4402 u29 29)⟩,⟨⟨Z956,Z6078,Z956,Z956⟩,⟨(R u112 Z2071 112),Z7020,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3103,Z7620,Z3103,Z3103⟩,(R (R Z5071 u23 23) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5166 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R Z6168 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u106 Z2187 106) u110 110),Z7051,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3243,(R Z7663 u110 110),Z3243,Z3243⟩⟩,⟨⟨(R u65 Z206 65),(R Z5335 u29 29),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1336,Z6514,Z1336,Z1336⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7196,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3641,Z7824,Z3641,Z3641⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z5576 u29 29) u63 63),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1738 u42 42),Z6781,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2736 53),Z7320,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3879⟩,⟨⟨(R u31 (R u15 Z711 15) 31),(R Z5856 u63 63),(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨Z1962,Z6920,Z1962,Z1962⟩,⟨(R u57 Z2948 57),Z7468,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4604 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5197 u23 23),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,Z6246,Z1100,Z1100⟩,⟨(R u106 Z2282 106),Z7089,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3351,(R Z7686 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z5386 u107 107) u120 120),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1394,Z6630,Z1394,Z1394⟩,⟨Z2610,Z7232,Z2610,Z2610⟩,⟨Z3721,(R Z7848 u64 64),Z3721,Z3721⟩⟩,⟨⟨Z546,(R Z5677 u107 107),Z546,Z546⟩,⟨(R Z1813 u107 107),(R Z6825 u110 110),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2755 53),Z7386,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4210 u23 23)⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z5958,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z2008,(R Z6945 u64 64),Z2008,Z2008⟩,⟨(R u57 Z3002 57),Z7486,(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4683⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5233 u23 23) u29 29),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1202 32),Z6326,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z7127 u64 64),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3415,(R Z7726 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z340 4),Z5415,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1500,(R (R Z6698 u64 64) u110 110),Z1500,Z1500⟩,⟨Z2663,Z7252,Z2663,Z2663⟩,Z3776⟩,⟨⟨(R u68 Z586 68),(R Z5719 u107 107),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1848 68),Z6872,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2843 117),Z7421,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z4296⟩,⟨⟨Z905,(R Z6026 u64 64),Z905,Z905⟩,⟨Z2036,Z6982,Z2036,Z2036⟩,⟨Z3086,Z7555,Z3086,Z3086⟩,(R Z4728 u63 63)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5291 u23 23) u63 63),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1288,Z6422,Z1288,Z1288⟩,⟨(R u112 Z2488 112),(R Z7168 u110 110),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3531,(R Z7762 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z5541 u29 29) u63 63),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1617 32),Z6741,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2694,(R Z7287 u110 110),Z2694,Z2694⟩,Z3830⟩,⟨⟨(R u78 Z684 78),(R Z5804 u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u117 Z1905 117),Z6899,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2930 121),Z7439,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4416 u29 29)⟩,⟨⟨Z970,(R Z6098 u64 64),Z970,Z970⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7024,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7626 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R Z5085 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5178 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),Z6186,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2198,Z7062,Z2198,Z2198⟩,⟨(R Z3260 u95 95),Z7670,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z5339 u29 29) u63 63),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1340,(R Z6532 u64 64),Z1340,Z1340⟩,⟨Z2581,Z7200,Z2581,Z2581⟩,⟨Z3647,Z7830,Z3647,Z3647⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5580 u29 29) u63 63),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u106 Z1749 106),Z6788,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2740 117),Z7338,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z4136 u29 29) u86 86)⟩,⟨⟨(R u31 (R u15 Z715 15) 31),Z5860,(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,⟨(R Z1971 u110 110),Z6929,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2955 57),Z7472,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4618 u63 63) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5204 u23 23) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1165,Z6266,Z1165,Z1165⟩,⟨Z2316,Z7105,Z2316,Z2316⟩,⟨Z3357,(R Z7696 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z304 u23 23),(R Z5396 u63 63),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u91 Z1422 91),Z6646,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2634,Z7236,Z2634,Z2634⟩,Z3727⟩,⟨⟨(R u4 Z555 4),(R Z5683 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1817 u107 107),Z6829,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2759 53),Z7395,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4230 u23 23)⟩,⟨⟨(R u65 Z843 65),Z5974,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2016,Z6964,Z2016,Z2016⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7502,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R Z4695 u120 120)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5257 u23 23) u63 63),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z6346 u64 64),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2412,Z7152,Z2412,Z2412⟩,⟨Z3422,(R Z7744 u110 110),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z347 4),(R Z5524 u29 29),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1518,Z6713,Z1518,Z1518⟩,⟨Z2668,Z7272,Z2668,Z2668⟩,Z3784⟩,⟨⟨(R u68 Z592 68),Z5727,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1857 68),(R (R Z6880 u64 64) u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2847 117),Z7426,(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4310 u63 63)⟩,⟨⟨(R Z915 u86 86),Z6042,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2053,(R Z6991 u64 64),Z2053,Z2053⟩,⟨Z3095,Z7567,Z3095,Z3095⟩,(R (R (R Z5059 u23 23) u29 29) u86 86)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5301 u23 23),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1302,(R Z6448 u64 64),Z1302,Z1302⟩,⟨(R u112 Z2498 112),Z7176,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3581,(R Z7768 u64 64),Z3581,Z3581⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5556 u29 29) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6746,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2707,(R Z7292 u64 64),Z2707,Z2707⟩,Z3859⟩,⟨⟨(R u78 Z692 78),(R (R Z5811 u107 107) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u117 Z1913 117),Z6903,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2936 121),(R Z7443 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4500 u120 120)⟩,⟨⟨(R u4 Z980 4),Z6110,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2128 121),(R Z7030 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3158,Z7635,Z3158,Z3158⟩,(R (R (R Z5111 u29 29) u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5142 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),Z6130,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2177 106),(R Z7036 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3199,Z7641,Z3199,Z3199⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z5307 u23 23) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1315,(R Z6478 u110 110),Z1315,Z1315⟩,⟨(R u112 (R Z2503 u110 110) 112),(R Z7187 u64 64),(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3616,(R Z7816 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z424 65),(R Z5563 u29 29),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1694 65),Z6753,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2717 u120 120),Z7302,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3868⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5832 u120 120),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1935,Z6911,Z1935,Z1935⟩,⟨(R u121 Z2941 121),Z7451,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5183 u86 86) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1069 117),Z6214,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7071,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7676,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z228,(R Z5362 u63 63),Z228,Z228⟩,⟨(R u91 Z1387 91),Z6562,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2600,Z7213,Z2600,Z2600⟩,⟨Z3684,(R Z7836 u64 64),Z3684,Z3684⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z5585 u29 29) u63 63),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1765,Z6804,Z1765,Z1765⟩,⟨(R u117 Z2747 117),Z7351,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4179 u86 86)⟩,⟨⟨(R u15 Z720 15),Z5866,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1977,Z6935,Z1977,Z1977⟩,⟨(R u121 Z2977 121),Z7477,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4644⟩⟩,⟨⟨⟨Z88,(R (R Z5224 u23 23) u29 29),Z88,Z88⟩,⟨(R Z1180 u95 95),Z6294,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2336,Z7113,Z2336,Z2336⟩,⟨Z3376,Z7715,Z3376,Z3376⟩⟩,⟨⟨(R Z329 u79 79),(R Z5407 u63 63),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1479,Z6666,Z1479,Z1479⟩,⟨Z2646,Z7243,Z2646,Z2646⟩,Z3737⟩,⟨⟨(R u4 Z564 4),(R Z5697 u63 63),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1828 4),(R Z6847 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),Z7405,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4242 u23 23)⟩,⟨⟨Z885,Z5998,Z885,Z885⟩,⟨Z2025,Z6975,Z2025,Z2025⟩,⟨Z3072,Z7516,Z3072,Z3072⟩,(R Z4708 u63 63)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5280 u23 23) u107 107),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1270 121),Z6374,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2430 112),Z7158,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3491,(R Z7753 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z5533 u29 29) u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6725,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2677,Z7278,Z2677,Z2677⟩,Z3795⟩,⟨⟨(R u78 Z634 78),(R Z5742 u63 63),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1864 68),Z6886,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2882,Z7431,Z2882,Z2882⟩,(R (R Z4388 u29 29) u107 107)⟩,⟨⟨(R (R Z942 u23 23) u27 27),Z6062,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u112 Z2061 112),Z7016,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3100,(R Z7587 u64 64),Z3100,Z3100⟩,(R (R Z5067 u23 23) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5161 u86 86) u107 107) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1004 68),(R Z6154 u110 110),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u106 Z2184 106) u110 110),Z7047,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3208 u110 110),Z7650,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z5312 u23 23) u63 63),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1328,Z6494,Z1328,Z1328⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7192,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3635,Z7820,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5573 u29 29) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1712,Z6762,Z1712,Z1712⟩,⟨(R u53 Z2728 53),Z7308,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3876⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R Z5853 u120 120),(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨Z1947,(R Z6916 u64 64),Z1947,Z1947⟩,⟨(R u121 Z2945 121),Z7465,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5191 u63 63) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z6234,Z1090,Z1090⟩,⟨(R u112 (R u106 Z2279 106) 112),Z7079,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨Z3337,(R Z7683 u110 110),Z3337,Z3337⟩⟩,⟨⟨(R Z253 u14 14),Z5370,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u91 Z1391 91),Z6618,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2607,Z7227,Z2607,Z2607⟩,⟨Z3692,Z7840,Z3692,Z3692⟩⟩,⟨⟨Z493,(R Z5659 u120 120),Z493,Z493⟩,⟨Z1789,Z6821,Z1789,Z1789⟩,⟨(R u117 Z2752 117),(R Z7382 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R (R Z4198 u23 23) u29 29)⟩,⟨⟨(R u31 (R u15 Z724 15) 31),(R (R Z5870 u63 63) u120 120),(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,⟨Z1995,(R Z6942 u110 110),Z1995,Z1995⟩,⟨(R u121 Z2981 121),(R Z7483 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4676⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5230 u23 23) u29 29),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1197 32),Z6310,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2346 u110 110),(R Z7117 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3384,Z7721,Z3384,Z3384⟩⟩,⟨⟨Z334,(R Z5412 u120 120),Z334,Z334⟩,⟨(R Z1497 u95 95),(R Z6686 u64 64),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2660,(R Z7247 u64 64),Z2660,Z2660⟩,Z3756⟩,⟨⟨(R u68 Z580 68),(R (R Z5704 u63 63) u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1836 4),(R Z6868 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2807 53),Z7411,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4272⟩,⟨⟨Z890,(R Z6014 u110 110),Z890,Z890⟩,⟨Z2029,Z6979,Z2029,Z2029⟩,⟨(R Z3078 u64 64),(R Z7542 u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩,Z4724⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5284 u23 23) u63 63) u107 107),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6398 u64 64),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u112 Z2485 112),Z7164,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3501,(R Z7758 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z5538 u29 29) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z6733,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2683,(R Z7282 u64 64),Z2683,Z2683⟩,Z3827⟩,⟨⟨(R u78 Z680 78),(R Z5751 u63 63),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u53 Z1891 53),Z6894,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2921 57),Z7436,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4404 u29 29)⟩,⟨⟨(R u91 Z958 91),Z6082,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2079 u120 120),(R Z7021 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3104,Z7621,Z3104,Z3104⟩,(R (R (R Z5072 u23 23) u63 63) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5168 u86 86) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),Z6170,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7052 u64 64),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨Z3245,Z7665,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z5336 u29 29) u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1337,(R Z6518 u110 110),Z1337,Z1337⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7197,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3642,Z7825,Z3642,Z3642⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5577 u29 29) u120 120),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u106 Z1740 106),Z6782,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2737 117),Z7332,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3881⟩,⟨⟨(R u15 Z712 15),(R Z5857 u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1963,Z6921,Z1963,Z1963⟩,⟨(R u57 Z2950 57),Z7469,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4608 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5199 u23 23) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1102,Z6250,Z1102,Z1102⟩,⟨(R u106 Z2284 106),Z7093,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3352,(R Z7687 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z269 78),(R Z5387 u107 107),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1406 32),Z6634,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2611,Z7233,Z2611,Z2611⟩,⟨Z3722,(R (R Z7850 u64 64) u110 110),Z3722,Z3722⟩⟩,⟨⟨(R u4 Z548 4),(R Z5678 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1814,Z6826,Z1814,Z1814⟩,⟨(R u53 Z2756 53),(R Z7387 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4212 u23 23)⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z5962,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z2009,Z6948,Z2009,Z2009⟩,⟨(R u57 Z3013 57),(R Z7487 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4684⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5234 u23 23) u29 29) u63 63),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z6330,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z7131,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3417,(R Z7728 u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z341 4),(R Z5416 u63 63),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1511 32),Z6702,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2665,Z7254,Z2665,Z2665⟩,Z3778⟩,⟨⟨(R u68 Z587 68),(R Z5720 u107 107),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1851 68),(R Z6873 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2844 117),(R Z7422 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4303⟩,⟨⟨(R Z911 u86 86),Z6030,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2042,Z6986,Z2042,Z2042⟩,⟨Z3088,(R Z7556 u64 64),Z3088,Z3088⟩,(R Z4730 u63 63)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5298 u23 23),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1290,Z6426,Z1290,Z1290⟩,⟨(R u112 Z2489 112),Z7170,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3563,(R (R Z7765 u64 64) u110 110),Z3563,Z3563⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5551 u29 29) u107 107),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1618 32),Z6742,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2695,(R Z7288 u110 110),Z2695,Z2695⟩,Z3837⟩,⟨⟨(R u78 Z686 78),(R Z5805 u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u117 Z1907 117),(R Z6900 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2932 121),(R Z7440 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4420 u29 29) u63 63)⟩,⟨⟨(R u4 Z973 4),(R Z6100 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7025,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7628 u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R (R Z5087 u63 63) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5179 u86 86) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1062 117),Z6194,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2207,Z7066,Z2207,Z2207⟩,⟨(R Z3263 u95 95),(R Z7672 u64 64),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u65 Z214 65),(R Z5354 u107 107),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1370 91),Z6542,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2582,(R Z7201 u64 64),Z2582,Z2582⟩,⟨Z3649,(R Z7831 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u106 Z470 106),(R (R Z5581 u29 29) u120 120),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1750,(R Z6789 u110 110),Z1750,Z1750⟩,⟨(R u117 Z2741 117),(R Z7339 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4156 u86 86) u107 107)⟩,⟨⟨(R u15 Z716 15),(R Z5861 u63 63),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1972 u110 110),(R Z6931 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2973 121),(R Z7473 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4620 u63 63) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5205 u23 23),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1176 u95 95),Z6270,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2318,(R Z7106 u64 64),Z2318,Z2318⟩,⟨Z3359,Z7706,Z3359,Z3359⟩⟩,⟨⟨Z310,Z5403,Z310,Z310⟩,⟨(R u91 Z1423 91),(R Z6650 u64 64),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2635,(R Z7237 u64 64),Z2635,Z2635⟩,Z3729⟩,⟨⟨(R u4 Z557 4),Z5693,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1818,Z6831,Z1818,Z1818⟩,⟨(R u53 Z2760 53),(R Z7397 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4232 u23 23)⟩,⟨⟨Z859,Z5978,Z859,Z859⟩,⟨Z2018,Z6965,Z2018,Z2018⟩,⟨(R u121 Z3036 121),Z7506,(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5263 u23 23),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z6348 u64 64),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u15 Z2414 15),Z7153,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3424,(R Z7747 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z351 4),(R Z5527 u29 29),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u78 Z1532 78),Z6714,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2670,(R Z7274 u110 110),Z2670,Z2670⟩,Z3786⟩,⟨⟨Z599,(R Z5731 u63 63),Z599,Z599⟩,⟨(R u68 Z1859 68),Z6881,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2848 117),Z7427,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4312 u63 63)⟩,⟨⟨(R Z916 u86 86),Z6046,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z2055 u48 48),Z6998,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3096,Z7576,Z3096,Z3096⟩,(R (R Z5061 u23 23) u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5302 u23 23) u63 63),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1305,Z6450,Z1305,Z1305⟩,⟨(R u112 Z2499 112),Z7177,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3585,Z7801,Z3585,Z3585⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5557 u29 29) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,(R Z6747 u64 64),Z1659,Z1659⟩,⟨(R Z2713 u120 120),Z7295,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3860⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5813 u63 63) u107 107) u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u117 Z1914 117),Z6905,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2937 121),Z7445,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4504⟩,⟨⟨(R u4 Z982 4),Z6114,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2164 106),(R Z7031 u110 110),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3179 u64 64),Z7637,(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R (R Z5113 u29 29) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5144 u86 86) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),Z6138,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2178 106),Z7038,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3205 u110 110),(R Z7642 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z5308 u23 23) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1316,Z6486,Z1316,Z1316⟩,⟨(R u112 (R Z2504 u110 110) 112),Z7188,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3619,(R Z7817 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z427 65),(R Z5564 u29 29),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1698 65),Z6757,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2718 u120 120),Z7304,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3873⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5834 u63 63) u120 120),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1937,(R Z6913 u110 110),Z1937,Z1937⟩,⟨(R u121 Z2942 121),(R Z7452 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5184 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R Z6218 u110 110),Z1079,Z1079⟩,⟨(R Z2266 u42 42),Z7075,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3317,(R Z7677 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z249 u14 14),Z5367,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z6568 u64 64),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2601,(R Z7214 u64 64),Z2601,Z2601⟩,⟨Z3686,(R Z7837 u110 110),Z3686,Z3686⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z5586 u29 29) u63 63),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1782,(R Z6805 u64 64),Z1782,Z1782⟩,⟨(R u117 Z2748 117),(R Z7352 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4186 u63 63) u86 86)⟩,⟨⟨(R u31 (R u15 Z721 15) 31),(R Z5867 u63 63),(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,⟨Z1982,Z6936,Z1982,Z1982⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7478 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4646 u63 63)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5226 u23 23) u29 29) u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1181 u95 95),Z6298,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2342 u110 110),(R Z7114 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3378,Z7718,Z3378,Z3378⟩⟩,⟨⟨Z330,(R Z5408 u120 120),Z330,Z330⟩,⟨Z1481,(R Z6670 u64 64),Z1481,Z1481⟩,⟨Z2649,(R Z7244 u110 110),Z2649,Z2649⟩,Z3738⟩,⟨⟨(R u4 Z566 4),(R Z5698 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1831 4),(R Z6862 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2787 117),Z7406,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4246 u23 23)⟩,⟨⟨Z887,Z6002,Z887,Z887⟩,⟨Z2026,Z6976,Z2026,Z2026⟩,⟨(R Z3073 u64 64),Z7520,(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R Z4716 u120 120)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5281 u23 23) u107 107) u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1271 121),Z6378,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2435 112),Z7160,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3493,Z7754,Z3493,Z3493⟩⟩,⟨⟨(R u68 Z366 68),(R Z5534 u29 29),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z6728,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨Z2678,(R Z7279 u110 110),Z2678,Z2678⟩,Z3799⟩,⟨⟨(R u78 Z635 78),(R Z5746 u63 63),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u53 Z1874 53),Z6887,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2883 u64 64),Z7432,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4392 u29 29)⟩,⟨⟨(R u91 Z952 91),Z6070,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u112 Z2065 112),(R Z7018 u110 110),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3101,(R Z7596 u64 64),Z3101,Z3101⟩,(R (R Z5068 u23 23) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5162 u86 86) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),Z6162,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u106 Z2185 106) u110 110),Z7048,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3209 u110 110),(R Z7651 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u1 Z186 1),(R Z5329 u29 29),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1331,Z6510,Z1331,Z1331⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7194,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3637,Z7821,Z3637,Z3637⟩⟩,⟨⟨Z436,(R Z5574 u29 29),Z436,Z436⟩,⟨(R Z1734 u42 42),(R Z6763 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2729 53),Z7318,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3877⟩,⟨⟨(R u15 Z709 15),Z5854,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1954,Z6917,Z1954,Z1954⟩,⟨Z2946,Z7466,Z2946,Z2946⟩,(R Z4550 u63 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5192 u63 63) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z6238,Z1093,Z1093⟩,⟨(R u112 (R u106 Z2280 106) 112),Z7080,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3339,(R (R Z7684 u64 64) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R Z254 u14 14),Z5371,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R u91 Z1392 91) u95 95),Z6622,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2608,Z7230,Z2608,Z2608⟩,⟨Z3696,(R Z7841 u64 64),Z3696,Z3696⟩⟩,⟨⟨(R Z517 u27 27),(R Z5675 u107 107),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1790,Z6823,Z1790,Z1790⟩,⟨Z2753,Z7383,Z2753,Z2753⟩,(R (R Z4200 u23 23) u29 29)⟩,⟨⟨(R u31 (R u15 Z725 15) 31),(R (R Z5871 u63 63) u120 120),(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,⟨Z1998,Z6943,Z1998,Z1998⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7484 u110 110),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,(R Z4679 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5231 u23 23) u29 29) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1198,Z6318,Z1198,Z1198⟩,⟨Z2347,Z7122,Z2347,Z2347⟩,⟨Z3412,(R Z7722 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z335 4),(R Z5413 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1498,(R Z6690 u110 110),Z1498,Z1498⟩,⟨Z2661,Z7250,Z2661,Z2661⟩,Z3763⟩,⟨⟨(R u68 Z581 68),(R Z5706 u63 63),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1837 4),Z6869,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2809 53),Z7412,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4280 u107 107)⟩,⟨⟨Z892,Z6018,Z892,Z892⟩,⟨Z2030,Z6980,Z2030,Z2030⟩,⟨Z3083,Z7552,Z3083,Z3083⟩,(R Z4726 u63 63)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5288 u23 23) u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1279 121),(R Z6400 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2486 112),Z7165,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3505,Z7760,Z3505,Z3505⟩⟩,⟨⟨(R u68 Z373 68),(R Z5539 u29 29),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 (R u31 Z1612 31) 32),Z6734,(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨Z2684,Z7285,Z2684,Z2684⟩,Z3828⟩,⟨⟨(R u78 Z681 78),(R (R Z5795 u63 63) u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u117 Z1900 117),Z6896,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2922 57),Z7437,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4408 u29 29) u120 120)⟩,⟨⟨(R u91 Z961 91),(R Z6086 u110 110),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2083,Z7022,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7622 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R (R Z5074 u29 29) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5169 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),Z6174,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2194,Z7053,Z2194,Z2194⟩,⟨Z3258,(R Z7666 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u65 Z208 65),(R Z5337 u29 29),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1338,Z6526,Z1338,Z1338⟩,⟨Z2560,(R Z7198 u110 110),Z2560,Z2560⟩,⟨Z3644,(R Z7826 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R Z464 u42 42),(R Z5578 u29 29),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u106 Z1743 106),Z6785,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2738 117),Z7335,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R (R Z4122 u23 23) u86 86)⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R Z5858 u120 120),(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨Z1966,Z6926,Z1966,Z1966⟩,⟨(R u57 Z2951 57),(R Z7470 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4612 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5202 u23 23),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1158,Z6254,Z1158,Z1158⟩,⟨Z2295,(R Z7094 u64 64),Z2295,Z2295⟩,⟨Z3353,Z7691,Z3353,Z3353⟩⟩,⟨⟨(R Z277 u86 86),(R Z5393 u120 120),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u32 Z1407 32),(R Z6638 u110 110),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2613,(R Z7234 u110 110),Z2613,Z2613⟩,⟨Z3725,(R (R Z7851 u64 64) u110 110),Z3725,Z3725⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5679 u63 63) u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1815 u107 107),Z6827,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2757 53),Z7390,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4220 u23 23) u107 107)⟩,⟨⟨(R u1 Z814 1),Z5966,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2010,Z6957,Z2010,Z2010⟩,⟨(R u121 Z3026 121),(R Z7488 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R Z4690 u63 63)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5249 u23 23) u107 107),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),(R Z6334 u110 110),(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z7135,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3418,Z7730,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z345 4),(R Z5417 u63 63),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1513 32),(R Z6706 u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2666,Z7255,Z2666,Z2666⟩,Z3780⟩,⟨⟨(R u68 Z589 68),(R Z5722 u107 107),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1853 68),Z6876,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2845 117),Z7423,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4304⟩,⟨⟨(R Z913 u86 86),Z6034,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2046,Z6989,Z2046,Z2046⟩,⟨Z3089,(R (R Z7563 u64 64) u110 110),Z3089,Z3089⟩,(R Z4732 u63 63)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5299 u23 23) u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1299,Z6442,Z1299,Z1299⟩,⟨(R u112 Z2490 112),(R Z7172 u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3566,Z7766,Z3566,Z3566⟩⟩,⟨⟨Z384,(R (R Z5554 u29 29) u107 107),Z384,Z384⟩,⟨(R u32 Z1620 32),Z6743,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2696,Z7290,Z2696,Z2696⟩,Z3854⟩,⟨⟨(R u78 Z689 78),(R (R Z5807 u107 107) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u117 Z1909 117),Z6901,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2933 121),Z7441,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4472⟩,⟨⟨(R u4 Z976 4),Z6102,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7026 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7632 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R (R Z5109 u29 29) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5180 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),Z6202,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2210,(R Z7067 u64 64),Z2210,Z2210⟩,⟨(R u112 Z3293 112),Z7673,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u65 Z218 65),Z5357,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1375 91),Z6546,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2585,Z7204,Z2585,Z2585⟩,⟨Z3651,(R Z7832 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z5582 u29 29) u120 120),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u106 Z1752 106),Z6790,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2742 117),Z7341,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z4175 u86 86) u120 120)⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R Z5863 u120 120),(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨(R Z1974 u110 110),Z6932,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2974 121),Z7474,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4632⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5206 u23 23),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1177 u95 95),Z6274,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2319,Z7107,Z2319,Z2319⟩,⟨Z3372,Z7710,Z3372,Z3372⟩⟩,⟨⟨Z317,(R Z5404 u120 120),Z317,Z317⟩,⟨(R u91 Z1424 91),Z6654,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2636,Z7238,Z2636,Z2636⟩,Z3732⟩,⟨⟨(R u4 Z560 4),(R Z5694 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1822 4),Z6833,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),Z7398,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4234 u23 23)⟩,⟨⟨Z864,Z5982,Z864,Z864⟩,⟨Z2021,Z6968,Z2021,Z2021⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7508 u110 110),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z4700⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5264 u23 23) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1235,Z6350,Z1235,Z1235⟩,⟨(R u15 Z2416 15),Z7155,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3427,Z7749,Z3427,Z3427⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z5528 u29 29) u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1533,Z6716,Z1533,Z1533⟩,⟨Z2671,Z7275,Z2671,Z2671⟩,Z3787⟩,⟨⟨(R u78 Z631 78),Z5738,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u68 Z1860 68),(R Z6882 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2878,Z7428,Z2878,Z2878⟩,(R Z4376 u29 29)⟩,⟨⟨Z917,Z6050,Z917,Z917⟩,⟨(R Z2056 u48 48),Z6999,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3097,(R Z7577 u64 64),Z3097,Z3097⟩,(R (R Z5062 u23 23) u86 86)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5303 u23 23) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1310,Z6454,Z1310,Z1310⟩,⟨(R u112 Z2500 112),Z7182,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3586,Z7806,Z3586,Z3586⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5558 u29 29) u63 63) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1663 1),Z6749,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2714 u120 120),Z7296,(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3861⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5823,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u117 Z1917 117),Z6906,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2938 121),Z7447,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4510 u63 63)⟩,⟨⟨(R u4 Z984 4),Z6118,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2166 106),(R (R Z7033 u64 64) u110 110),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3180 u64 64),Z7638,(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R (R (R Z5114 u29 29) u63 63) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25754 ok25754)
