import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s18913 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1080989263820882020) (lf 90119) (lf 90119)) (node (lf 12550758563) (lf 8486529214475047567450) (lf 12550758563) (lf 12550758563)) (node (lf 16174915785) (lf 7010591498306157215776) (lf 16174915785) (lf 16174915785)) (lf 16577781975)) (node (node (lf 13624369291) (lf 1026943867054456860) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 1022413882368851988) (lf 31339638464533) (lf 31339638464533)) (lf 104576584816600607743361050) (lf 3162383)) (node (node (lf 819738705199775878) (lf 123159664394326) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094074925) (lf 1022438072832983078) (lf 4094074925) (lf 4094074925)) (lf 57731139018789) (lf 3359067)) (node (node (lf 15033704592) (lf 8855473082258443518004) (lf 15033704592) (lf 15033704592)) (node (lf 98531217821732469624815622) (lf 7010483400919983849484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906676909) (lf 16912539772))) (node (node (node (lf 172037) (lf 12080021532) (lf 172037) (lf 172037)) (node (lf 8707709976289488486540) (lf 9298194966416557129828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728659) (lf 8560118003799113007142) (lf 1728659) (lf 1728659)) (lf 2072701)) (node (node (lf 81605370723237347941498886) (lf 1144052852273938460) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 1022425977131155478) (lf 31339772698647) (lf 31339772698647)) (lf 68725987057693) (lf 3211553)) (node (node (lf 12416393367) (lf 139653010145376) (lf 12416393367) (lf 12416393367)) (node (lf 4228341815) (lf 1044959920468590648) (lf 4228341815) (lf 4228341815)) (lf 9076870067985174806694) (lf 3359083)) (node (node (lf 8412490009117514285188) (lf 9371972912422530613306) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 8560280119092047478796) (lf 14564270279) (lf 14564270279)) (lf 17114718415) (lf 1144009971790233646))) (node (node (node (lf 204817) (lf 1035923578652311580) (lf 204817) (lf 204817)) (node (lf 8781505959233624260750) (lf 1022401787203895308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1098999269451923604) (lf 140204511707326)) (node (node (lf 11879456909) (lf 138550143057966) (lf 11879456909) (lf 11879456909)) (node (lf 8120639543) (lf 124804905287706) (lf 8120639543) (lf 8120639543)) (lf 69825498701915) (lf 3424565)) (node (node (lf 119859250946194) (lf 9371729710346070769708) (lf 119859250946194) (lf 119859250946194)) (node (lf 139650796044462) (lf 1044959921273897028) (lf 139650796044462) (lf 139650796044462)) (lf 8855486620552901755048) (lf 3539327)) (node (node (lf 8486322021408760414342) (lf 9371981929517390020684) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698537163) (lf 8117360107336654782484) (lf 14698537163) (lf 14698537163)) (lf 2007219) (lf 1026922978548154426))) (node (node (node (lf 1384601) (lf 1035940071326973980) (lf 1384601) (lf 1384601)) (node (lf 1080961228892078224) (lf 1022405085873045518) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1777753) (lf 991345)) (node (node (lf 7748434236364146507923) (lf 123157785346106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559987) (lf 1022418281489170468) (lf 105016045559987) (lf 105016045559987)) (lf 6510321697) (lf 3342661)) (node (node (lf 33537319477261) (lf 1008901982096457774) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624713411) (lf 7010429357724455305228) (lf 13624713411) (lf 13624713411)) (lf 1859755) (lf 12080685108)) (node (node (lf 12416524455) (lf 1144027563506466894) (lf 12416524455) (lf 12416524455)) (node (lf 15906480269) (lf 8560009910810986151962) (lf 15906480269) (lf 15906480269)) (lf 16980549861) (lf 1026938371845161046)))) (node (node (node (node (lf 1204357) (lf 1144039658604183652) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 8486529217773582450784) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079625) (lf 8560118000500578123808) (lf 16175079625) (lf 16175079625)) (lf 8121032793)) (node (node (lf 80999653353768227677749252) (lf 1135030259721961500) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916265447589) (lf 1022424877485293588) (lf 103916265447589) (lf 103916265447589)) (lf 1126020867820175514) (lf 3195157)) (node (node (lf 1253401) (lf 123159932829786) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 1022424879364341808) (lf 8389107757) (lf 8389107757)) (lf 128108474179749) (lf 3539291)) (node (node (lf 11208532131) (lf 1135006070466347060) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 6789140486433576091660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584211047) (lf 1008900883457245228))) (node (node (node (lf 1220741) (lf 14630469660) (lf 1220741) (lf 1220741)) (node (lf 26941189316623) (lf 1135032458745413732) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 7231952435987167510576) (lf 14698569923) (lf 14698569923)) (lf 1139548161054703836)) (node (node (lf 927837190414786694) (lf 123156845821996) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015777091751) (lf 1044959918186889238) (lf 105015777091751) (lf 105015777091751)) (lf 15101305051) (lf 3227941)) (node (node (lf 14563877013) (lf 138553766936676) (lf 14563877013) (lf 14563877013)) (node (lf 8523341879) (lf 1022438074309378108) (lf 8523341879) (lf 8523341879)) (lf 57731273498665) (lf 3482023)) (node (node (lf 1368103) (lf 9372026955618059157562) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 6789095454835348815892) (lf 15638012101) (lf 15638012101)) (lf 7584161841) (lf 1008905281503756340))) (node (node (node (lf 79791760605869320014184452) (lf 1144009971319816220) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7583703087) (lf 1022413881831981068) (lf 7583703087) (lf 7583703087)) (lf 52232775720983) (lf 8523849825)) (node (node (lf 1450129) (lf 131953475846196) (lf 1450129) (lf 1450129)) (node (lf 101717040857256) (lf 1022413883174158368) (lf 101717040857256) (lf 101717040857256)) (lf 69825364451407) (lf 3522871)) (node (node (lf 18143888236565) (lf 8412724198492798189612) (lf 18143888236565) (lf 18143888236565)) (node (lf 516153) (lf 1044959921408114758) (lf 516153) (lf 516153)) (lf 893003) (lf 95666571690012)) (node (node (lf 2751782949) (lf 8265105228598277226574) (lf 2751782949) (lf 2751782949)) (node (lf 8043708269824413548682) (lf 8117414150532183326740) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056419) (lf 1026932874287022156))) (node (node (node (lf 1138699) (lf 981897974504865820) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 1022418280012775438) (lf 3959873587) (lf 3959873587)) (lf 12691900407449987498008) (lf 3383707)) (node (node (lf 10182836931263069331460) (lf 139650460008506) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224227824150620029098) (lf 1022425978070679588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15101304993) (lf 3260743)) (node (node (lf 51129237020685) (lf 8043600170231632674868) (lf 51129237020685) (lf 51129237020685)) (node (lf 8338874188302428700867) (lf 6936651388628737638412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 8389501029) (lf 13825531982)) (node (node (lf 15637749925) (lf 9298140915524447191126) (lf 15637749925) (lf 15637749925)) (node (lf 52232104501263) (lf 8117396139432208695322) (lf 52232104501263) (lf 52232104501263)) (lf 16443547829) (lf 1144031962022789206)))) (node (node (node (node (lf 1204359) (lf 1135033558861054054) (lf 1204359) (lf 1204359)) (node (lf 103915728511141) (lf 8855473106447699329120) (lf 103915728511141) (lf 103915728511141)) (node (lf 1080977173958426768) (lf 855771896439357472) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 1024123)) (node (node (lf 81000834017453136398098436) (lf 1144039658134208540) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 6936804533563976614036) (lf 1044959918052671508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53332555817037) (lf 3211543)) (node (node (lf 2214797333) (lf 14630715482) (lf 2214797333) (lf 2214797333)) (node (lf 103916399665325) (lf 1044959919931719728) (lf 103916399665325) (lf 103916399665325)) (lf 9003074083391570215076) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 1008906380142968886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 8117360102938608271372) (lf 1646665) (lf 1646665)) (lf 7449927727) (lf 1135001673023848492))) (node (node (node (lf 122887) (lf 983068) (lf 122887) (lf 122887)) (node (lf 97318524510351) (lf 1135033558257041510) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836757) (lf 846773493277622320) (lf 14832836757) (lf 14832836757)) (lf 9335178535360133824700)) (node (node (lf 3288473615) (lf 139649520484396) (lf 3288473615) (lf 3288473615)) (node (lf 105015642742935) (lf 1022413882771505178) (lf 105015642742935) (lf 105015642742935)) (lf 16980353243) (lf 3227943)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 1022425979815510078) (lf 69823216705583) (lf 69823216705583)) (lf 66528037642341) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 8265123241897275113548) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302231115) (lf 6493974571253223391252) (lf 5302231115) (lf 5302231115)) (lf 16175145137) (lf 1144013270325116980))) (node (node (node (lf 1646727) (lf 1144013269854748700) (lf 1646727) (lf 1646727)) (node (lf 132503030849705) (lf 1022424876948422668) (lf 132503030849705) (lf 132503030849705)) (lf 135804250415303) (lf 1040505)) (node (node (lf 1812127763) (lf 102266795671606) (lf 1812127763) (lf 1812127763)) (node (lf 101716906541208) (lf 1022424878290599968) (lf 101716906541208) (lf 101716906541208)) (lf 53332690051161) (lf 3473723)) (node (node (lf 15944730714125) (lf 1026915281094344748) (lf 15944730714125) (lf 15944730714125)) (node (lf 499761) (lf 124809334472796) (lf 499761) (lf 499761)) (lf 1958125) (lf 125353386082332)) (node (node (lf 3288670245) (lf 8265123242996786741326) (lf 3288670245) (lf 3288670245)) (node (lf 13758980293) (lf 8560280123490093989908) (lf 13758980293) (lf 13758980293)) (lf 1728691) (lf 1135019265209892940))) (node (node (node (lf 9597722763) (lf 981902372551442460) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 1022438071222370318) (lf 12148170899) (lf 12148170899)) (lf 15101272265) (lf 3260681)) (node (node (lf 810731505810817156) (lf 13691191372) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548349) (lf 1044959919126413348) (lf 1548349) (lf 1548349)) (lf 827491) (lf 3440975)) (node (node (lf 1318945) (lf 981883682867068980) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 6936669403027247153164) (lf 15369543875) (lf 15369543875)) (lf 8389500973) (lf 15033475168)) (node (node (lf 3154485291) (lf 9298167937122211463254) (lf 3154485291) (lf 3154485291)) (node (lf 1071970524325265550) (lf 6789140497428692369440) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121147447) (lf 1026943867054456839)))) (node (node (node (node (lf 1335443) (lf 138547391594616) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 9372026976508780085344) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 6789149506826970382372) (lf 6107619411) (lf 6107619411)) (lf 2072827)) (node (node (lf 918828891648401540) (lf 131949449314332) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857884217955877012) (lf 1022408384944848918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 51133398229021) (lf 3326231)) (node (node (lf 5972959257) (lf 126458870415456) (lf 5972959257) (lf 5972959257)) (node (lf 103916332548268) (lf 1022425979412856888) (lf 103916332548268) (lf 103916332548268)) (lf 108203214782563297027211302) (lf 3408231)) (node (node (lf 99517413499043) (lf 1144014369366933558) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047028805) (lf 846753702068322316) (lf 7047028805) (lf 7047028805)) (lf 16175194319) (lf 1008901982968873006))) (node (node (node (lf 1171591) (lf 1080958476085461020) (lf 1171591) (lf 1171591)) (node (lf 105015105904783) (lf 1144052852273938552) (lf 105015105904783) (lf 105015105904783)) (node (lf 1098999269854691524) (lf 1044953867785846872) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 140204310388927)) (node (node (lf 9731956877) (lf 119858445107246) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 1022424877887946778) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16980353229) (lf 3391789)) (node (node (lf 120409073868947) (lf 16912449656) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551833775) (lf 1022425980218163268) (lf 140200551833775) (lf 140200551833775)) (lf 132506789404901) (lf 3416479)) (node (node (lf 127005338443943) (lf 8486511192379956658252) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980291) (lf 8117288049742616723476) (lf 13758980291) (lf 13758980291)) (lf 111830139851395718072385586) (lf 1026920779524898870))) (node (node (node (lf 1646725) (lf 1144016568389681180) (lf 1646725) (lf 1646725)) (node (lf 797232803100295312) (lf 124803965763596) (lf 797232803100295312) (lf 797232803100295312)) (lf 1108004270019068054) (lf 1024121)) (node (node (lf 14161191059) (lf 12214796342) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 124805307940896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 53332690018337) (lf 3547567)) (node (node (lf 51131384569883) (lf 9372026947921477763116) (lf 51131384569883) (lf 51131384569883)) (node (lf 466977) (lf 5903624713299868942348) (lf 466977) (lf 466977)) (lf 1958115) (lf 131948911755271)) (node (node (lf 7046832169) (lf 9298140911126400680014) (lf 7046832169) (lf 7046832169)) (node (lf 14832738501) (lf 7010483408616565243930) (lf 14832738501) (lf 14832738501)) (lf 8121131061) (lf 1135020364721520718))) (node (node (node (lf 10403045515) (lf 1008926169741606940) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 1022401787740766228) (lf 12550824099) (lf 12550824099)) (lf 52233044189211) (lf 3195149)) (node (node (lf 84023517546404981246148614) (lf 13825409102) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107771) (lf 1022421580158320678) (lf 8389107771) (lf 8389107771)) (lf 1859779) (lf 3227993)) (node (node (lf 10625756950164750401552) (lf 9371954894725486215220) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1630279) (lf 8559982881516640485388) (lf 1630279) (lf 1630279)) (lf 16175177933) (lf 16107233392)) (node (node (lf 11611234467) (lf 8412724223781565628506) (lf 11611234467) (lf 11611234467)) (node (lf 15101190345) (lf 7010555469509138186272) (lf 15101190345) (lf 15101190345)) (lf 7986667575) (lf 1135030260326170720))))) (node (node (node (node (node (lf 155659) (lf 125352379449349) (lf 155659) (lf 155659)) (node (lf 12550758539) (lf 8855464095949909688410) (lf 12550758539) (lf 12550758539)) (node (lf 16175079629) (lf 7231952427191074488352) (lf 16175079629) (lf 16175079629)) (lf 16577781943)) (node (node (lf 7453250302387237781643) (lf 1035951066443415580) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 1022418280415428628) (lf 33538661720085) (lf 33538661720085)) (lf 104576584825607806998102042) (lf 3211535)) (node (node (lf 963853893275631750) (lf 125358687682646) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074909) (lf 124805710594086) (lf 4094074909) (lf 4094074909)) (lf 107598678076773038304280644) (lf 3440987)) (node (node (lf 123156108083344) (lf 1035926878395613236) (lf 123156108083344) (lf 123156108083344)) (node (lf 98531217821735768226848774) (lf 8117288045344570212364) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16980484301) (lf 17046741118))) (node (node (node (lf 303109) (lf 12482723868) (lf 303109) (lf 303109)) (node (lf 8707709974640019669132) (lf 9371981942711529554020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698602707) (lf 846767995719483430) (lf 14698602707) (lf 14698602707)) (lf 8389369917)) (node (node (lf 783705509597364358) (lf 95669054717996) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 34638307581975) (lf 1022435872735952918) (lf 34638307581975) (lf 34638307581975)) (lf 68725718491165) (lf 3244321)) (node (node (lf 14563877015) (lf 126459138850916) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 1022424880169648188) (lf 4228341807) (lf 4228341807)) (lf 1908841) (lf 3457387)) (node (node (lf 8412526037914533249156) (lf 8855473085556978401338) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 846754801579950094) (lf 15638012103) (lf 15638012103)) (lf 17114718383) (lf 1144009971924451374))) (node (node (node (lf 335889) (lf 1080959575597105180) (lf 335889) (lf 335889)) (node (lf 1450033) (lf 1022405085738827788) (lf 1450033) (lf 1450033)) (lf 1098999269854576788) (lf 1148555360443678910)) (node (node (lf 1187981) (lf 139649654702126) (lf 1187981) (lf 1187981)) (node (lf 8120639541) (lf 1044959918455324698) (lf 8120639541) (lf 8120639541)) (lf 69825498701903) (lf 3522869)) (node (node (lf 119859250946186) (lf 9371756731943835041836) (lf 119859250946186) (lf 119859250946186)) (node (lf 139650796011694) (lf 1022435875957178438) (lf 139650796011694) (lf 139650796011694)) (lf 1049465172316979368) (lf 1089564)) (node (node (lf 8486322024707362447494) (lf 9298239989218691383372) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13893197963) (lf 8560081965106489327636) (lf 13893197963) (lf 13893197963)) (lf 2023651) (lf 102263507845178))) (node (node (node (lf 1646745) (lf 112158239719452) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 1022407284896333838) (lf 1466419) (lf 1466419)) (lf 66526963769431) (lf 991329)) (node (node (lf 1220629) (lf 131953878499386) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 1022420480512458788) (lf 105016045559979) (lf 105016045559979)) (lf 6510288929) (lf 3162439)) (node (node (lf 51129505521677) (lf 9371954891426951331886) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161584323) (lf 8117234002149041668108) (lf 14161584323) (lf 14161584323)) (lf 1663147) (lf 12214902838)) (node (node (lf 15637749927) (lf 8265123247394833252438) (lf 15637749927) (lf 15637749927)) (node (lf 8707854107422429315212) (lf 8117360110635189665818) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2072821) (lf 1035945571099918422)))) (node (node (node (node (lf 1335429) (lf 1080990363332509798) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 8855464099248444571744) (lf 33538124849165) (lf 33538124849165)) (node (lf 16175079569) (lf 8117414157129253093408) (lf 16175079569) (lf 16175079569)) (lf 8121032761)) (node (node (lf 81000833945388945089052676) (lf 1144037459110920220) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916265447573) (lf 1022425976996937748) (lf 103916265447573) (lf 103916265447573)) (lf 9224362949183415074970) (lf 3227925)) (node (node (lf 1677910037) (lf 125358956118106) (lf 1677910037) (lf 1677910037)) (node (lf 8389107741) (lf 1022435874480783408) (lf 8389107741) (lf 8389107741)) (lf 9003074085041039229124) (lf 3342685)) (node (node (lf 8338730055520019054755) (lf 1144013269855305780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 8117306059743079727116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584210991) (lf 1026915281966759980))) (node (node (node (lf 1351813) (lf 15033171996) (lf 1351813) (lf 1351813)) (node (lf 34637770711055) (lf 1144039658134372452) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569875) (lf 828759094768107568) (lf 14698569875) (lf 14698569875)) (lf 1139548161054703804)) (node (node (lf 1187857) (lf 131952938975276) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 1022405086678351898) (lf 105015777091735) (lf 105015777091735)) (lf 123709890977997) (lf 3260709)) (node (node (lf 12416458905) (lf 139653278580836) (lf 12416458905) (lf 12416458905)) (node (lf 8523341871) (lf 124807186989116) (lf 8523341871) (lf 8523341871)) (lf 66528037642343) (lf 3424627)) (node (node (lf 56628540153895) (lf 1144016568390189114) (lf 56628540153895) (lf 56628540153895)) (node (lf 1777865) (lf 7010456383720266088468) (lf 1777865) (lf 1777865)) (lf 13577312605488510992432) (lf 1080962875541815348))) (node (node (node (lf 1187975) (lf 1008905279020367900) (lf 1187975) (lf 1187975)) (node (lf 7583703085) (lf 1022418279878557708) (lf 7583703085) (lf 7583703085)) (lf 48934106488855) (lf 1040509)) (node (node (lf 1204243) (lf 12080578612) (lf 1204243) (lf 1204243)) (node (lf 101717040857240) (lf 1022418281220735008) (lf 101717040857240) (lf 101717040857240)) (lf 69825364418639) (lf 3359035)) (node (node (lf 18143888236557) (lf 8486511174787770613804) (lf 18143888236557) (lf 18143888236557)) (node (lf 516145) (lf 1022438076188426328) (lf 516145) (lf 516145)) (lf 811083) (lf 117656804573212)) (node (node (lf 3288670247) (lf 8855401038958056620110) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 846758100114833428) (lf 1679437) (lf 1679437)) (lf 2056371) (lf 1035940073541779532))) (node (node (node (lf 1006739467) (lf 1008919572671741980) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 1022424877082640398) (lf 12282405043) (lf 12282405043)) (lf 103972048137830297584074776) (lf 3178761)) (node (node (lf 99516071190675) (lf 119860458373196) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227824150620029082) (lf 1022435873675477028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15101272225) (lf 3293511)) (node (node (lf 51131384569877) (lf 819754096281436212) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 5903651734897633214476) (lf 1613893) (lf 1613893)) (lf 7315693645) (lf 14362386518)) (node (node (lf 12416589993) (lf 8412724221582542372950) (lf 12416589993) (lf 12416589993)) (node (lf 12322920488879339946054) (lf 972862188216320026) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 2007221) (lf 119855693889626)))) (node (node (node (node (lf 1204363) (lf 1144040758115811430) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 1035951067651424352) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069697327248) (lf 990879885260718112) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 1040507)) (node (node (lf 774698310208405636) (lf 1080990361923141660) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759972) (lf 1022401787874983958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 68725987057755) (lf 3227927)) (node (node (lf 3825410069) (lf 138553095848026) (lf 3825410069) (lf 3825410069)) (node (lf 139100906021045) (lf 1022420481854636088) (lf 139100906021045) (lf 139100906021045)) (lf 57731273252903) (lf 3375461)) (node (node (lf 88255274378863047984037892) (lf 9371954895824997842998) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 8560081960708442816524) (lf 4899528773) (lf 4899528773)) (lf 7449731119) (lf 1144008872278605868))) (node (node (node (lf 188423) (lf 16912449564) (lf 188423) (lf 188423)) (node (lf 105015240155303) (lf 1144040757646000230) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564237461) (lf 8560280138883256778800) (lf 14564237461) (lf 14564237461)) (lf 2089087)) (node (node (lf 2214731789) (lf 102266258800686) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 1022418280818081818) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101305037) (lf 3260711)) (node (node (lf 50031738724379) (lf 16107110512) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309487) (lf 1022435875420307518) (lf 105015911309487) (lf 105015911309487)) (lf 108807751456828358694338600) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 8412697194487219961932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107537483) (lf 6789122476433113088020) (lf 6107537483) (lf 6107537483)) (lf 1085498367919587504) (lf 837769595174993974))) (node (node (node (lf 1187973) (lf 1008906378532012060) (lf 1187973) (lf 1187973)) (node (lf 132503030849681) (lf 1022425976460066828) (lf 132503030849681) (lf 132503030849681)) (lf 119311441649815) (lf 1040497)) (node (node (lf 10134659219) (lf 119858981978166) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1022425977802244128) (lf 1531963) (lf 1531963)) (lf 6510338141) (lf 3506491)) (node (node (lf 33537051025429) (lf 9298185928430976794668) (lf 33537051025429) (lf 33537051025429)) (node (lf 499745) (lf 1044959922884509788) (lf 499745) (lf 499745)) (lf 1941731) (lf 126450682527751)) (node (node (lf 3825541157) (lf 8412697195586731589710) (lf 3825541157) (lf 3825541157)) (node (lf 14832738507) (lf 6493974574551758274586) (lf 14832738507) (lf 14832738507)) (lf 9224480056518695862450) (lf 1144026464464650316))) (node (node (node (lf 10403029131) (lf 1008923970718318620) (lf 10403029131) (lf 10403029131)) (node (lf 12550856883) (lf 124804099981326) (lf 12550856883) (lf 12550856883)) (lf 15101272217) (lf 3293449)) (node (node (lf 1237015) (lf 138552156323916) (lf 1237015) (lf 1237015)) (node (lf 4094124085) (lf 1022413883576811558) (lf 4094124085) (lf 4094124085)) (lf 843875) (lf 3424599)) (node (node (lf 2214830105) (lf 8412724202890844700724) (lf 2214830105) (lf 2214830105)) (node (lf 13758963909) (lf 7010456379322219577356) (lf 13758963909) (lf 13758963909)) (lf 7315497005) (lf 15033491552)) (node (node (lf 3959791659) (lf 9371954913417183887446) (lf 3959791659) (lf 3959791659)) (node (lf 15101190349) (lf 8117306070738196004896) (lf 15101190349) (lf 15101190349)) (lf 8523800679) (lf 1035951068523839584)))) (node (node (node (node (lf 1597587) (lf 139646903238776) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 1144037459111116896) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1761491) (lf 6789194542823244169252) (lf 1761491) (lf 1761491)) (lf 2089211)) (node (node (lf 1171471) (lf 1144046255204073500) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 1022418280549646358) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 68725718605853) (lf 3195163)) (node (node (lf 5973155865) (lf 131956428636256) (lf 5973155865) (lf 5973155865)) (node (lf 138551150198964) (lf 1022435875017654328) (lf 138551150198964) (lf 138551150198964)) (lf 9076870068535266394310) (lf 3457383)) (node (node (lf 125906229436579) (lf 9372080996614564446262) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159881) (lf 8117423153333391573004) (lf 7047159881) (lf 7047159881)) (lf 16175194287) (lf 1080959577006932014))) (node (node (node (lf 1237127) (lf 1144008871808172060) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 1022395190134030348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 990910679371776148) (lf 140204511772910)) (node (node (lf 11879456911) (lf 123156980039726) (lf 11879456911) (lf 11879456911)) (node (lf 1515577) (lf 1022425977399590938) (lf 1515577) (lf 1515577)) (lf 1135030266232520908) (lf 3457325)) (node (node (lf 120409073868939) (lf 17046683768) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015844192430) (lf 1022435875822960708) (lf 105015844192430) (lf 105015844192430)) (lf 132506789404841) (lf 3441021)) (node (node (lf 127005875364007) (lf 9298167931624653324364) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698520779) (lf 720657310548230164) (lf 14698520779) (lf 14698520779)) (lf 2023669) (lf 100064484589622))) (node (node (node (lf 1253521) (lf 981896874993221660) (lf 1253521) (lf 1253521)) (node (lf 1080961229026328744) (lf 1044959917515800588) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 9076770979996205891734) (lf 1024113)) (node (node (lf 10403111059) (lf 138550679928886) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550600218) (lf 1044959918857977888) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 6510338081) (lf 3178821)) (node (node (lf 18143888187405) (lf 1144008871808794668) (lf 18143888187405) (lf 18143888187405)) (node (lf 401441) (lf 6493920523659648335884) (lf 401441) (lf 401441)) (lf 1958091) (lf 8926461980)) (node (node (lf 7046897705) (lf 1008919574282502222) (lf 7046897705) (lf 7046897705)) (node (lf 15906480325) (lf 7969714100451206758426) (lf 15906480325) (lf 15906480325)) (lf 8389566565) (lf 1144027564110495822))) (node (node (node (lf 11476787339) (lf 1026940568519524380) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 1022405086275698708) (lf 1482805) (lf 1482805)) (lf 104576584825608357357961290) (lf 3244301)) (node (node (lf 118207768879251) (lf 138552290541646) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064504349) (lf 1022424878693253158) (lf 33539064504349) (lf 33539064504349)) (lf 1859747) (lf 3277145)) (node (node (lf 10805772432) (lf 8486529193584326639668) (lf 10805772432) (lf 10805772432)) (node (lf 56630687948871) (lf 6493974566855176880140) (lf 56630687948871) (lf 56630687948871)) (lf 16175177901) (lf 1089656)) (node (node (lf 12550774955) (lf 8855446081551400173658) (lf 12550774955) (lf 12550774955)) (node (lf 16175079631) (lf 8117360113933724549152) (lf 16175079631) (lf 16175079631)) (lf 17114783975) (lf 1144037459580928096))))) (node (node (node (node (node (lf 286731) (lf 125353252028516) (lf 286731) (lf 286731)) (node (lf 1417261) (lf 9372026973210245202010) (lf 1417261) (lf 1417261)) (node (lf 15101173905) (lf 8117396142730743578656) (lf 15101173905) (lf 15101173905)) (lf 16577650871)) (node (node (lf 1155085) (lf 1080987063388209180) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 1022420479438716948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1126020867820241098) (lf 3244303)) (node (node (lf 963870386017198214) (lf 14362280022) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8389107765) (lf 1044959919260631078) (lf 8389107765) (lf 8389107765)) (lf 107598678076773038304280612) (lf 3473755)) (node (node (lf 123156108083344) (lf 1080962874669400116) (lf 123156108083344) (lf 123156108083344)) (node (lf 118211393167559) (lf 720652912501719052) (lf 118211393167559) (lf 118211393167559)) (lf 16980484269) (lf 17046757502))) (node (node (node (lf 565253) (lf 13825064988) (lf 565253) (lf 565253)) (node (lf 8707709976289488437388) (lf 9298240002412830916708) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134467) (lf 6936804530807277813808) (lf 14430134467) (lf 14430134467)) (lf 114852565098911132447113276)) (node (node (lf 927820697673220230) (lf 102266124582956) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93696104730989123407855654) (lf 1022438071759241238) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 12839366271999406604316) (lf 3277089)) (node (node (lf 10805780629) (lf 131956697071716) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 1022425979681292348) (lf 8523341883) (lf 8523341883)) (lf 62129454243941) (lf 3285391)) (node (node (lf 8412526040113556504708) (lf 1035930176930496570) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646789) (lf 5903651739295679725588) (lf 1646789) (lf 1646789)) (lf 16040714415) (lf 819754097153851444))) (node (node (node (lf 598033) (lf 95665565057052) (lf 598033) (lf 598033)) (node (lf 3288719405) (lf 1022407284762116108) (lf 3288719405) (lf 3288719405)) (lf 1761367) (lf 8523849849)) (node (node (lf 11879587985) (lf 100067638165556) (lf 11879587985) (lf 11879587985)) (node (lf 101717107974313) (lf 1022407286104293408) (lf 101717107974313) (lf 101717107974313)) (lf 52232909938767) (lf 3424567)) (node (node (lf 981886983751221386) (lf 9371783753541599313964) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228358177) (lf 1022438074980466758) (lf 4228358177) (lf 4228358177)) (lf 1080992019110232232) (lf 1105948)) (node (node (lf 8486322024707295297670) (lf 9372026965513663807564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698504387) (lf 6936804515414115024916) (lf 14698504387) (lf 14698504387)) (lf 2023635) (lf 1135009369605242938))) (node (node (node (lf 1646761) (lf 1135019264605519900) (lf 1646761) (lf 1646761)) (node (lf 3691421747) (lf 1022408384407977998) (lf 3691421747) (lf 3691421747)) (lf 12691900407449987498056) (lf 925793)) (node (node (lf 83417800140907063963435012) (lf 12483231802) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105016045559963) (lf 1022421580024102948) (lf 105016045559963) (lf 105016045559963)) (lf 15101305049) (lf 3211591)) (node (node (lf 51131384602653) (lf 9372026949020989390894) (lf 51131384602653) (lf 51131384602653)) (node (lf 14161600707) (lf 666609716973174796) (lf 14161600707) (lf 14161600707)) (lf 9224444023323630321834) (lf 12483338298)) (node (node (lf 11879653541) (lf 8855419057754612645974) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 7010591495007622332442) (lf 1695823) (lf 1695823)) (lf 16980549813) (lf 117656804851798)))) (node (node (node (node (lf 1597573) (lf 126451891093509) (lf 1597573) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 1026943868396666976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1080987069697327304) (lf 846764697184600096) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 8120901689)) (node (node (lf 81000834017446539126980612) (lf 1080989262411497500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 1022435872601735188) (lf 101716973625493) (lf 101716973625493)) (lf 1126020317460381850) (lf 3277077)) (node (node (lf 2214797335) (lf 126458467762266) (lf 2214797335) (lf 2214797335)) (node (lf 68723570810925) (lf 1022438073504071728) (lf 68723570810925) (lf 68723570810925)) (lf 9003074085041039229092) (lf 3277151)) (node (node (lf 1351717) (lf 9372080995515052818484) (lf 1351717) (lf 1351717)) (node (lf 8486466157489772093574) (lf 6789194529629104635916) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 8523735143) (lf 1080958477495304236))) (node (node (node (lf 1613957) (lf 15435874332) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169894) (lf 9298240003512342544486) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564352149) (lf 8560118009296671146032) (lf 14564352149) (lf 14564352149)) (lf 1139548161054572732)) (node (node (lf 1140973581) (lf 11543707692) (lf 1140973581) (lf 1140973581)) (node (lf 135802505339063) (lf 1022407285701640218) (lf 135802505339063) (lf 135802505339063)) (lf 139103322218715) (lf 3309861)) (node (node (lf 14563942553) (lf 15436021862) (lf 14563942553) (lf 14563942553)) (node (lf 34638576148527) (lf 1044959920737026108) (lf 34638576148527) (lf 34638576148527)) (lf 66527500755017) (lf 3539315)) (node (node (lf 56628003266595) (lf 9372080998813587701818) (lf 56628003266595) (lf 56628003266595)) (node (lf 1908937) (lf 8117261028144852451348) (lf 1908937) (lf 1908937)) (lf 16175194289) (lf 98964972961844))) (node (node (node (lf 1253511) (lf 1080962874132037660) (lf 1253511) (lf 1253511)) (node (lf 97318524526761) (lf 1022420478901846028) (lf 97318524526761) (lf 97318524526761)) (lf 52232641372183) (lf 8523817073)) (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (node (lf 833265998702641304) (lf 1022420480244023328) (lf 833265998702641304) (lf 833265998702641304)) (lf 12913153249393756520526) (lf 3391803)) (node (node (lf 33537319477275) (lf 9371954890327439704108) (lf 33537319477275) (lf 33537319477275)) (node (lf 516129) (lf 124809066037336) (lf 516129) (lf 516129)) (lf 811051) (lf 125353251864604)) (node (node (lf 3825541159) (lf 963883578008715342) (lf 3825541159) (lf 3825541159)) (node (lf 51132458639373) (lf 8117423157731438084116) (lf 51132458639373) (lf 51132458639373)) (lf 1859795) (lf 112159112495180))) (node (node (node (lf 1812045835) (lf 1026933971449659420) (lf 1812045835) (lf 1812045835)) (node (lf 12550840499) (lf 1022425976594284558) (lf 12550840499) (lf 12550840499)) (lf 12691900407449987383320) (lf 3211529)) (node (node (lf 12147925139) (lf 123158993305676) (lf 12147925139) (lf 12147925139)) (node (lf 9224218816401005428890) (lf 1022438072698765348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 123709823844512) (lf 3342663)) (node (node (lf 51131384569869) (lf 9297978767246163886132) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953832472922519257092) (lf 6493947545257412608012) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 7315693613) (lf 14630821978)) (node (node (lf 15637815465) (lf 8486511197877514797142) (lf 15637815465) (lf 15637815465)) (node (lf 13893197967) (lf 990876586725834778) (lf 13893197967) (lf 13893197967)) (lf 2023543) (lf 1144034161046044762)))) (node (node (node (node (lf 1335435) (lf 1135039056419192944) (lf 1335435) (lf 1335435)) (node (lf 103915728511117) (lf 9371981940512506298464) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080987069697294480) (lf 8560280130087163756576) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 1007707)) (node (node (lf 918813498284261508) (lf 126451891093532) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759956) (lf 1022405086409916438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332555816989) (lf 3277079)) (node (node (lf 5972893717) (lf 139652607492186) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021037) (lf 1022421581366280248) (lf 139100906021037) (lf 139100906021037)) (lf 108203214782563847118798918) (lf 3457381)) (node (node (lf 88255274414891845003001860) (lf 8486529194683838267446) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286983) (lf 8117396131735627300876) (lf 5973286983) (lf 5973286983)) (lf 16175194343) (lf 918829990421299246))) (node (node (node (lf 319495) (lf 17046683676) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 1135039055815180400) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449493) (lf 972878680890736696) (lf 16443449493) (lf 16443449493)) (lf 8523604031)) (node (node (lf 3288473613) (lf 113261375242286) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 1022420479841370138) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16980386013) (lf 3309863)) (node (node (lf 10404369013426366930962) (lf 138554572243056) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 140200551866551) (lf 1022438074443595838) (lf 140200551866551) (lf 140200551866551)) (lf 108807751488355205487591464) (lf 3219847)) (node (node (lf 88859811120682653817520134) (lf 9298140910026889052236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 6936696429023057936404) (lf 6107553867) (lf 6107553867)) (lf 958547) (lf 963870384875814966))) (node (node (node (lf 1253509) (lf 1080963973643681820) (lf 1253509) (lf 1253509)) (node (lf 132503030833321) (lf 1022435872064864268) (lf 132503030833321) (lf 132503030833321)) (lf 1108004270019068102) (lf 1040481)) (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (node (lf 34638710399003) (lf 1022435873407041568) (lf 34638710399003) (lf 34638710399003)) (lf 53332690051105) (lf 3522875)) (node (node (lf 51129237069845) (lf 9371972904725949218860) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825606689) (lf 127558583386206) (lf 3825606689) (lf 3825606689)) (lf 1941707) (lf 126452897726492)) (node (node (lf 7046766629) (lf 8855419053356566134862) (lf 7046766629) (lf 7046766629)) (node (lf 13758980237) (lf 6789122479731647971354) (lf 13758980237) (lf 13758980237)) (lf 2007157) (lf 963883579015348302))) (node (node (node (lf 11476770955) (lf 1080981565829988380) (lf 11476770955) (lf 11476770955)) (node (lf 12282388643) (lf 1044959917650018318) (lf 12282388643) (lf 12282388643)) (lf 1008925627905540248) (lf 3326217)) (node (node (lf 10256632912558071889926) (lf 119860592590926) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094124077) (lf 1022418281623388198) (lf 4094124077) (lf 4094124077)) (lf 1876195) (lf 3178841)) (node (node (lf 2214830097) (lf 8486511179185817124916) (lf 2214830097) (lf 2214830097)) (node (lf 15369609413) (lf 8117261023746805940236) (lf 15369609413) (lf 15369609413)) (lf 16175177957) (lf 15436128358)) (node (node (lf 3959808043) (lf 9371972927815693402198) (lf 3959808043) (lf 3959808043)) (node (lf 16174932173) (lf 6789194540624220913696) (lf 16174932173) (lf 16174932173)) (lf 7986798679) (lf 123154228772960)))) (node (node (node (node (lf 7158066364012550996100) (lf 139647037456504) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 9372081019704308629600) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794259) (lf 6936768495413189017636) (lf 1794259) (lf 1794259)) (lf 2056411)) (node (node (lf 9961448974183116652550) (lf 138546787581980) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1499191) (lf 1022420479572934678) (lf 1499191) (lf 1499191)) (lf 68725987057741) (lf 3490077)) (node (node (lf 10268893333) (lf 15033368672) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198956) (lf 1022438074040942648) (lf 138551150198956) (lf 138551150198956)) (lf 9076870068535266394278) (lf 3539303)) (node (node (lf 99517413531813) (lf 8486511182484352008250) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 8560262104693537964044) (lf 13490512069) (lf 13490512069)) (lf 17114718439) (lf 95666438078510))) (node (node (node (lf 1368199) (lf 1008901980485435420) (lf 1368199) (lf 1368199)) (node (lf 8781442908838841073806) (lf 1022398488668962828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1098999269854691476) (lf 1148555360443678910)) (node (node (lf 1187983) (lf 126455514972206) (lf 1187983) (lf 1187983)) (node (lf 3825655861) (lf 1022435873004388378) (lf 3825655861) (lf 3825655861)) (lf 53332690034775) (lf 3408175)) (node (node (lf 102264984453258) (lf 139654889193596) (lf 102264984453258) (lf 102264984453258)) (node (lf 1144019321196298414) (lf 1022438074846249028) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1080992019110461640) (lf 3473789)) (node (node (lf 6715398561535624495238) (lf 9371954907919625748556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980235) (lf 8560009907512451268628) (lf 13758980235) (lf 13758980235)) (lf 2007267) (lf 1135007170581987382))) (node (node (node (lf 1384593) (lf 1008918473160097820) (lf 1384593) (lf 1384593)) (node (lf 1080961229026328720) (lf 1022398488803180558) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1108004270018969750) (lf 1024097)) (node (node (lf 12013756563) (lf 139650191573046) (lf 12013756563) (lf 12013756563)) (node (lf 94905178115550791936065562) (lf 1022408385884373028) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6510321753) (lf 3195205)) (node (node (lf 33537319477269) (lf 9371783754641110941742) (lf 33537319477269) (lf 33537319477269)) (node (lf 4765294659) (lf 6789068428839538032652) (lf 4765294659) (lf 4765294659)) (lf 1958059) (lf 8053293063)) (node (node (lf 11342766245) (lf 8486529207877977800782) (lf 11342766245) (lf 11342766245)) (node (lf 13758931085) (lf 8117288053041151606810) (lf 13758931085) (lf 13758931085)) (lf 8389566517) (lf 981902375571374166))) (node (node (node (lf 13624270987) (lf 1080983764853276700) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 1022407285298987028) (lf 33538930286629) (lf 33538930286629)) (lf 104576584825608357357961242) (lf 3260685)) (node (node (lf 118209782161559) (lf 139651802185806) (lf 118209782161559) (lf 118209782161559)) (node (lf 33539064438813) (lf 1022425978204897318) (lf 33539064438813) (lf 33539064438813)) (lf 1876069) (lf 3293529)) (node (node (lf 123156108083344) (lf 8855464075059188760628) (lf 123156108083344) (lf 123156108083344)) (node (lf 98530627489893313900199942) (lf 6789122472035066576908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16980484325) (lf 1106040)) (node (node (lf 11611234443) (lf 9298167939321234718810) (lf 11611234443) (lf 11611234443)) (node (lf 15101190289) (lf 792721501656055840) (lf 15101190289) (lf 15101190289)) (lf 17114783959) (lf 1035953267547095140))))) (node (node (node (node (node (lf 1138821) (lf 1135032459349426276) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 1144034160576233562) (lf 33538393350181) (lf 33538393350181)) (node (lf 16174915729) (lf 828750298675085344) (lf 16174915729) (lf 16174915729)) (lf 1144050110474928310)) (node (node (lf 42334217805837) (lf 123153356161052) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996995733) (lf 1022421578950361108) (lf 103915996995733) (lf 103915996995733)) (lf 1126020867820241050) (lf 3260687)) (node (node (lf 963870385950048390) (lf 138552827412566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 1022418282294476848) (lf 4094009373) (lf 4094009373)) (lf 130307766132933) (lf 3490139)) (node (node (lf 2617548835) (lf 9372026952319524274228) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 8560009903114404757516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906480301) (lf 783720902088310828))) (node (node (node (lf 1155205) (lf 14362001436) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 9372026978707803340900) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 7010591507102250238000) (lf 14430134419) (lf 14430134419)) (lf 139104127525053)) (node (node (lf 7600842263877932630150) (lf 119858310889516) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015777091763) (lf 124804636852246) (lf 105015777091763) (lf 105015777091763)) (lf 12839492374438441746460) (lf 3195173)) (node (node (lf 12416393365) (lf 15301804132) (lf 12416393365) (lf 12416393365)) (node (lf 4228309039) (lf 1022435875286089788) (lf 4228309039) (lf 4228309039)) (lf 66527500755045) (lf 3457393)) (node (node (lf 8412526040113757855876) (lf 9298194943326812946490) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270277) (lf 6493947549655459119124) (lf 14564270277) (lf 14564270277)) (lf 1974385) (lf 837768495663366196))) (node (node (node (lf 598041) (lf 1135002771930857500) (lf 598041) (lf 598041)) (node (lf 62125695688749) (lf 1022408384273760268) (lf 62125695688749) (lf 62125695688749)) (lf 52232775721031) (lf 8523849841)) (node (node (lf 1319057) (lf 119858847760436) (lf 1319057) (lf 1319057)) (node (lf 101717107974297) (lf 1022408385615937568) (lf 101717107974297) (lf 101717107974297)) (lf 69825364451415) (lf 3473719)) (node (node (lf 981886983751221386) (lf 8265105209906579554348) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228325409) (lf 124807858077766) (lf 4228325409) (lf 4228325409)) (lf 1080992018976014504) (lf 95666437472284)) (node (node (lf 1384489) (lf 1144026463994839116) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 8117396136133673811988) (lf 14698504331) (lf 14698504331)) (lf 2023603) (lf 1144016568860000314))) (node (node (node (lf 7379454317793767374980) (lf 963883575726948380) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 1022413881966198798) (lf 3959857203) (lf 3959857203)) (lf 12691792317210438467608) (lf 3514795)) (node (node (lf 10182728842672787832836) (lf 138550948364346) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015911211163) (lf 1022424878559035428) (lf 105015911211163) (lf 105015911211163)) (lf 123709890961569) (lf 3227975)) (node (node (lf 33537050976269) (lf 1144009971320422446) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161633475) (lf 8559955859918876213260) (lf 14161633475) (lf 14161633475)) (lf 7584194661) (lf 13825515598)) (node (node (lf 12416524453) (lf 981902374564741206) (lf 12416524453) (lf 12416524453)) (node (lf 52232104534031) (lf 7305739400187512029210) (lf 52232104534031) (lf 52232104534031)) (lf 2007269) (lf 1135024762902249558)))) (node (node (node (node (lf 1138823) (lf 126452763656294) (lf 1138823) (lf 1138823)) (node (lf 103915460059277) (lf 9371972933313251541088) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008919579920498832) (lf 8117423164328507850784) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 66527500640313)) (node (node (lf 81000834017453136196747268) (lf 125352379449372) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915996881045) (lf 1022438071625023508) (lf 103915996881045) (lf 103915996881045)) (lf 1810525) (lf 3162391)) (node (node (lf 5972893719) (lf 131956025983066) (lf 5972893719) (lf 5972893719)) (node (lf 68723570745373) (lf 124806381682736) (lf 68723570745373) (lf 68723570745373)) (lf 8707908163813707907236) (lf 3318163)) (node (node (lf 55528894341157) (lf 981884782378696758) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 6936768482219049484300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449927759) (lf 94566926450732))) (node (node (node (lf 1105927) (lf 16107044892) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 9372026979807314968678) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832836805) (lf 8117414165925346115632) (lf 14832836805) (lf 14832836805)) (lf 1139548160517701820)) (node (node (lf 2214731791) (lf 138550008840236) (lf 2214731791) (lf 2214731791)) (node (lf 101717107859607) (lf 1022408385213284378) (lf 101717107859607) (lf 101717107859607)) (lf 14832853197) (lf 3162407)) (node (node (lf 14564139161) (lf 138553901154406) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 1022424880303865918) (lf 69823216705591) (lf 69823216705591)) (lf 66527500754985) (lf 3252619)) (node (node (lf 56628540203047) (lf 8265105227498765598796) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638143177) (lf 693635712783958036) (lf 15638143177) (lf 15638143177)) (lf 16175177905) (lf 1135006071070359604))) (node (node (node (lf 1384583) (lf 98964099989532) (lf 1384583) (lf 1384583)) (node (lf 132503030849709) (lf 1022421578413490188) (lf 132503030849709) (lf 132503030849709)) (lf 103367511432038939215151174) (lf 8523817057)) (node (node (lf 1812111379) (lf 139650057355316) (lf 1812111379) (lf 1812111379)) (node (lf 101717040758936) (lf 1022421579755667488) (lf 101717040758936) (lf 101717040758936)) (lf 1843297) (lf 3440955)) (node (node (lf 51129505521691) (lf 8855464070661142249516) (lf 51129505521691) (lf 51129505521691)) (node (lf 499769) (lf 1044959922616074328) (lf 499769) (lf 499769)) (lf 109412288176133264657432618) (lf 125351036682247)) (node (node (lf 7046766631) (lf 9298122896727891165262) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285601153092) (lf 990873288190951444) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1859763) (lf 112159246712908))) (node (node (node (lf 1812062219) (lf 1035941170838618140) (lf 1812062219) (lf 1812062219)) (node (lf 12148170915) (lf 1022435872199081998) (lf 12148170915) (lf 12148170915)) (lf 15101272279) (lf 3227913)) (node (node (lf 12147957909) (lf 131955086458956) (lf 12147957909) (lf 12147957909)) (node (lf 9224227823600260169882) (lf 124805576376356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1859683) (lf 3457357)) (node (node (lf 85837127663781805736280076) (lf 9371765743541136310324) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681079912863791333380) (lf 6789095450437302304780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8389501005) (lf 14630838362)) (node (node (lf 15637881001) (lf 1008923972329013334) (lf 15637881001) (lf 15637881001)) (node (lf 13893165199) (lf 8560280126788628873242) (lf 13893165199) (lf 13893165199)) (lf 8121147479) (lf 1026943867054456837)))) (node (node (node (node (lf 1597579) (lf 1144046255673950320) (lf 1597579) (lf 1597579)) (node (lf 130304812916909) (lf 1080987063925211232) (lf 130304812916909) (lf 130304812916909)) (node (lf 1080987069563076752) (lf 1044923081460269088) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 1007675)) (node (node (lf 918828891447050372) (lf 1144040757645852700) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 1022407285433204758) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 68725718605901) (lf 3293463)) (node (node (lf 3825475609) (lf 125359358771296) (lf 3825475609) (lf 3825475609)) (node (lf 139100905971885) (lf 1022424879901212728) (lf 139100905971885) (lf 139100905971885)) (lf 108203214782563847118798886) (lf 3359079)) (node (node (lf 88255274414894044227608580) (lf 1135007169977974838) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028807) (lf 8117414146134136815628) (lf 7047028807) (lf 7047028807)) (lf 17114734831) (lf 981880385204600878))) (node (node (node (lf 581639) (lf 1035922479140667420) (lf 581639) (lf 581639)) (node (lf 105015240155279) (lf 9372081028500401651824) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832672917) (lf 1044936275599802424) (lf 14832672917) (lf 14832672917)) (lf 115457101795695841518534718)) (node (node (lf 3288604689) (lf 117659421818926) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 1022421579353014298) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 139103322218701) (lf 3375405)) (node (node (lf 10404369013426366930954) (lf 139654083887216) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 140200551866543) (lf 1044959920871243838) (lf 140200551866543) (lf 140200551866543)) (lf 108807751488355205353373736) (lf 3375485)) (node (node (lf 88859811120685952419553286) (lf 8412724216084984234060) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893214411) (lf 7010483405318030360596) (lf 13893214411) (lf 13893214411)) (lf 679987) (lf 1008906381015384118))) (node (node (node (lf 1384581) (lf 1080966172666970140) (lf 1384581) (lf 1384581)) (node (lf 132503030833297) (lf 1022438071088152588) (lf 132503030833297) (lf 132503030833297)) (lf 972895731106496662) (lf 8389599329)) (node (node (lf 12013707411) (lf 125356540198966) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 1022438072430329888) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6510338137) (lf 3350935)) (node (node (lf 51129237069837) (lf 9371981911925203976236) (lf 51129237069837) (lf 51129237069837)) (node (lf 466993) (lf 5682263784414951669772) (lf 466993) (lf 466993)) (lf 1941675) (lf 131950321729564)) (node (node (lf 3825606697) (lf 981897976518230094) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849541) (lf 6936696432321592819738) (lf 121509793849541) (lf 121509793849541)) (lf 8121131109) (lf 113258758340686))) (node (node (node (lf 13624254603) (lf 1135024762163740700) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 1022399588717477908) (lf 12282388627) (lf 12282388627)) (lf 1794139) (lf 3178765)) (node (node (lf 10256777027746147745798) (lf 123159127523406) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4094124061) (lf 1022420480646676518) (lf 4094124061) (lf 4094124061)) (lf 1892579) (lf 3211609)) (node (node (lf 6509830173) (lf 1008905280631341108) (lf 6509830173) (lf 6509830173)) (node (lf 8412634141899923931268) (lf 693631314737446924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16980517101) (lf 16107217008)) (node (node (lf 11745468587) (lf 1144031961552978006) (lf 11745468587) (lf 11745468587)) (node (lf 13893214353) (lf 6936768493214165762080) (lf 13893214353) (lf 13893214353)) (lf 7986798647) (lf 123154362990688)))) (node (node (node (node (lf 106501) (lf 1144052852743716988) (lf 106501) (lf 106501)) (node (lf 8707655931444491223180) (lf 1035953266674679908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728707) (lf 7231952430489609371686) (lf 1728707) (lf 1728707)) (lf 2056379)) (node (node (lf 9961593089371192508422) (lf 139646433427484) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638441930775) (lf 1022424877619511318) (lf 34638441930775) (lf 34638441930775)) (lf 53332555702301) (lf 3178785)) (node (node (lf 10805780631) (lf 138553498501216) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 124806918553656) (lf 1564735) (lf 1564735)) (lf 8781695141208057757862) (lf 3309929)) (node (node (lf 125906229502117) (lf 1008908579166224442) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646791) (lf 990868890144440332) (lf 1646791) (lf 1646791)) (lf 16040911023) (lf 1135002772535476270))) (node (node (node (lf 1630343) (lf 1026916379263352860) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651726) (lf 1022399588180606988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1098997070428668052) (lf 140204511772862)) (node (node (lf 10805715085) (lf 11677925422) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 1022438072027676698) (lf 66524279136309) (lf 66524279136309)) (lf 53332690034767) (lf 3457327)) (node (node (lf 119857170497674) (lf 8264925065921484406828) (lf 119857170497674) (lf 119857170497674)) (node (lf 139650796044470) (lf 124807723860036) (lf 139650796044470) (lf 139650796044470)) (lf 1080992019110461608) (lf 3383707)) (node (node (lf 8486285992611741450374) (lf 9371972922318135263308) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 6789194534027151147028) (lf 13893198019) (lf 13893198019)) (lf 2007251) (lf 1144014369836744758))) (node (node (node (lf 1646737) (lf 1026932871938015260) (lf 1646737) (lf 1646737)) (node (lf 1080961229026295952) (lf 1022399588314824718) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1108003719927611542) (lf 8121098337)) (node (node (lf 14161240211) (lf 119859250413626) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 1022413883442593828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 53332555800609) (lf 3293509)) (node (node (lf 51129505521685) (lf 8412724199592309817390) (lf 51129505521685) (lf 51129505521685)) (node (lf 13356277955) (lf 6936642381429482881036) (lf 13356277955) (lf 13356277955)) (lf 1859787) (lf 139646903238684)) (node (node (lf 11879653543) (lf 9371972923417646891086) (lf 11879653543) (lf 11879653543)) (node (lf 14832738445) (lf 720660609083113498) (lf 14832738445) (lf 14832738445)) (lf 7852564533) (lf 1008923973335646294))) (node (node (node (lf 11476885643) (lf 1135026961187029020) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 1022408384810631188) (lf 33538930286613) (lf 33538930286613)) (lf 104576584825608357357895706) (lf 3326221)) (node (node (lf 118209782145171) (lf 119861129461846) (lf 118209782145171) (lf 118209782145171)) (node (lf 68723570860061) (lf 1022435873809694758) (lf 68723570860061) (lf 68723570860061)) (lf 59930430971941) (lf 3342681)) (node (node (lf 15033704600) (lf 1026919679140855860) (lf 15033704600) (lf 15033704600)) (node (lf 98531217785703672605851654) (lf 6936696424625011425292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906676941) (lf 16912523388)) (node (node (lf 12550791339) (lf 9371954915616207143002) (lf 12550791339) (lf 12550791339)) (node (lf 16174932113) (lf 6936804522011184791584) (lf 16174932113) (lf 16174932113)) (lf 17114783927) (lf 1035953267681312868))))))
set_option maxRecDepth 524288 in
private def p18913 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a601080e8832f008c0cb41b7806a06da073c02101cd0dfe01b837e870300dc1c0437d806e0df21c1c0370705145e27985168d731ce435c46e98e7e1c5a359c7250d651aae39286aa8cfb1c9433e46878e4a1a1a373c7250dd11ac639786b08d271cbc349468b8e5e1a2a36cc72f0dcd1b0e36c86c28d3b1c4434e454f8e52153a37fc7290e4d1b0639886c08daf1b5c38546e18dae1b82376c6d70dfd1b7636b86ec8d6b1c3c38f46af8e1e1ad2356c70f0d591a6e39a86dc8ceb1cd434d46738e661aba2dcc72d0b71012633a80488cdb19cc024466b8cda012231bc66b00910b7e30b82de85b3185c16c42dd8c2e0b72312c6110c49184e309863688ff185423f447b8c2a11ea240c615090114162788504990b00e4642444383ee110a63ac61b18e931fe30c8c7e98ef186c63b47238b461c8a390c61b0e41024e0608092853700fc14d41078076041a631c61f18c5317e0ee8c5e98a300a46284c55805231520dec03d037906fe01e81be838300f40e041c5807a07121c5c03f07150e3e01f838e871300fc1c44387807e0e1a1c6c03f071918fe30d863e8c83186c32046438c36190a61ec61b1879070e01e81c2834300ac0d044898c3a1222243c61d090d0bbe30f82ee891b187424644858c3a1212245c61d091530ee30e8c3a8c5b18643164097804e025a04ac0270129062e27d818a86d313e41b440f1805203c2053c039014d148627b8520820700ec081410580760412054c0390151028e01c80a2814b00e40524099804e0262080c03b0201143627a850c8a3f13dc28f451d89ee147228dc4f70a35069e01581a6834700ac0d141a5805606921bbc02d06ed0ba630f82e885d7187c17542ed8c3e0bb2287c4f50a1d144627a85108c631864318462f8c3218ba315c6190c5518a630c862887db00e41f64c838af632aa62dc61d19051c1e01e87068c7700b462d407d8c3618ea03dc0a300f601f42b24cbb871613e41b285d2884b1094213801c984b15842af808318d92ffe6128bff06ae2fda612c35906b630921f6c0bd07da01f40524cb989f615840d1821e992f0d5c1ad8c068787005c1e18c96979b106c21f4b9b97362f340ad8c0e996f04b40c24cb58292056c5ba4cb39966057c0b18b6499672f3c0ad8b9e99632e045db8169181d32be0078011027d306627985910bee06bc28b46bb8e521aea5ebc15115551c761bd8b468d930c9c13282bd09e216442fb81af18320a9429186c90a2e1b6438e42d783ea0b5a133c1f504cd18f619a863c96e32dc45bf815117ad2dc60a4815b16e132a66458ca8995b07cc17a82d69957009c015824f03ee087a654c265057a0a92653c6bf0da1311e62385b8994b07245824c9b99360122118c231046e0bba610c0491936024260fc05300ae096231ec5970c793066015802d183230842808c1e994719743fd47158e521c52650c61b0c3e08dc1a04c9f8b1a1452337c72f0cde0122119c233037d1bd637a868f8e661a3a64ec71b0e091a2639a86889937325433647d5889a0fa43ea4c99807200fc1f84679819a03da09ac1350cf1325e1c583f093b3102c03346c58e621b12395c7310e5616e237cc72f0df11a0639986808907276424189e893b3131c26589d8992b1cd433c4c93818e019a37dc46d0ce3012433886fa8d531a1439786a8992302f40334143825e019a0a0c14300260502241c4c9139d110e127859b047d0b6e16d86d5090510ee21d85bf08851b5636a86d90e1131ae30e8c6a98d3186463446f38e621bca61dc41d1875323e06480668b6f185c09984990b6d323636c86d499171b1c38dc7290e350b5e30b832105ad32260328260990f31b42b2451989e61462642c0bb0149320e2af85cd091532061bd851498ff15dc3154c7d83d60b4263dc671009131e60f485448e47187c19b86408a9f1c8c2a74c778b2e18ea380c73f0e0131d62cb8640820f036c083445d8bc610f212ec41f0842007212dc25d00ba096a22bc45d0b8a115a1dfc3c3077e0072639c3b718b11c862fe863a86730ce431e470789ee13ec0df46698cd21c842a746678cce1c1a638c3bd07720072637c01b027d0d9e040836701be0072636c4f909f60072377c7290ddd31662c38c588a330dec28c42d784d20b5a635c5e3096218a2634c4b50bc618a2633c12f05a11cde380873f0e6d1afe39486be8ce31c94338429b86be0e22148c2910b820a6a632c0c50309024e0138215012504de34481358e6a1a8206cc137000604d206bc0d901ae174a631c26d05d10606301818098c300a4093806698bf06240d04c5d8bd60a5262dc4f509f20dda62cc61f03f6159262bc03d03c2019a62ac0d501e1314e19d85a3067d314606a812701e1313e1dd8564989b04ac0bd4c4b842a0982371c4f70c3617ec2e946cb804e024a353c7350d4d16d60ee803d031207022a4c7330dc511f630886cb0da619a433387370e0e11f423f85b50a9218922dbc2dd0b6e1202624c3ad00cd311e39587310d9d311620e84a90d9b18743664c438b4a0fc2209c73f0d951036206805f082510ae215848c8a1713d42854c418c0a174a61fc61d08461b361e0848485971ce4366426784ce0b5a164c2cb00c20b22215c429085600720c0c4f70b3e06ec290417f82fe016c0c04c3d8bfe190a61dc4b1090914fe02d806104c114f629e80650a7d) (ReplayFast.packedGroup 6 0x290c0a7815f1482211c51e497782c6055c0b48aab108e29ea442c8830a4a22122c6c58d0256014c0c244ef96a6053c277496182b62a423fbc12f00ce07ac0f3821e8feb030c207474183ce068a38fc35b15011c7608881cf1a8d1c665658ac5050229ea309c6130e1f2b2c1ab8ac88c270d641ad8b068be72d1c5a6844b154d16361d18d3489ff093c2d944ef95862d4c0af81631522296c1f3c0d500e631b21d1c05d018a02fc38f42cb8b7a18a2117c5c30ab201f207ec4f71426170c6b18a1718ee286c2c685f3062a267c61e861709ea283418b89770fee1fd417885590abe13bc2c286190596148c2d9824304aa0844064824f0e0e25840fa82670da2323435f8741045e08b4309809b0a2606bc4c880fd07e22ba44ed84ff07ce153a07ec5c30b9a173c27b85bd073e32ec03380fd08b204bc15b42cb89ee284c2e18d63142e31dc50d858d0be60c544cf8c3d062e25dc17885590ac213d427c85850e1e1c741bc8d61074614542a183890e320954165826707de08f44b0471d8b8631dc50d84f71426161468689db1aca27bc265871c9acb170c2e684f509ee11541d785430e7201742074d0d8ab2157c2b084f509ee0ffc1f885b1075a0fd42a181e9043e01c404a470f89ee284c2c685f30ab2157c2d98b550486093c4b082670da21afc38d8d0d0e1e026c1bc83e907e2276a6b1c5c30ab201f43298a1a987b0c844c8831f06460c944b08a1b0b4630f20cfc5e9033d19c633884669ac3078c1d185429abf07840e047398bc61ce2227c419089d211e0948c548b5b16bc2d68564908b211432c8663108d33c62bb8737862633c22efc41b0bbd11ee23d84970e6d16e60c785b88e2f13cc38b4cf38bfe33ca696cd2d00be32da68cc5fd0c7d33ce30f8cf2856706fc1594847907a211c68c88431abb15dc6344d5b8b2e1c82334c6690d6d346633088448b73346413285b89ab3186c2ff8d5784d6174a0c4c1890379355620d84749aa704b46a8c0c70305353e1e08c4a833f16040cf4d4d818e13ac0be44258032004c07d84248b0f0a040c8427980e202e436580951a42028c1db85a50b0d080613c820105d9352e28981b29a9319cc0d882270145351e059801f0066033433586891a8535160ad80909a87056c0734d41819e052407346dd8dba1a6269fc06108e934f60328d3b80c60b3a69cc0c9082d34de02d84749a6b04ac0c24d3387460e32640c3bb190134c62dd85c50879161e2c38cea9a5f32540474d2d825a11d2301c3970cdd167e2ff863e8377180c2cf81bb0a3934ae2c285e50c610f561ea83e10ac9037606e85d29a530334073470d81ca000c04446878d0e1c32693c07301293496035809f011632543414d2380d602825fccc0106ae2fe2690c0710172029268fc5cf0b860ada68ec1e50345346e0f381a09a33099415e82849a2f125c24d885c8d27043403780d10d0a1a4c07b444f8bde118c25e844e9a2b049c14582d080df01bc04f4d13824e0a62688cb4315fe144c5a74ca1817608dc650807a9a1f0aac08245378cda1ad429b4a0f9436149c5074425884a1162686c1f5045d1ca61ce87288427084c0d04d0b83f6342c67e4c418c3e09cc6204d0b8b820bb20ffc27303fd342605f80989a0f01cc09f4d0580f204fa681c0b9013134062ab82ec99ff19f434641ff866607fc1774cfd8b0a0c543154cfb81b6040a67cc14117b133de2ff83350c8533d62c2862a99e709cc2e945df8bd6174a282c18f0bbe1412678c5e50c550ce62ff85a3067133be0fb822099db07dc11f4ceb83ee1592672c3bf0ac917762ee857119c91cde2b7873699d30474080419f833e1432673c1af0459322e64582a499cb0c343124ce384d20b6223ec47d05b11b0e09181048b731b0c2dc41c383c2070a643c13b02720b9c6434ce182560b3a66fc05b082d3376136829499b70b940a04cd9833e16042884cd783f60ba266ac26d0ba5334e17681ff06853346100820304b9333e03a86ca89570eec2554c3b987615546354ccd8bf6167403e4ccb883a10e2664c35f070d12de25b8c9e8a3716742fd85210a36078c2a34cc7883610e2662c37708711b861b686e10091330e2be85e10c51330603c80a2997f07bc2a04cbd8cda1abc0d84cb9896a10f265ac44f0de61c0a655c12701e130de0ff82e881af035c0784c358c1a182461b473f8e7e30d239bc7370c491a3e3478636993f160c3144c81895e312e20e84848aff15fc2f383750a1530e62be8c68815302f40544c218b421c8239fc60b18711ce62c184b90c5111ee20c8497076611ea255c4ab09091cd62ad807c8e6707b42a04731876a11ea397c45708aa109c080472d83da1512378c6f10de6113a394c35f07151c9e2d0807c8e4b007c61042db8c2e0b6a03dc03900f51c7e27a8cb88787003c1e145b7876616da215c61d08551c5e2fa8c808c7b186c31e43398c360ce2388c15f196908c630f823084cf185c1334679806619e2387c4f3193d08ce01e82328e170304625450389e2140a072c02101c9145627985148327008c0c94195804606520c8c02303210dbe012836e86db00941b6408d803e0232047c01f011d022600f80888117007c0454091803e024207cc03301f103de01980f681eb00cc07a409d80620272050c0310141027e018809e836700d40d941b5806a06d20d8c0350361)) (q (ReplayFast.packedGroup 6 0x1cfa6d8c39b1b7535e60898db6992700ec649466d816a19b21bfc39906fd344e0878d128e1f04643874d438222350a692c0ad1a4935360928d4c9a97073c6a5458783a6161a68bc4931a2d14260f485089a470eb46d84d0f825a35e2156c11d0559285e0a58a168e2f163c38b4d0b862a342a66cc0ad1a45084e0f28212999304846874679821619e2119c1df04651c2e0f5870a8c7b17fc31e46e580e21b920c4c1dd031117a62f48cd898bf0e74664429b873a0a6a2b7c02b18bd09c6138856e99df093c67744698bfe31da0a1c1eb028511961d685b103da151a023c465008e11a26e0c0c3013114261d485089b7f00cc087866e81cf033c08a815501cd36f60ed811b0cdd36ee08d860f08d91b2e06086ca9b7315742b183f09b6f0a0407442258186089228dc51b0a7936d62758d529b6703241304c4983da312203fc08100fe15926d8c5b10e59360e0618d828adf09bc00e442b8b320edc2bc8564827310ac09c801c879f15bc1d98497079d324e08f8c9299ab187c66a4daf89f213dc2e685c308aa36b61cf83889b5704940bd4d3780be34da318c5570c6136a61398c3685b30bec16c46cb80e61b2a60ec18f183934a60858d289b4f0484155810081bb037c06e4da585320b226d0c06b1b41368e26781849b2f08ac6cb4da1815a022a6cfc06100ba05ea6cec1870361366e1ea80949b33004400481290756019a509c0c31425365e28981b6844b0f7c693421b8436155c1124d958dba0e026c9c3ab08e9142628485429b2304bc1674d8f80da022a09bc111026d3636490891f0c8a24726c5c1ef00cd3626056809e9b0f04bc62b4d8587420e1a09bc0cd026d02e603880b90129360e1ee80949b030d74226837c855b034c08142a7855a0a9c2e94d7f88f2055c4144d7d883a121a3c2c7850f06019a6bdc5a10c8135e61d584eb08e935de01b86029aeb002400880669ae7001c00780668e1b3254386436186c20dda370c03706ba1b826b8c1ef0a8532ae1458caa9a8304446a04d678516314203ac07500ee1592579c02115e50dfe1ae851306fd085e10b825a9ac712d46a2c5e30c5934ae0918cfa8dcb02e4365469b87260d741be836d0d361b92133c2f30646099a68ec3171a55344e22580f68cdb082404641c9806a0e5c289866d0d5e06d20cac1c9030e065209bc15f02f204dc0734c4981923122686c5e50bc2068a07ec5850b7a03f43154cbf843a088c0608094994b112c5544c678166351261ecb4f09b22d524bfc07918d9221644288808d2702bc349497d807600f468f427d84fa2b845898283150525ee27a84f712f625fc295897c941328246528af095e731ec34680e6951b02e450dc0710145285e059898380da022213fc4f509f634720d6c1ad130509f613f8a8504fa29f213fc27f05022b8a509c3df0129282e1648d13059d28260ea81cf15b9221e012802315cd21866b888868e1b1a24386485f90c2149c42f497392e629340ad8a8492e705744b949db851a05d24c2c035006229924b9c1611479257e4af8b1103962c124afc1d9039e2bca44acad102922ae2449c5b1197d223e0388a608fe3017402d82d08fdf018c03282d08e832d440a78ac08e1f04340888aa303262a3237ac4e90c511a9e08f817a8b1b11e4552452f81ee1bd423343a3911e198444941ad8a4a26120c9c11d032504d609a81788327034c07840fd81fa05ce2c28c6881fb13d427b80fd02e6064c0d6817f15962b6c1d18543075e183456a43a382e6064c0d6817f15b607b438741ad832605cc61e80fd062e161429181ad159622541d18cb7195106b627a84f7035a149c1618972835b0b0c4ba419382e630f418b84f509ee16142c68175158a06b456d819314121404568852d874a18ea0c9c1730b0a0c5c2c680fd035a2b6c61e8192835b13d427b81ef0a86018c16841938ab213d450586091426319c56a417381fa0c5c2b08585142e286c0b981751ac6087a0bac4f509f61d020b9c0fd187a276c6b8817502e6286c0b8831709ee359c6868613086208440c989750586292c0ad8a82832713d427b84fb040a149c296852f141625cc3f887ef0cd6095412782c30d4e06fc4af8ae1032606b457a4d7189ea13dc44185271101359e0b889771ace058c52a860f1495359e58e860f1695276e50d8a1701fa0c5c2c289db1ace358e0f582d100c604bc31d8d6293b7158427a84fb043e1d044ed4a1b942e30f407e8585042a286c6b7c35b1621286e2ac84f509ee16cc508ca0b141214c45084a0b8a4e14ac5054a1789ea13dc50b8a1a9adb0fbc1c44d6b8a022b426b4c10d01ed359e1ac8b209acb00dc0198aa09ac717342de8ca91a2a10fa6b0c095002603c250bc4f509ee285c29e4d478b86173422c4ca999523436304860b163532a6590860d169d30f633180fc912713d427b88930a4e2232583c4f509f607a40d1463b8e7218ea553c6b50cd91d262fb8327183206bc65447478e8e1d240334a1b875a150a50bc05d00c209540f781850c250f661ec822f874a0dda07ec0fd045e195449d4a1384aa07bc2d948998b0a18a21f3c02907cd225602980550309223e27a84f7111e2264292889493df27bc52b815b151d27be0af81631479276e59083551621267e5708501162d264656b8b1d06aa2c324bbc97715ae295c0ad814b151e211c55f497792ee) (ReplayFast.packedGroup 6 0x14662fa85188c3b18746e8848c9b17178c3144cef8bc63782653c4f709ea150a16bc56b0bb6125c312422d865a0b5c0d78ca7045933860f481a0993f17ac14c829503ce33821b8c371088114662c7851890b3384c42c830b13592f962f5802b00520a5a34ec5eb00ae00ac01480550d39228e12588a2954f15ec6774a258b6603242074a15817608d46eb42218282349c0fd8220937b149449649a7819210424d2c64d1449268e2958525145114d6553853487430e841c5499d875a362a4b1c9a5133a269c63489a70aee258c4d149a58cc626924d3c9bd134d27ce20e84a9090926f632c89a492f317f44b2c07d0aa231a24b1c66113492276035809c9117196c330889c8e6b192c328889c8d9f0e9c01680390176050a365c2150d951b1649e86c18cb224ea317c3150c5d17c60928c54861b0c343318c9f1aba25e22ecc09701321b1c0608d090026016c07889f68a972df40b48bb2861b19644c642d98026016c07842a58bc633f2142c5dd061a063c6ff873a83f31064262873082df12a46be414592ca355c4b2814503f219442ca82850aee198c39c8c6b129a26f44ff81f3195a04cc0b7428592ca19443318ddc83f319440c6c663111505164b28651028a17643318de512f105162c280fd0bc618644b282c10642194413482d30be20a7433186610e7218a46f28c6b1116152c50c848f059225e44ff82d902661b3c0fc86c10d8a106414282a513e606340d48dd3067a258c5f28735028a28526e9c59b03ee093c6e949c58b3607dc1278e05044105be2b98087093205ba4b2c6510cb224f433082c10642194413482d30be20a746ae873918d2358c70b89c50aa2155c2c282f112b207cc65686d10d9e1aec3628307041a0a944b282430352375619f823a8b2b0bdc17a883a828b165430081449ba737d411e4dcd898a11ea20fc43b083e0dda377c0cd15e50f3e37783ce9aaf198c6ec4cb38c32355a183c3071ba50dbe1cc836e989f056c6e649438c3a313a212c04d084914162b685048c5f161431742fb85f60bf44a14c199966304c5dd816917091cd62f882d70e6a1b443058c188e6b09a46fb82d6895b12b470c86291baa16ec39a4e198aa2155403e85c50909385e330889a9c2b156c24249c58cc2271264fc661130d17963308a368b27179464f457d8afa164a148c057005600a402a82cf052114e629c850e9c270bdc17c88a099c70bdc671435f86be0dda27fc57b0b3613fa708c59b0b6533962cc8ce48a5f043c29740ef8bd610e421e837301dd0b6609982d89c1f10f4220847106ed33ae30c8cea81df03bc0334ced8bc631fa2d2c5a519d938360fb859b049e08ea671c13319c5382e2588d7c9c1304cc6d4c4991b51373e6e786d09c0f15542ad85b29c0b02e411e4c198e363062701c5c500f933ae2d28cea9c0304cc4844dd59baa18a26f6c5951bd937fe36082849bfb07ac6304dfb875a35c26fcc02d004e0f8a6fbc1af0d9e1b141524df58172087a6f6c5751bd937ce1d6840e9b9f185c0f983b11b9d37c61898c630aae1cda6f7c5e50c5937b629c85b29bd715d42854de98af6087a214c3c5085212126f3c57b044137962f28585062e18aa6f1c5fd0ba5314e68c8c530e4137862bb862899cf07c41228ce69bbf00ac01482989aaf17946ab4a0f941e28526eec6611431376e4908909099223da6ecc6510cb228726dbc59b1b6d375e0ef82589bab16fc242463f8bfe0cd431f454b85e60bdc42541f98c2e17c4190826903f2152a0a2c07f028930de19b8c3699d7161407e8cea8b2700b4015851086470c8c461454f8b26153a4e0c5271381374e0f88245041937462af85d286df14041b74c0f99363682605cc0b181d311e0a88b8298170b94605454f8762153a5f4c563043d1ace0d886b30d29153630b8269195a17e4623454b8642338a154c6e5047a0aa411f414581ba0512240c14917d107e60fc86cf0902152c395451d826624520ccc26f03310b7e2ce85fb0a3907e630b87030e121cac646854d05bd06660fc8198989f15e4627420d810e15cc1064bc980c2016c12c4b9797922e5c0ad8c0a9b9f15cc2a74dcd82ce05a46054dcb83f609b418882ec932f017402d82ce8e5b1cb44c482bd132d1cb6160872c946b0c1c4574a2d946a28942938a2c9b9314c45184dc797d230140a58b949b530ecc2404cd380ea025265fccbf00e6088a060c0c1013132c60f582ce8c6318c41764ba7860e0c0c4a149f793ee2e9c0af8cb098df0ccc6d44017802e31ba175ccd305d5371602f806302f532c65d3815517a52e6e5cd8cb102be058c5b04ba7974e053c5d849f797f62f040a48be2928327dc4a0895892df25bc4c582bd133130761808c1c9b8714fc6dec0c502f536ee0f6826093ef092c122896493c314ac511496f85860b044b7496d940e278426289f6928309244a04247810e091a396c2c312d916062c082110a1a14441d4872c8d3b0b3c14b416f8da21b4c35d869d041a0d6c0b746c780e6025a35fc1f504d206bc152822d0d7e1b1a1ddc3bb0af2321a214c3c700390f1621483c5090906660cc818a840300641004db783ee15ec2b24019802a006409f4247848e07c4334820c93b310244ec4c878c3e321a370c3930dc107260e781c8997700fc65d4d97873636f261ac1cf1b2d04de26a8136884b0154212473f986a))) (q (q (ReplayFast.packedGroup 6 0x267c2a0433d86260634180833d04c215642b088510b6208f2428c237109120ee71482611642261c4a0430d861a20ea424c5530b7a184c37a817e907703f42a985bd0c52256c33184b512990c3627a80fd04c213ec0d2830d126224aa2a0c9a1028a28aa186c30d13150cb62a08dba8607056c522430189ee13ec0f181c085d30ba41308b13057a0634130830116260b044c543018b9e2c4c27b85bd05260a542da832c85d30ba418180fd174e2144180883a860721244c6830311412126185830510a11e8e54c8aa90a262a82174c18d09ee16f413085cf052616d435f85590ac213d427d82e9009e00e43d181a1047a165607e8309849e1792174c2610b9e16f414a86bf0ac20ba417683090c420be44a28e4112ba2a9c32d89a88613173c2b086bf05d20bb40c684f70b7a098414985b50ab216544ae89ad01fa25646ea42e986120ba42cac59501fa384a174c5cf031a158442482e912b9212613085cf17ca16f414a80d518da01e40c684f7052616d42ac8561047a256407e893c861309842e785bd052a0f9c1858309109220ec5538e24865b33a41964931857a063c57046bf89ee13ec0c68227038a1afc1a18af88d7f13dc0d78930865b2a741508af6855317dc2c8832d0d7d0986154818d09ea13e41308adf146e1794201896100c60dda596c55318d12b7e6488a3784c218ec0c68d3c9447288c5694a2f87ca0a6a507c987141d289e1cb8395169d0f6627a84f907b1288e563851315b528761cc839b1675282e27b84fb1abd277e59c850115d125862ac8553196216ca130c2a90aa609842ac85b303d606346c882a90aa609842ac85b303d606342e685bd059e049c21f426189ea13ec13081e71416068242cc1eb1b650986154885912c2277c50782611659283e27a8a2709ee28bc293893293bf25840f58a370cb6287407e8db292c306342e685530b7a258416485e50c560a2c21f496194160aa44b0835b09ea277c51389f50bca154c2de862909ce05fa4efc5530b7a19944ef824b0c5213944a6496189ea2c4456f8961144d282e07e85e493eb35ac56d49df86b6196c2d48a1d09d62b6a42cc18d0b9e16f41788da50b7a154c178862b13be013c0f581e113ea15842ac823d047600a417885590abe15842e7855310b20bb406a8c871a0927d62de855305e218ac0c685610b9e2164174c34305d1277e2de82f1031a173c505495786b62b42449c4f509ee0eb444942a989ee13d40f7818d1a76150a0c6c2a912ae063444f4891875e07b2154c6c50552357444849c197ae056c0a58a7891230aa40bf8891137f15642a985b312ab38fc309489182fe224415485b115b605dc49041ed83da329a448c6c501fa13d427b8e2d12b222444aa895702fe27040bb852d1ad5255e3628d5d055125562a986c50b7a0aa4716862901fa255427b84f51122170c2e684f9144628ac4ab84b707f6102427280c1137e0e244ef8455010e294c1bd89f492af198c4e0495589ea13dc4ab8954938313d427b8a0e937f13d427b89c1137d256627a84fb12b1081e5648207159939062b085cf07ce0bb442c4e3d89ea13dc0f78e3c9c7f07bc708494585f20c244a24e3d8752150a71dc5cd0b7a10fa3c9cc830f2538e65218ac904122b126dec12b1b7938de5568ab1041229025ebcbd714f538d658f835915b138ce02f805d194d38c65868aed0412295a56fcadf0a022c22717c3dd06ed114e27b84f908a60e2a29ac5130a692b7656e850115f538b629182a90ab2154c2d948139026149c40d49c19382271a4abc95b0a4e255a495c4f5125538ae2e185cf09ee13ec15a82331a3d35ae6b58ac485530aa451bc55318d21792154c2a9146e350e330891c946f199415449e183c61c1a2a0c4f509ee017c02e8540930f13dc4b085310a4a28ca4b0c4f509ee2784515421189ea13ec108895983ca068239bc96114b508fe158823e855325644c382a91352154c39b8a3692b309ec6a1817509ea289c27b8a2f0a7a24cc2938a3715e203f40c7895885530aa46a1ce29128313d451384f7145e154c2de89330a4e32a45908a370c520d646c68adb09ce2862154ce2b09ea289c27b8a2f1c5a0984154489b95da140459e470b874e10f2169c0031a85098638581eb09ea289c27b8a2f0a7a24cc68a8527152228dc52d80fd04c2031456d815b11350aa616984f5144e13dc5178e2f0a7a24cc29384f5144e0aa40ba898715e2063c4ac80fd06350aa658885590ac20a245788a3701fa25644a082090552296a51bc9330cb228da717ce2b09ea289c27b8a2f1c5b24cc293853d165938ae17a82f912b203f451b497f81b625fa714c4f509ee14f2713c4f509ee01741ff85409c4b196c44d4e2387561052710c6511239387e40d881f0cae1fea708c3ad194d36363318665126532e61298e10912f106c23785e31971224644f88910a4e225a51cc5570aba16ca2f2cd570bca28e26abc65b1bb932466c686551aae197451c46bd8756324235cc6b90d79287650e8665146d387632c881a9883106c2f18c409c37206c32c881e9c0b194432588189bff0914125879a9bf316841db83f09bef00ec01f845e9beb198c4994ddd8cb224ca6ecc095013215ec03a4ce981a633a26ebc5630aae37e264ecc9d0a3108b62c8822c8ae305c4276430f8ae20c3c3124dd3873e0e2a6e8c5230e2d) (ReplayFast.packedGroup 6 0x324713811916122d040e886bf0ce1048607e8dc114a202b400f803101622a2408e802900ba071c0c28ad1023219c435f8b4103de3124309411581ca17342e18b3f01ce11546d783ef14d637dc0588a89005211640698c6d00d20f942228b3b09760f7c1fa8a51015a0454342809e822b13d427b86f9008e14f43048b4081cf2cec24780b1151203e459c844710e6039c4f884bb07be04844a3811513b62c5c306891c822b13d44f585690bb613dc4f685610aa6088c17881150c49048627a89eb0ad2176c27b89ed061e045639e87150a06149c48e40e790e603f425c8dc101ce294207cc4f709f2374a073c947010e26ba072c0b108622a22071c0d1074203da066c11908622cea062c1df046a1c1a058c0b1019a2b42058c0b1162e13dc27d80c5161202c41ab8b16818b031457d82330a8103360588359162d02c60588b09019a255a067c1d91aed022606180bd14a229ac090806b011103360638c4c816303240588465019e056c0af8a51044a2cf2058c0cf01621a2407185cf09ea13ec2de80e714a2009c03982130d962b9c59182990506072c568811101ca032c0668c6d00762a7a073c0c908ca04540588c9501f229ac0358089040a03240f5895915ce096411388931682075407381a90d12008408880e5019a2a7c35f866f0d0a227207cc11501ce224c5a080cf01621a2401c80f900f22b9c0ea8dbd15a2044438680e5040a032c0668c6d153e015460f86bf02022854113829d0dfe2bea08ac0e70192033c05886890b86173402080b3015a03945688a6b019603340958079153e3194052810309d60fbc22a40e78192039c059846481cf032406780b1192a170c2ac80e7011201ac5358b3f00fa063431a8b2f021308dc66040e784f605d45738893168207540d48021040a063c42c85a701ce04240978b3b143a182429b40e784f631f2067c2ab02a62b440588c951572039c52881510a5a2c2409580cf0d12039408a8b3b09d63192155c0b1192a2ae40738a5102a214b41558b088a5b02d409089828557054c568827b039704ac63e41539572039c5288151019e02c43448c950222285c0a980e5040a0484591827b161207ac06481ca81cf2ae407382aa835300d40d48a0b15f5039e06180b10d1234d427584e91676039c59e4153819e02c4344815301ca09ec141817515cd0aae0618ab9019e02c43448ad1112a0444072827b02ea2b9c1418b2312ae2c240f582150397096416481ff0631048627a84fb040a082468d8ae681f300e40f580b1192a13d427d802b02ea0684109828904f608145288b2302ce1c344c1810b157225fc54f40b18d2202c450582af053a03e2058c0b1153e1a442d58678820b0e442e185cf0b9213dc2de8b3b072a351c2c440b181622c2409082ab196102c62ac8561048602c411e80bd055604842b08559048602c411e81050202004c3538afb039600d401084f509ee14b45688111109114b609082ab0ac2156412180b1047a040400980a5020a170c29646a78b8602ac05b80a515a214b61f7818309d61cba058c52d015602d40588a51143629aa296cafb039614b457d8035004213d427b86a7109319ac1c886bf107735c45a046a7824204440bd8ad08a5b014c02e805f1926255a155c5c30ab21a9c155852d165d1a9e14e869101f32a7c08580cd01f216ae59f83a1888a13dc27c8449089a2cec1d08b3888cb313456842bb806a073c33541a9806a00cc57d82af153d031606281a905421a9a0d4c465018a06a42d5817b15ce0aec2e785bd024a047c54482971a3e0a044b5481d875a07b237fc03515ce221c0c38cbc8d8302bc0598a6b14a208dc03880ab01451afe1c88a1d072e114c59c42958b9e16f4108829504fd1a9e3538a9e8b5708441a78b2288cb13d4232860b1681165603584f709f236241f283e91b5a2ce22c4ccbb1671150659785c30ab214b659f8643060318d40c6423f8ab21584180823f13c10c2605780b714cd0ba632886551419098632589a5145109060f18e108477149c2928932846316a4499418d8b56063429682e9063e15642b0823b1186090418482310b1209842e786bb0f06233c17782bd12fe2a6c1518af4861315642b08039007a090211dc589064e0ba2118c58905d20c9c46185ab05d20c7c0c685590ac213dc11885b504760c244ac42318b560ba418f818d0ab2158411885950a8208ea118c5ab031a08c4296c3010ada14b2118c2610b9e16f414b82930b560ba418f85590ac208ec12080390a3a08c22d5c58905d216ac35dc32111d116ae07e82e9063e13d427d8df1034a233c2c48261125624c4458423184620c722c4c18d11b90ba62c4818d05d22cb44c98663133116260c682e9133606341748659133115b627b84fb03be0702174c6c105d224f22a0c3010a5b15642a985b30bc9147601484fb09f201e406a801c867b0b9418d430d8a3a20d2174c52d067a0ba4186831301fa13d427b8a0f058228ac4d5895b146624cc2b68cad0b12092c36886ff0b5514b619e82e9061a1afc18980fd04c20b044b389ab12b632b436886bb0a5a16c4424452d81fa256c18989ab03e6227c40e84f5145609842e78be505e215642a985bd0b6632e4121821104a214b41068297138e0d6420089f5024a019a19ec2e9061a0c4c130855909ea154c58a883b067a2c842d982110a5a)) (q (ReplayFast.packedGroup 6 0x43e1cb86b1006217342de84611b2e10f456589db158a07546df8a9501a633a46d3829d055e2b3c61a8ac681cb170c2ac864b023d02262e684f509f216f438583768093011c024808901622aac52189c102ae10dc56b4089809208fc02383d9074a031c04484eb196d0226063812109ee0cb414d85cd0062026c01685bd087a022402781c7184a032c06980e5157a290455d8a93072a007c056810f0896368c33840e581ca055c51f8a5314aa112c1ca84dd0a5d03960188b4514ae2d2c552801f015a0e54087868f1a2502262e685bd087a13d427c8377018e048427b832d053600b464980e500ce351c09681d301122d420e9c03d02b2055c5268a3f14a62954523828b0896292c4be82a10f6904b62e6855f091600c455e8a4115762afc5498395003e02b40b6810f08962ad43ee828b051e12545598aad03a619c2090c02d0b9a13d427c806300c2013402d812d02420dda196c55f0ab2026c1f8802d0b8613d427b84f9007e0e743948c2506ee0fcc1fb817d025a109211fc0b1008d048607780e58b9a16f41b9843d024a35d407840b189ea13e41d28e2e8093012407280b0823f01f40c641158c96120a082cb51168a113455240e58b9a16f40728db5087903961ec804681c717cc071844708922a82071cb43089a2a8a066c11f19f502c6024804714f601ce27a84f9074a0f641bb8ad707ba01ca046ca7b15ae01ce0b48a428093011c0398437086600c427a84f709f20e941bb83cb07ba02c414d8b4d16a2296456c8b47003e01ac056816d024a0e545958c551ace0a3c58f8aef0236074c33780490cf61bb4336808d161e081415584cf080611b4196873e816313d427c83a506ee0fcc1fb8ad9024a05f2039c047086e13d427c807315ae049406383a506ee02241f9817c811313d427c83a506ee10cc5a584f7053636bc5a283e9088e0aac2e185590aa616f437a840300fa273c4e58647031901ce023808900e6360a044c48f008e10cc27a84f9074a0ddc04483f3080613b46d7855f0b9a123c24285c30ab2154c2de86f500fa0634241849b0162191c4ea40b18b86156403e818d0996191c4f24089886613dc058829b01120fa41558ad281630e9427a84f906ee10cc018809b005a170c2ac855f0b9a15842a984f707e20fdc01f8729088a116408e819300ce071c0be8ad51486134400f80ad02da2b346b3828f1596046c338839b15b6312411f8ac9043e38e411e8ac7045224fa044c8f709a20aac56a40478112033402384eb15a1011e2e18559019a022403e818d01c62ae40238b3d071e157c2e68485167e02c4535846f01f22ce41f883e910d2131c43340e3808e17342af81310916038a058c0470b9a157c01c80b1151214742458ab901c72cf42e185590aa616f403e8629167e063423c89130c8a2442066c115008f022402384e915a1011e04480b1151213d427b84f908622cec023839107360e545a08b3907120fec29e404781622a240238ab908622cec0958a6b019a02242678225167e294409085950d0a1be42334047819a022426780b11512170c2ac8b3f01ca2cec0718193024201f40c68635165e041402386f90d4605e40a6835916460a2c58b40478112133c27a84f7008e119c3068609072220ec58b4105816e1b0458440e3967e03940668a9f01c61a643768b3f153e0e8459d8089099e13d427b810508d618343048b171bf62d02066c0b1019a2a22207c5c30b9a00ec01f845a871f02c4544816502c62c8c52886cb1ace2c241aa8b16870b04a46c9430f89ea13dc508425981a631b211acd1704b208d2165c4f509ee217a155c1251aa10a0e0928c6484b3125424c89ba846b345c444849110c9072e1ef8dc0835321fc24e885a81cf127c25089b4813f154c16540898abe173459f80e7167a12140448ab908f2027c528815709a621e204fcb3f01ce2cf40448ab908f2157c2e6848501622a2401485c309ee13ec27c809f007201c4372801d01fa034c54f83a10352117c1cf8d6c8353278c43884a113d1027e0448ab901ce02c454485c30ab2157c2e68a6b013e0f941f880c3073e03e422281cb153e116434981290351072e2e685bd02a7114c21c409f94d6039c59f85cd0b7a027c21c815307d22ce40bac3ab08a5054e59f80e7167a022455c84790abe173424289d109aa354c568409f81122ae459f80e7167a11e42af85cd090a170c27b84f9153e0e8447f845908be0eac1c440898abe1734073848501622a240448a51195e0f9a044c0b1151204ac53580ad01ce2cf459f809f018e03245688b0909aa058c2ca86830d02325434f808902f2045c58b409f81622a240a981290756157c2a980e7010a0f8c0958a6b015a01ac59e8b3f0ab2103c1f283f108a62a7c04f86810d3e05d40d4c18515a105d626a8163021a05e20a9c0e7022b17342de843881cf039c59f80b1151204540a984db15a1054e0948d50822b039c59f84d71675039e59f80e5167604840588a890b8617342e785bd01ce11dc30e822514a204ac08a8a6a825700e428e4121888a111c07c8b38822b2cfc27b84f9022a36bc4e4838f07d22ce208acb3f07ca165434384cc81cf039459d8b3f01622a2401485c30b9a13d427d80e7088a11646fb8daf08aa047406983ef070a31b45358031022a03f425c8dc114a2007c0568121192606846b98ad115ce) (q (ReplayFast.packedGroup 6 0x13d427c8377079608fc0d88223059607640eb42cb94b6295c12cc4df0746100c430422b89ea13dc1fa83f31109088e27a84f9074a0ddc27b803700621d3c3a98a6d14ea149414d83f50eb107661cd822314e9075e00f84f50cde1c9433d8205041236842b78a6283a307640e881d715e2276c590422389ea13e402383a506ee0f2c27b826105360f9469241b1809202dc12180ad0242046427a84f9008e0e941bb83cb047e257c4c2820b003e06c45828a650736303a0d8c049047e13d427c8047074a0ddc09080ad0416007c4c2824312be02dc14e81190796088c53a839b05761c9431b8c95048a19cc04580050361088e00f84f71b4208a433d86770cde1a041308a2f19b1082e2b08559048608f427a84f714b6295c51d8a4709be08a441f8841107a14942018842815b01240908047074a13d427c8377047e15642b084f703da0abc1208223047a082c5238a3b14ae292411484df015a20f2105c047074a07b4024811909ea13e41bb83cb04162c3453384df026a3682111c2410b9a16f421e85c30b9e13dc0508e3d056e1154156420b8092011c1058e3d06aa2bd2105c5610ab2011c1d281ed047a082c11488448417011c0248e3d06aa29a2090c121008e0e940f68b0b06b60122090c5cd0b7a011c1d2843d09ea13e41bb83cb047e295402480b30416325412c801f169e08ac1308d1115fe048415d420b811636840368a6f02562af2090ca550ac2154c27b870f02420a2c4ed8223164e2bac1058836845708fc52a825904c22d3c5a18037009202cc00f84f509f2011c1d28377079617342de843d005a00f41968a6f017a04ac0628abd161601b40ec808b045619ec0c982cb01dd0cb6059801f09ee13ec6d0867b0cee1a0416581bf044e2272165c1c703c204846bb425989ea13e402383a506ee0f2c27b829b01420f946928a6e84630b2c431411382262afc0a48a8e8227053c0af8a78804713dc55e8aad1526008c0ea80330ce2111422587291575027604e814f029a2ca205ac03b04b1027655f8165156901ae02480af09ee011c6a3872904c208c46b280b1022601ac52d8a5514ae28fc5298a4509be112c0ea867080d7011c0588113009202bc27a84f9074a0ddc1e5806b1b4219ec33b866f0d0202d4113809c861f13dc02383a51a8e1ca41308d6509ea13e41bb83cb0b9a16f421e80b1009200b427d89db022605f401c80bd003a318403481c703d608ac157c0b701662922115c231045619ac64a808b14aa137c52b4261944e2d0c1cd8b48846304640868aa2845731ec352817882fb044c6b28a7514de29c45318a3b14be29b41cd811909be0754059844b0ce100d601b803515f9048608c811f822e2c6a089c023003e291205ac1c70e0e282204dcb4f194a2d22048caa9072e2a82047c4f712f6047c11d8531130101ce02681848093012402385cd09ea13e42de809b14c200e41d283d9016202f41bb8ad714860f2c0898adb00e6023c102809115aa10f426e812b13b62aac565815700da05f46d84091811e2b6c01685590ac2154c21987f715960a543058ac90b6608c2047cadb0ab213d42a984fb034225640f38ac90b662b2c2d4812080e7044c56d83a5017a02c42e785bd158a08ac2198a7b00e6023c71c86cf15961c6414b860b109d023e2198a7b09ea13e41bb83cb148600b4130868d0cfa1aac048808f016a001456485870d9e2b2a130ca7b007215842a984f71a5235e454a8acb08a6048c3fb8c57144620da115c11315b613d427c83a506ee02c452183d915ae17342de8ad5087a1374304812b123a2aac2018157074505f669786f6822702c452184f509f20e941bb83cb07b22b5c2e685bd03da2b2405a817d02262b5421e84dd02562aac0ab89830cfe1b5c25281d388f22b620d6c1ef18c1044e05883a503da05f45218ac9016a13d427c8377079610cc71f8a7b159601cc08980910cf61a2c074827b160e1c620bec4f509f608146708e388243182c499409b9b6a026a050c3ef0535026e02380a109f213d42e685bd07b210f41d4809a823f13dc0d6897a821f0c3c48e40a1808e170c2ac85cd09ea13e41d283770c76043c1f9840309560282087c0470b9a16f41ec82ab087902866d7807d031a13d427b82610c96120c5a68b550c1208ec518409b86ee043c1554049808e0124050811f008e026c2e683d90b7a10f406384eb0b9a16f465b843c819b0f942618dda8137011c05884f707ca0a6c04d802d024200ec06980cd18490486023843309ee0f9414d85cd0b86116c2ac85530b7a038c15586f500fa06343258876823f13dc1f2829b15a60fa456c40a18092011c050811f09ea13e4569839d06ee0f2c0588d251485047e02384f509ee13e41d283d9018e0ddc090811f07e6100c087886f10da08ec5a4412189ea13e41d2837709ee0a6c1f981208143012402380a10b9a16f41ec80c702fa05ee09280c702f505f621e84eb023d033606685c30b9a10cc22a410b82161bba090c3d9018e047e090817c821f13d427b80ad880614f2050c4f509ee13e41d283d901620ddc52183cb003e01ac056808b0cf619dc34080a1044e043c4f08ac704522b242d88732821f1a2c36c803115b60e5c0878ad5086629ec6948a95023e2b2c08981db0cdd047e08f812d855e282a08fcadb072e0de45118ac7070608ac2228cc9159d) (ReplayFast.packedGroup 6 0x297401d802f007e368453b8a8b0cf604343014001815a011c00283a7085e10cc044823f03da01242e784f70b7a000405980af14b628ec05080c50d9e294c5238295052e292c2898a45050225d4201808e8003026c0238005000202b405d842f086602241e5867f0dae03942534001815a011c002842f0866022411f809b09ee03fc074800114a608ac14d400181fe03a40778049022202ec0238005074e10bc219808903da026c1e5802d017a368404580690002000c5798101026e024401d845318da036c55d409189ee02440508a5e8203011c53984f701422d1a07fc0bb008e00141d3842f0866022411f81ed01360f2c024802d14b602f46d08ac314ea00e44bf8b55026e2aa2074c037009204440108047000a10bc2198089047e032404d83cb074e00b41cb80ef021619ac5798689000603a4045827b147e09fc01d8a45028635e452540ef808e001411f80c9074e00b40ed81d5039e03bc5258d87148d03be0238005074e10bc219808903da026c1e580491b42319c10289591412031453140bb808e00141d3842f0866022411f81ed01360f2c0248a8f14ae2d4c07f811101662d1401b8397017636840458c6714e2000c10280c515e6256450440bb808e00142178433047e012452b80b3151e0444056809b026902b611f8047000a10bc21980890796012405680ed14ae02cc07f8b4501de02ec55f40ff808e0014217823f14ae10cc044809b079613dc14d80a107ca349453840ef8092011c002842f047e03b452b80b3074e10cc04481ed16a602b4088802101360f2c1cb80ef14e2368433d8c950d1635dc15d8d2903b62c04552812d163903be0238005085e0e9c11f81ed01da2d4c52b80ad009200b401c80c512fe2c0438e8aa481db138402440bd816602ee6a08cff002102b60238005085e10cc02484e1151d026e0238005085e10cc02489ef01361b2c0568a8f02ca2a12056c047000a10bc024815f02ba2ca204dc047000a10bc21981130091001602383d9000901b64b98211060629f2035c0bb0211008e169808a8023052c6c74005800a01240bb80050b9a16f421e80490022007c0598163029605845a58abf165204640958d6714e22c74018802316a60e6c30781db0df5008e024800502c617342de8047074a10f40a58abf02c22ca46b3817103da2642008c0050b9a16f402383a5087a13d427c8377047e012452a8a570232053c0b28a41149a04ac6b38a3b149600c4057801103da0d5452440119496295427a84f714b60e6c30781db123a1bec201880d0476200a002c047074a08fc0088005194e011c1d2804903da29240f7835514950016024823f008e0e9400881ed055e0904002812109ea13dc00f853d0a46012408c8047074a13d427c83770aa613dc2de840307ea18a414d803509c6214c440886b1112220c2fb858f0ad2176c28187130dd2145c38b851503560e543384011800a048427a84f9008e0e941bb823f009213dc27d801100ba032405e806b0382008c1054011800a0124090811909ea13e402383a506ee0f2c2e685bd087a08fc27b84fb00220abc03681c1038e0b2c077809b1a8e1ca41308d65065a04ac0eb409b8b7a001403684f709f6070403085cd087a034c080406d8022048402383a509ea13e41bb823f00920b2c011c95f009208fc15780050242046427a84f9008e0e941bb83cb0b9a16f421e802d09ee13ec00f8ce91a8e1ca413080350cd61c9464a820501163684034806d004631b407680d5034a38da011c4f509f6013c01c81a102f900460028121047e13d427b856d004600ec01f840f0eaa1d443a587a30136112c294801114a5008e002856d0242011c1d284f509f20ddc11f8049005a07441658011800a15b40248121023213d427c8047074a0ddc1e585cd0b7a10f411f84f7003e02cc6748d470e52098401a866b0e4a3254102808b1b422564036817d02562afc56184df0045001609085cd0b7a011c1d2843d09ea13e41bb823f009200b42e185cf09ee13ec05681b1002201ac16580b3000a03bc11981df18c2019c08e82b481df2c4412c8b0c80d713d427b80c9080e10145888b0d09be2212002c047005a0e9427a84f906ee02b407780110092048408c823f09ee0b2c00f806b0142088c00281d9193501ae024823f09ea13e402383a506ee0484056802d00220b2c00f80ef0232098401a83730cde19ec0024011815a17342de843d007600444be830f13b601aa002c0ad053a0124090811909ea13e402383a506ee0f2c11f802d09ee0b2c002808b0e5201a46a380ff18d903be2e685bd087a13d427d81c71412257c4ed81a31c5600ec06480ee800b007c0458da1000a29d453281c914d907462e684f509f607421b9c0ad053a0124090811909ea13e402383a506ee0f2c2e685bd087a08fc01684fb007202f416580b3070607460e38a0901de068a0d8c0ad053a0124090811909ea13e402383a506ee0f2c2e685bd087a08fc27b80b703a206c405e80a104c20dcc01a82cb070704ac00f866f0c6e19ec0458069000a01b46a48aae86e702b427b80470362028413085cd0b7a0e9421e812b03a2012405b8121023213d427c8377079608fc165832d006e1d3c3a9875d0a4e2d22196c01f09ea1c943378205041219ec2b78d8f155906c62e685bd008e0e9421e80ad03a2012405b81210232))))) (q (q (q (ReplayFast.packedGroup 6 0x21c5c4408b8bc215f2034c5eb04d6377a023c04700ce01a4044c6510ef501a619c8782808f0ce43c2833900d2022402384cb0ca21f92044c03f0076181422f84230ed213243b74069807e00e462183c10ede13043b983fb0ef20126326877c808f1f5c32887da808b0e741af40438e4e33341c64041885a10d42e9402f8bfe1c9a011c5bf0b7612a470a807c803f007c000402183a621ea00fc36b0b7a007a002c00106d638ea001c045000202cc0578003000a28ec40e80c514b6291c0118a5306ba144c0108a3f005e2904068804107021b746b440418046294c2268a58805f00040118a5306ba04ac51e8a59089a365433c402181660014001881d14b602bc51d80c5148e008c5298513005e00e44bf8020805f000427a84f7005601043fe4021800a02cc00180af14760314523881d14b6008c5298513007200042e185cd09ea13dc0108029023a0ab422a86bd03ca00ba020c501148900860598005000602bc51d80c5148e207452d802314a6144c055800109ea13dc0108211005f291428089228043290451e81490ac2173c2de8a4d05da0084009802f149e369c14a829304fa2082010c021149e00be16a8822800b13ec00184f5042602bc000881d000a29d45318501005e01045378043008e04b4534860f124d011e5378a6d0b86173427a8a5f08b6112c4814043815e00140208a6f005e29b40008003103a29d427d84f50426298c28084f714ca144c50f881d0c1229d2020c0af000a00bc53680010006207453a84fb09ea084c5318501004e02ac27b83ab0086297c0208a650a261ffc0a18e2b14d20a844ca40438756011c00080af000a00bc536835d0006207453a84fb09ea084c5318501004e011405585c309ee00ec091814300ce29a40ef8a650a26277402186df06de0f2c2088c770dd629cc0c684cb0701010e0c3804500861abc35686b5036a065415f8532808f001401785590abe0fc2020c03d0ada050c715402f8002000c40e80af000a29d427d84f50426298c28080ab007e03e41cf802f015602bc00180050002207453a84fb09ea084c531850101f20e7c02383df14e61114020804500860dac2e685bd08a629bc26c843f08ce047406980f10dfa370413d86ad040a065a023c03f00020dac2e685bd02a600be01385c30b9a13d452f8459028638ac534856d14ca0a8446b402387de0042002c0050b7a0894000836b00720f9c00fc5cd088100160388003000a3212008c4f709f236b2002c0710006207427d84f5042602ac2e1855907de004400280210c860c0459b400589f6000c27a821300e20f941f780ab000a031400085c30ab215842e784f7155e2ab455d837f030e008428986eb0c860bbc55b89630d5e06341988d4a800b13ec00184f504262074038800507ca0fbc00885cf0b7a170c2e6861d018a010c055800106d615642b084f7003e008432182ef031a028c113802315ba14044ef837f15ca144c37589630d5e0cbc0db402387de00e4013807118da170c2e684f51216131c2608903122e115407d83f30d7a09346814021846e028a00fc00109ea13dc54b87a3142614042c68a008023000c062800109ea13dc5818aef168e2d5428085131245001600180710072009c636809309f613d410980cb142600440628041008a02ac000801f014e0f941f7802116062bf41ae844d000a03da010c5cd0b9e03cc07080cb0006010405580211ad203d407182a11b3207ac58f844d16310086001804500861a5c34886950d5a19d43738021029e008c5a38ae9164a11e40c380d905ea0bcc0c8402381e600041ae837d06fe1134071889116a900860008ac11b022aea00fc00300e200e40138c6d0b9a173c07980e1046e007c0658003018a00e402080ab1ad203d422280f900420a8c1508b31162a344c0f581270d7a2cca010c0cb15f22bf414f8d1315ea2bfc0f58d98803f000c11b822700e2024c01c80c509f613d410980430d2e1abc00f802115f20d1457b402189f613d41098027008602ac15182a115ca2c540c381eb1126049c0d98067166e0e7c2898b30803f1abc00f834515ca367457c401f95ee3674571401180060314020804301562bb458081870022029c1138237166a0a8c35980f4802303cc020804500020f941f78105168a03dc1ae80058d2a1b9c1be4003816e0c2415780710006284c5864003816e0abc18480390006123c000836b0abe17342de844107ce2ac42458b0f08f220a2001c15f029e2a041f38ab0800301240008047000a10bc001835b1619000e0768049000604440108001008e0014217843301120f2c05882af13de007c011802f0d421a8c0088a49019e294a017c049000604440238005086610bc05889ef00020abc0bc4023803e011c002842f0866022427b829b07ea0fcc087401f809200040b886130092000471f8d6e802332543448022800701240008047000a10cc38f4001808e001421983a7005a03240f6800115220044545800303b6073c5418d8714fd004611f8047000a10cc0008a3d085e022404d83cb09ee0a6c05083e51a4a2972001c0490002011c002843300062a0c08b823f147a02cc00f83a7085e02240f68a910192026c1e58d770cf60d1c6d08011150e29740848a788007012411f8047000a10cc0008a3d0166007c1d3842f011207b454880c901360f2c01686cf0286) (ReplayFast.packedGroup 6 0x323a048c57b1389022e24a80e6811318cc066406986521aea02fc5eb19b901662f58cd480af17ac6ac40558bd60a4a029c5eb0531011e01286e0805b17ac14b400d84d60032015c3e5019a376c25f8914804f001c4ce400d8c0a177a005c05f00ba1512004cce30daa36a2003c0090cb61964499800d08d200340058006801b022470e8009801a022440f8009102a11a4003800d0112207c00488150017165c0594009801a002a003c007001a002440a800b8cc22062004cd57000f001c3d6800d000e19643d74007801a022470d802b005a0024023805700aa0b440138659199a203c0058007037e1e742cb88050d921eec014c5ff00f9002602b805505a2009c32c85230012014c4024009800e1e7402a8009001600ac01680570aea029c28881bf101e16ec2e0874900521eea029c05700b213f4065402780ae0154168800d000e0024005802b005a1e7c01388070aea029c2878511037e204429185bb0b821d240498029856e356c0814027801a206405b80070f3e015c02a82d1004e1f1430b826703ea1b4433187f908060fec3e887d90ad6153a013c00d000e1e7c00580570c7a06f43de86c9199a2042006c00d000e014c02b802719da097a013c00d017a001c0158027005237fc0488c1d00d2022a056c6651a85024601480d881171ea433287aa8053036c045805700b2032c0674027801a009c015821b017a1e24331878e801b036c666800d0116015c02c8542801b02f40068007062e307c06d80cf01d10036006862701b602442ff8029063201f40038053004e00ac02b855d0b2e02b204dc6290b0a0c62048c0db0116001c005805700b206f404885fb05be31dc2a340918052015c17880db017a022c31080590a8602442bb85970b66090c05880af01361f0c3d387b312c6149c3a440af815e1edc33187ba816302f400387990cc61e72057c0af101e198c3f940af83ea08b2048c00d0c4e001c029805704be00a406d80bd004e00ac0578319043e157403e400d817a0032014c05700aa0b4406d8007001600a42ff8cf704e60cd42ce82b2805302f402a8053030a001c18a8c1f00ae0b440458621004e00ac016805901ca150c05880ef00522fd45f88b7d1806082428080908053015c02a82d1000e0c5460f80bd00a6061402c808b01ca150c05880ef06b600a4013802b005a2efc5c68c291836056c280874c81df30241ad8c2c81db09cc15c40e98ee219943bb40e5999a036a006c5e30019036e04480bd0ff6198c40d40bd9aba02f406cc08b100a022c3308800817b022c003805500a6015c02c80bd0f3a1d1c6ae854701b21ce43ca40d9800e35743cd853101121e842568797004e126463484b50b0a2e840438786817b357405e84f11266159c2c58089103612b43f586150eb61ce46348d630f9a161417883b3048e1e3a05ec00700a6015c05e8d5d04bd02f605e8249048a35740b9878c819f15dc2cb85b2817b12d405e40cb999a150a05ec08b1aba022402b80590a8e198440b8757017a149c666880a817b00a40138b93178605a461940bb8ca2194c32a89331aba247205bc4f109e6201c0538810815b097c10f40a78aea00ac016853881231e44045878a811f176c23d40478aea143a003c047011e001c0488d5d0143194c49940919c0a001a047c007008e195448e40478ca2001a006c055005200b402c808e800f001c40d800d0cc2205a006c0070b3602b440480470bd6178c3d8881f016e02443e9800d092e1fb2048c18d014e100c3f684930ff5011e00380470fa6024405084b31c3d028602a8029005a016421d844108063552048c055005200b402c8d5d0972023e21d8d550881011e00387931036015402b80bb103e011c3df80910f620b3415f808e808f001c0568809001a1fb405d881f1aba1fec24883b30f26320c40d8055004e015c02c80470e061c243798c8d0142106c3f4847508c6113c1bc81810ebe150c40980871739028630c818d00aa00a40168059087e11d462086050ebe1f1c2e98cb305f607cc099826305b9011e02b805500a60164023800708fe04c40ff80a10f8d02ee0038e1c816f001c40d80ad1012175c3c985dd0e7a1c542828523102606ec3df8265057e0a12056c02b005a179c2ba8510814f12bc6eb8942801b001c053881f083a1e4c014802d001a12a422085eb0f62063c3af80270056128c0438b8a814f1074014802d0bc602f2006cca3000f1dec056877100aa014c0048007001a02dc20e841b0eda1dac23187230306051c3a18177014e2f6a05bc029005a00340568771087e178c32b877e801b0034056805500b2308423a40af80aa00a401680590b7602da056c00d00aa00a40138009000e00b402b8c4506721dec39181470ec60b3c16087270b76171c2e280ad17ca10fc25a87610636139c3a1877f060a2dc45e2400d8b4602ec3b3872300fa1dec02a8009000e003402b80590b8e17ec2fe85ff015a1dd41c5876b0d3a0b3c05784a906f61d0c09f876d014e2f9a05ec4b1088102ee3bd86630ee102de2e285fd08ea10fa059c69d0b8e01f2034c069052102c605787ad057a1eea057c2c105861e92056c029005a02ae2dd85c50881029e099876481472ee46238bdc814304cc3af409b8f82022c3e240938f72022c3de409190361efc34e814504da1f1a047c0270056022c404875f031e)) (q (ReplayFast.packedGroup 6 0x101c20080668257075409541899bc237d20b9c651143105460b98bbb170a05445ef417382e62ebc0a58b6482e7056c0a48b76816309cc05882b481db196448f40b1825e0b243f887ef016203b20b4c65d0cc624e209ec25104a6019a09bc25504ae019a091cc9718560d645fe4111864a0cac45940d186b604f2044c0d11ad101060708040805700ac6ed808911f903862e080e080f3070c03c410b905220d4260882a81df1994330810a81c3172c2e781fe81bf348454680b90dca0edc67540b592da02d426484c7139902d64eb84cb13cd01ee03d80b5029e058c5bb40b597be055c5c240b3816602d45ef8155177502d60b9815f175d02ce5f68bcf0292304a051c74115b101ee5cf8bed0296304a03cc189038a09bc02a4043814608ec0218b6b02d22e92021c15702aa2d62005cd0f0016010c2188d4f0e4e16ec6bd8ccd0b4e08b46618d450c521ce429e8cdb0b0a37040eb81b3016a08f2005c5a7001602cc03c807a8167010c21884350b4e002c0da88990341015e06a8d06801701e400585a7075603ea005c079008610c42168435199a169c687800b045a330c6a28629187615442a9864119b60eac20881d700ae03ba005c3af00161042035c41d0919010e03585a700860f7c0884043999a0eac05981ed008502ce03580c3199a186c1d580b30e4e16842e182791bf20f0c04a40b3875601ac06185a70822388c1f08c69045902b60c881b680d701ac03cc739045901ae2d38079015a343c6bd85a10e4e171c2e185ff00d633341d58d39022202ac2398729016501ae035823719420cec10b8d0081671c9c69c8ccd1a4616ec2d083f10aaa0d8428681e5026e36cc2c0816b0e8902b603c85a7015a01ee23889a680f3343c2d383ab0222082c03c8d2b0d86167c2ff802f05622594208818f035501e62d3820b0222343c0cf80b30c3635ec2d087270b860ff403d8ccd0b4e02ac03c85070a7901ee091807a80f30ff4070807919821c8c06f40e183a608f2059c3ab033e168466683c30e4e17fc2e285c70b7635ec2d381111a1e02ac39483f11b7215541b08629045615140f180b3037e03840e4833a845716841f885551b721c9c2ff85bb1af6333428685b5037e0cec31481ab03930b9411c41ab83a6222a0cfc5a702220eac6878461081a10442d38ccd001608fc0cf8ccd045630ec445419f82d607440cf81ab0e46050461d831c833f090461d8023039227cc0cf855b067a1902120c1410c5e08b211fc1d31afa08aa11ec661106108e60b5888a82230eac2728110841734dc105409b8136178c18d409b81360c6a0cbc6a9032d074e4fb85a903a506de11c8bfe81670ebc2a2851b036e013c0f1818b016503be0d9835901dd08ee38880a3029e058c5ab423986a60d3c5fa42238446128c1118499122502d605a8b7902c62fba05ac14b029e2e82045c08b016908d6028804d08e904460888474845b198432d893884572094414882701ee20b2060c2150181082e1d584168147082c051413d869a0d64613405980b2076206fc141027a037c36641a9845608b40b281a8845b2dec0b68bfa845730bc5fb8163171d089e1e2801681070ef4041422391e6126c47541d183a2088c0b1815f16b5089641986591061088e5c8815b1781086e2a9855f07c506a60b08b90816b08d40d488788117022c05a84a3093626c206ec61b01ba04fa072c0e518b9082e3888bad02962d8a104c2f70616239a032c0651a7d07fe020828703b107b639480aa82b32b5c56681591555077e09787ef08e907465fd81d117610706147821e80af1fc402b8996816702cc0e0416b83da077c0b58b5902da2ee20f6c1ed02c205740b28b6283db2e5c0af816316bd05ae0b58c4f1705077e5bf8c4f1769074e0e98bbd170e05445f041d98252035a0ebc1b3170e305460b8d7f17c1074e3888bd102be058c5b341d182d22dea034c06911a20c9446e41c9883a12ac1e28e0e8383179c1b8801c837f168c11e41bd8aaa2fa20ddc9a31b9228820dbc3af18f106d629f8d37191211d20d9c1b3124e14ac49141b38a6226f20d8c8c7058624420c7c05d0016151c2fd859d0a42179c0c741ab8492228a0d1c03d03be019a0d0c65b1272197c48f41958cca24720c8c35117fd063e62f838706ca11020c3c831010e22b20c2c419196a07e205bc0b718b10426156810919d1060e06485b1075a10420c0cbab17b2056c5b9417d8266238a0bcc30d11d105ce0a78149179d054e0a8814b176d051e4158e0111c1050e01e81e300cd022626780888273059c0b08bba826f0ff41fc8066826b15542a88c9882632e645e5815b181904b60c788c88113022426088f4825714041cc8536824708e41f68564824317ac13683130c6104764a886610cb2198c4a789531aba2522089c5d308720dac000411180c6337a085c46f123901d603a8d9a821300340c941038bca028632880a08203079402a40ff87720da207dc0c3082103de2fa837b0b1e13141da84190de20faa05ac235011627f2003c007016903d60038ce481e7001c21440e9800e0eea073c00713b10396003827081b7001c09c40d9800e050a067c00709dd03360038cd08197001c1b340bd800e0efa05bc00718e102ce003825c8163001c62b401d800e0072033c00700cd020604083c8815f186c6f140a79a1a18aa049c0070756) (ReplayFast.packedGroup 6 0xb41e6803d006e296201ec01102d2154c2ac804b007e157c01c83f100a210442d980050b9a170c6fb807d031a121404f803d09ea13ec10980c1041a058a01dc559007e157c01c83f10b9a170c6fb816900762aa453a8b490faa2d5201ac5cd0b8637dc0b4803f007a00ec00284f716a62c045a2810503f900b627a84f70f9e1f2c29387c88023001404f806b0022156401685c300fa06342af85cd000a12142a9807307f616cc064846f006901ce03983f30ab2170c03e818d09ee11bc05a80c58c9608aa05ac5590b8601f40c6855f0b9a0014242811516a901ce2ac85c300fa06342af83ab000211bc06283cd00e603ec05c80f880e713d427b81bb14b501ae27b84f50a7a01cc01640378906191405a40118ab200b42e1807d031a001400080250aa613dc27d8ad716a201ac00186350b4e0fec59a8011168a00dc1c9807316a616cc0648233163a2c040e681170c1614d2039c891137d01b62e48005022501ae27b84f50a7a00140dd8b52805b13b4002c02d00d601cc002406b800a00b4018c169007e00f401d85c30b9a13d427b8df7046a038c3f287df0fc21f8c2938c3d144500b625a8005007e00ec2e185590b9a37dc27280e300fa1f9410c87e6800b001401885c30ab2154c2de807d04c10016016800500620a0c0168005039e084406c806b006232a448e85590b8601f40c6800106d613d4104806d05d1036640e802d805a047c002402d8062170c2ac855300fa00b2035c431000b00c40bf8004805b16cc09c40058aa616f4016862b00d600b401880d901ea170c2ac85cf00fa0014064829518ba09f4081406d89b627d2016c0d90422173c0e5802d025600c42ac85c300fa08440a6831900da082410e80db021508762e185cd0b9e16f430e810a841315642e1807d031a000427a8b5515de140417441cb81b20324002412b81fa04aa035c1cb01fa01aa0a6c891000901ae061806a81b3154c2ac89550b6600c406c406b80620f7c03584ba825700c42ac85c300fa324206cc5c300fa04e2064c0c90756036208fc0310556255208cc5610aa60874000836b09ea047a081c2391095015e4df853c8063099440e84e50192099c27485590b8601f4018821f081237f4654855307f636bc2de862b095202d41048ad9165605340b08ac100ae2962018c4b504ca20742728267039e32a42748119042215642e1807d0002009408185a707f600446d78031095202d456c8b5515de000c095426789ca0012132c4e9137e15642e1807d04c906ee32581ba84cb02840c6421f8aa616f43158102843319140c642098ab2170c03e87350319076e104883305f2208a0e7c1eb1a2904762b084f50aa6087c718811c839b07340ed81cf15e9073659081cd16090836325835309062caa103c4f509f6086414781a4818b192c10640358c96120c71a40318062031401a411f958a27d4103811c8233046408f8ad4806300dc0188a6c82c700041b584f509ee2b5c5668a2313ea188c5104159813a056209dc00106d6226c28081631489046e0f480548233046c08c8aca81b7157c27d84f90276036a0f9c2fd03e5098e028804b082d09863158c9084bf18b464841fd8a261f8a0e9c11d0a4e252a0b4c051009e329a009c5610aa6087c147801280db08440c684f519220ba407e809f00020dac40e89f5039601b4280873681c3171c070416783a6231416088ca81eb25cc5218acd02ce29ea046c9770225004e4f7808c801f0054007801303fa03d2076c16901da247212ec57b0b2e030c669425982662392129c73904a5095e1ef840c84a7178c6618cc480c301740308d60849b09344724187830e23c2126c1331221016621a80588273363409c424986ea179c21f41938836064a123c41b088101d60618074848b16142c186c68327064c21884588483107421e423f887a0f5c21f423b824a035a039c04b00e508ae291822a847308e4324864f131108e64c686571315055e04b82d90131052e0ab814b02c6053c5b6414b97c6052c5c8415797a62fec0ab8b7a82bf371c0af8163029e2dba0afc23917a905560aa823b02be053c5d4423b89022f1a0aacbd5180a05545d9415b84762f1c602815b172908ee2a5815f02c62d7211cc15716f908de1a68bfc83a307441a581f180860b945cd41ed876615cc27981f10b2207b2105c20b12d20b044b8422b8afe06ea106c6531385082e161820a83e707cc10686b70e02104c2db42298cc2271a10bcd5d014107fe33081fe841725c415e898e83ff194c50341ed8cd20c1a0f1c66112b5075e3308a06801304cc00441bb837628b2004c321001105261908133029106be0fc81af19390576193859102b905ce132817283ab373c65641bd849e110c7068db7017216d40de41858bf631da0c0c4190bde13141bd8731030a1c1438d86090e2d05ce2fc81af064e322c28c415d860e1ae4673415388323822089c5c30225052620c800882732474330817280b3187c02c41318302054c5c0814916c101de0988139170a05745b2406b9902349c04a807700d503362e880cc81f3156407c83f083a70b0c15e88d8819b033417741c9883e1172089c5bd0b9e173408941b589c606d20e1cc91031319940c441b798622e8c1148c22836b135c5ef41b386c608ba0d5c0c31b82333c1ea41a18b8a10e20cfc0c31a4d06466a28c90831f))) (q (q (ReplayFast.packedGroup 6 0x17f446a8901083202e44708659001202c448f40b9816e16ec67e80ec816f246c7108c77124102d648d857b18d603b2058c73911d9029e2dd81a0800315ec00040978036094a03bc15119b601da040c00709d901fe20d85e300fd010e20d803c80530344014834906962fd2014c0d117f1009601285e3096a18b401483130c5216142ab87391872357430c847108e611bc04084eb0086089c67d82e518aa0ddc5cd80ab01620d24164815a8087010c21680e105de00dc0af80a106ae052c12d8723066625ba040c5e30c52161439c824502ae02642ec8d090fe20d5c0aa405786b2057a01bc061059100a625a85e30c52155462584b50bc618a42c287391b82009423784b50bc618a42c287391aba085c014803711de002c11440378282021c01b890f0016075a01bc49916ea0964330817c805322ac00581e2802b069400a8096804b12d42f186290b0a15443168c391aba11bc01284ad001621f443a8933107222342f785d709e2106430a82f10052215c1898cf7109a16e442a4029883215340148854804b3574012403387b60f44023403189ca001a016c00b1bb900960508e17113d001e25a8006803f02d46e04019862a08042c281fb1a1632fc053805d03ca088200bc93b0cc224da003c225095202e4009848f000e00cc6ad8c77080617fc00b80b71225005e66687231226230449788fb11b606bc48340078172004c003848f1aae356c63b8c750bfe0c7c32c80c280230c6c008831c800f001c2018d56800f02e400987230c7e333430d848f1aae102c2048d5b0b2e31dc63a80730b76171c00b8037000e00640a84007886e001c00c801f004a28e439f82ed05160b22012c1ad0245007e00f8123006206b46f54007830616bc6fe850b000e006632c88f9098a2412003c73f003e001a00bc0a9002e0064040810719b60b9c0e280571bce00840168659122224b447c8905004a03da016c1b70059030e46c88e511f2244448282ff026609a4262847c81730fec6ab8032816f23cc46d89070292239a007c13311cd0006000800e80eb000403a40b58002097202cc00100b102be000823a8147000406b409f800206f204ec001035501060008040811f000406e408d80020762045c001016d02260008108801b0004006407f800202ba039c0011bb101c60008c7280df000403f406d800236da035c0010855018600082a680af00042d640478002159201ec0010ba500ee1b583ce806f19644884005800a24ca01ac00119e500ce1168934805b00b445a4031800e2442016c8bf117a22e40c088b6804b24140c3844916d100861858a34803f0c2c49c40138d8a19443258938802315ec0fb824f03822a9a003c92711e2023c48240058ca22812001c8df1172234c154890c800300046da806c80030004008803080030014000836b004a086c061806d07560f2c00884f709f2000c0198adb073200b4094838507ce019c222800702b20e8c1fa8dad15a60d741b686db0a920e0451181dd03460462003c00500020dac012821b005a000c1f38aab18b600cc56d801309ea081c6b5802100020dac001803315b600b400280250436081c6b5806d00220e1407783e718b6007c00984f509ee13e424a8a0307ea36b400389d2803f000c0198adb00020dac002802504360f2c036801109ee13e40878861003e0fd41c283e71b5a1114569869b000f2b4c00285c30b9a028c22f83e9111e001a001c025000a00041b580350022086c01683e7002601b41c283ab0252030c03381c709c21114001800106d6001410d83cb0b86173427b84f9021e21841fa809d029e00dc6d68abb08be1a6c023800701a60fa408b8071195629a201bc0050e8100d601a84e1002500d6002800106d6009410d8011002600b41f38033000a316c0678ac310f211e45aa403380da13d427b889100ad00b6002801e804b00140088013004a007c000836b0abe17342e484f5005a00cc52183cd006a08c424a808d02da2b3414784851ad626ca019c0050022004c012801f005a138400880050002157c2e685c909ea00d443083cd093202340b28a4d051e04ec24289f8804b004c0088005003e009456d8005019e00040168a5b079a138442e402d800a0f9c6e08c5b01fa022a012c06d000a007c0088385002638cc6f9809f187e022a009c06d00220014000802506d62b5c001801f025200b45a9839900260f2c10d83ab070a030c1f3844500ce2afc0e38037154a00cc086868f011100de2228005000205d40038b51168a01c434d83e914e1004e002806d003e04a40168b5315ae00441d58385002600f401d8036807b0eac00285590aa616f469c8a251842070a01bc00500da007c0168b53006e276c4c8403b80060014000836b0186067c3fa80b91b82019c55f83e514e208140e38061033a01bc13d889b032e2bb201bc00500020dac44d811c80270044002806d003e04a40168b53006a043c48e83ab15ae172427a84f710c200dc52b808d02c2021c59481d3026e004a01bc011000a01b400f8129005a2d4c430810f07562b5c061819f1b82019c04e813700c20a2c4c84035923a13d427b89b70a4e26e2016c00509ea13dc44883af1ae22642008c0050b86156427b8011013e01f40c6803b005a100c062402d802200ec01a85590b8601f40c6803f0abe00e41f885cd1bee0014242809f0002) (ReplayFast.packedGroup 6 0x5fc61d802b002e016a022c1fb00890136029804d02f219540a3405b9876006c0bf802b00fa304202cc0391275015600d807c80a70444031404f8072013c49d4051803604e2021c5850c5e0c540fd84b9197d00fe30280428073014400dc5e30035009600a8932803712dc0188c39004a006c02d843c802b19841168665123a1ce4478804b096a005200dc025096a13b4092801a8043136c5ed401d8b2e311401189f302de19042398471078e0b94023833a800f00e46788021003a00fc0038c90807f13b40c84039818e31340bd805e804317ac63f801d004200a4076402198ee17fc136817b193d00761d5826d003a3174097805303ce00e42f584751ab631fc648401d8252007401c83851ab601e200ec26d0252019c00e8a3903de046a00ec26d00aa04a403384310bd6318c176831f1a9a035400e8c7f001a067c6f3842d015a0a340c5803f009606a4111802106b6302a00ec05904da318c6a6805d0252019c1d58343003a02b202cc26d18de30dc175807900b101560f081dd00a901e621885eb08de097a02cc59b086204a41d5847500b20fec11386071b0a14ec0dc851e80cf01040f58100803b0b14163801c808f158c01c804700ba381c0528081037d018e19188e880b706cc21d40578056054201ac17f09d610ea00bc34b046d005600a85851b1500561e5808b002a005c1ad85d8802f0f2c00a8171002e00d401280b109b6306201accc303920e9421d4017802a05c400b808b006a009400d812700ad006e2f1808b0c32028c00d83a5014d00d60b883cb0162136c03c40178796022c62a85e300c6016c3148577082e022c4238571002b005424f8017016200940144017811605fc00b85f10069005e66183cb002d005600a806702fe00d60458d45006a026a033c0150796022c2f88cc3002f05fc6e28025039100560458083002e35141788c0b002a31441a48c04802b020c00b8015010a35141788c0b0bc618a42bb808b03a20d2429f8c7d1809005e04580830796005c0334083810630ec0a04083802a021c5ee8e0b010500561e58cef002a023c049401b811603c400d842104a5024e6e08b82811f330c6848dc31b3e37145c885a90a8e2e8200ac3cb0116330c00a88ab025a249200ac0151a12367c0d38b8a802b2e0c00a8bf2811717ac6f783130c5215dc04788e30bd618a42bb8d1d011e22ac0458477011e012c2f586290aee37bc18985931a3a05044778133010e12640f98b75013202fc1ad8bdc8117023c2f586290aee022c487408f8ca6023a045c08b078a164c2f58cc3004a08bc665408f9a3a023c33088ac811f023c02585eb0c5237bc18985930496198404380931222386449d409388ee096424c814116ea03045f1408f8b261984478408b816217ac0c4401f8c36007a044c1f102d5016621680588107229409988a681030ebc0a1400f801e244a03ec0b102ee012a024c24f03ee37a201ac7391b8a04842f180250c3200d4057812501e2171404b40359b8a009466181c8802f33bc2f180350142005a01ac335009200d203cc07b02ae02ca033c2c90096059c0aa815702bd019626080b080a3198c058403189d200c2027c32511c901361a08cf8804712a401184ed02f60902025c225009602c43318830809708f46ae882e805300a404040078052001a018c0290061012601480cc808f00a409e40418052024a013c029004d00fe01480f2807300a40734033805202f200ec02900cd00362bc85970c360034201807d18ea356c171804700660f4c05383850155003601c8d5b0052165c20183f50af216cc1d6840704da30dc67b85eb0c3602a401f86e31a66003400e81ad049235c200ec029075a09b42bc8c5d00aa07a4284818f0a8617a407f80eb0336007404e806f0406020a006c00d070a317201fc5c518ed00e6014826d186e165c67b803f1b9600e201fc02918ea17ac2bc85970c3601bc074803f0bf6023a01fc0290c36165c2bc82e7008e0ee4037826d186e33dc2f58079007e06640458255019603540728d91047d00fe0148039979232c402a81e5031d00a601c804d0096013c02880290ef201243c24029807e00e40208c690072012c0288029082900e601c87811aba02c4331877c808b0c5417640418096014409a8583082100fe3c080398cb21df2014c039007e37e4131400d80ca3642002c489090e156c70140039c16000c61c80051c1602d40018c390019000e30c80030052009444b808908ad00a605a8e0b005200362fe8c77001900a670580048007382c05a80b7000633b4006cd8d13f5000e05b8e0b008a0104001800500fe0b8468c4005800a281c33189fe800b195471040039c161864001800d18a6244446f814511a5000e0bf84b9016a382c2f186190632000c5e68451121e244463b86511229000e0c985fd0c0a1804002833f04160b2404f80290486000a020c0450bc618641238cc708a20102022c739008902de05a8e0b0bc612d46f0897900090236044808d08b102d633080b50bfa25940ca40b59c1607fa058cd4301da02d44708e211242246c05888a9105615dc6358739199a1c8c48488ed123222ec30a81ec816b02d446a8e211242246c48e80b1115220ac65686d30cce196448f857718d61ce46ad890911da054c48040b59c422484234891a81633884490882b123a02d448480b70bfe)) (q (ReplayFast.packedGroup 5 0xec401e803f0832131400083390086002402540019ab6013c01f841900ae0c7c01e804503ea012c028800105b500ce00a800b006d00b6026865911f100a60028c76801b0c2c025400b80ae11a419d400788e211cc0378046800b015c2ff8017066e01242fd800b07f60014006805300720114021804d02e600ca002c00b0c36015c31c80170806102c03983fb00b200a4272831f0092012c0448129000e001403d86591222131447c400785ca001c62a400b802e016401485fd001600dc2fe801700b200b4014400d80ae17fc19b85fb001a001c188804b00720114021802b02ba009202cc0170b8a16ec27584e902f610f202bcc75002a01564998659006d01262fe804f0cb22412007c59b0af607dc03a804880030004007405380021cb2008c0010021014600081da809f0004483404d800223ea022c0011181010e00088da8083000449c403f8002244a01ec00111cd00e6000892e806f000449a403380022332015c00111e5009600088ae80430004494401b80020c6a00cc04109d9004e00084690025005e00080ec8007004c000c00100720092000c039017624ec000800319e2006c48e804b187605fc0a0824d036a00845f54001800631d46ad859719e2022c0008619086212e404e801b009634b448e800118760504126807709b6061c5b54003803602c432a801b016201540bf8c3b0c3201644888d5b18ee31d400185bb0b8a17fc25e803700790006025801b0162379461d801b02fe015400c82a50282000400b8bda8003000461d801b054a00ac0a0805502fe077c0198bd50cc6241425e81b0806730ec1528016805730ec0a08055003605fc0158bde80331ce461d8019006500f60b38c068067006c0bf8c3b028206d461d802b80720932001c0391209000602580030b8230ec0008cfd0281000600185c119ea379400185c10b8e174401f8055003600f400040178cc60932000c5c10b0a18a418a801b002e08540008257002e037c00d817f187600cc2d2804c802f006c0bf8017006604c4034802b00a500fe30c808c80670d0419f802b99d609d413b8032802f30ec00d805680030c5400d817f0ba2170461d8619042a083c000802b002e048c030833e8003000403583ff0129000e03f8002807b02c46ad8d8c8007379400184270c32178c01f803d0c0201440b3801b059201540bf8c3b180e00ac2cc804f062a335c022804300e20d0c2da8090809f0b2419f804f1801000e6f28c3b003618642f1803f059205fc02a8051000625bc603802b000204fc022817917a9000e30c85e3007e379400d805100aa05fc1648c3b02ce301c0158065000204fc00140178036) (q (ReplayFast.packedGroup 3 0xc00086590b2e1c84482800d080623c41fd802d0012244424b81f9001e1c14493871b0aea37b42d98dd1125900260018597001200c420580130046386400e84730b66009c056400f8bb613c43088dcd08320b5c016873b0e4e00bc2f6800511b21cac13488e48013102c6da84e918ee36ac69840078002005401b4001802e00a4201800107f600b2000c02b0c3600f40208015006e0f2c000802109e200cc19c8043002e0b040258007004a13fc03683ad06c2186c007801f154e00c400d8011051200d40ad400783aa163c0c280388003005401b85750b2e186c1f280170002002c0b789f3000e008a000cd5b009e) (ReplayFast.packedGroup 2 0x30cb6197400080b08007001c001400180aa000c0008659001200344888c77000a002c1288023095211cc2758018801b002400180010cb2165c3908905001a100c1fd85b10b5e23c40168497001e37340fc89270baa1c1401d850a8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18913 : (runProg 6 (evenMask 217) (s18913,get4 s18913 0) p18913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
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
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h96 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18913 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4678,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1067 117),Z5823,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2068 104),Z7435,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z219 65),(R Z4883 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1302,Z6122,Z1302,Z1302⟩,Z2320,Z3382⟩,⟨⟨(R Z540 u79 79),(R (R Z5022 u15 15) u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1511 32),Z6434,(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2576,Z3733⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z5408,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1789,Z6784,Z1789,Z1789⟩,(R u117 Z2786 117),(R (R Z4116 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4735 u15 15) u78 78) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1126,Z5855,Z1126,Z1126⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7586,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3158⟩,⟨⟨Z304,(R Z4903 u78 78),Z304,Z304⟩,⟨Z1349,Z6206,Z1349,Z1349⟩,Z2364,Z3470⟩,⟨⟨(R u68 Z580 68),(R (R Z5041 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1554 32),Z6526,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2665,Z3801⟩,⟨⟨Z913,Z5576,Z913,Z913⟩,⟨(R u68 Z1853 68),Z6879,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2846 117),Z4250⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4779 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1181,Z5966,Z1181,Z1181⟩,(R u106 Z2187 106),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u68 Z372 68),(R (R Z4935 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1401 32),(R Z6282 u111 111),(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2404,Z3566⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5072,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6622,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2715,Z3886⟩,⟨⟨Z967,Z5701,Z967,Z967⟩,⟨(R u117 Z1911 117),Z7114,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2934 121),Z4398⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4844 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1234 u96 96),Z6042,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2242,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨Z436,(R (R Z4972 u15 15) u79 79),Z436,Z436⟩,⟨Z1474,Z6358,Z1474,Z1474⟩,(R u64 Z2470 64),Z3641⟩,⟨⟨Z666,(R Z5295 u124 124),Z666,Z666⟩,⟨(R u65 Z1692 65),Z6739,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2748 117),(R (R Z4058 u15 15) u79 79)⟩,⟨⟨(R u68 Z1004 68),(R Z5751 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 Z1966 104),Z7305,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u121 Z2977 121),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z5838,Z1088,Z1088⟩,⟨(R u104 Z2073 104),Z7442,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u64 Z3069 64)⟩,⟨⟨Z249,(R Z4887 u78 78),Z249,Z249⟩,⟨Z1325,Z6138,Z1325,Z1325⟩,(R Z2345 u111 111),Z3413⟩,⟨⟨Z546,(R (R Z5029 u15 15) u79 79),Z546,Z546⟩,⟨(R u32 Z1515 32),Z6462,(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2602,Z3741⟩,⟨⟨(R u65 Z840 65),(R Z5415 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6795,Z1814,Z1814⟩,(R u53 Z2807 53),Z4162⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1135,(R Z5860 u124 124),Z1135,Z1135⟩,⟨(R u121 Z2126 121),Z7635,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z332 u79 79),(R (R Z4914 u15 15) u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1372,Z6226,Z1372,Z1372⟩,(R u106 Z2375 106),Z3491⟩,⟨⟨(R u68 Z587 68),(R (R Z5045 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1560 32),Z6554,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2670,Z3830⟩,⟨⟨Z917,Z5583,Z917,Z917⟩,⟨(R u68 Z1860 68),Z7057,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u64 Z2877 64),Z4286⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4783 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1191 32),Z5982,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2196,(R u64 Z3267 64)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4948 u15 15) u79 79),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6302,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2415,Z3579⟩,⟨⟨Z653,Z5172,Z653,Z653⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6646,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,(R u53 Z2724 53),(R Z3984 u78 78)⟩,⟨⟨(R u4 Z973 4),Z5718,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1919,Z7133,Z1919,Z1919⟩,(R u121 Z2939 121),Z4492⟩⟩,⟨⟨⟨Z175,(R Z4851 u78 78),Z175,Z175⟩,⟨(R u57 Z1248 57),Z6058,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2265 u42 42),Z3341⟩,⟨⟨(R Z466 u42 42),(R (R Z4978 u15 15) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1495,Z6374,Z1495,Z1495⟩,(R u104 Z2495 104),Z3647⟩,⟨⟨Z670,Z5319,Z670,Z670⟩,⟨Z1706,Z6754,Z1706,Z1706⟩,(R u53 Z2758 53),(R (R Z4080 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),Z5794,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1995,Z7349,Z1995,Z1995⟩,(R u121 Z2981 121),Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4702,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1113,Z5843,Z1113,Z1113⟩,⟨(R u104 Z2079 104),(R Z7458 u111 111),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z254,(R Z4893 u78 78),Z254,Z254⟩,⟨Z1335,Z6162,Z1335,Z1335⟩,Z2350,Z3424⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1531,Z6486,Z1531,Z1531⟩,Z2611,Z3763⟩,⟨⟨Z885,(R Z5491 u124 124),Z885,Z885⟩,⟨Z1818,Z6825,Z1818,Z1818⟩,(R u53 Z2819 53),Z4182⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R (R Z4748 u15 15) u78 78) u79 79) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1158,(R Z5866 u124 124),Z1158,Z1158⟩,⟨(R u106 Z2175 106),(R Z7649 u111 111),(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3209⟩,⟨⟨(R u4 Z340 4),(R (R Z4920 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1384,Z6246,Z1384,Z1384⟩,(R u106 Z2380 106),Z3501⟩,⟨⟨Z599,(R (R Z5050 u15 15) u79 79),Z599,Z599⟩,⟨Z1568,Z6574,Z1568,Z1568⟩,Z2677,Z3861⟩,⟨⟨Z938,Z5680,Z938,Z938⟩,⟨(R u53 Z1874 53),Z7070,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u104 Z2904 104),Z4310⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4798 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1215,Z5998,Z1215,Z1215⟩,Z2223,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4952 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6318,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2455,Z3594⟩,⟨⟨Z657,(R Z5180 u124 124),Z657,Z657⟩,⟨(R u64 (R u32 Z1621 32) 64),(R Z6690 u111 111),(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,(R u117 Z2737 117),(R Z4028 u78 78)⟩,⟨⟨(R u4 Z982 4),Z5725,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 Z1951 104),Z7168,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2944 121),Z4506⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4868 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1271 121),Z6086,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u106 Z2279 106),Z3355⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4999 u15 15) u79 79) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1500,Z6394,Z1500,Z1500⟩,(R u57 (R u53 Z2512 53) 57),Z3683⟩,⟨⟨Z758,(R Z5394 u124 124),Z758,Z758⟩,⟨(R u106 Z1746 106),Z6769,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u53 Z2762 53),(R (R Z4094 u15 15) u79 79)⟩,⟨⟨(R u53 Z1027 53),Z5800,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2029 u111 111),Z7400,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3003 57),Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4722 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z5849,Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z7490,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z280 u78 78),(R (R Z4898 u78 78) u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1339,Z6182,Z1339,Z1339⟩,Z2357,Z3430⟩,⟨⟨(R u4 Z564 4),(R (R Z5037 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6506,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2639,Z3786⟩,⟨⟨Z895,(R Z5507 u124 124),Z895,Z895⟩,⟨(R u4 Z1834 4),(R Z6845 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2835 117),Z4226⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4764 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1169,(R Z5872 u124 124),Z1169,Z1169⟩,⟨(R u106 Z2183 106),(R Z7846 u111 111),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3255⟩,⟨⟨(R u68 Z361 68),(R (R Z4929 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1393,Z6262,Z1393,Z1393⟩,(R u106 Z2391 106),Z3528⟩,⟨⟨Z644,(R (R (R Z5054 u15 15) u79 79) u124 124),Z644,Z644⟩,⟨Z1597,Z6602,Z1597,Z1597⟩,Z2693,Z3875⟩,⟨⟨Z950,Z5688,Z950,Z950⟩,⟨(R u117 Z1903 117),Z7078,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2929 57),Z4346⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4825 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1229 u96 96),(R Z6018 u111 111),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2238 u111 111),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1470,(R Z6338 u111 111),Z1470,Z1470⟩,Z2461,Z3620⟩,⟨⟨Z662,Z5189,Z662,Z662⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6733,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,(R u117 Z2742 117),(R Z4035 u78 78)⟩,⟨⟨(R u4 Z989 4),Z5730,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 Z1961 104),Z7298,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u57 Z2950 57),Z4546⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4876 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),Z6106,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2299,Z3373⟩,⟨⟨Z517,(R (R (R Z5009 u15 15) u79 79) u124 124),Z517,Z517⟩,⟨(R u32 Z1504 32),Z6414,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3727⟩,⟨⟨(R Z780 u15 15),Z5402,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1765,Z6777,Z1765,Z1765⟩,(R u117 Z2782 117),(R (R Z4108 u15 15) u79 79)⟩,⟨⟨(R u117 Z1056 117),Z5817,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z2061 104),Z7425,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u57 Z3015 57),Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4681 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1069 117),Z5824,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2070 104),Z7436,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u121 Z3040 121)⟩,⟨⟨Z225,(R Z4884 u78 78),Z225,Z225⟩,⟨Z1305,Z6126,Z1305,Z1305⟩,Z2321,Z3384⟩,⟨⟨(R Z541 u79 79),(R (R Z5023 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1512 32),(R Z6438 u111 111),(R u32 Z1512 32),(R u32 Z1512 32)⟩,Z2581,Z3737⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5409 u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1790,Z6789,Z1790,Z1790⟩,(R u117 Z2787 117),(R (R Z4118 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1127,Z5856,Z1127,Z1127⟩,⟨(R u121 Z2121 121),(R Z7594 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z328 u79 79),(R (R Z4904 u15 15) u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1358,Z6214,Z1358,Z1358⟩,Z2368,Z3471⟩,⟨⟨(R u68 Z581 68),(R (R Z5042 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1555 32),Z6538,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2666,Z3806⟩,⟨⟨Z914,Z5577,Z914,Z914⟩,⟨(R u68 Z1854 68),(R Z6998 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2847 117),Z4252⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4780 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1182,Z5970,Z1182,Z1182⟩,(R u106 Z2188 106),(R Z3263 u111 111)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4936 u15 15) u79 79),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u32 Z1407 32),Z6286,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2409,Z3570⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5087,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6634,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R Z2716 u124 124),(R (R (R Z3974 u15 15) u78 78) u79 79)⟩,⟨⟨Z968,Z5703,Z968,Z968⟩,⟨(R u117 Z1913 117),Z7116,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2936 121),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4846 u78 78) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,Z6046,Z1235,Z1235⟩,Z2248,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨Z440,(R (R Z4975 u15 15) u79 79),Z440,Z440⟩,⟨Z1475,Z6362,Z1475,Z1475⟩,(R u64 Z2473 64),Z3642⟩,⟨⟨Z667,Z5297,Z667,Z667⟩,⟨(R u65 Z1694 65),Z6744,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2751 117),(R (R Z4062 u15 15) u79 79)⟩,⟨⟨(R u68 Z1006 68),Z5789,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1975,Z7339,Z1975,Z1975⟩,(R u121 (R u106 Z2978 106) 121),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4694,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,Z5839,Z1093,Z1093⟩,⟨(R u104 Z2076 104),Z7449,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u64 Z3070 64)⟩,⟨⟨Z250,(R Z4888 u78 78),Z250,Z250⟩,⟨Z1326,Z6142,Z1326,Z1326⟩,Z2346,Z3415⟩,⟨⟨(R u4 Z548 4),(R (R Z5030 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1516 32),Z6474,(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2607,Z3749⟩,⟨⟨Z859,(R Z5416 u124 124),Z859,Z859⟩,⟨Z1815,Z6802,Z1815,Z1815⟩,(R u53 Z2810 53),Z4166⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4744 u15 15) u78 78) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1146,(R Z5861 u124 124),Z1146,Z1146⟩,⟨(R u121 Z2128 121),(R Z7640 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3206 u128 128)⟩,⟨⟨Z334,(R (R Z4917 u15 15) u79 79),Z334,Z334⟩,⟨Z1373,Z6234,Z1373,Z1373⟩,Z2376,Z3493⟩,⟨⟨(R u68 Z589 68),(R (R Z5046 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1562 32),(R Z6558 u111 111),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2671,Z3837⟩,⟨⟨Z926,(R Z5585 u124 124),Z926,Z926⟩,⟨(R u104 (R u68 Z1862 68) 104),Z7059,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R Z2882 u40 40),Z4298⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4792 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1197 32),Z5986,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2198,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z387,(R (R (R Z4949 u15 15) u79 79) u124 124),Z387,Z387⟩,⟨(R (R Z1443 u96 96) u124 124),Z6306,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2418,Z3589⟩,⟨⟨Z654,Z5173,Z654,Z654⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6674,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,(R u53 Z2731 53),(R Z4016 u78 78)⟩,⟨⟨(R u4 Z976 4),Z5721,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1924,(R Z7134 u111 111),Z1924,Z1924⟩,(R u121 Z2941 121),Z4496⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4852 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1265 121),Z6070,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2267,Z3351⟩,⟨⟨Z469,(R (R Z4994 u15 15) u79 79),Z469,Z469⟩,⟨Z1496,Z6382,Z1496,Z1496⟩,(R u104 Z2498 104),Z3649⟩,⟨⟨Z671,(R Z5324 u124 124),Z671,Z671⟩,⟨Z1712,Z6764,Z1712,Z1712⟩,(R u53 Z2759 53),(R (R Z4086 u15 15) u79 79)⟩,⟨⟨(R u68 Z1013 68),Z5796,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1998 u40 40),(R Z7389 u111 111),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u121 (R u106 Z2982 106) 121),(R Z4638 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4706,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R Z5844 u124 124),Z1114,Z1114⟩,⟨(R u104 Z2080 104),(R Z7483 u111 111),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z275 u78 78),(R Z4894 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1336,Z6170,Z1336,Z1336⟩,Z2351,Z3425⟩,⟨⟨(R u4 Z560 4),(R (R Z5034 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1533,Z6494,Z1533,Z1533⟩,Z2623,Z3775⟩,⟨⟨Z887,Z5493,Z887,Z887⟩,⟨(R u4 Z1822 4),Z6827,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2822 53),Z4186⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1160,(R Z5867 u124 124),Z1160,Z1160⟩,⟨(R u106 Z2177 106),Z7683,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3211⟩,⟨⟨(R u4 Z345 4),(R (R Z4923 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1389,Z6250,Z1389,Z1389⟩,(R u106 Z2385 106),Z3503⟩,⟨⟨Z609,(R (R (R Z5051 u15 15) u79 79) u124 124),Z609,Z609⟩,⟨Z1590,Z6582,Z1590,Z1590⟩,Z2690,Z3866⟩,⟨⟨Z940,Z5681,Z940,Z940⟩,⟨(R u53 Z1879 53),Z7071,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R Z2907 u128 128),Z4314⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4806 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1218,Z6002,Z1218,Z1218⟩,Z2224,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4958 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z6322,Z1447,Z1447⟩,(R u64 Z2457 64),Z3595⟩,⟨⟨Z658,Z5181,Z658,Z658⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6694,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,(R u117 Z2738 117),(R Z4031 u78 78)⟩,⟨⟨(R u4 Z984 4),Z5726,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 Z1952 104),Z7295,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2945 121),Z4510⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4869 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1274 121),(R Z6090 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u106 Z2281 106),Z3357⟩,⟨⟨Z493,(R (R Z5000 u15 15) u79 79),Z493,Z493⟩,⟨(R u32 Z1501 32),Z6402,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3719⟩,⟨⟨(R u32 Z770 32),Z5397,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u106 Z1749 106),Z6770,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2763 53),(R (R Z4096 u15 15) u79 79)⟩,⟨⟨(R u53 Z1032 53),Z5801,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 Z2058 104),Z7407,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u57 Z3010 57),Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4726 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,(R Z5851 u124 124),Z1123,Z1123⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7501,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z281,(R Z4900 u78 78),Z281,Z281⟩,⟨Z1340,Z6190,Z1340,Z1340⟩,Z2358,Z3443⟩,⟨⟨(R u4 Z566 4),(R (R Z5038 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6514,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2660,Z3789⟩,⟨⟨Z899,Z5508,Z899,Z899⟩,⟨(R u4 Z1838 4),Z6852,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2836 117),Z4238⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4767 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1177,Z5954,Z1177,Z1177⟩,(R u106 Z2184 106),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u68 Z366 68),(R (R Z4930 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1394,Z6266,Z1394,Z1394⟩,(R Z2398 u78 78),Z3531⟩,⟨⟨Z645,(R (R (R Z5055 u15 15) u79 79) u124 124),Z645,Z645⟩,⟨(R (R Z1600 u79 79) u96 96),Z6610,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2699,Z3876⟩,⟨⟨Z961,Z5691,Z961,Z961⟩,⟨(R u117 Z1905 117),(R Z7079 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2930 121),(R Z4358 u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4841 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1230 u96 96),Z6022,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2239,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4964 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1471,Z6342,Z1471,Z1471⟩,(R u64 Z2464 64),Z3632⟩,⟨⟨Z663,(R Z5191 u124 124),Z663,Z663⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6736,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,(R u117 Z2744 117),(R (R Z4038 u78 78) u124 124)⟩,⟨⟨(R u4 Z990 4),(R Z5735 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 Z1962 104),Z7302,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u57 Z2951 57),Z4552⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4877 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1288,Z6110,Z1288,Z1288⟩,Z2316,Z3375⟩,⟨⟨Z523,(R (R Z5010 u15 15) u79 79),Z523,Z523⟩,⟨Z1506,Z6418,Z1506,Z1506⟩,(R u121 (R u117 Z2551 117) 121),Z3729⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5403,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1782,Z6781,Z1782,Z1782⟩,(R u117 Z2783 117),(R (R (R Z4110 u15 15) u79 79) u124 124)⟩,⟨⟨(R u117 Z1058 117),Z5819,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 Z2064 104),Z7430,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u121 Z3036 121),Z4670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4682 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1076,Z5834,Z1076,Z1076⟩,⟨(R u104 Z2071 104),Z7440,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u121 Z3041 121)⟩,⟨⟨Z228,(R Z4885 u78 78),Z228,Z228⟩,⟨Z1310,Z6130,Z1310,Z1310⟩,(R Z2342 u111 111),Z3385⟩,⟨⟨(R Z544 u79 79),(R (R (R Z5026 u15 15) u79 79) u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u32 Z1513 32),Z6442,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2582,Z3738⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5412 u124 124),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1796,(R Z6790 u111 111),Z1796,Z1796⟩,(R u117 Z2788 117),(R (R Z4120 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4740 u15 15) u78 78) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1128,Z5858,Z1128,Z1128⟩,⟨(R u121 Z2123 121),Z7633,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3183⟩,⟨⟨(R Z329 u79 79),(R (R Z4907 u15 15) u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1363,Z6218,Z1363,Z1363⟩,(R Z2370 u42 42),Z3472⟩,⟨⟨(R u68 Z583 68),(R (R Z5043 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1557 32),Z6542,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2667,Z3823⟩,⟨⟨Z915,(R Z5578 u124 124),Z915,Z915⟩,⟨(R u104 (R u68 Z1857 68) 104),Z7053,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u117 Z2848 117),Z4254⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4781 u78 78) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1184 32),Z5974,(R u32 Z1184 32),(R u32 Z1184 32)⟩,Z2189,(R u64 Z3265 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z4937 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1422,Z6294,Z1422,Z1422⟩,Z2412,Z3575⟩,⟨⟨(R Z650 u78 78),Z5114,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1609 32),Z6638,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R Z2717 u124 124),(R (R (R Z3976 u15 15) u78 78) u79 79)⟩,⟨⟨Z969,Z5704,Z969,Z969⟩,⟨(R u117 Z1914 117),Z7118,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2937 121),Z4414⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4847 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),Z6050,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2263 u42 42),(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨Z461,(R (R (R Z4976 u15 15) u79 79) u124 124),Z461,Z461⟩,⟨Z1476,Z6366,Z1476,Z1476⟩,(R u104 Z2491 104),Z3644⟩,⟨⟨Z668,Z5309,Z668,Z668⟩,⟨(R u65 Z1700 65),(R Z6745 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2752 117),(R (R Z4066 u15 15) u79 79)⟩,⟨⟨(R u68 Z1008 68),Z5792,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z7344,Z1977,Z1977⟩,(R u121 Z2979 121),(R Z4612 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4697 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1100,(R Z5840 u124 124),Z1100,Z1100⟩,⟨(R u104 Z2077 104),(R Z7450 u111 111),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R u64 Z3071 64)⟩,⟨⟨Z251,(R Z4890 u78 78),Z251,Z251⟩,⟨Z1328,Z6150,Z1328,Z1328⟩,(R Z2347 u111 111),Z3417⟩,⟨⟨(R u4 Z551 4),(R (R Z5031 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1518,Z6478,Z1518,Z1518⟩,Z2608,Z3754⟩,⟨⟨Z864,Z5417,Z864,Z864⟩,⟨Z1816,Z6818,Z1816,Z1816⟩,(R u53 Z2817 53),Z4174⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1151,Z5864,Z1151,Z1151⟩,⟨(R u106 Z2166 106),Z7641,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1374,Z6238,Z1374,Z1374⟩,Z2377,Z3495⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1564,Z6562,Z1564,Z1564⟩,Z2674,Z3841⟩,⟨⟨Z930,Z5586,Z930,Z930⟩,⟨(R u104 (R u68 Z1863 68) 104),Z7064,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R u104 Z2895 104),(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4795 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1209,Z5990,Z1209,Z1209⟩,Z2207,(R u64 Z3269 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z4950 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1444 u124 124),Z6310,(R Z1444 u124 124),(R Z1444 u124 124)⟩,(R Z2423 u15 15),Z3591⟩,⟨⟨Z655,Z5177,Z655,Z655⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z6678 u111 111),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,(R u53 Z2732 53),(R Z4026 u78 78)⟩,⟨⟨(R u4 Z978 4),(R Z5722 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1942,Z7141,Z1942,Z1942⟩,(R u121 Z2942 121),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4853 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),Z6074,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2268 u42 42),Z3352⟩,⟨⟨(R u106 Z476 106),(R (R Z4995 u15 15) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1498,Z6386,Z1498,Z1498⟩,(R (R Z2503 u111 111) u128 128),Z3651⟩,⟨⟨Z672,Z5325,Z672,Z672⟩,⟨(R Z1734 u42 42),Z6767,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2760 53),(R (R Z4090 u15 15) u79 79)⟩,⟨⟨(R u68 Z1015 68),Z5797,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z2007 104),(R Z7392 u111 111),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z2999,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4714,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1116,Z5846,Z1116,Z1116⟩,⟨(R u104 Z2081 104),Z7484,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z276 u78 78),(R (R Z4895 u78 78) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1337,Z6174,Z1337,Z1337⟩,Z2352,Z3427⟩,⟨⟨(R u4 Z561 4),(R (R Z5035 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1535,Z6498,Z1535,Z1535⟩,Z2634,Z3780⟩,⟨⟨Z888,Z5494,Z888,Z888⟩,⟨(R u4 Z1827 4),Z6835,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2833 117),Z4206⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4750 u15 15) u78 78) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,(R Z5869 u124 124),Z1161,Z1161⟩,⟨(R u106 Z2178 106),(R Z7724 u111 111),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u4 Z346 4),(R (R Z4926 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1390,Z6254,Z1390,Z1390⟩,(R u106 Z2386 106),Z3505⟩,⟨⟨(R Z622 u15 15),(R (R Z5052 u15 15) u79 79),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1592,Z6586,Z1592,Z1592⟩,Z2691,Z3868⟩,⟨⟨Z941,Z5685,Z941,Z941⟩,⟨(R u53 Z1885 53),Z7072,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2917 57),Z4336⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4809 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1221,Z6010,Z1221,Z1221⟩,(R Z2236 u111 111),(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z4959 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1450,Z6330,Z1450,Z1450⟩,Z2458,Z3596⟩,⟨⟨Z659,Z5182,Z659,Z659⟩,⟨(R u32 Z1623 32),(R Z6702 u111 111),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u117 Z2740 117),(R Z4032 u78 78)⟩,⟨⟨(R u4 Z986 4),Z5728,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 Z1954 104),Z7296,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2946,Z4520⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4872 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1276 121),Z6094,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2293 u124 124),Z3359⟩,⟨⟨(R Z514 u15 15),(R (R Z5004 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1502 32),Z6406,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3725⟩,⟨⟨(R u32 Z772 32),Z5398,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u106 Z1755 106),Z6775,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2780 117),(R (R Z4102 u15 15) u79 79)⟩,⟨⟨(R u53 Z1038 53),Z5806,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z2059 104),Z7423,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u57 Z3013 57),(R Z4662 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4728 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1124,Z5852,Z1124,Z1124⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7502,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z302 u15 15),(R (R Z4901 u78 78) u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1341,Z6194,Z1341,Z1341⟩,Z2362,Z3456⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6518,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2661,Z3792⟩,⟨⟨Z901,Z5567,Z901,Z901⟩,⟨(R u68 Z1848 68),Z6876,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2843 117),(R Z4242 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4777 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,Z5958,Z1178,Z1178⟩,(R u106 Z2185 106),(R Z3259 u128 128)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4932 u15 15) u79 79),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u32 Z1395 32),Z6274,(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2402,Z3538⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5056 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1601 u96 96),Z6614,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R Z2713 u124 124),Z3877⟩,⟨⟨Z964,Z5692,Z964,Z964⟩,⟨(R u117 Z1907 117),Z7080,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2932 121),Z4362⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4842 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1232 u96 96),Z6030,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2240 u111 111),(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4965 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1472,Z6350,Z1472,Z1472⟩,(R u64 Z2466 64),Z3633⟩,⟨⟨Z664,Z5234,Z664,Z664⟩,⟨(R u1 Z1663 1),Z6737,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2745 117),(R (R Z4039 u78 78) u124 124)⟩,⟨⟨(R u68 Z999 68),Z5738,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 Z1963 104),Z7303,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u57 Z2953 57),Z4592⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4879 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1299,Z6114,Z1299,Z1299⟩,Z2318,Z3376⟩,⟨⟨Z529,(R (R Z5011 u15 15) u79 79),Z529,Z529⟩,⟨Z1508,Z6422,Z1508,Z1508⟩,Z2560,Z3730⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5404,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1787,Z6782,Z1787,Z1787⟩,(R u117 Z2784 117),(R (R (R Z4112 u15 15) u79 79) u124 124)⟩,⟨⟨(R u117 Z1059 117),Z5821,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 Z2065 104),(R Z7431 u111 111),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u121 Z3037 121),Z4674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1087,(R Z5836 u124 124),Z1087,Z1087⟩,⟨(R u104 Z2072 104),(R Z7441 u111 111),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R Z3050 u124 124)⟩,⟨⟨Z248,(R (R Z4886 u78 78) u124 124),Z248,Z248⟩,⟨Z1320,Z6134,Z1320,Z1320⟩,(R Z2344 u111 111),Z3386⟩,⟨⟨(R Z545 u79 79),(R (R Z5027 u15 15) u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1514 32),Z6450,(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z2598,Z3739⟩,⟨⟨(R u1 Z814 1),Z5414,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z6791,Z1813,Z1813⟩,(R u117 Z2789 117),Z4122⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4742 u15 15) u78 78) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,Z5859,Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z7634,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3204⟩,⟨⟨Z330,(R (R Z4913 u15 15) u79 79),Z330,Z330⟩,⟨Z1368,(R Z6222 u111 111),Z1368,Z1368⟩,(R Z2374 u42 42),Z3489⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1558 32),Z6550,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2668,Z3829⟩,⟨⟨Z916,Z5579,Z916,Z916⟩,⟨(R u68 Z1859 68),Z7056,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2859,Z4258⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4782 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1186,Z5978,Z1186,Z1186⟩,Z2194,(R u64 Z3266 64)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4944 u15 15) u79 79),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1423,Z6298,Z1423,Z1423⟩,Z2413,Z3577⟩,⟨⟨(R Z651 u79 79),Z5158,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1612 32),(R Z6642 u111 111),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R Z2718 u124 124),(R Z3982 u78 78)⟩,⟨⟨Z970,(R Z5706 u124 124),Z970,Z970⟩,⟨(R u117 Z1917 117),Z7124,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2938 121),Z4418⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4850 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),Z6054,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2264 u42 42),Z3337⟩,⟨⟨(R Z462 u42 42),(R (R Z4977 u15 15) u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1487,Z6370,Z1487,Z1487⟩,Z2493,Z3645⟩,⟨⟨Z669,(R Z5311 u124 124),Z669,Z669⟩,⟨(R u65 Z1703 65),Z6746,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2754 53),(R (R Z4078 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),(R Z5793 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1992,Z7346,Z1992,Z1992⟩,(R u121 (R u106 Z2980 106) 121),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4698 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1110,Z5842,Z1110,Z1110⟩,⟨(R u104 Z2078 104),Z7457,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3072⟩,⟨⟨Z253,(R (R Z4891 u78 78) u124 124),Z253,Z253⟩,⟨Z1331,Z6154,Z1331,Z1331⟩,Z2348,Z3422⟩,⟨⟨(R u4 Z555 4),(R (R Z5032 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1520,(R Z6482 u111 111),Z1520,Z1520⟩,Z2609,Z3756⟩,⟨⟨Z882,(R Z5485 u124 124),Z882,Z882⟩,⟨Z1817,Z6819,Z1817,Z1817⟩,(R u53 Z2818 53),(R Z4178 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4747 u15 15) u78 78) u79 79),Z88,Z88⟩,⟨Z1153,Z5865,Z1153,Z1153⟩,⟨(R u106 Z2173 106),Z7648,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u4 Z339 4),(R (R Z4919 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1375,Z6242,Z1375,Z1375⟩,(R u106 Z2379 106),Z3498⟩,⟨⟨(R u68 Z592 68),(R (R Z5049 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,Z6570,Z1566,Z1566⟩,Z2675,Z3854⟩,⟨⟨Z935,Z5673,Z935,Z935⟩,⟨(R u68 Z1864 68),(R Z7065 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u104 Z2901 104),Z4306⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4796 u78 78) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1212,Z5994,Z1212,Z1212⟩,Z2210,(R u64 Z3270 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4951 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6314,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2454,Z3593⟩,⟨⟨Z656,Z5179,Z656,Z656⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6682,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,(R u53 Z2736 53),(R Z4027 u78 78)⟩,⟨⟨(R u4 Z980 4),Z5723,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u40 40),(R Z7167 u111 111),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u121 Z2943 121),(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4854 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1270 121),Z6082,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u106 Z2269 106),Z3353⟩,⟨⟨(R u106 Z482 106),(R (R Z4998 u15 15) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1499,(R Z6390 u111 111),Z1499,Z1499⟩,Z2507,Z3675⟩,⟨⟨Z676,Z5326,Z676,Z676⟩,⟨Z1735,Z6768,Z1735,Z1735⟩,(R u53 Z2761 53),(R (R Z4092 u15 15) u79 79)⟩,⟨⟨(R u68 Z1016 68),(R Z5799 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z2010 104),Z7393,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u57 Z3002 57),Z4649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1117,(R Z5847 u124 124),Z1117,Z1117⟩,⟨(R u104 Z2082 104),(R Z7486 u111 111),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z279 u78 78),(R Z4897 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1338,Z6178,Z1338,Z1338⟩,Z2356,Z3428⟩,⟨⟨(R u4 Z563 4),(R (R Z5036 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1544,Z6502,Z1544,Z1544⟩,Z2635,Z3784⟩,⟨⟨Z890,(R Z5506 u124 124),Z890,Z890⟩,⟨(R u4 Z1828 4),Z6844,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2834 117),Z4222⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4763 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1163,Z5871,Z1163,Z1163⟩,⟨(R u106 Z2180 106),(R Z7730 u111 111),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3237⟩,⟨⟨(R u4 Z351 4),(R (R Z4928 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1391,Z6258,Z1391,Z1391⟩,Z2388,Z3527⟩,⟨⟨(R Z623 u15 15),(R (R Z5053 u15 15) u79 79),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1594,Z6594,Z1594,Z1594⟩,Z2692,Z3873⟩,⟨⟨Z942,Z5687,Z942,Z942⟩,⟨(R u117 Z1900 117),Z7073,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2928 57),Z4342⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4822 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1224,Z6014,Z1224,Z1224⟩,(R Z2237 u111 111),(R u64 Z3276 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4960 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1469,Z6334,Z1469,Z1469⟩,(R u64 Z2460 64),Z3613⟩,⟨⟨Z661,Z5186,Z661,Z661⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6732,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,(R u117 Z2741 117),(R Z4034 u78 78)⟩,⟨⟨(R u4 Z987 4),(R Z5729 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1955,Z7297,Z1955,Z1955⟩,(R u57 Z2948 57),(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4874 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1277 121),Z6102,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2295,Z3372⟩,⟨⟨(R Z515 u15 15),(R (R Z5005 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1503 32),Z6410,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3726⟩,⟨⟨(R u32 Z774 32),(R Z5400 u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1761,(R Z6776 u111 111),Z1761,Z1761⟩,(R u117 Z2781 117),(R (R Z4106 u15 15) u79 79)⟩,⟨⟨(R u117 Z1053 117),(R Z5815 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 Z2060 104),Z7424,(R u104 Z2060 104),(R u104 Z2060 104)⟩,(R u57 Z3014 57),(R Z4664 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4730,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1125,(R Z5854 u124 124),Z1125,Z1125⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7580,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z303 u15 15),(R (R Z4902 u78 78) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1347,Z6202,Z1347,Z1347⟩,Z2363,Z3469⟩,⟨⟨(R u68 Z577 68),(R (R Z5040 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,(R Z6522 u111 111),Z1553,Z1553⟩,Z2662,Z3799⟩,⟨⟨Z908,(R Z5569 u124 124),Z908,Z908⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6878 u111 111),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u117 Z2845 117),Z4246⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4778 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1179,Z5962,Z1179,Z1179⟩,(R u106 Z2186 106),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4934 u15 15) u79 79) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1398,Z6278,Z1398,Z1398⟩,Z2403,Z3540⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5066,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6618 u111 111),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R Z2714 u124 124),Z3881⟩,⟨⟨Z966,Z5697,Z966,Z966⟩,⟨(R u117 Z1909 117),Z7107,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2933 121),Z4366⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4843 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1233 u96 96),Z6034,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2241 u111 111),(R u64 Z3281 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z4971 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1473,Z6354,Z1473,Z1473⟩,Z2467,Z3639⟩,⟨⟨Z665,Z5292,Z665,Z665⟩,⟨(R u65 Z1689 65),Z6738,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2747 117),(R Z4046 u78 78)⟩,⟨⟨(R u68 Z1002 68),Z5742,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u104 Z1965 104),(R Z7304 u111 111),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u57 Z2955 57),Z4596⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4881 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1300,Z6118,Z1300,Z1300⟩,Z2319,Z3380⟩,⟨⟨Z535,(R (R Z5021 u15 15) u79 79),Z535,Z535⟩,⟨Z1510,Z6430,Z1510,Z1510⟩,Z2573,Z3732⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z5405 u124 124),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1788,Z6783,Z1788,Z1788⟩,(R u117 Z2785 117),(R (R Z4114 u15 15) u79 79)⟩,⟨⟨(R u117 Z1064 117),Z5822,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z2066 104),Z7434,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u121 Z3038 121),Z4676⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18913 ok18913)
