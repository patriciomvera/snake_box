import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s38847 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 140749299908628) (lf 90117)) (node (lf 8560118009301034123428) (lf 1144016568389681157) (lf 999920069864292414) (lf 8560118009301034123428)) (node (lf 121510062301381) (lf 918836585276473402) (lf 121510062301381) (lf 121510062301381)) (node (lf 57731273498697) (lf 140752723329050) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1384593) (lf 3391803) (lf 1153040261929697302) (lf 1384593)) (node (lf 91277957943850287122137102) (lf 1117012563281772634) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107619411) (lf 1117004865827799116) (lf 6107619411) (lf 6107619411)) (node (lf 7315693645) (lf 990888681689284656) (lf 7315693645) (lf 7315693645))) (node (node (lf 5570207763) (lf 3441003) (lf 1044943972181000224) (lf 5570207763)) (node (lf 1107986675349635222) (lf 1144050653720461432) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384921) (lf 1117015860944076896) (lf 14564384921) (lf 14564384921)) (node (lf 811091) (lf 140751447810128) (lf 811091) (lf 811091))) (node (node (lf 122056126677134) (lf 1116987273641295879) (lf 8117396151526836600880) (lf 122056126677134)) (node (lf 13758931139) (lf 9150666019036560490540) (lf 13758931139) (lf 13758931139)) (node (lf 14967070935) (lf 846754801915494414) (lf 14967070935) (lf 14967070935)) (node (lf 136904835801273) (lf 1153049057351761932) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1204359) (lf 3260687) (lf 999906875724562452) (lf 1204359)) (node (lf 1417261) (lf 1080976068271767559) (lf 8560262142076933308496) (lf 1417261)) (node (lf 14966989003) (lf 8486484160886587736122) (lf 14966989003) (lf 14966989003)) (node (lf 108807751488355205487591464) (lf 124807857881120) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476787339) (lf 3162439) (lf 1153035864151556122) (lf 11476787339)) (node (lf 62125695688721) (lf 1080987064931844192) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832787653) (lf 8855419057754612645974) (lf 14832787653) (lf 14832787653)) (node (lf 8523735143) (lf 1044959920468590648) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429642899) (lf 3539315) (lf 6789194542823244169252) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 9297942734051098345516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 50033349713947) (lf 1144040757645852772) (lf 50033349713947) (lf 50033349713947)) (node (lf 1859795) (lf 639588115048153100) (lf 1859795) (lf 1859795))) (node (node (lf 11476983971) (lf 981880382318559239) (lf 8191327243009885143088) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 7896125293534955274286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332555735073) (lf 124806381305876) (lf 53332555735073) (lf 53332555735073)) (node (lf 2072701) (lf 6494001589552452780046) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1351813) (lf 3277083) (lf 972859988789952534) (lf 1351813)) (node (lf 103915460059277) (lf 981902375571374166) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074081079438) (lf 8855473085556978401338) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 893027) (lf 792723701014855716) (lf 893027) (lf 893027))) (node (node (lf 1171471) (lf 3473751) (lf 792724797103849504) (lf 1171471)) (node (lf 132503030833297) (lf 138547391594596) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 9150621006130030886998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992464) (lf 1130525564877914172) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14564139161) (lf 3359103) (lf 8117414159328276348964) (lf 14564139161)) (node (lf 16980091067) (lf 8855355984270085161004) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 9372081032898448162936) (lf 68725987057741) (lf 68725987057741)) (node (lf 8121147495) (lf 936825693675978764) (lf 8121147495) (lf 8121147495))) (node (node (lf 10847144904496058220550) (lf 1135002772535476270) (lf 8191291218610912624696) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 9371909855430677545006) (lf 14027399365) (lf 14027399365)) (node (lf 1153045214564942040) (lf 124804636344342) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 14093884496544902529086) (lf 1153035863346249742) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335889) (lf 3359023) (lf 8117396137233185439766) (lf 335889)) (node (lf 1433647) (lf 1135024762163740679) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 9298122895628379537484) (lf 14027432137) (lf 14027432137)) (node (lf 1958115) (lf 1022424878693253158) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3514795) (lf 140749836845088) (lf 2214731789)) (node (lf 4094107685) (lf 1144040758250029158) (lf 4094107685) (lf 4094107685)) (node (lf 9076770979996205891734) (lf 1080983764853358682) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419314353) (lf 140752723673156) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550627467) (lf 837764092583575557) (lf 1153042461892509732) (lf 12550627467)) (node (lf 12617973936) (lf 9298140892434703007788) (lf 12617973936) (lf 12617973936)) (node (lf 1810637) (lf 1022431474018287628) (lf 1810637) (lf 1810637)) (node (lf 66527500640313) (lf 8117360102938608271372) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3288670245) (lf 1008908580038639674) (lf 8191327249606954909756) (lf 3288670245)) (node (lf 1663115) (lf 1116988373153382446) (lf 1663115) (lf 1663115)) (node (lf 1892455) (lf 140754333909014) (lf 1892455) (lf 1892455)) (node (lf 17249067233) (lf 4161011732) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 972878680487821332) (lf 155655)) (node (lf 3154468899) (lf 963882479369502796) (lf 8560226106682844512324) (lf 3154468899)) (node (lf 121510062301325) (lf 9298077849736501100602) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454243881) (lf 137999849668640) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1646761) (lf 3522875) (lf 1153043560464629782) (lf 1646761)) (node (lf 131403519221927) (lf 1135026961791287386) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107586579) (lf 9150621000632472748108) (lf 6107586579) (lf 6107586579)) (node (lf 7315497005) (lf 140752723509296) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 3285391) (lf 1044949469739221024) (lf 10403111059)) (node (lf 8120639529) (lf 1144052852743716988) (lf 8120639529) (lf 8120639529)) (node (lf 16711950553) (lf 9150621011627589025888) (lf 16711950553) (lf 16711950553)) (node (lf 2023669) (lf 1022439175700070488) (lf 2023669) (lf 2023669))) (node (node (lf 122056126677134) (lf 1144008872278605868) (lf 7231970450385677025328) (lf 122056126677134)) (node (lf 12027664485213765386246) (lf 9372062976718496792620) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1827031) (lf 1022435872199081998) (lf 1827031) (lf 1827031)) (node (lf 9187586568371679461560) (lf 675618011578810382) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1335435) (lf 3195157) (lf 999913472794427412) (lf 1335435)) (node (lf 33538393350157) (lf 1117004865827602439) (lf 1153042464845299792) (lf 33538393350157)) (node (lf 16040845521) (lf 9371927876426256826426) (lf 16040845521) (lf 16040845521)) (node (lf 132506789404841) (lf 138003205521440) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155085) (lf 3293511) (lf 1153049058291286042) (lf 1155085)) (node (lf 11216124826914795126800) (lf 1135030260326170720) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098999269854691524) (lf 1008923970986836054) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17114734831) (lf 882808887701962812) (lf 17114734831) (lf 17114734831))) (node (node (lf 1677910037) (lf 3424633) (lf 8560081973902582349860) (lf 1677910037)) (node (lf 1126003273486450858) (lf 8043618180232095678508) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 104576584816600607743361050) (lf 1135043453861691492) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007157) (lf 76967961591820) (lf 2007157) (lf 2007157))) (node (node (lf 6778298403) (lf 1008901983103090734) (lf 1153043562209460272) (lf 6778298403)) (node (lf 5973286983) (lf 8486421103894734667822) (lf 5973286983) (lf 5973286983)) (node (lf 12986944728738600452128) (lf 124807723646996) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 14020088513050675216444) (lf 6936768483318561112078) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 188423) (lf 3277089) (lf 6789140491931134230550) (lf 188423)) (node (lf 103915728511117) (lf 117656670470230) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 9150666026733141884986) (lf 1712209) (lf 1712209)) (node (lf 1007727) (lf 1022420480512458788) (lf 1007727) (lf 1007727))) (node (node (lf 11745239183) (lf 3277145) (lf 936845484885409824) (lf 11745239183)) (node (lf 1466419) (lf 139646433263623) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 9298239994716249522262) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13577312604388730732592) (lf 140752723607612) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738707979) (lf 3473791) (lf 140748494716964) (lf 50031738707979)) (node (lf 16980091053) (lf 8043744281021662281772) (lf 16980091053) (lf 16980091053)) (node (lf 14832853197) (lf 1022399588180606988) (lf 14832853197) (lf 14832853197)) (node (lf 7986798679) (lf 140746883858444) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745435815) (lf 1144009971319816199) (lf 8560280143281303289912) (lf 11745435815)) (node (lf 15638077641) (lf 8855419035764380090414) (lf 15638077641) (lf 15638077641)) (node (lf 827491) (lf 1022413882503069718) (lf 827491) (lf 827491)) (node (lf 141304358953183) (lf 1153043559927758862) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 598057) (lf 3211569) (lf 8191201127926667378710) (lf 598057)) (node (lf 34637904994319) (lf 1144031961552699399) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101206729) (lf 8486484170782192386124) (lf 15101206729) (lf 15101206729)) (node (lf 1859787) (lf 1044959919260631078) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 3457381) (lf 999902477677985824) (lf 5436088337)) (node (lf 11363716799950966112292) (lf 1135039056419192944) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 53332287348809) (lf 8855473103149164445786) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445818464107210014896) (lf 1022438074980466758) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14832607373) (lf 963864887183458348) (lf 8560081975002093977638) (lf 14832607373)) (node (lf 140750106329264) (lf 9150593961442522431532) (lf 140750106329264) (lf 140750106329264)) (node (lf 53332690034775) (lf 1022439170599796748) (lf 53332690034775) (lf 53332690034775)) (node (lf 13872496543862660726840) (lf 1153024868095590412) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7046832169) (lf 1035930175722176517) (lf 1153042463503122492) (lf 7046832169)) (node (lf 44535388921925) (lf 9150620984139798331438) (lf 44535388921925) (lf 44535388921925)) (node (lf 108202919607636519910162470) (lf 1022413882771505178) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 17249050865) (lf 122052099178516) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 936852081955274772) (lf 286739)) (node (lf 12550774955) (lf 1008918475643289676) (lf 1153043563551637572) (lf 12550774955)) (node (lf 130306960629901) (lf 963872581550260282) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129454227529) (lf 124806918242336) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812045835) (lf 3350935) (lf 140747823382554) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 1144034160575987719) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728659) (lf 9298239989218691383372) (lf 1728659) (lf 1728659)) (node (lf 16980484301) (lf 124806918291512) (lf 16980484301) (lf 16980484301))) (node (node (lf 1252013892092182534) (lf 3457393) (lf 1044953867785797664) (lf 1252013892092182534)) (node (lf 1515673) (lf 7527055302971760164908) (lf 1515673) (lf 1515673)) (node (lf 136904298930377) (lf 9298240000213807661152) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007219) (lf 140754334449752) (lf 2007219) (lf 2007219))) (node (node (lf 158336117121040) (lf 837765197128482862) (lf 140749300023344) (lf 158336117121040)) (node (lf 13490512067) (lf 8043618181331607306286) (lf 13490512067) (lf 13490512067)) (node (lf 53332690051161) (lf 140752723230734) (lf 53332690051161) (lf 53332690051161)) (node (lf 1024123) (lf 936826793187606542) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597603) (lf 3326229) (lf 140751984590868) (lf 1597603)) (node (lf 90673421184014633310388236) (lf 1135019264605519879) (lf 8560280160873489334360) (lf 90673421184014633310388236)) (node (lf 13624729743) (lf 9150593969139103825978) (lf 13624729743) (lf 13624729743)) (node (lf 136905372803241) (lf 124809468690464) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9887797121270329483268) (lf 3457357) (lf 90164114522144) (lf 9887797121270329483268)) (node (lf 132503030849709) (lf 1144037459110920199) (lf 132503030849709) (lf 132503030849709)) (node (lf 134155184259268) (lf 9298167937122211463254) (lf 134155184259268) (lf 134155184259268)) (node (lf 1958119) (lf 936852083230507068) (lf 1958119) (lf 1958119))) (node (node (lf 2214797333) (lf 3219847) (lf 7674674287159932289060) (lf 2214797333)) (node (lf 1126002723126591642) (lf 8855274919476792344620) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675162) (lf 9298240003512342544486) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566565) (lf 936825693675880460) (lf 8389566565) (lf 8389566565))) (node (node (lf 774711505958748292) (lf 1035923580867362862) (lf 8191201146618365050936) (lf 774711505958748292)) (node (lf 7047028805) (lf 9371864819434403758126) (lf 7047028805) (lf 7047028805)) (node (lf 123710025179345) (lf 124809065988116) (lf 123710025179345) (lf 123710025179345)) (node (lf 9445872513900345131228) (lf 8191201123528620867598) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1237127) (lf 3211559) (lf 7305658333195195957270) (lf 1237127)) (node (lf 130303739076749) (lf 1035945571099918422) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418129) (lf 9372062984415078187066) (lf 62127843418129) (lf 62127843418129)) (node (lf 811051) (lf 1022435873675477028) (lf 811051) (lf 811051))) (node (node (lf 1171595) (lf 3440987) (lf 140749299908640) (lf 1171595)) (node (lf 1532083) (lf 1080990363466727526) (lf 1532083) (lf 1532083)) (node (lf 122610110881943) (lf 9372081014206750490710) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419363505) (lf 122052435230782) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1532059) (lf 102263507337223) (lf 8560172045895129923620) (lf 1532059)) (node (lf 174826577149998) (lf 8855401020266358947884) (lf 174826577149998) (lf 174826577149998)) (node (lf 16980353243) (lf 1022407284762116108) (lf 16980353243) (lf 16980353243)) (node (lf 2040055) (lf 7674584201973245181964) (lf 2040055) (lf 2040055))) (node (node (lf 15503515811) (lf 918836583665713159) (lf 8117450201319434911804) (lf 15503515811)) (node (lf 6107521091) (lf 1008901980754280494) (lf 6107521091) (lf 6107521091)) (node (lf 1892579) (lf 1022425977131155478) (lf 1892579) (lf 1892579)) (node (lf 1153061709118554334) (lf 846759197344448532) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1253511) (lf 3424565) (lf 140747555192854) (lf 1253511)) (node (lf 34637770711055) (lf 1008926172358901850) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948497) (lf 1008918473428697164) (lf 16174948497) (lf 16174948497)) (node (lf 1663147) (lf 846773493613166640) (lf 1663147) (lf 1663147))) (node (node (lf 14026940559) (lf 3408231) (lf 120952453578784) (lf 14026940559)) (node (lf 12416606359) (lf 1144046255673950320) (lf 12416606359) (lf 12416606359)) (node (lf 66526963769417) (lf 9150666044325327929434) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445818463007429755056) (lf 140754334302278) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120958896783500) (lf 94566926286892) (lf 999890383050096678) (lf 120958896783500)) (node (lf 14161600707) (lf 1080958476085919788) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 140754333827084) (lf 15101321435) (lf 15101321435)) (node (lf 136905775325369) (lf 1153030365653811212) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416524455) (lf 1080966174076698682) (lf 972891874627551294) (lf 12416524455)) (node (lf 51132458688525) (lf 9298239972726016966702) (lf 51132458688525) (lf 51132458688525)) (node (lf 135805189808295) (lf 1022425977399590938) (lf 135805189808295) (lf 135805189808295)) (node (lf 17249018081) (lf 90164114522132) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 1044938474622779412) (lf 1204357)) (node (lf 11745452171) (lf 112159112331340) (lf 1153042464174211142) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 9298122885732774887482) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642313) (lf 138001326243872) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 3227973) (lf 1153024869035114522) (lf 10403029131)) (node (lf 1450033) (lf 123154362826848) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 9372081008709192351820) (lf 14698569923) (lf 14698569923)) (node (lf 1957999) (lf 1130517868027969592) (lf 1957999) (lf 1957999))) (node (node (lf 1253527) (lf 3391859) (lf 140752253059104) (lf 1253527)) (node (lf 16711622825) (lf 783720899873718316) (lf 16711622825) (lf 16711622825)) (node (lf 52233044189211) (lf 9372081019704308629600) (lf 52233044189211) (lf 52233044189211)) (node (lf 2023603) (lf 1044959923018727518) (lf 2023603) (lf 2023603))) (node (node (lf 2617548835) (lf 963865986695086126) (lf 8117504237917893689392) (lf 2617548835)) (node (lf 14430036163) (lf 8855274920576303972398) (lf 14430036163) (lf 14430036163)) (node (lf 53332690018337) (lf 15233974292) (lf 53332690018337) (lf 53332690018337)) (node (lf 2072827) (lf 6493992582353198022670) (lf 2072827) (lf 2072827)))) (node (node (node (lf 172037) (lf 3277079) (lf 140753058463764) (lf 172037)) (node (lf 97318390292645) (lf 1144026463994478599) (lf 1153049062720471132) (lf 97318390292645)) (node (lf 16040648847) (lf 1080966172667314234) (lf 16040648847) (lf 16040648847)) (node (lf 1117020816129196200) (lf 17180680224) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11611021453) (lf 3342673) (lf 990882084149297184) (lf 11611021453)) (node (lf 11879686313) (lf 131950321729636) (lf 11879686313) (lf 11879686313)) (node (lf 52232775721031) (lf 1117010363385938006) (lf 52232775721031) (lf 52232775721031)) (node (lf 1958063) (lf 1022435875286089788) (lf 1958063) (lf 1958063))) (node (node (lf 5972959257) (lf 3441021) (lf 846766894060372004) (lf 5972959257)) (node (lf 68723570860077) (lf 7896125292435443646508) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 9372081023002843512934) (lf 1810525) (lf 1810525)) (node (lf 2040053) (lf 738667307118886924) (lf 2040053) (lf 2040053))) (node (node (lf 1368103) (lf 1116988374025961518) (lf 8191237175415384080440) (lf 1368103)) (node (lf 13490512069) (lf 8486466139891008454702) (lf 13490512069) (lf 13490512069)) (node (lf 141302345474265) (lf 127558583386132) (lf 141302345474265) (lf 141302345474265)) (node (lf 9335178535360133824700) (lf 1153030365788028942) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 204807) (lf 3375405) (lf 1153018271696814102) (lf 204807)) (node (lf 8707655931444491223180) (lf 1117010364258517078) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632368042000) (lf 963882477154910284) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941731) (lf 1022413883576811558) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3318163) (lf 972878680487821344) (lf 1140973581)) (node (lf 3825623077) (lf 1135033558995271782) (lf 3825623077) (lf 3825623077)) (node (lf 135804116066455) (lf 9150593986731289870426) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507057856689) (lf 1022431477776384068) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550627467) (lf 138547391594503) (lf 1153035864822644772) (lf 12550627467)) (node (lf 12685090993) (lf 8265123224305089069100) (lf 12685090993) (lf 12685090993)) (node (lf 139103322218701) (lf 846753702403866636) (lf 139103322218701) (lf 139103322218701)) (node (lf 16577781975) (lf 1153011673955860492) (lf 16577781975) (lf 16577781975))) (node (node (lf 2751782949) (lf 963872583899070522) (lf 8117504244514963456060) (lf 2751782949)) (node (lf 14698520779) (lf 9298167915131978907694) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076773038304280644) (lf 1022438071759241238) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249067261) (lf 140747823333396) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1253509) (lf 3227961) (lf 8117504223624242528278) (lf 1253509)) (node (lf 91276186993368266130636814) (lf 1080983766262743130) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 132506252353737) (lf 9298167931624653324364) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389533805) (lf 1022425978875985968) (lf 8389533805) (lf 8389533805))) (node (node (lf 936845489248256140) (lf 3309929) (lf 936856480001851424) (lf 936845489248256140)) (node (lf 16577257623) (lf 1135043454465704056) (lf 16577257623) (lf 16577257623)) (node (lf 12691900407449987383320) (lf 9372063002007264231514) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 958515) (lf 1130524466708447312) (lf 958515) (lf 958515))) (node (node (lf 14966546583) (lf 1035922479140667399) (lf 8560226090190170095654) (lf 14966546583)) (node (lf 11953832472922519257092) (lf 8855473077860397006892) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114603743) (lf 1022407284896333838) (lf 17114603743) (lf 17114603743)) (node (lf 136905641107641) (lf 8560262104693537964044) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15637749925) (lf 1135009369000722437) (lf 140751447654462) (lf 15637749925)) (node (lf 51132458639373) (lf 9372080992216517935150) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870067985174806694) (lf 1022438072027676698) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195139) (lf 999889283538255892) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 846777889042399252) (lf 155653)) (node (lf 1400875) (lf 1144016568860000314) (lf 7674737355146901635140) (lf 1400875)) (node (lf 130306155323589) (lf 8486421110491804434490) (lf 130306155323589) (lf 130306155323589)) (node (lf 57731273498665) (lf 140754333941786) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1646737) (lf 3440955) (lf 8191345243114743496726) (lf 1646737)) (node (lf 91277957943849737030778894) (lf 1117012562409111559) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839151171) (lf 1135019264605716556) (lf 5839151171) (lf 5839151171)) (node (lf 7315693613) (lf 1022438073504071728) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812127763) (lf 3457387) (lf 972891874627551264) (lf 1812127763)) (node (lf 135252279607446) (lf 1144050653250650119) (lf 135252279607446) (lf 135252279607446)) (node (lf 136904298930391) (lf 1135030259721994336) (lf 136904298930391) (lf 136904298930391)) (node (lf 811059) (lf 140752723771472) (lf 811059) (lf 811059))) (node (node (lf 14899429526) (lf 1135001672419213317) (lf 8191183127821809025072) (lf 14899429526)) (node (lf 13758963909) (lf 9298239971626505338924) (lf 13758963909) (lf 13758963909)) (node (lf 17114587355) (lf 1022424877082640398) (lf 17114587355) (lf 17114587355)) (node (lf 9445854497302812360920) (lf 792711602964168718) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1335431) (lf 3293455) (lf 140750642249748) (lf 1335431)) (node (lf 26941055131661) (lf 1080976069815566412) (lf 1153040265822011472) (lf 26941055131661)) (node (lf 14027415695) (lf 8855419042361449857082) (lf 14027415695) (lf 14027415695)) (node (lf 108807751488355205353373736) (lf 124808529051680) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476885643) (lf 3211591) (lf 8117540254620284813338) (lf 11476885643)) (node (lf 62125695672337) (lf 1117015861816655968) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832836805) (lf 9150566962934502342742) (lf 14832836805) (lf 14832836805)) (node (lf 7449927727) (lf 140752723574840) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642899) (lf 3252619) (lf 6936768495413189017636) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 9371729710346070769708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961290) (lf 1117024657037197412) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1859763) (lf 7674485122781442850828) (lf 1859763) (lf 1859763))) (node (node (lf 8338730055520019054755) (lf 981880385338818606) (lf 1153040263674527792) (lf 8338730055520019054755)) (node (lf 1646665) (lf 8043699246124900122670) (lf 1646665) (lf 1646665)) (node (lf 53332287299617) (lf 124806918242324) (lf 53332287299617) (lf 53332287299617)) (node (lf 68727329366109) (lf 7305658328797149446158) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1613957) (lf 3178785) (lf 990874387567869974) (lf 1613957)) (node (lf 103915728511141) (lf 1008923973201428566) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978771065159822) (lf 9150620990736868098106) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 893003) (lf 1022413883442593828) (lf 893003) (lf 893003))) (node (node (lf 1215980696489771014) (lf 3490135) (lf 936839987327189024) (lf 1215980696489771014)) (node (lf 16174686377) (lf 138547525812324) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215151126) (lf 9298194958719975735382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577312605488510992432) (lf 1044938474623098940) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118759605084310) (lf 3383707) (lf 8191201135623248773156) (lf 118759605084310)) (node (lf 12685107373) (lf 9150503889449974857772) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 138001326563388) (lf 15101305051) (lf 15101305051)) (node (lf 8121147479) (lf 972854491231813644) (lf 8121147479) (lf 8121147479))) (node (node (lf 10847144907794593103878) (lf 1135002771930857479) (lf 8117540271112959230008) (lf 10847144907794593103878)) (node (lf 14564270277) (lf 8265123225404600696878) (lf 14564270277) (lf 14564270277)) (node (lf 1153045214564942032) (lf 137998775877654) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 14093884496544902398014) (lf 8117540248023215046670) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 598033) (lf 3408175) (lf 8191183113528157863958) (lf 598033)) (node (lf 34637904994347) (lf 1135024762902249558) (lf 34637904994347) (lf 34637904994347)) (node (lf 15101206733) (lf 9371909871923351961676) (lf 15101206733) (lf 15101206733)) (node (lf 2056431) (lf 1022425978204897318) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3375461) (lf 936852081955274784) (lf 3288473613)) (node (lf 4094107669) (lf 1117024657037197317) (lf 4094107669) (lf 4094107669)) (node (lf 9076798002144061472918) (lf 1117012562409193562) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132506789224625) (lf 140754334285892) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12684845197) (lf 837764097616855084) (lf 1153049058962374692) (lf 12684845197)) (node (lf 17181409464) (lf 9371927868729675431980) (lf 17181409464) (lf 17181409464)) (node (lf 2072797) (lf 1130517865075179532) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466164312) (lf 8191147079233580695564) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825541157) (lf 1008908577555300359) (lf 1153040264479834172) (lf 3825541157)) (node (lf 14698504387) (lf 1135002771931299886) (lf 14698504387) (lf 14698504387)) (node (lf 57731273252903) (lf 124804904779802) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304224751857) (lf 114354578259988) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 548871) (lf 3227913) (lf 1044936275599491092) (lf 548871)) (node (lf 3959808043) (lf 963882479503720524) (lf 1153035866970128452) (lf 3959808043)) (node (lf 130306155323533) (lf 9371864826031473524794) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500755017) (lf 96763667415072) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7379454317793767374980) (lf 3162431) (lf 1153049058022850582) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 1135026961187028999) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761491) (lf 9298194953222417596492) (lf 1761491) (lf 1761491)) (node (lf 16980517101) (lf 140754334122032) (lf 16980517101) (lf 16980517101))) (node (node (lf 945853788618670227) (lf 3375473) (lf 140751447654432) (lf 945853788618670227)) (node (lf 8120639513) (lf 1144052852273938439) (lf 8120639513) (lf 8120639513)) (node (lf 15101272217) (lf 9298194964217533874272) (lf 15101272217) (lf 15101272217)) (node (lf 2056437) (lf 1130525566756962392) (lf 2056437) (lf 2056437))) (node (node (lf 158331889188880) (lf 1144008871808172039) (lf 8191201142220318539824) (lf 158331889188880)) (node (lf 12027736542807803314182) (lf 9372080991117006307372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17114587351) (lf 1022438071222370318) (lf 17114587351) (lf 17114587351)) (node (lf 9445854497302006923448) (lf 8191029986742780477454) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1597579) (lf 3227925) (lf 1044949469739221012) (lf 1597579)) (node (lf 33538124849165) (lf 1117004866834595916) (lf 1153043564356943952) (lf 33538124849165)) (node (lf 14966988943) (lf 1008908577824047162) (lf 14966988943) (lf 14966988943)) (node (lf 136904835915977) (lf 120952923586592) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887652990688889487364) (lf 3342663) (lf 792723697592205344) (lf 9887652990688889487364)) (node (lf 11216124826914795094032) (lf 1135030259721961479) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120960776290500) (lf 8486511197877514797142) (lf 120960776290500) (lf 120960776290500)) (node (lf 1974511) (lf 1022424880169648188) (lf 1974511) (lf 1974511))) (node (node (lf 2214797335) (lf 3449251) (lf 1153018272636338212) (lf 2214797335)) (node (lf 1126003273486450842) (lf 8264979109117012951084) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 104576584825607806998102042) (lf 1144050653250650212) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389599349) (lf 738667307118788620) (lf 8389599349) (lf 8389599349))) (node (node (lf 3020234789) (lf 95666437914670) (lf 1153049059767681072) (lf 3020234789)) (node (lf 7047028807) (lf 8855355985369596788782) (lf 7047028807) (lf 7047028807)) (node (lf 12986944727638820388896) (lf 124807857881108) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 14020088513050138345532) (lf 7674638246268285353998) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 319495) (lf 3326241) (lf 6936714444521079078934) (lf 319495)) (node (lf 130304812916909) (lf 117656804687958) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750395977) (lf 9298239979323086733370) (lf 53331750395977) (lf 53331750395977)) (node (lf 909387) (lf 1022424878559035428) (lf 909387) (lf 909387))) (node (node (lf 1187983) (lf 3342681) (lf 972874282441244704) (lf 1187983)) (node (lf 483379) (lf 139647037456484) (lf 483379) (lf 483379)) (node (lf 119311441748119) (lf 9372026971011221946454) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363561) (lf 140754334220348) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1270046982567772170) (lf 3506559) (lf 7674728330355460833316) (lf 1270046982567772170)) (node (lf 2072765) (lf 8265105209906579554348) (lf 2072765) (lf 2072765)) (node (lf 16980353243) (lf 1022401787203895308) (lf 16980353243) (lf 16980353243)) (node (lf 17114800375) (lf 6493992581253686394892) (lf 17114800375) (lf 17114800375))) (node (node (lf 15503532199) (lf 1144009971924451374) (lf 8560289150480558047288) (lf 15503532199)) (node (lf 15638143177) (lf 9150566940944269787182) (lf 15638143177) (lf 15638143177)) (node (lf 843875) (lf 1022418280549646358) (lf 843875) (lf 843875)) (node (lf 141304358887647) (lf 1153049057485979662) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 79791760605869320014184452) (lf 3260721) (lf 8560136009401529499670) (lf 79791760605869320014184452)) (node (lf 61027123601455) (lf 1144031962157006934) (lf 61027123601455) (lf 61027123601455)) (node (lf 16174948553) (lf 9150566957436944203852) (lf 16174948553) (lf 16174948553)) (node (lf 1859755) (lf 140752723427366) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 3506533) (lf 140750105313312) (lf 5436219409)) (node (lf 11363716799950966112276) (lf 1135039055815114759) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 66526963769431) (lf 9150621008329054142554) (lf 66526963769431) (lf 66526963769431)) (node (lf 8892402629997261095088) (lf 1022439174492110918) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12617728140) (lf 981879285692973100) (lf 1153018272770555942) (lf 12617728140)) (node (lf 4765294659) (lf 9298167914032467279916) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701915) (lf 1130525561656688652) (lf 69825498701915) (lf 69825498701915)) (node (lf 13872496542763149099064) (lf 140746884104204) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7046897705) (lf 1035930177802911802) (lf 1153043563014766652) (lf 7046897705)) (node (lf 44535388921869) (lf 9298194936729743179822) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563297027211302) (lf 1022418280818081818) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 17249050849) (lf 17180131348) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 548883) (lf 3178765) (lf 972880879511109652) (lf 548883)) (node (lf 11611234443) (lf 1008918473160097799) (lf 1153049061109858372) (lf 11611234443)) (node (lf 8707854109071898132676) (lf 8486466146488078221370) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454227497) (lf 138001057775648) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812062219) (lf 3547567) (lf 8191102050933888303130) (lf 1812062219)) (node (lf 1071953480082866318) (lf 1144034161180262490) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14698602707) (lf 9372026965513663807564) (lf 14698602707) (lf 14698602707)) (node (lf 16980484269) (lf 1022424879901212728) (lf 16980484269) (lf 16980484269))) (node (node (lf 10256777027746147745798) (lf 3482023) (lf 140751984590880) (lf 10256777027746147745798)) (node (lf 2039993) (lf 7895990184446622285868) (lf 2039993) (lf 2039993)) (node (lf 136904298930329) (lf 9372026976508780085344) (lf 136904298930329) (lf 136904298930329)) (node (lf 2056439) (lf 1130525567025397852) (lf 2056439) (lf 2056439))) (node (node (lf 1297089471455625232) (lf 837765197262700590) (lf 1153029268558086192) (lf 1297089471455625232)) (node (lf 14430052551) (lf 8264979110216524578862) (lf 14430052551) (lf 14430052551)) (node (lf 53332690051153) (lf 140754333843470) (lf 53332690051153) (lf 53332690051153)) (node (lf 1040507) (lf 972855590743441422) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7158066364012550996100) (lf 3162391) (lf 140752253059092) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 1135019265344110668) (lf 1153042465382170712) (lf 90673421238059478307651596)) (node (lf 14966939791) (lf 9298167921729048674362) (lf 14966939791) (lf 14966939791)) (node (lf 1117024664621465800) (lf 138003608223776) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11610988683) (lf 3490125) (lf 882795691481792544) (lf 11610988683)) (node (lf 11879702697) (lf 1144037459715145824) (lf 11879702697) (lf 11879702697)) (node (lf 134155184308420) (lf 9371954913417183887446) (lf 134155184308420) (lf 134155184308420)) (node (lf 16040911023) (lf 1022431477239513148) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410069) (lf 3375485) (lf 8117396144929766834212) (lf 3825410069)) (node (lf 1548349) (lf 9150422824656682041388) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 9372026979807314968678) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1024117) (lf 140746883760140) (lf 1024117) (lf 1024117))) (node (node (lf 92370051022980) (lf 1080959577006932014) (lf 8560136028093227171896) (lf 92370051022980)) (node (lf 5973352521) (lf 8043744282121173909550) (lf 5973352521) (lf 5973352521)) (node (lf 141302345490649) (lf 124809334456340) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445872513900345131196) (lf 1153024868229808142) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1368199) (lf 3227943) (lf 8191102048734865047574) (lf 1368199)) (node (lf 130304812884109) (lf 1080981567239487574) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192777) (lf 9372080998813587701818) (lf 62128917192777) (lf 62128917192777)) (node (lf 614443) (lf 1044959919126413348) (lf 614443) (lf 614443))) (node (node (lf 11745222795) (lf 3473755) (lf 846777889042399264) (lf 11745222795)) (node (lf 1466531) (lf 1117019160351539302) (lf 1466531) (lf 1466531)) (node (lf 119311441649815) (lf 1008926170010091610) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507191877809) (lf 17180680254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1794203) (lf 9060515845) (lf 1153029267752779812) (lf 1794203)) (node (lf 174830805049402) (lf 9150548925446248644652) (lf 174830805049402) (lf 174830805049402)) (node (lf 15101305037) (lf 1022408384273760268) (lf 15101305037) (lf 15101305037)) (node (lf 17114783975) (lf 8117306059743079727116) (lf 17114783975) (lf 17114783975))) (node (node (lf 15503581351) (lf 918836587625283642) (lf 1153029269363392572) (lf 15503581351)) (node (lf 6107521035) (lf 8486511175887282241582) (lf 6107521035) (lf 6107521035)) (node (lf 1859779) (lf 1022431474689376278) (lf 1859779) (lf 1859779)) (node (lf 1148555360443678942) (lf 972859988789870612) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1384583) (lf 3473717) (lf 8191237156723686408214) (lf 1384583)) (node (lf 61027123585063) (lf 119855693725786) (lf 61027123585063) (lf 61027123585063)) (node (lf 132505178579145) (lf 8486511192379956658252) (lf 132505178579145) (lf 132505178579145)) (node (lf 9224444023323630321834) (lf 1022420481317765168) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456909) (lf 3424615) (lf 122052099424288) (lf 11879456909)) (node (lf 12416508055) (lf 1144046255204073479) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769369) (lf 9298239996915272777818) (lf 66526963769369) (lf 66526963769369)) (node (lf 974965) (lf 1022435876628267088) (lf 974965) (lf 974965))) (node (node (lf 120958896783500) (lf 94564711235591) (lf 140748628934694) (lf 120958896783500)) (node (lf 8338874188302428700867) (lf 1116987273641754668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321435) (lf 124804099375118) (lf 15101321435) (lf 15101321435)) (node (lf 141303956283625) (lf 7969930265536739541004) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15637749927) (lf 1080966172666970119) (lf 990906273405468734) (lf 15637749927)) (node (lf 51132727140421) (lf 9372026949020989390894) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266394310) (lf 1022431474957811738) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 17248952545) (lf 882795691481792532) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 140750105313300) (lf 1335429)) (node (lf 12550758563) (lf 112156897542151) (lf 1153049061244076102) (lf 12550758563)) (node (lf 8707854107422429315212) (lf 9371909862027747311674) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642281) (lf 6644285472) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3260741) (lf 8560181047596826542106) (lf 11476770955)) (node (lf 26941189365801) (lf 1035951068523839584) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 8265123247394833252438) (lf 14698569875) (lf 14698569875)) (node (lf 7584211047) (lf 1022435875017654328) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429659287) (lf 3424627) (lf 1044957166320730144) (lf 14429659287)) (node (lf 16711622809) (lf 8486285994806401679404) (lf 16711622809) (lf 16711622809)) (node (lf 52232909905995) (lf 1080990361923141732) (lf 52232909905995) (lf 52232909905995)) (node (lf 2056419) (lf 140752723886174) (lf 2056419) (lf 2056419))) (node (node (lf 11208532131) (lf 963865983540641799) (lf 8191291214212866113584) (lf 11208532131)) (node (lf 15503777987) (lf 9150422825756193669166) (lf 15503777987) (lf 15503777987)) (node (lf 53332689952801) (lf 16844587028) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089211) (lf 7969732108252646506510) (lf 2089211) (lf 2089211)))) (node (node (node (lf 303109) (lf 3293463) (lf 7674539171474529533974) (lf 303109)) (node (lf 103915728511147) (lf 1144026464598868044) (lf 1153049062854688862) (lf 103915728511147)) (node (lf 16040845455) (lf 1116994970223149114) (lf 16040845455) (lf 16040845455)) (node (lf 9150666052579047833768) (lf 17181728800) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13758505101) (lf 3359063) (lf 999889283538255904) (lf 13758505101)) (node (lf 132503030833321) (lf 131948912345095) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775720983) (lf 1135024762163855446) (lf 52232775720983) (lf 52232775720983)) (node (lf 1974385) (lf 990895278759051324) (lf 1974385) (lf 1974385))) (node (node (lf 5973155865) (lf 3473789) (lf 7231970443788607258660) (lf 5973155865)) (node (lf 8389107757) (lf 8043699245025388494892) (lf 8389107757) (lf 8389107757)) (node (lf 53332555817037) (lf 9298276037806919712880) (lf 53332555817037) (lf 53332555817037)) (node (lf 2072821) (lf 792710503452639244) (lf 2072821) (lf 2072821))) (node (node (lf 56628003266595) (lf 1116988373152940039) (lf 1153029269094957112) (lf 56628003266595)) (node (lf 14027399367) (lf 8855401021365870575662) (lf 14027399367) (lf 14027399367)) (node (lf 141302345474257) (lf 17181728788) (lf 141302345474257) (lf 141302345474257)) (node (lf 2089087) (lf 7969930266636251168782) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335879) (lf 3440941) (lf 6936804516513626652694) (lf 335879)) (node (lf 8707709976289488486540) (lf 1117010364392734806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396716473473078755344) (lf 8486466156383682871372) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2056429) (lf 1022418281623388198) (lf 2056429) (lf 2056429))) (node (node (lf 2214731791) (lf 3375457) (lf 990893079265738784) (lf 2214731791)) (node (lf 4094058533) (lf 1144040757645852677) (lf 4094058533) (lf 4094058533)) (node (lf 9076798002144061571270) (lf 9298167939321234718810) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419347121) (lf 1022435875822960708) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14698111115) (lf 139647037456389) (lf 1153040262869221412) (lf 14698111115)) (node (lf 17248526521) (lf 981879283478380588) (lf 17248526521) (lf 17248526521)) (node (lf 15101305037) (lf 1022420478901846028) (lf 15101305037) (lf 15101305037)) (node (lf 2023655) (lf 1153012773467504652) (lf 2023655) (lf 2023655))) (node (node (lf 3288670247) (lf 981886982274367546) (lf 8191291220809935880252) (lf 3288670247)) (node (lf 13758980235) (lf 9371954891426951331886) (lf 13758980235) (lf 13758980235)) (node (lf 107598678076773038304280612) (lf 1022439171270885398) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358969585) (lf 90162369658900) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1384581) (lf 3277113) (lf 8191291199919214952470) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 1080983764853276679) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353681) (lf 9371954907919625748556) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194637) (lf 1022431476434206768) (lf 7584194637) (lf 7584194637))) (node (node (lf 1204243) (lf 3342697) (lf 990899676335603744) (lf 1204243)) (node (lf 101167016493206) (lf 1135043453861691399) (lf 101167016493206) (lf 101167016493206)) (node (lf 15101272279) (lf 9372081016405773746266) (lf 15101272279) (lf 15101272279)) (node (lf 974947) (lf 1022439175163199568) (lf 974947) (lf 974947))) (node (node (lf 14966546575) (lf 1080958477495304236) (lf 1153040263003439142) (lf 14966546575)) (node (lf 97926681079912863791333380) (lf 9150620983040286703660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 1022408384407977998) (lf 1843423) (lf 1843423)) (node (lf 141303956185305) (lf 1153040261258608652) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416589993) (lf 1135009369605242938) (lf 990910671452045374) (lf 12416589993)) (node (lf 100344827939109294114947140) (lf 7896125300132025040954) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1022439171539320858) (lf 1908841) (lf 1908841)) (node (lf 3260675) (lf 1044925280483049492) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 101159230963732) (lf 548869)) (node (lf 3154485291) (lf 1144016568389681159) (lf 8560181070686570725444) (lf 3154485291)) (node (lf 114912724033677) (lf 8855355991966666555450) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642343) (lf 124805575901216) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1384601) (lf 3473723) (lf 1153042460952985622) (lf 1384601)) (node (lf 97318524510375) (lf 1117012563415990362) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839151123) (lf 1144026463994675276) (lf 5839151123) (lf 5839151123)) (node (lf 8389501005) (lf 1022439173015715888) (lf 8389501005) (lf 8389501005))) (node (node (lf 3422740499) (lf 3506539) (lf 990906273405468704) (lf 3422740499)) (node (lf 135251876954262) (lf 1144050653854679160) (lf 135251876954262) (lf 135251876954262)) (node (lf 136903762043033) (lf 1144037459110953056) (lf 136903762043033) (lf 136903762043033)) (node (lf 679987) (lf 140754334384208) (lf 679987) (lf 679987))) (node (node (lf 14899429518) (lf 1135001673023848492) (lf 8560118009296671146032) (lf 14899429518)) (node (lf 918844288368394372) (lf 9372026947921477763116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827035) (lf 1022425976594284558) (lf 1827035) (lf 1827035)) (node (lf 9445854497302812360888) (lf 846754799297921038) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597575) (lf 3326223) (lf 999907975236206612) (lf 1597575)) (node (lf 33538393350181) (lf 1117004865827602437) (lf 8191345275000580702288) (lf 33538393350181)) (node (lf 14966988999) (lf 9150566947541339553850) (lf 14966988999) (lf 14966988999)) (node (lf 136905372803303) (lf 138002668584992) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3227975) (lf 1153040262198132762) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 1117015861950873696) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443482329) (lf 9298140915524447191126) (lf 16443482329) (lf 16443482329)) (node (lf 8523735087) (lf 140754334187576) (lf 8523735087) (lf 8523735087))) (node (node (lf 1761431) (lf 3375481) (lf 792723698531827748) (lf 1761431)) (node (lf 94905178115550791936065562) (lf 7527109346167288709164) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961242) (lf 1135039055815114852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1728691) (lf 7969633027961332547596) (lf 1728691) (lf 1728691))) (node (node (lf 1351717) (lf 1008901982968873006) (lf 8191345257408394657840) (lf 1351717)) (node (lf 4899528773) (lf 8265060175009817395246) (lf 4899528773) (lf 4899528773)) (node (lf 12986944728738600517712) (lf 103360737280020) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 1153012773601722382) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1105927) (lf 3211553) (lf 999881586956828694) (lf 1105927)) (node (lf 97318390243469) (lf 1008923970718318599) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065127054) (lf 9298194943326812946490) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 892971) (lf 1022418281489170468) (lf 892971) (lf 892971))) (node (node (lf 9961448974183116652550) (lf 3178841) (lf 990883183660941344) (lf 9961448974183116652550)) (node (lf 16174686353) (lf 139646433263621) (lf 16174686353) (lf 16174686353)) (node (lf 103367511405016791359471638) (lf 9371981935014948159574) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 111225344864161882050265136) (lf 1044959920737026108) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1269787) (lf 3408255) (lf 8560136017098110894116) (lf 1269787)) (node (lf 16980091067) (lf 9298077842039919706156) (lf 16980091067) (lf 16980091067)) (node (lf 123709890977997) (lf 1022395190134030348) (lf 123709890977997) (lf 123709890977997)) (node (lf 8523800679) (lf 990868890009731084) (lf 8523800679) (lf 8523800679))) (node (node (lf 96218610196643) (lf 1135002772669693998) (lf 8191327247407931654200) (lf 96218610196643)) (node (lf 15638012101) (lf 981880382990008366) (lf 15638012101) (lf 15638012101)) (node (lf 1153045214564909264) (lf 1022407285433204758) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 14093884496544365527102) (lf 1153040261392826382) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 335897) (lf 3457327) (lf 7305757412386998288406) (lf 335897)) (node (lf 34637904994343) (lf 1144031961552699397) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174948557) (lf 8265123241897275113548) (lf 16174948557) (lf 16174948557)) (node (lf 1958091) (lf 1022431475763118118) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3391845) (lf 972880879511109664) (lf 5435957261)) (node (lf 3825508373) (lf 1117024657037197319) (lf 3825508373) (lf 3825508373)) (node (lf 9076798001593970114710) (lf 1135026961187111002) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419117745) (lf 1022431477910601798) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14832328845) (lf 918828890909671468) (lf 6789194543922755797030) (lf 14832328845)) (node (lf 17181409456) (lf 1008900881242652716) (lf 17181409456) (lf 17181409456)) (node (lf 16980353229) (lf 1022435872064864268) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164280) (lf 1153018271025725452) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7046766629) (lf 102261292744709) (lf 8191345264005464424508) (lf 7046766629)) (node (lf 14698504331) (lf 1144009971320258606) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563847118798918) (lf 137999044313114) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 17249050873) (lf 118753161642004) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155659) (lf 3260681) (lf 140749836845076) (lf 155659)) (node (lf 11745468587) (lf 981896877879017548) (lf 8191345268403510935620) (lf 11745468587)) (node (lf 121509793800333) (lf 8043744288718243676218) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500754985) (lf 124806381305888) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1138699) (lf 3211583) (lf 990876586591125530) (lf 1138699)) (node (lf 792729753094504590) (lf 1135026961925505114) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1794259) (lf 9371981929517390020684) (lf 1794259) (lf 1794259)) (node (lf 16175177933) (lf 846777891659677752) (lf 16175177933) (lf 16175177933))) (node (node (lf 1243006692703223812) (lf 3408241) (lf 990910671452045344) (lf 1243006692703223812)) (node (lf 1405189058262794264) (lf 1144052852877934716) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 16711885001) (lf 9371981940512506298464) (lf 16711885001) (lf 16711885001)) (node (lf 2007267) (lf 1044959922616074328) (lf 2007267) (lf 2007267))) (node (node (lf 1297089471455625232) (lf 1144008872412823596) (lf 1153024870511509552) (lf 1297089471455625232)) (node (lf 98531217821732469624815622) (lf 7527109347266800336942) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2089183) (lf 1022439170734014478) (lf 2089183) (lf 2089183)) (node (lf 9445854496202495295672) (lf 1153003977508569102) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1335443) (lf 3277077) (lf 140751447654420) (lf 1335443)) (node (lf 90671650296583557193433100) (lf 1135019264605519877) (lf 1153049061915164752) (lf 90671650296583557193433100)) (node (lf 16040730767) (lf 8486511182484352008250) (lf 16040730767) (lf 16040730767)) (node (lf 136904835915945) (lf 124809334456352) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887797105876965343236) (lf 3375437) (lf 828752495148040224) (lf 9887797105876965343236)) (node (lf 11216124826914660876304) (lf 1135030260460388448) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134155184308434) (lf 8855446079352376918102) (lf 134155184308434) (lf 134155184308434)) (node (lf 16175194287) (lf 891816086956720188) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825410071) (lf 3473785) (lf 6936804524210208047140) (lf 3825410071)) (node (lf 1126003273486385306) (lf 837764095402262572) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 122610245066907) (lf 1144052852273938532) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121131109) (lf 792710503452540940) (lf 8121131109) (lf 8121131109))) (node (node (lf 6778363941) (lf 1035923580733145134) (lf 846777889176649784) (lf 6778363941)) (node (lf 5436416069) (lf 9150503890549486485550) (lf 5436416069) (lf 5436416069)) (node (lf 123710025212121) (lf 124808529051668) (lf 123710025212121) (lf 123710025212121)) (node (lf 114852565098911132447113276) (lf 1153018271159943182) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 581639) (lf 3195173) (lf 7674584207470803320854) (lf 581639)) (node (lf 130304007577741) (lf 1035945570965700694) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 9372026955618059157562) (lf 62128917192781) (lf 62128917192781)) (node (lf 909355) (lf 1022425978070679588) (lf 909355) (lf 909355))) (node (node (lf 11745239183) (lf 3359067) (lf 990888681219162144) (lf 11745239183)) (node (lf 417827) (lf 1080990363332509798) (lf 417827) (lf 417827)) (node (lf 122610110881991) (lf 9298276023513268551766) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192074449) (lf 124807723647038) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269907) (lf 3539327) (lf 8117450188125295378468) (lf 1269907)) (node (lf 16980091053) (lf 963864884968865836) (lf 16980091053) (lf 16980091053)) (node (lf 1810651) (lf 124803965255692) (lf 1810651) (lf 1810651)) (node (lf 16712130791) (lf 6936714439023520940044) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745419427) (lf 918836583665713157) (lf 1153043562746331192) (lf 11745419427)) (node (lf 1663051) (lf 9298140893534214635566) (lf 1663051) (lf 1663051)) (node (lf 811075) (lf 846759199962005526) (lf 811075) (lf 811075)) (node (lf 9445881521099734106334) (lf 82465519747092) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1106053) (lf 3309873) (lf 1153024868766679062) (lf 1106053)) (node (lf 34637770743847) (lf 1008926172224684122) (lf 34637770743847) (lf 34637770743847)) (node (lf 16175079633) (lf 9298140910026889052236) (lf 16175079633) (lf 16175079633)) (node (lf 2056395) (lf 140754334040102) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 3539301) (lf 114354578505760) (lf 9731956877)) (node (lf 11363716797751540088852) (lf 1135039056553410672) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 53332287348761) (lf 9298194960918998990938) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445818464107209818288) (lf 1044959921408114758) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14765211788) (lf 1008900883457245228) (lf 8560118003799113007142) (lf 14765211788)) (node (lf 13356277955) (lf 9371954890327439704108) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701911) (lf 1044959917515800588) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956300009) (lf 8191237151226128269324) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11342766245) (lf 1035930175722176519) (lf 1153049060572987452) (lf 11342766245)) (node (lf 51132458688581) (lf 9371981913024715604014) (lf 51132458688581) (lf 51132458688581)) (node (lf 131407277777063) (lf 846761398985261082) (lf 131407277777063) (lf 131407277777063)) (node (lf 141303956250849) (lf 792723697592205332) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 990895278289027092) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 1008918475777507404) (lf 8560226107782356140102) (lf 11745452195)) (node (lf 8117504253868195217548) (lf 8855401027962940342330) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66527500738633) (lf 103360737280032) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2885902347) (lf 3178821) (lf 1153018271965249562) (lf 2885902347)) (node (lf 1071953480082833550) (lf 123152013983749) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134467) (lf 9298276018015710412876) (lf 14430134467) (lf 14430134467)) (node (lf 15906480301) (lf 1022425979412856888) (lf 15906480301) (lf 15906480301))) (node (node (lf 1252047977019793414) (lf 3539313) (lf 999920069864292384) (lf 1252047977019793414)) (node (lf 16711622825) (lf 8043564137036567134252) (lf 16711622825) (lf 16711622825)) (node (lf 9150593986187843141784) (lf 9298276029010826690656) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023651) (lf 1044959922884509788) (lf 2023651) (lf 2023651))) (node (node (lf 1297089471455625232) (lf 918829990421299246) (lf 1153030368069730352) (lf 1297089471455625232)) (node (lf 15503794375) (lf 837765194913890350) (lf 15503794375) (lf 15503794375)) (node (lf 53332690051105) (lf 124804636262420) (lf 53332690051105) (lf 53332690051105)) (node (lf 1007707) (lf 990869989521358862) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1089541) (lf 3211543) (lf 1044957166320730132) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 1144026463994478597) (lf 1153043564893814872) (lf 90673421238057828838834188)) (node (lf 16040845511) (lf 9371954898024021098554) (lf 16040845511) (lf 16040845511)) (node (lf 1117024664621465768) (lf 127558583386144) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13758472331) (lf 3244369) (lf 936838887815544864) (lf 13758472331)) (node (lf 11879702673) (lf 126452763508836) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 1035945568885309526) (lf 1761367) (lf 1761367)) (node (lf 2089199) (lf 1130517868296405052) (lf 2089199) (lf 2089199))) (node (node (lf 5972893717) (lf 3391869) (lf 8560118002699601379364) (lf 5972893717)) (node (lf 4094124077) (lf 9297996777246626889772) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 9298276032309361573990) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 958565) (lf 7969669056758351577100) (lf 958565) (lf 958565))) (node (node (lf 94569074278532) (lf 1080959575597105159) (lf 1153024871048380472) (lf 94569074278532)) (node (lf 7047094345) (lf 8265105211006091182126) (lf 7047094345) (lf 7047094345)) (node (lf 141302345490641) (lf 124809468690452) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445872513900345000124) (lf 140747018321934) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1630343) (lf 3309863) (lf 1153012774138593302) (lf 1630343)) (node (lf 6936768500368374268044) (lf 1080981565829988359) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192721) (lf 8043744298613848326220) (lf 62128917192721) (lf 62128917192721)) (node (lf 109412288176133264657432618) (lf 140752723410980) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1433743) (lf 3490139) (lf 101159230963744) (lf 1433743)) (node (lf 1466515) (lf 1117019159478976519) (lf 1466515) (lf 1466515)) (node (lf 135804250415255) (lf 8486511200076538052698) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419347177) (lf 17181925438) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12550627475) (lf 126452897726469) (lf 8191246171619522560036) (lf 12550627475)) (node (lf 1432213954964701230) (lf 9298122878036193493036) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 16980386013) (lf 1022413881831981068) (lf 16980386013) (lf 16980386013)) (node (lf 17114783959) (lf 8191093036038052151308) (lf 17114783959) (lf 17114783959))) (node (node (lf 8486285992611741450374) (lf 963872583764852794) (lf 1153030368875036732) (lf 8486285992611741450374)) (node (lf 1679563) (lf 8855446057362144362542) (lf 1679563) (lf 1679563)) (node (lf 1859747) (lf 1130517865746268182) (lf 1859747) (lf 1859747)) (node (lf 141304359002361) (lf 999881586956746772) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1646727) (lf 3522869) (lf 8191246163922941165590) (lf 1646727)) (node (lf 61026049777679) (lf 119855827943514) (lf 61026049777679) (lf 61026049777679)) (node (lf 132506252353741) (lf 8855446073854818779212) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941613) (lf 96763667529776) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 3457383) (lf 17180377120) (lf 14026940557)) (node (lf 16577405079) (lf 1144046255808168048) (lf 16577405079) (lf 16577405079)) (node (lf 12691792317210438467608) (lf 9372026973210245202010) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 958563) (lf 1130522267685158992) (lf 958563) (lf 958563))) (node (node (lf 14765490316) (lf 94567060504620) (lf 8191246172719034187814) (lf 14765490316)) (node (lf 1613893) (lf 1135001672419672108) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 1022399588314824718) (lf 15101321431) (lf 15101321431)) (node (lf 141303956283609) (lf 1153035863212032012) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11879653541) (lf 1080966174210916410) (lf 999913472794427454) (lf 11879653541)) (node (lf 44535388872717) (lf 9298276001523035996206) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394278) (lf 1130517866014703642) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770506747171700960) (lf 936838887815544852) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 17180377108) (lf 1597573)) (node (lf 12550758539) (lf 1035940073407561804) (lf 8117540284307098763344) (lf 12550758539)) (node (lf 8707854109071898083468) (lf 8265123232001670463546) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 108807456308923179341512744) (lf 124807723647008) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624254603) (lf 3293509) (lf 8117504225823265783834) (lf 13624254603)) (node (lf 62125695688749) (lf 1035951066443415559) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832836819) (lf 981902373222563926) (lf 14832836819) (lf 14832836819)) (node (lf 8523751535) (lf 1022438074040942648) (lf 8523751535) (lf 8523751535))) (node (node (lf 14429659287) (lf 3473779) (lf 140752387293216) (lf 14429659287)) (node (lf 1531963) (lf 8855220876281263800364) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 1117019159478976612) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056403) (lf 140754334498910) (lf 2056403) (lf 2056403))) (node (node (lf 11476967587) (lf 963865986829303854) (lf 1153035865627951152) (lf 11476967587)) (node (lf 127008023044291) (lf 9297996778346138517550) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332555800657) (lf 124805575901204) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056411) (lf 8191093037137563779086) (lf 2056411) (lf 2056411)))) (node (node (node (lf 565253) (lf 3326231) (lf 828744798566613014) (lf 565253)) (node (lf 97318390292621) (lf 981902375437156438) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978771065159878) (lf 1135009369001066554) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1117024664621220008) (lf 17181925408) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 13758734477) (lf 3408215) (lf 1044925280483049504) (lf 13758734477)) (node (lf 11879686289) (lf 136348368306276) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 1144031961552814166) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856913457) (lf 1022438074309378108) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12416393367) (lf 3506557) (lf 7674692301558441803812) (lf 12416393367)) (node (lf 12685107373) (lf 8265060173910305767468) (lf 12685107373) (lf 12685107373)) (node (lf 68725987057755) (lf 9372063014101892137072) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023543) (lf 76969974956044) (lf 2023543) (lf 2023543))) (node (node (lf 10846892702916925472774) (lf 1116988374160179246) (lf 8191246182614638837816) (lf 10846892702916925472774)) (node (lf 14564270279) (lf 9150548926545760272430) (lf 14564270279) (lf 14564270279)) (node (lf 141302345441489) (lf 17181925396) (lf 141302345441489) (lf 141302345441489)) (node (lf 69826438225983) (lf 8117504219226196017166) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 598023) (lf 3457325) (lf 7674674279463350894614) (lf 598023)) (node (lf 8707709974640019669132) (lf 1135024762163740677) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473473078722576) (lf 8855401037858544992332) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941707) (lf 846767996055027750) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 3408225) (lf 999900278654697504) (lf 3288473615)) (node (lf 4094058517) (lf 1144040758115811430) (lf 4094058517) (lf 4094058517)) (node (lf 8191327264458147414166) (lf 9371954915616207143002) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507057660081) (lf 1130525565414785092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698373275) (lf 139646903238663) (lf 8191345250811324891172) (lf 14698373275)) (node (lf 17248526513) (lf 8855419034664868462636) (lf 17248526513) (lf 17248526513)) (node (lf 16980386013) (lf 1022424876948422668) (lf 16980386013) (lf 16980386013)) (node (lf 2023639) (lf 6936768482219049484300) (lf 2023639) (lf 2023639))) (node (node (lf 3825541159) (lf 981886982408585274) (lf 1153035866433257532) (lf 3825541159)) (node (lf 1663171) (lf 1035923578652753966) (lf 1663171) (lf 1663171)) (node (lf 107598382910851810972958756) (lf 1130525562327777302) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 17249067257) (lf 101158828113940) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1646725) (lf 3309881) (lf 1153035863883120662) (lf 1646725)) (node (lf 91277957880799342247591950) (lf 1080983766396960858) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8855446076609772716176) (lf 1035940071327170636) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584194605) (lf 972874283179769904) (lf 7584194605) (lf 7584194605))) (node (node (lf 1543675923) (lf 3359083) (lf 1044942872669356064) (lf 1543675923)) (node (lf 135252279705766) (lf 1135043454599921784) (lf 135252279705766) (lf 135252279705766)) (node (lf 14564384969) (lf 1035951066443448416) (lf 14564384969) (lf 14564384969)) (node (lf 974931) (lf 1130525566220091472) (lf 974931) (lf 974931))) (node (node (lf 14966513807) (lf 1080958476085460999) (lf 1153042462026727462) (lf 14966513807)) (node (lf 11953940559313576148996) (lf 9298194935630231552044) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 17114603743) (lf 1022413881966198798) (lf 17114603743) (lf 17114603743)) (node (lf 141303956185273) (lf 1153042460281896972) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15637815465) (lf 1135009369000722439) (lf 999917870841004094) (lf 15637815465)) (node (lf 100344827939109294114947084) (lf 8043699252721969889338) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454243941) (lf 1130525562596212762) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293443) (lf 140748494503956) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90119) (lf 3178761) (lf 936849882931986452) (lf 90119)) (node (lf 3959791659) (lf 1144016568994218042) (lf 1153030369411907652) (lf 3959791659)) (node (lf 130306960662733) (lf 9150503897146556252218) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129454243913) (lf 124805710135328) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1646745) (lf 3506491) (lf 8560289131788860375062) (lf 1646745)) (node (lf 97318524477583) (lf 1135026961187028997) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586627) (lf 8855473095452583051340) (lf 6107586627) (lf 6107586627)) (node (lf 8389500973) (lf 1044959919931719728) (lf 8389500973) (lf 8389500973))) (node (node (lf 5570256915) (lf 3539307) (lf 999913472794427424) (lf 5570256915)) (node (lf 1515577) (lf 1144052852273938437) (lf 1515577) (lf 1515577)) (node (lf 15101272265) (lf 8855473106447699329120) (lf 15101272265) (lf 15101272265)) (node (lf 111830139851395718072385586) (lf 1022438076188426328) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14899396750) (lf 1135001673158066220) (lf 1153022671488221232) (lf 14899396750)) (node (lf 1630279) (lf 9298276000423524368428) (lf 1630279) (lf 1630279)) (node (lf 17114587351) (lf 1022431474152505358) (lf 17114587351) (lf 17114587351)) (node (lf 9445854497302812229816) (lf 140747017977870) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1204363) (lf 3178773) (lf 140750776483860) (lf 1204363)) (node (lf 26941055082509) (lf 1117004866700378188) (lf 8560280156475442823248) (lf 26941055082509)) (node (lf 14027382927) (lf 9298140900131284402234) (lf 14027382927) (lf 14027382927)) (node (lf 132506789404873) (lf 124809065988128) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 1153043560733065242) (lf 7453250302387237781643)) (node (lf 91882494582086001678942224) (lf 1135030259721961477) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16443449541) (lf 9371927891819419615318) (lf 16443449541) (lf 16443449541)) (node (lf 16175194343) (lf 103360737296444) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 3408249) (lf 8117360116132747804708) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 7896044227642150830124) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357895706) (lf 1144046255204073572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9224480056518695862450) (lf 1152999579327774732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3020202019) (lf 1008901980485435399) (lf 1153042462697816112) (lf 3020202019)) (node (lf 5436416071) (lf 918829988206706734) (lf 5436416071) (lf 5436416071)) (node (lf 12986944728738600517664) (lf 124807186710548) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14020088513050675347516) (lf 6789194530728616263694) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 122887) (lf 3244321) (lf 140747554947094) (lf 122887)) (node (lf 130304007577765) (lf 1008923973335646294) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770662473870) (lf 9371981919621785370682) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 909411) (lf 846766896543399972) (lf 909411) (lf 909411))) (node (node (lf 1215997189231337478) (lf 3227993) (lf 999890383049900064) (lf 1215997189231337478)) (node (lf 8855234388183685070992) (lf 139646903238756) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215052822) (lf 9150666042126304673878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13577312605488510795824) (lf 140750105632828) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 50031738707987) (lf 3441023) (lf 1153024869706203172) (lf 50031738707987)) (node (lf 1548461) (lf 9371864818334892130348) (lf 1548461) (lf 1548461)) (node (lf 15101305051) (lf 124803965157388) (lf 15101305051) (lf 15101305051)) (node (lf 8523800663) (lf 999876089398689804) (lf 8523800663) (lf 8523800663))) (node (node (lf 11342766243) (lf 1144009971790233646) (lf 8191345261806441168952) (lf 11342766243)) (node (lf 14564335817) (lf 8486484154289517969454) (lf 14564335817) (lf 14564335817)) (node (lf 1153045214430691536) (lf 1022408384944848918) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 115457101795695841518534718) (lf 1153042460416114702) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598041) (lf 3178801) (lf 8117414151631694954518) (lf 598041)) (node (lf 26941189316623) (lf 1144031962022789206) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 981896875664425036) (lf 14027432081) (lf 14027432081)) (node (lf 1958059) (lf 1022438072832983078) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 3424613) (lf 990895278289027104) (lf 3288604689)) (node (lf 4093943829) (lf 1135039055815114757) (lf 4093943829) (lf 4093943829)) (node (lf 1777753) (lf 1144034160576069722) (lf 1777753) (lf 1777753)) (node (lf 9445818464107210014928) (lf 1022435875957178438) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14832607387) (lf 918828887084204039) (lf 8191147093527231856678) (lf 14832607387)) (node (lf 17181376688) (lf 8855446056262632734764) (lf 17181376688) (lf 17181376688)) (node (lf 1826911) (lf 1022438071088152588) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466033208) (lf 1153022669072302092) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825606697) (lf 102263507681338) (lf 8560280145480326545468) (lf 3825606697)) (node (lf 1679437) (lf 8855473078959908634670) (lf 1679437) (lf 1679437)) (node (lf 108203214782563847118798886) (lf 1022407285701640218) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224686305) (lf 120952453333012) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 548875) (lf 3293449) (lf 103358254252052) (lf 548875)) (node (lf 11611234467) (lf 981896878013235276) (lf 1153042464039993412) (lf 11611234467)) (node (lf 130305886822541) (lf 8265105217603160948794) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528037642341) (lf 138000520839200) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1006739467) (lf 3309887) (lf 1044919782924877850) (lf 1006739467)) (node (lf 1071953480082866342) (lf 1144034161046044762) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1728707) (lf 9150666036628746534988) (lf 1728707) (lf 1728707)) (node (lf 16175177901) (lf 1022420481854636088) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 3441009) (lf 999917870841004064) (lf 1237015)) (node (lf 1515689) (lf 6862972516317008347180) (lf 1515689) (lf 1515689)) (node (lf 16711884953) (lf 9150666047623862812768) (lf 16711884953) (lf 16711884953)) (node (lf 2007251) (lf 140752723837016) (lf 2007251) (lf 2007251))) (node (node (lf 158336117121048) (lf 837765192095219717) (lf 990888681219276848) (lf 158336117121048)) (node (lf 12027736550504451858438) (lf 7896044228741662457902) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1843297) (lf 1044959917650018318) (lf 1843297) (lf 1843297)) (node (lf 2056315) (lf 792711602964267022) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3293461) (lf 999917870841004052) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 1135019265209892940) (lf 8191345279398627213400) (lf 90673421238059478307651620)) (node (lf 14966939847) (lf 8855446063959214129210) (lf 14966939847) (lf 14966939847)) (node (lf 136905372803273) (lf 138003473989664) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887797121270128132100) (lf 3391821) (lf 846766893925957664) (lf 9887797121270128132100)) (node (lf 11879702701) (lf 1144037459580928096) (lf 11879702701) (lf 11879702701)) (node (lf 134154915823812) (lf 9150593984532266614870) (lf 134154915823812) (lf 134154915823812)) (node (lf 17114718439) (lf 1022425979681292348) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893719) (lf 3187075) (lf 828752495550857252) (lf 5972893719)) (node (lf 9224218816401005428890) (lf 8486340038001930223660) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 9150666050922397696102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 991349) (lf 882782497342128140) (lf 991349) (lf 991349))) (node (node (lf 88255274378863047984037892) (lf 1035923578652311559) (lf 7674692312553558081592) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 9298077843139431333934) (lf 5973286981) (lf 5973286981)) (node (lf 141302345490653) (lf 138002668584980) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224522429) (lf 1153022669206519822) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1171591) (lf 3162407) (lf 8191093041535610290198) (lf 1171591)) (node (lf 103915460010125) (lf 1035945568885194759) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395921) (lf 9298276008120105762874) (lf 53331750395921) (lf 53331750395921)) (node (lf 811083) (lf 1022431475628900388) (lf 811083) (lf 811083))) (node (node (lf 11745222795) (lf 3391835) (lf 999895880608120864) (lf 11745222795)) (node (lf 417811) (lf 1080990361923141639) (lf 417811) (lf 417811)) (node (lf 135804653084887) (lf 9372062999808240975958) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074417) (lf 120952923586622) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269899) (lf 95666437472263) (lf 8191237164420267802660) (lf 1269899)) (node (lf 69823216705583) (lf 8486466138791496826924) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853197) (lf 137998104789004) (lf 14832853197) (lf 14832853197)) (node (lf 16712130775) (lf 7231862344203410636812) (lf 16712130775) (lf 16712130775))) (node (node (lf 127005338427555) (lf 918836587491065914) (lf 140750105329724) (lf 127005338427555)) (node (lf 6107537483) (lf 9371927869829187059758) (lf 6107537483) (lf 6107537483)) (node (lf 811043) (lf 1022424877619511318) (lf 811043) (lf 811043)) (node (lf 1153061709118619886) (lf 828744798566531092) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1187975) (lf 3375413) (lf 999881586957074454) (lf 1187975)) (node (lf 25841409253391) (lf 1008926169741606919) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206673) (lf 9371927886321861476428) (lf 15101206673) (lf 15101206673)) (node (lf 2056363) (lf 1022418282294476848) (lf 2056363) (lf 2056363))) (node (node (lf 11879456911) (lf 3359079) (lf 118753161887776) (lf 11879456911)) (node (lf 11363716799950563344404) (lf 1144046255204073477) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 66526426882121) (lf 9371981937213971415130) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445818464106941382832) (lf 140752723689542) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14765490330) (lf 1008900880973791239) (lf 1153024869840420902) (lf 14765490330)) (node (lf 13624713411) (lf 1035922479141126188) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451415) (lf 140752723214348) (lf 69825364451415) (lf 69825364451415)) (node (lf 141303956299961) (lf 1153029266142167052) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879653543) (lf 1035930177937129530) (lf 140750776483902) (lf 11879653543)) (node (lf 42336231399437) (lf 9150666020136072118318) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608413863) (lf 1022424877887946778) (lf 128108608413863) (lf 128108608413863)) (node (lf 17249018097) (lf 828752495148040212) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 999902477677985812) (lf 1138821)) (node (lf 12550791339) (lf 112156897542149) (lf 8191345269503022563398) (lf 12550791339)) (node (lf 8707800064226900869260) (lf 9150548933142830039098) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500738601) (lf 124807186710560) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9597722763) (lf 3195205) (lf 7674674281662374150170) (lf 9597722763)) (node (lf 1071952929991475342) (lf 123154228609120) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 9372062994310682837068) (lf 14430134419) (lf 14430134419)) (node (lf 1135039063399170220) (lf 1022431476971077688) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 10268893331) (lf 3359091) (lf 1044956066809085984) (lf 10268893331)) (node (lf 16711622809) (lf 8264925065921484406828) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 9372063005305799114848) (lf 1794139) (lf 1794139)) (node (lf 2023635) (lf 140754334482524) (lf 2023635) (lf 2023635))) (node (node (lf 1335331) (lf 918829990555516974) (lf 7969930285327948841008) (lf 1335331)) (node (lf 127008023060679) (lf 8486340039101441851438) (lf 127008023060679) (lf 127008023060679)) (node (lf 53332690018385) (lf 124804904730644) (lf 53332690018385) (lf 53332690018385)) (node (lf 1007675) (lf 140747018076174) (lf 1007675) (lf 1007675)))) (node (node (node (lf 106501) (lf 3227927) (lf 140752387293204) (lf 106501)) (node (lf 90673421238059478307602444) (lf 1144026464464650316) (lf 1153043565162250332) (lf 90673421238059478307602444)) (node (lf 14966907023) (lf 1035930175722520634) (lf 14966907023) (lf 14966907023)) (node (lf 1080992019110232232) (lf 138004279394336) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112711552835723) (lf 3260753) (lf 972867685371379744) (lf 112711552835723)) (node (lf 16174686383) (lf 126452897726564) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587207) (lf 1080981565830103126) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114718383) (lf 972880880249536572) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825475609) (lf 3416479) (lf 1153022670682914852) (lf 3825475609)) (node (lf 8389107771) (lf 9371783753541599313964) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956382669815962) (lf 9372063008604333998182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980582645) (lf 8191029985643268849676) (lf 16980582645) (lf 16980582645))) (node (node (lf 94569275629700) (lf 1080959577141149742) (lf 990893079265787960) (lf 94569275629700)) (node (lf 7047159881) (lf 963865984480493614) (lf 7047159881) (lf 7047159881)) (node (lf 123709890961617) (lf 138003608223764) (lf 123709890961617) (lf 123709890961617)) (node (lf 9445872513899808129212) (lf 1153029266276384782) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 139271) (lf 3326247) (lf 8191147084731138834454) (lf 139271)) (node (lf 8707709976289488486564) (lf 1080981567373705302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396716473473078755400) (lf 8265105227498765598796) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1958125) (lf 140754334023716) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3539291) (lf 936849882931986464) (lf 1187857)) (node (lf 12550824099) (lf 1135033558861054054) (lf 12550824099) (lf 12550824099)) (node (lf 122609976533143) (lf 8855446081551400173658) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507057856721) (lf 1022425980218163268) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14698111123) (lf 131950321729543) (lf 8117504231320823922724) (lf 14698111123)) (node (lf 174830805049390) (lf 9371909854331165917228) (lf 174830805049390) (lf 174830805049390)) (node (lf 1843421) (lf 1022418279878557708) (lf 1843421) (lf 1843421)) (node (lf 2089207) (lf 8560027917512914272268) (lf 2089207) (lf 2089207))) (node (node (lf 1384489) (lf 963872580610506759) (lf 7969930291925018607676) (lf 1384489)) (node (lf 13758980291) (lf 9150593962542034059310) (lf 13758980291) (lf 13758980291)) (node (lf 57731139018789) (lf 1022435872735952918) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304359002353) (lf 1044919782924828692) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1187973) (lf 3178809) (lf 1153030366324899862) (lf 1187973)) (node (lf 61027123585039) (lf 1035947769988956250) (lf 61027123585039) (lf 61027123585039)) (node (lf 132505178579089) (lf 9150593979034708475980) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194661) (lf 1022424879364341808) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027202705) (lf 3228009) (lf 891820483057057824) (lf 14027202705)) (node (lf 12013854871) (lf 1135043453861691397) (lf 12013854871) (lf 12013854871)) (node (lf 12691900403601495359512) (lf 9298276025712291807322) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 958547) (lf 1022438075651555408) (lf 958547) (lf 958547))) (node (node (lf 10403111055) (lf 1035922481221517356) (lf 1153030367398641702) (lf 10403111055)) (node (lf 55530505183301) (lf 1144008871808630828) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321431) (lf 124804099473422) (lf 15101321431) (lf 15101321431)) (node (lf 141303956283577) (lf 8117540246923703418892) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12416524453) (lf 1116994971095728186) (lf 1044949469739221054) (lf 12416524453)) (node (lf 51132727140365) (lf 9372062977818008420398) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076843046387410583718) (lf 1022435873004388378) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162371) (lf 990882084149297172) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 972885277557686292) (lf 1138823)) (node (lf 6862972516324592599178) (lf 1080976069681348684) (lf 8191327260602071187536) (lf 6862972516324592599178)) (node (lf 14027415751) (lf 981886980059775034) (lf 14027415751) (lf 14027415751)) (node (lf 108807751456828358694338600) (lf 138001863180320) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403045515) (lf 3342661) (lf 8560226083593100328986) (lf 10403045515)) (node (lf 62125695688745) (lf 1080987064797626464) (lf 62125695688745) (lf 62125695688745)) (node (lf 14564352197) (lf 8486484176279750525014) (lf 14564352197) (lf 14564352197)) (node (lf 7584210991) (lf 1130525564609478712) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237139) (lf 3506547) (lf 140753058463776) (lf 1237139)) (node (lf 34638710399003) (lf 9150368781461153497132) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232909840411) (lf 1135033558256894052) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056371) (lf 140753059471464) (lf 2056371) (lf 2056371))) (node (node (lf 12013838499) (lf 981880385204600878) (lf 8117540266714912718896) (lf 12013838499)) (node (lf 15503909063) (lf 9371783754641110941742) (lf 15503909063) (lf 15503909063)) (node (lf 53332555800609) (lf 124805710135316) (lf 53332555800609) (lf 53332555800609)) (node (lf 2056379) (lf 1153011674090078222) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1155205) (lf 3195163) (lf 936831191234117654) (lf 1155205)) (node (lf 95119232770189) (lf 981902372551442439) (lf 95119232770189) (lf 95119232770189)) (node (lf 999913480043151502) (lf 1144016568390025274) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 909421) (lf 1022408385884373028) (lf 909421) (lf 909421))) (node (node (lf 7527046280383705464964) (lf 3424599) (lf 140748494503968) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 138546787418117) (lf 16174686381) (lf 16174686381)) (node (lf 52232641372183) (lf 8855473100950141190230) (lf 52232641372183) (lf 52232641372183)) (node (lf 62129454063665) (lf 999902478013808700) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877015) (lf 3539325) (lf 7969840206738331500580) (lf 14563877015)) (node (lf 1548475) (lf 918828888695078956) (lf 1548475) (lf 1548475)) (node (lf 68725718605901) (lf 9372081028500401651824) (lf 68725718605901) (lf 68725718605901)) (node (lf 8523817079) (lf 882782497342226444) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811084653856798556166) (lf 1135002771930857477) (lf 7969930289725995352120) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 9298122879135705120814) (lf 15638012103) (lf 15638012103)) (node (lf 1013431976714764496) (lf 1022401787874983958) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884496544902529118) (lf 8560226076996030562318) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 204817) (lf 3522861) (lf 7969822184643240591382) (lf 204817)) (node (lf 8707709976289488437388) (lf 1135024762768031830) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461164236816) (lf 9150548943038434689100) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941675) (lf 1022420480646676518) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 3490145) (lf 1044936275599491104) (lf 5435957263)) (node (lf 3422855189) (lf 1144040757645852679) (lf 3422855189) (lf 3422855189)) (node (lf 9076798002144061571222) (lf 1035947767908565082) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419314385) (lf 1044959921273897028) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12550627475) (lf 783720902088310828) (lf 8560280132286187012132) (lf 12550627475)) (node (lf 17248493745) (lf 9150566939844758159404) (lf 17248493745) (lf 17248493745)) (node (lf 16980353229) (lf 1022425976460066828) (lf 16980353229) (lf 16980353229)) (node (lf 2039929) (lf 7674638245168773726220) (lf 2039929) (lf 2039929))) (node (node (lf 7046766631) (lf 1008908577555300357) (lf 8117540273311982485564) (lf 7046766631)) (node (lf 1794251) (lf 1080959575597547566) (lf 1794251) (lf 1794251)) (node (lf 107598678076771388835266596) (lf 1044959918186889238) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 17249067249) (lf 103358119804948) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1253521) (lf 3359035) (lf 8117540252421261557782) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 1117012562409111557) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 1080976068271964236) (lf 1728595) (lf 1728595)) (node (lf 8389501029) (lf 1022435874480783408) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812111379) (lf 3391851) (lf 140750642249760) (lf 1812111379)) (node (lf 135252279705750) (lf 1144050653250650117) (lf 135252279705750) (lf 135252279705750)) (node (lf 16711885015) (lf 1080987063388242016) (lf 16711885015) (lf 16711885015)) (node (lf 974899) (lf 1044959922079203408) (lf 974899) (lf 974899))) (node (node (lf 10335993998) (lf 1116987274514333740) (lf 1153049059096592422) (lf 10335993998)) (node (lf 13490495683) (lf 9371981911925203976236) (lf 13490495683) (lf 13490495683)) (node (lf 14967070935) (lf 1022418280012775438) (lf 14967070935) (lf 14967070935)) (node (lf 141303956054201) (lf 1153043559793541132) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15637881001) (lf 1135009369739460666) (lf 140751984590910) (lf 15637881001)) (node (lf 121509793849485) (lf 8265060181606887161914) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500755045) (lf 1044959918455324698) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326211) (lf 1044926379994693652) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p38847 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21f646c887ca66b1204261533389f61702998c68d0dcd4c7e34e931ea65f1a743df532d8d5a1bb2995c9030ca94ca6356828e9003200449a52e38f2a0f3c34292e2900b201449987a6865b1e7c10b832ca64f0354221531f8f2a233c98f931aa64b118c2df53238e221c9425653218d2a02f412d531f919a1efc40286f312661e9298ec94311994c6e3ca85270a4a192c97847c58f261f1298cc39f247d49d639d927491bf1aa43e848cf8f2225044a28805100224cc46793189007200c46f53198a4e149432186f70f494bb63cf92eca62f1cec256531582a24c4e19f924ca6230c1c987c29906c149363cf924ca6071a1c98187bea61b123c248803289c71d74092830489bb138c38b84dca6170f841ee8032a6131e4c3a286a10f8117ae2e585eaa60f1744358839f0eb217e2982c4fb0b7d4c0e96c87aaa60317442ea81d4a5ff49243df52fd86220d8a47ec80511fa195297dc6551266250c47e52f9856e0d9246ac80311a94bde49b88ce87af0f6c1eb8032a50f4a1c46752f58bfa179a979d2d5128d4bc637e87bea5df174c2ea8032a5db0cfc19648b1922622c2975c9490f7d15662ac86910f6d4ba636192e7926a24dc48652e5a486242a971c9451002233c4a08805126614fc3d286f70a454b8634e92df8f261f0296ec0c108814b6e3ae812505fd4b669628940a5af1c9427252d5925623ca969c20b04f5491e9238654a5a323d448988c0a59f112436352cd857e095a3dfc7930f7d4b2e22486c0a593155439d87b0915b148c1fe88cd128622b2963c8cd258b250c499486592262192961c79304160d3c14187c710ca244c4a452c18ea20c4c3c4487b861a01ac43d85ed92122032144c0530bda0a240ea52bf808207b40cd81b2a57b20a495dc93110894ae6070818aa56f001c004814aa47f1d6c91f52b383de07b412b50fda56643f41d69108a1ef43dc88083a521f943de1d583b121ed4ad60d0821ea5670ed41d890f8a56310bc95883a1084a0db420952b187720eec20952af8f3e084433952ad8d620f5433952ab80a607c404552a987b219ca953c055077e022a88fd11f0d7e442a952c3c90efa1b7c31d484d92622132951c00f000e00040358389100e228649788a0a5431e6c3a5929f8d6e1f3a18cc3190636022a94ec31306c54a6e1e4808aa4df14242e04571891a150c3ce857124dd4a6627385a6a52f1ae42235295928621fa949c2d3061e071c17e529183920acc14a528f8232061a946d2730b494a2e4a188daa50f20044a25285873200ca93fc211067a0cb293ec0d50525496e349834904b5495e3c9834f0d4a082c3e29263064532fe2e487350d06496a568c12509bd1ef66998793250a495c6988cbf1266201443f88cd1282499c67487bd0dfa2b42933c79d0a9a49f2568d27f15a1494e3ce854f24f932fe65f92571a6234cc3c9873324ce0ccc19b8c410f3e054492952578e7632fc1a6869324b932fe5bc92571a6232fc9278ce8a50b159c942524f8aa2054c3cc924ea4fb054c927c58507be14ca65fcb7924ae34c42b18b79197e31040a892571a620d2c3cc924d85a20caa75ec8371246207a65fcd3316f2495c698924d249e2514400891906962b3419a8cbf05a6346c0da81ad228132fe1a587990f260cd475d8ebd23d21f94697873f05961cbc383847f090232fc39d92798eba1c9a927cb7906961e649279287066a3102927c56b06961e648f2924f11aa200c4439279250e310293dc299045d49e6103879305960c9492cc14502dd493e3c99278a49b495c698924d19d214ec9278c86a49b14e43cc815324b214e43cc865d0e76493292bd257100a24cc699879324d1495e699887f119a250492b8d3124f64a1493e52898f3e4a1e168815106552b4693d92850f262b449438cbf0e8e1efc3de86990d4a33a45f3879d07be035429b8443088e12641dd83a0a50f49ec94052858ad615b46748cbf25071e74925c153249549f6699927d1a614a060928182a4fb49ec3c9927d0dfa1d1c65f8125030649fe0a2815319d214f4292527da4f61e4c3df86a517ce03543de8ce924a3054c0c247bd8f261efc325853d0a4649442408c410f7a32fa93dc7930ace1614674853d24f3162465f8747090249e293bc0d50309495e1a585630f3249dc674815324f6495c3dc527b8f32197492c52778f3234cc93b8c870d22490293cc7bf0c96148a93bc56b128223343c9853b079e148c29386fd090232fc3e192511882162418f91e4a4eb158c3da5273a486236a938c79d092615fc937c3df0a5d49b63ce84930afe0f7c29b526b8ac205c2934c7330d0e0cec3d352678f4e19fc68d52658f261f0c3e286f30c7e1e9a931c945110324dc440526185960c8292fc5630f6149763cc85630f71496e0d685dea4b3123429a52578f321c3c1ef8534a4ab1e4c46688cf100a200449989450f4a18fc3df525384220cb2928c79f0f261efc168864b0d4a149c5f38145042e0cc2927c5390a7a34c43cc873b0d2249361a587b8a4970f7c2498536a49319544a29247926e23fa922c79b0fc21f423dec7050b121a945f380d50c9a19243de8327028a06123dec47f0b121a945f380d50c9619243de81250eba137c0c484fb028a341c29e8526a487250c4a052418e761ee291fc5d10d66074c2fc523d8eae1f4a31ac54b0a5d18ce31980890c69) (ReplayFast.packedGroup 6 0xafc7715375a6ea257a9e8c03f00824dd44b153cf807e010419993cd066e0cec4b153cd857e097a9e5c6a5258b1e4496253c9826621ea9ddc04327754efe036803f00824dd4399879112be258c4b892610cfe2012036c06d00f6006c9df53c78e6219fc9e2c7910f4d4f0e2e893b4a7830afc1088258a77f1d44168924b03aa189439c878e90e721cc9dec91310b94eee28484aaa77300fc021847508394ede355846d08891ea63c887a8a4c3082c93053b58c4a1d3476a53afa75e06e414c827aa76706b48a353b18d5611b437653af8c4a1a9c3745351890215bc29252c58f4e4b149a8487f8ade1efa402c80510fd4dd615f937491e74d7447948e985d223a44898872a73b00fc02082b1041a0962479c9c1273a2b0447985fb06260d9c39a85c905320afc4c28683040a176c473892b10b608bc1998362a75b239c495885aa73b2b040d68985057e010401f9375868e097a430c94310c14dbe0d68e48a6cf0764734536580d64e7405848f38e7223ca925c31305f93b8e18983669dab1a9c2fa48f38a0a23cc58489418e961aa635487ce91e71aac373844908da2aa447987170e7a1d343a78ad714be1a842b687bf1282250c46d8903808612bc25884e70a721692479c50500861aac373844908da11943c184ff14be23cc2738a2f1552240c5448e57891a153425849038f260f3c240853b0a462336466894311b61692479caa90ace15ac2b68a892496297a431c6ad056e1ba23c7c3130ea21e12282c505007e01049b78ed50cde218c371825908ca1b8c31285fb0b921e743cd878f0e3a1c4c3cf8ee30d02395c5448b0913f62b5c4c283cf040e1d1435086551202240c495891311e6234c2f2838708da0f3c554853b2696297c2c492dd89fe136a72bc0430f3a1e6c3c7871d0e161cc425884af1d4a14e427f8e57131225ac4b6897712d20f3c2b5874524aa4d2a72bc03f0082395a778c91311d1395e7458e57044e35c2771ca37143a273c5178965141a1d14350833911fe11b450848ff8a7a3b8a431c505007e010c9b786250bf63b543ce879b0f1e1c7433686630f3e1c2c376841710c60afc2588ea50a7223fc51b8a1d139e25945068a110e8a1a8419b8ee38ad64c0a47fc03f008623fa752c509095d23fe7828ee307ea35c2431c2990b922a2458489fb15ae28bc3a286a1057e0adc34083cf130a2704103834f0caa240447f892b126e23cc4318e6d04fe0e1c96e481b808e24bc40d80c29cdb1a842f24de1918e11726c9c8b712122122405c923101601aa463c8b9031a2244425463188ba4d9c0354505a6ca4dbc31886631b261bb49ba86250d761d7c7828e3d01d2231c3c08ea5026e0b140458505027e37846de8049007239b477883a7057e06dc72b81e310f54eae2ed87a71e23239c49589389cdb36f401c80e9074200c41b68ee3075a0adc6f080491d4a04dc0ea8e6d03ba21ea463cf051c7a03a43af8f11076604e42d1845d116a248c46384f8a75304f404553a7899a134c0c35377918a20ce4978832923324dc48c87069b274dbc9b284710e261c2c9bb87870dc6364c18c480d901a01aa9c0d381106d364e7888e8b0e3a1c4c337866300a2013c02980551bc2364c73682911de2138413384bd133920a64988828a74b14fc63d53a3866e2caa9d0c337166d4e7e1d784f8a73b4dec404539b918e248c9ccc84703294dde2389376a72f21b446c8822a6ef1e04318850f26ee022a9cac53f0a7a28529bbc05300a24dda9c9c0fd02254e4668c938f99b615bc65852bb8316205695d8814a71b11ec045538b80a2014c18253898e6a246e495891b0e0d4e1e49188c6a70b210c9c1c92f10354e064918846a6ff0c4c3c352d18e92130496885e4a6eb19b43319374a6f724c440a53778e3e1c4c1805375809e4dce02a8440a6df1c2c38983130f094d9638986630e1618bc37383c70f053c5e19d8b2c9dab38f4385871306261e143c38ed50cc63a949b793731e2e1bb49b2870b0e261e1431786310cda198c162808b254e013c2204f17826e18bc31886e31d16079c07393751e2e16dc9bb8f170f3a1d7c27f84a31dc64dec2b6937d8ad632729bdc03d1e3a10ac2128d931de2011c9bcc3a510f54dd63ce850926ea14f49bbc47126d54dd653a8cd308ee150463353738e161c4c18993718a1e1e1a9b7c7130e160c4c3c3850f0f361c2c38983130f0a18c4317936315962b1c331935b26db11c43764a7594ea29cc045536b952e2a64045480d901a0434484882c8bdb01ac2f688c8a6cf4d9c4055369918e4d9e49188b4a6cb3c143368043007e105c7718d7107ea28629b1cac71596022a9afc0f101153b563cd8d2d0f3e30f49af8ed4a6c30504045535f869e2f8c9aec313056e0d9a9adc2c50586022a9acc6ad052512ce3cc8563248112ae255870f096549fe0a8927ea51716a494588cca5931e64964525f8f321cec92f48bf925622fa31ac48d0c694d5e34e856f0e8e4bfa9aac0f701154916449888891eb244c47a457d8afa49129a9c39f0be54d464a0887f0f831e4c3e086ff06414d3e94a8932a69b1b0c14c828ea69712042b48522a69324dc46e53478e8a1a843df53458cd21c8429a531b919e4c6a9a1c68b0fd21eca9a0c46508814cfe1ea8412a67b0f14045533b87b212342a48534a673212499bc5ed00d521e6423892310f1)) (q (ReplayFast.packedGroup 6 0x516e92a85230c86192c3d292d90f7d5166a0980cd0525515e46e88db1002490ca2ac7a528a718fc3df5451a486148ca27c64b0f7d51361c385f2a897139c3b15449a5b24f12a23c19f036151160788292a7ef4fdc49e5443891612a21bdc8a3112e0deaa20d2f70a4550fe1c3843ca87b0de4448806aa8771cb42ec54398ec650de4708924a86b24644a242db85b6176aa19c8d5120d50c639c850d0f0d50be4008926a85b1cb42ff8764a85722fc4685429842e0ca2a13d4210a4d5096404942390da0aaa968d2d12475508696387aca83f156c2e3541d87be12342a6852ea8370d2c93a5419822620cc3ff541788c60f5421e541586961ed22acc34b0ab1504e15a82b3011518d61ef8634a82314ec1e788f6a81f15042a69236a81b1524246852ea81714ec3e654098d6e1f42a03c2cb064d50162a094038d0a1e929f9c6910e764fcaa00c72b27ff1a1429f93e127fb4b1c3d253fb8596246a9fcc4cd0a294fde40185a4a7eb1a449f9c5650f614f86240853f0f9b0f3c29145798d6a15e43e653d38eaa161c95853cd83ea06da9e0c1fd0c6d4e4e15e82b901154dd61e78526a6cb202443682aca6af19fc3d6535189d61d8a9a5c20b064d4cae0fe863aa60722fc260443f8cca10fa968d1cd0ec248d2961c36d07414ac635a87cca4c317fc3b1524b806e4d92736c79326ad22b63ca88ac92871e4498149378b964b4247fc79111fd24c635292c2925f0154958492b8b964f82494c75d27a5248e3ce937492431e5c930491f80924e4a48ec5cb1cd9245e34793cc92271a3c9e0490985a2492a480c79326a123de3ca934a8bd3172c2f443238f2e0c8a2ecc5c90bb117962e585e4835f00ec0d7437b807a0dea1bcc03d06f10df601e837c815f00dc05740ab806e02aa056c037015902c601b80b082270124089411580920452088c0490221031602380c48187011c06140c7808e031a0dfc04b037d070602581c0837b012c0de41c38096070a086c03902190e2e026838a871b01341c64389809a0e221c7c04d071d1f0e3c987c28bcf172c2f348af926e22ba472c93711c923be4a1890091c3250c47748bb928622ea3fdc9090ff5226e484889a9033242440c486b921221aa410c909104122de48488b6914f242445348a5924623da44cc9231131214e4918852906f248c41b482b924620aa449c923114921d6449887490bf224c42f48c391c2230a459c8e111652446489932a91f7244c48848e7925624a2438c92b10e1227e49588e69123224444f48f9912223ea465c891119522e644888b89157224445548d991b223e2447c8d9111d21b646c886c90ab236442a47f992621fe244bc931112d20fe498883e8fef24bc3fb488b925e222a427c92f109d1c1e4908706920f247c3834905923a1c1a480c9170e0d195648386549023241432a480f92021952035c81100d52026407806a900f202403547ff900e01aa00ac7ff00291fee3fd80148ffb1ff400a47f98ff20052444c889112625343e352f58d36172c97a43218f2e0c82193c797064d0c963cb83248f4b1e443d247ad8f221eb23d5c7910f551f1e3c987c68a4f1e54293452b8f2a14aa291c7950a4514963ca85248a531e5429445db8b92176a2eec5c90bb9177e2e485dea7af1a3c9eb46a98f361aa276ac5d11da94eae23293aaa6bb1a349ae53b98d1a4ee293fc79f24fd237e3cd88dea6871e649a1428983de0a22920c799248149d63cc92748ab31e642ac52a583fe4a9294fc79b253d075602981d4874301541d047cf8f361f3a3e8c79b0fa11f363cd87cc8fa71e6c3e9523d8f3648f2299c79d0a6514c63ce853086631e7c19845378f3a14da297c79d0a5d14d63ce85348c6b1e7431a47b58f321ed20d1c5d503450dce2e983728bf317442fc40bf807e02fa2fbc5d10bed17d62e885f48be717442f941b1808206c20dbc041036d06ce02081b2836b01040da438580860e12194c79f06510cae3cf832a865f1e7c19752698f2249a23dcc7990f711ede3cc87b68f671e643d947b18f321ec29efc79127bd4f6e3c893daa6771e7499d536d80824db29cec68f27394d163ce9344a603014c98052a18fba4a829f8c229044a3d623fbc7f700294fbe39c8784a7db0e842e983710e4d4fae393810b27c94fa624a849700654f9e87591dd0b46478a9f2c66b0cd2029c97753e382ea05bc04c80bea7c31a842f353b58ba2074c9da53df8f2a1e5c61353dd8d0606b411753db8f2a1e4c67d53538e9e1aac2e8862526a54f662e485cb1a3d4dc639c9370a7af0b0493d53d58e8a1d1c66153d38aee2b429e8cfb504ce45ca9e7c6a50d422faa752c48b095d1e3639c8ea48f171e2c384878ca7970f8406880a6a77f04fc09e8786a7571aac1ea8442a6eb1ce42468726a17742ec7f482e521b94db6039802303654d7635584650dd94d2639c850d0f0549ee355936c862f1d4418b811905fd20163c8880492831a1c3c885c90e6206b49d548f3a486238a036d35d00d91e9e105885c8a0b1d44925406d8a0a2504479806d279e1ccc9a486870f4e26ac4f38ac7040a21761a793ca8f4f1414479806d279e4d240d6885d13220c4c10387a690bb23cc9e78205035a0c4c3d3c6870e661e443d3893b1226217493d8366a69300fc02093bf26e916ae2d58935a69224d29dfc94100da4efc9e8834f1312) (q (ReplayFast.packedGroup 6 0x175c749555b81ea556ab07c3bb088d58360fb81b2ac1704c40ef9566ac13384470282e51b31581e7758f09097a376ab02c1ef03a9580e2e88087010a18dab00c15b02ae00caaffc6b50b1a48f2afec69d0e7e4b7aafdc56f0ad6303aafccc0d0ada3072afac0492bea3e322f6c5ed09e957de32b865f052557d60258fa505e63ebc0258fa5257e3e7c1728f86abe7066c0d8552189025482af8c2d10eb60bfa194c2d704360ca2af7c69504b95636396958c8eef03cc07b84168edf1dbc3bb8726abdb0d8c3728360abd71b7436986728a8b0f642a28532abd3120429555e7857e1ba2ac1d583124957960fb81b6abc712bc20684acabc31d4417f54218e8e1204aee53e1a7c214fca1055dfa8921efaaeec53d28b51bc69ad86ef8de2195c37755db91220052aecc68d08ea1b9aaebd2c70a511f3e3ee87ceabab1e94a178762aba717943b1838709ce136aae8c8e11265573e49d88fb0d81573636092e70f4921fe3a3887ea733202c9cc479f8ea21e7aae5c60f0ec5572617085daab8f157c92055c586825352ae1c3750bb1535e3f786250f1d4fd639c87e527e91e7e3cf94d6ab83490c9a355bf8fe60d9aaded58b0bb556ee2c4812509b956e607182a501564dec43455b7ab161d8aadac763286e1792ad9d2df0c9a0c82ad8c7652b5f239c487490592222412475c5d907f622cc47555ad83f206daad5c3c5070956a646a893d0f55569e34e867b089a1b02ad2c2070641568e2b59346ab4317ecacfc2990d8556763ad8726ab370f3c73655998d3a1cfc307957725bd565e1c08372ab2b561c4a448e591ca2432ac9d527128d564630785db2b161d92ac7c48b0a29563630785d8ab17239449355898bfa1762ac3c8fb0d85561638b8788ab07490c3df55818e660cdc9e2557fa5ca1efaabec15d267555ee2f19238aaf311342a085a4aaef4b9436055758f7a341aab9c47d01e2111aab8c27103794ab695683a0aadf22ac412441d8d660a3a20ad56b0ffd104620e865d08290ffe20883ff0ce5231e07488c708b106fe2f181beaadb03a445a8458aad720cc0885569806e03943ff556781c200dc02480fd10194e6e32f8671083141d6034806500c24e6c27a483d8f020f2c31c4445915620f221fc43f088921b6026804920e90a9e404886d054d55962d19234aac7021428a5561893a1c9aaafc0f708f9557603f8514aab7102423e4011822200440de546f8a9e51baa06c3d92819556638487170959555e32b86650831555635f923aaaa7024c40d52e98cf24ba2aa8c3ab10154b5e3ae812525ae138aaa7c75b0d66074c2fa43038cba19c412b42fb86061c6417d554d893e129c393554b87aa1062aa4c0ed2a59551e07e810c906b03f441a5545833e06ca17ac2f505e21c9aaa1d4eb0219550607f810c906b247c41a8829021954fe0cc81c0aa77023ca9d481da6f62072a9ec08f018954ee061881d26f602b23e0d243252a1f02180c7230e2a0c02a9cc6fb0e0654de96f9509a4c60c8229bc3df0b0a14da942d3e92a12136c0909284aa6b07d40d952e9a5d21e92a79d30b29e554ce0fb81b0aa631d4417e533d80864cf2a97c3b30b4603a4318552d812e02faa95c3d52a53156ca2e552791ce1d92a92c56f28d1548e2b58bb2aa431d0c27585690981547e8f091d70b364392a8ec56d0ade334aa8dc7950f2633e2a8cc8ef1249545e78885d8aa2b1bfc190551381ba036c86455118126030a7c7c0e901be3e3a22dc8370221115e22b806308b5543e1d98efeaa1b18fc3d2550ba19a467c2d19198aa134fa426f55078e32541639284dea5870ee4961550391ce251aa80c245036153fe6dc82e71ca54df665e937d195153f62b084aca4e71f1493985a8a9f71e7c1689278a9f34b643d554f78d6207442fc54f5a9a633a2a79c6b10ce553c635287c6a9df21c417554ed8e561ea2a75c819105913de99b84f6a9d333fc0d68b66a9cf1cfc3e144f7919213daa72c2d1296d538e3a387c2a9c3074c18254df8d0a1eaaa6ec6fd0c96148aa5bc217296e50a2a6dc7c50f8618fca6cc6f30f49535e16887268f671a4c1a487b2a9ab0b4419454d38d621d641cf85f2a9a30f2c31e54cf835a1cd42ed54cd8ca60c9aa65c313067e0d8aa64c3371241531e35287c4a6ff1d449bf54c58e82246aa61c2d303a9526ea4d8324a983083412d54bf841a0a4aa5ec0e1016152263ab9488a97706b4174537f8e724dfaa5cc67f0d0e2dc2a5bc167066152d62248440a9674a1c29347d18d6a1f42a58d30b0ce552be3d292d90f85517e358945ea95b193c29154ab8e665292a54c33102ce0ca2a53c0970065529634387a4a9471d342fc54a18d4a2f9aa4fc2af06c950863429420a93b495498d549b8ca6149aa15c48109d650aca0854998bf617d2a15d42b0985525e39987a8a92b02f434a820d055e096aa49c6410f4952464778932a91f1c04488548d81d24ce699c818aa91713ac99a54898d6a1f3aa43c72b280952160418384a907191c3df5481870a12aaa3fc48b095951f69638526a8f70e042545479891a51c2a3bc6b50fa551d61cd8032a8e701fc23e547187be14baa37c3d928b951b610382cb064951ae349834d0f7151a639f872b28b5519e33f87310f4951962b287b8a8c7086c10e930ca8c31d641cf848b09f6136aa2fc39f0879517634a80bd0831) (ReplayFast.packedGroup 6 0xbf42fd83070ec95686359828f2b4217d2b92c5fb0d8514ce065843e8a6308540e681a2893719fc39885da89331264b0085310a66126c1f28032893312641f1852eae470f6405e947d8d2a106aa2fc3cf0a7e51f4a3344978eb604941cf945f09ca53dc24b930aae4319dc3078ef111f656341f986c0ae3f183cb8ed5932bf956663cb9598ab2b1a7433b95fd0c1e56529e1c20527b94d36359954f03a617ec9a642b18d5a0834158868f051e4afc12b53afa75e4f0aa95c4632a55509e1e7853f284d56c6ad886c2ae37540cafe57198676081414e92692e2f4f74b8ac85f127d5c4ea2492dea71b11e49c65711ab024d3ca6455a585960cd4ad256978b965a5ab47c1312d1d59f6244967ca9e71744a7952858b124a12924c79324915a060269680acf304c4b3c552f827254ba9f6c05527d922b61e788acaa770364a9d402da60200b2b68c73f2da15c3e2ca96acabf357ecafc55678256559a41ec1ff107954e632395388ab31fac2ac402587820092b86c0df2a215c2e06f80c2ac470ec4b11561b8d1e586ab70c131021906fe0ef81bea85b1d04a16568583f25bea205c0ed081558fe0fc9684ab1b19dcac654f78eb653daa89c0d92a7954060fa9500a973037ca894f8f81d63e3aa4ac679297124ae1a39494923f1d14495491d8252247a484c7451239219e3a8890885570374155963f10cd1f9e3f396e0abeb011cafa55c78d22571ab84c6b901aa0a5a924c5cb24924c22a60c2b129815c1e1a687b6ae0b491449f87a8ae070d2c9a157018eb617e29b0c1fb26c100ae1c2802b017d5bfe0fa81b0adfb0ecc07587feadf70f1431c45f78eb217da0d7c199035d13762c484dcadf3197422156f78d721102b7ac68f0dd5226601e88991016002c1bc481d8cce19c422340c584ce023cb60881d0189206e0c696791086003440d553b87f254eab79c53902e15bc632b866704ad009602180f5080a022c0128384addf0ab4b65c86b10914a6e07a96ca814b07f494d40a3814a028c33956ed81ee07f437182c6add70db41c256e9880a0e12033c06703195b9e35583d50d1a19cab72c685079e14fc1fd415982b205560aa92eeadc74b9c36356e18d164b22aaed3831066030c0068110852b020caae428d852a199c14656df8b961a6c47e56dd929a1f12b6ac2d12da95b6e1689428ab1319dcac456d98e220bfab6bc68d03fa1b8c99e8412adab0c4c17f56d38cf25602b68c72b2bbd5b3e35385f2aad703f4ab556cd8252551a354c7df0d515b2e20280bead9308840da56c781f60432b62c8d90c3d5b0eb4983a0ad83023c06c80ac847f08fc3395553831a554c42156bf8b42231ab5ec3bd01155aee026939884bf22e422c425584aa197c12f56b9809a2032b5bc37d112a22841c44445888a0e32acec165021500b601681d505aa5672b5ac36b07115ace1df83a0ac7b58f40c556b183e60bf2b57c09101595ab60988824ad571d542c39476ad53153429ac48d0a6955ae094956aad4f0364a9d56a5811e03640614879831621e418656a3821a20a4b50c84503155a7e07e956b821a55ac413569d82824aaab4dc8450329209607e967880cf206c4214021904a4e0c45c884308b2019c0c6401f809a554200cc0190042022a00bc017003e022ab4cc36f07095a5e48c88f10bd55a560ff8638ad271ac42fa56918262550204dc09b013a19cab47c039032a211442388292d1b202c004810cad1709c406255f383da57cab44c8470315203601c880cac470dac2f1838aaa5b1a3cb1147b58aaa1cec3da442d89161392205c40b2a59108e211842d0ce5228e1d2836b07120de444b88a2ad0f1cac9e24237886210e4339422d845a191411b5685878a18f2b41c48b09fe1ce42574835825220d2b40c8a7266e00141c4567f81ce4e62b3ec103020a50cc294567b8d1a106ab3cc18d257a043294dc0f7253559de25e8ddeaceb1afcb185673807a4cdab38cf0d0b323c62b37c09f25dd59b66fb85a31be559ae028805306015956b2a8e451d1e0b9c6d1566981b6361ab33c6bf1c45599609a8e26a4bb1a4c386834d24b9598e1fa80e50161598609480fd0221593647d88d2991317f46445367ac9a3b7c1d68efe9c7f38fc9b38e52acbf04e40988db0acbb20b4086565b808200fc12e565981c2595e04880aaaa6b1754a9a5655acaa369c1708d9cacab0b8c1728e48aca716ecaad56519d66168c75c4e3f83ca077c71f564f807a00ec725564d876a0ec476c564b81c203a46b056499dfe168c78642a78d7e0a9ab23d6451d0e076c734564583d2077c72c44cd877a1332b21cf091c4e38c42cb8e229e133c2477985991df53c262d1859b1e1159066d885a31b595666488888506494dde33b95988227044c9bb84f4ac7f4e0c0624815902a0632b1ed56b108558362ea960cac773a743b08f06ac7358e467e860f1a0d58e62ff860519fd379e6f58de705ca365ab1bc5d71c3958d60958112ac6701340248dd0ac63039c9b2562f8e2a1c84270842509bd3c3e78f8f0f0ec23a8ab16c0cb088558ae2ea962983f206cab13c5692c4b1204292562385821bb246cc8d9101113362e885d3099a0e82153c267054d58867878f030b4638eab0fc4012c3b0f041c2561b857607fc37456198e2a1c8c17f56178bfa58567298db905ca3a82b09c3c101ea101423e56119c8a)))) (q (q (ReplayFast.packedGroup 6 0x1d4cbd058bb868e2e2ac5cc8d111ae246c9228651064962de232843c8afb1ad42be58b5866a2e2aa38c4630b85160e2c19470898b013402484c4b167035494b52c98fd64b22c58c8dd0b4962be34d86c0a64b15d499255198b925464ae558ad82a60602c55c20b064161763ac985cb153197492058a79a2215ac67958a59e221e92a66c88125ee5332c51c82b2d9903e606580f8b1431aac220589f81aa05fac4ec7012815626e2c49276b133113433d86c6b12f1a74360589581c24ce2c49c67b168910a62148672b1230f5420d55c38dd6104c2fd95c2b11f49c428a588d88921692a58c6ab2961044e0978112b1170a745f1588987220dcac43c3ab27315336a66852ab10b1534c41c15302dd62060cd9628b0f71724340987ab0ff15840b7587d83720a32c3dc7970d4a082c4885879b07e220ac3bc7010a4261d63cb82070cfa2442c39d58d2b9661c61ba84e70951572e39695ca8f6b1fac3da586f88da15ec2e1586daa925d4c1f08442a667155c999586b86ea12c2c34c73b2685619e1068256b0cb035415786b9297d618e27585a4929b49144a6888711aa12042b787c70c9614aac30c56b2815617e2269376b0bb0e7c272585b8d561a3423286e706ba1baac2cc68b0fd2218a219c4330ce5615e11c82470ce5615615f868f276153d62fd94f4b0a7189c3ac86a7072e17cac28c54724e1613e0a2972eb09b02d40a78170af231d8c36084e72f21612e05a83db083161263378292a6231a6c98858478c0a2422118c205053a08c2c22c68f0dd1610e190934f0f594f4e3ef93d2ae53183cb945841841e58a2c1fc87105d15cf6b9e85f8b07b19e43d254658d225192c1dc07f058d52462e4949128cd60e61cc8372b06f0144027817eb06b010c01f841aa9df53bc49c58338b9e386c0c7c1470292063ab96d7fd2bf915462a894ad8696600a0c7c7fb031d064649c893312364c74a56418f9092017e0c7805f032149b60a9926c91835cb446055a1842a5682c18c54f2f5560bebaf8938b05b183cadb958cb05714e493858298c0a1792c13c73f265d60964809287a50e21fac11c69d10fd5f0e3ca87bf128e5f0c4a25821a4c657f2c0fc5d10c663c7ac0ed3ad27b95e563ad9794b0370b2c17758198532605e1838366b02b0d3cafe532d856e4cb2c09c2cb0e7e54de1a786a5041654dac08c5db05b21d92c07d2870a49603633e867b1679602e48d88d10a45602606a86b9264e19c414958078f26172c3508904b00b16240c158038d161fa43db5801864a5ffe94a88e2affb251444095a4aff70d1c15f8364aff3054cbfbc58524ed5fd615b828cafe70b44a14c33f285104569c08114a6074c0c4a357f18a9e49c2bf7c66704b55fb635296d0afd7073417e57cd82a65f32bf4c5ff123d5ec61a397b0afcf17fca67432b867e0caabf2c6a10bd54a4694792910115217619c82070d0e2172bf1c34f2f714c4e0ae9312afc30b2cbefc20b06495f763078cfca6231814bbb93110d855c8e2a79722ae0b0cdcb8257db85965244ac057d9841a0abc20e57d78cee2442064c0c905195f560f782c6afa752543d257d18eae1aa2be7c75d092604942c084deaec70b4cbb157cd87be14d2be5c58328ed49263509248af9324f4a0157c781aa0a32be2c56724ed5f0e48d92f729595f0635597bf88ca1baaa9cc7932a715ef61a29288af774e0c06357b98d4a4b7abdbc75b1da956ce06a8186aa7354e4383891b248a251cad955398ca254e2141c0c105055ed62ff942d286e247ab82d70512415ece0a6810aaf6302f40b857af8d1a010c01f97ad88ca0f5420b57ab88ca0f54a2e57a98b42465abd3c58d28ed5e965b885ff16f15e8ebad841aaf431abc2f9579f889210fa35bc7550d6e162e2c587d2af3b50b4646579b91620feabccc75b05f95e5eaa4816aa98b172ca62538b8f5221d643a893e82ab1c5416892ed02c24e2c0aa57458af65d12bcac6b10be55e4e328870306415e4622485beaf1f1fdc40955a1839e5682bc6c03f02d956163879584af171ae4221574588c65d12bc4cb770bfa2dfabc3c74d0be55e1638887190f115e0e02980550bf15d3e34d974e834706940d157818d0a5dfe1e783fcaefb066c0ea577b8d3618143a085e6aef3192c1fe5385a70a0632bbbc6050e821d92bbacb2729a62cbabb9cb8f29a62e5abafc5cb2ebd14c61698530aee30f7c993576f815205aabb6c11902855dae1ba80a908215da605d80c901f15d9e05e939b26415d962bb9280aec70b54019576183a60bf241dc88f1075239647286c08a8b15cc0a98544aebf1d2448d549990ca23ec13d86c303725262baec1b9060e0bf2ab6c80b2ad95d6e32e867104b95d66020803f04a95d5e35b923caeab0fac363554b88c6552a954c68d25515d4e07980beaea302f40ba574f8c0a1b0aba6cd3b1a4a17fc698574b8c1e34d2ba4c8fb0d8d564633b9590ae8f23bc471574587aa4c9aba1c6570cca104aba0c69f0d855cfe0ba80f327c5097e12f806aae7b01541ce8032ae7717f469c441d83a61072a70c75b29c15ce63028d20ae6f01440278186ae6b0734146432b82a20caab99c7410d3618142f394370ec95cc633e8232ae5f15ec93b572d91ea17aa993c6b9264d510643f84810ade51044a2572b857e1a3c37657299de223ec2ed82250d855c9e0e9875b2a9e) (ReplayFast.packedGroup 6 0x4b7c1a7987d17ad4b7e96f86f3258961f6ca4893b1de261f4684954f0bf6533c680587d91ea4c54618869d154a2a8c2e593470ace61d41e693273166109c1c383bb251e5f94a09987cb2934c54b698c30b0f3345c33c931518620cdc39987a730f1651ebec8d08b28b631c5b459438fb2506aca0c679278964fe9e38d00b27b1a04398853f0f5964bec978cd8b0f361945eb43318596532419b873330f10b5e0fc81b084370b5c10d8330a89351243e287c3268e1a943a38d0917ae4c64657593b83a65c22c9cc481326f15bc3a3945ab26b026401948898e0a1bf41a78889269564ce38286f70c9a18fc4028320b26348fc0e98437051964be3ad86b12f06074c06a977129c20a3408c80a4b25b119cb16592babe617e4c7c85f4b253166c8f858b787aa62dabd1c6952f4563ee48898faa8e3043c99a53518e864d422adc55b28e1530634794c0b24f649c20955d38e82574ac93c169082d579e34795e6b19b464c2eb912aad0f17fc3078d3f1a721a9cc66542fa85e5a1ab8dc73f2e3564961c385ff12114b2e9659326b247074cc84571bae36572aadac5ff2b696486355843cb23f0d3caca591d846a038c117449b83c6126ac8dd9190b52039c0708232b23303ac0728232b22f1ca43889726a8a34c74a284de1827203a46f058f18fe60adcc7859158aea136ac89c3cd30f5644639f98272a06572ac87d54f177d643696c87c4b2170d3c3e255158f8a1f0c3269514b21319c42188296b20f0a64149541f88ea507ac82c57b087d230646084c8b2070a8422886c6b203172419c987512764f1ac7fc69d0f8963f62fe98aeb1f724eca3354758d620744221843d01a251d2baec93911ce24ec47a87410e521c4438485e72eba1d9294fc7e1253d63e61df81f90c7963ce49a87a8aec31c443849760b1e311b4377588d809a012cbf2587187321392bcfc56731195b1635682b70dd557463a086790c0a5752ac9c6792ef657443d253fd8e7e564cc1353f5921e4b54bbd52b18c0a17f4694525f8a121ce43c348d991b21882623d827089a4a32622c3bd0741310e3a7878898830e04b9143fbb0e20fea158c347056130b6a1281e703d21d92610c6850a761bf437993fd2815304e3f2941a972f1f8c4f749ed91ba236c97b924330c21bf43e149e989d648ca0e3c9e9038e30b43ebc7eb28351f561ef98b2838f071c60989ed0faa1aac3eb85670b1a16146238c210e8e1204a0883cf0a765104468931d0d4a22fc46d8b9701aa310426085a5070e1124c6e8671056e0a4a620c1c718261f544f4868b09d6310462147d78faa27a434587d718831f8c92f4c378b4a0e1cbcf47d793d230dc0e38c130fae311c2b68c430e8613ac4f69411079e14ec4689441117e1a9499a8b97021e56ca3ebc7d513d21a2c3eb925e8fab27b44f481c718261f5446e92f7282230da3eacc4113d21f5461bd24f18411f564f6844d13d2071c6098569282214ec46a85a51296300c623858d0faa13ac62147d58e961f549584c038ada2cbe3a3932e93db27a460189ed188e1f649f949ed93da490c4f48c030d22071c609856d0e8e1efc99786a5188211945cb87e9265927b660189e9038e304c49293f327ea1f643f48c43188e310439f84eb2b9630da4f4cc4513d22cbc61685410a7a300c9298c2093d331145978c2d2bfe311c0e38c130e8e15b44f689e931e2139c27584e909da310cc7998f718824cbc4a48945129623ec400880328ce5b142d458f78fde4dfab62c69d0cf21b1c36081e901ce5b12c79d8f3188963c66228b2f185a57fc62381c718261d1c2b698f10b4a63ce22498f31266519c61b58f5826e4ce2c79cc45165e30b4aff8c47038e304c3a3856d263a490c3df864b0d4a23dc5cb9771184163c6a2b8731186d2cbe597857d188d63b618987510f0d5ca608c831105fd2cbec768c03165e15146104b2fb1da300cc78857b08c62cbc2df850918852cbe0e38c130e8e30dc398856f31da300cc78867f0af65d14231952b172e170c59786a510fe577c4a497290fe63102c76d8ed186e1cc40e398ef182563c661b8731038e304c2a185531842300cc77c56f27fd63b62b88c20b1d717eca6758e98696571ac73c53d28cd27be345925e93d71a2c3f4925e838f04942c489eb13de071c96b84e307320b5416998e8838f04943ae858913d627bcc7381f1038e4b6c39282d509ca0e64c74c033031303440a78188b1cf6394092875d0b120754169842d0eba049417f89ef13d616241c9818701960c4404558e5824a1624ad958e3877a0f1c21f58e1872610fa494c4fb091624a2c6fc48b09fe137ac6ec0d50881004641b885300214e069c09660b1b70f0c021804f01de4d82c6cc3d508ca104a420c79528221204a19414b8ff621040a5583fa9560cec0d6983f12714cc623286ab26615de6bbc86c0af932354be458d789363c44a3358d581fa2032c69c3cf12215f9e34197e6a5531e7495454218ad65082a30c57528c15f963a297e4af5b1a34bd641558cd60552bb8c5852ee1533e34194ceb1a34a9c045804f087d10560258414b19f15dc99958cd8bf617fc2f98d38b0cf0abcc3358cb810218f2c64c3cf0a760ff2474c683299e06b447458c78ac663161a698c38d264902c60c6830bfe533cac5942cb17f04c4406549f868e527ac5ed43311ed5c1e3499706af43)) (q (ReplayFast.packedGroup 6 0x2bbc57985d11a66651c7478e171ce63b140f5813701ce17fc300887a89df13bc335827929aa313469385d505660abc0d88b85066a4dba277c66b04f253546268d270ba234cc38a87230baa13bc5c285e92c0a0bf22f4c307062618d439685ff066a0b2c47444ef86a619ac13c94d5189a349c2e88d330e2a1c8c92e82b91a7e4c0417e83130c6a0cdc2ff8ec486a709e438a87230ba218cc189994905fa0d840f982af260109e62e882790c660c4c38a86610cd61c8c17f82fd329a07cc3bd835d0fe218dc9808d1307920a4c0be964284f3349c2e88d3304f20c4c31a960d0bfe394c0d68347170909e61a9827901120ef41e38af515e21c5433086690e46586417e811f26024bbc067844086a7349c5778af30ba234cc38a87230e1a1e2431a85ff1e1e3a8471a8f0d06ba04dc74381e725b6332c27784eb2cfd09f6084966e84f32bd457887150cc219ac391827904fa4c0417f813f28b2022a13ec7150e460bf213cc33303ae139c6938aef15e6174469987150e46174c17f82fd037207240f681ef17e60d9c35185e70c6a1fc43f28d131a7e19fc39893c712763bc443288f50bd21804b0482791d22584473784a3070a09a474e8d7f02ee14f499d8cf484f304dc43d830d01b6039c43b827904fa222c10583528bd33a8471a8e870bb217a409b80e726f1179e3a0872d0bfe50e42f3594d8e2a1744386863303e61e1cca5c3cb0c6d65262ea82d72ca9651eca3925d066a2e12ca3c3371a7d651612b8b84b27f2e24a678d2ab2670c3c18986590cd61984a6a83590dd21bb4c97c3c9154964ae070821d8262062a0b0c21d02c24bb2bf2c4df09c2159c1c392f2a6bf0f1c9af5527aa4e24e2979d34725e65f92c59d1192452166c91b58b1a23248cc2d19228adf3195cb7c4bef89162fbac3ec15130b961e62d0859f244561760929804b06b53bc3d65279aec649e2bebc34b096554962409524af171a1439586052b9e500aae8c72b2ba15dfe29e98b12d7b4bdc400940b0dee345aae0d5c1038d54e622496f6a6831aac02a804f07aa4d02930c74124c11abe35787532f0551de355865d08421b9aa07c3bd078e10f2948d327195e62ca69ec6252f0d34eea088c23180630a243ac87505dd34be3f7878e9a47348c2b6856f19ad348e656856b194133c6028805509c9331e23184108a6f4c4c29b8c4d0ae230bc2b6926d1829323e3ae82d30e4d31262cb90ec97df1ce4a7d453782a6159c29b871728ed248e3a8892280cf023c0334b8180aa5af2572c6710cbe60d2571c3d5070260e24a6c6930f7118d64a68cf124da18d44a6858519e118d6aff8d3d2522331c2b6894d19e2163ca068c8f0c6a34ec3fa940e8c6b253431a8cf0929b25342b1894d1a462b8cc638b8095c725341a5894d0e7625345f792911a7a15ac98a8c4915c606b419a822128ca1ee464786570a764d1c8a08d2f0eb664aa571d31518922b945718d01928e21c44a493bd1de21a0c10382cb066a1cd40d694cf045e0ba4c8e82ef0bbe0ec40f493c897df650c4a6d291129a15ac2b48d3d2d56331a4a6d2911a7614f42c78bef170257fc69e87f5262a312419b894d069e54e25f7cd3b252214f4a558933263a1ccc6808bef2bfe34f4a10931b198e0514c4d4d0186761a1c39995ff1a7a1e9c98a8c48929b34f44a692d91a0154e6a4f8bee850315840ba42798502193413c5291901e4a442be8d3ca523203ca9c8bef25225d146475291901e54e45f787d71a764c54624929117020ce4103857119e214fc16594ab12664a54c278324aa731f5c69d929117021a1c98a8c49299b0ce4103834f25f71a9437c52918fae34ec2b88cf1252214fca958c8ea5234c5462487d71a761cccc328bef069e5c1268bc53f280534560dc82fa9a1f1c5c39297289a031ea43988d22929b1f143e193090d4a1d1c6978bef2632331a3e3c56f09022534a668327128a19343e34cd987aa5e2a657c3bb074131de16587333085203e40792911a29203e407924f19b130c63a287c696d30744b80480fa52234541a592fb195e122c9488d150e7657fc68b8799262a30c43cb95c7268631dc68783cf0d3a19ecc63856309662da432c82071a02172432a880f10be227c3ae872705a60cd439a81ad036a450411a83f90bbd5426092985ca7f70f840688446a5f74a4468a99452522345497d89eb1a1d4bee98a8c31040e57fc68b869d10fe251c3a384812522345498a8c310f2e0d2c97d864f079e31dca32872927f54beeaff8d170d3a21fc4a4931518621e5c68092df8b925f5a962c5c90cfe4bec9e34805900a0c92948d5ff1281342629c817497af177c44f8939278d2a962e8863895471a1429f977e9283250433f8d009283250498a8337186125069628d0f1a2e4c5461892df069e2f5c4a08d092b021d14350931518620d3c5eb86ad056e24ec49992430f7e159c551820324f92a8e35085cb262a30c41a78bd70d5a1e5c5528aa312220f3499380d508d611c49484941afb2553c5b48d010bf62502a24cef1299d4b7e68b92df0d4234243528bd7262a30c4c998aa32a9e4c646808caf0e621d1ca2495390ade0b24c9752df9a2e4c5461886f90416081c5eb8b69327e24cc9219309328d4b1668b987930fa2da237cd2c525be1be4a84587da62a30c4c3e894510025b4ac3ed31518620ce4103869d0cf2) (q (ReplayFast.packedGroup 6 0x6502c5ad3832f3f210c0c5578982ca12c2b9dd3a1316a314ab81ce311b6a35a4ab38ddaad635944772564fac9e3882a87d50f076e0ed4779550faa1e3c32b0fc5d32c3d594677f85e31cc9593e70385e31c693bbe7778f1eac870ec41db8edaaa5f3b5c2eb8e4c9ddf39ac2f18eeea8b33c7c77085d71ca921ceb018e348b8f21cc69341598cd61c8c0ac42798aae171a012c279004a1c34b8152cd90be08d275cd4cf2ffe5692757c1ff325d397e0fe8aa495ff1754b7f4adb9c1a089470b402595b600940ff82790d7619ac32c85d1062618e4c97966b2c1a0efc1e5964f28b24b34a6a8aff274239247598eb91d5e0134b28932d2c86397c70b81d92a5d5946b0694591c924b343f98e172ca234140d68b6ca8b3198432c835906b61bb257fcadb2c1a09e433592cd29aa2bfa012cadb004a09e4a2c86610cb20d641ad86e8a7430cec9d052cd8cd61964966566b8ba207fcb7d563babc60e12b1bd3a51a31585e9ce8988ac23353470682271c0950bea178764a87307cc0ea4f07a99e227c49c926895ff58446294adb804a2bfc56d82791e0e1ccc11082790e460d9c3f787f324d224ec49c8ef111ce533cc9f8d0526a24b6c65e4adb84f23c1c57f822115b6009438a87230ba22c1c58594391ca639147218e0526de04dc07382fd06ce4ce40f987ef074618e29b7c1e303ce390a57fcaff31761ccc57f802504f21c5439185d10baa0bf49b7836705860adc0ea536f868e2ddc33f85d116fe0ccc390870d0fde4f1c5c4893b12721d0477888e70ec617642739788a68b5ac45524affacaa2b6e38a872315b52b160f380e70559009613c870d0bf634bc012460b83920802301cee90b423b922f4c5d10ba6134c1d04025804a17ec13c87150cc21c8c32c85e9268a1bac301860b078e11c49b1813f05fd182e2fd865904f219849a286eb08d6180c2fd865904f219849a286e90dd617a469580250fe6341430584eb197a58bc08e847126c5182e73f860b26de4d8a305c5d11a4218343058ac9158a09e435d87150e46049c71380e7284a098457f536f9d361744690860d0c162b2456280d731ea389a301d3450bd20094b0b82790bf6196433086e90fe60224695860304f217ec32c86610dd21fcc68280890dd62b1cb3585d3065e0e14200994f2c754d1601293448bd300942f4934584f23c1e38a872305860adc57fd30105f917a601296170bf609e433086590dd61ba43f985e9078e180e38a872325b65ca428a460195ba17fc58045e984f217ec32c86610dd21fcc375966b0ba60cbc02183c1070a100420285e90bfe58ec2e893452f3d17a62e88d3715fe2c0c4a086030c0217a429e934519f117a674e8d671e0e3a0c09d80e310f50cbe390870d095d0096b0b85e9004a0cbc2fd865904f21984374866b0ba21754187835b0366095cb1b833b26dd58de5c485ff16fd00962fd82790e1a34bc2f496170ba2348469587410e5617ec32c82790cc21ba437583070e4219ac2ea870d061e0c441ad81b329aa095c61f8b77066e49a47248e731272089c4738d5b0ece009427384ae8bd30c1cb0b82790ba20a64197835f06b20afcc9985e916ee0cec76445e9ac6e17fc0e385e916fd58de5c48c510bd30cec2f4432f8bf609e43868d2e82b30564197561784f21c342fd8d2d0ba234e42ff8d2f1a81580eb1b8e049d231d2442045eb8a7633ea13cc5d10e1a09e42f596030bf63a443c787e52c2b5cec6965603ac2a1754b018ea12c2e49740da8e5305c20d2c7625617ac2a580c75085eb0e2a1c8c17e92bf1ca650e417083471d89580eb0a87150e46580c17e5611a8722e2c19a8e48ac075854b0896030ba218ccb3587210e1a65340f9877b267a12bab0ac27906263a442e886332c2a0d6c78f56158ba20c4c31982791d225166b0694ff1d8950e669681ad171517ae13c866b0cb2174433c85eb060e0c4cb0686331d221ccca1c94d51d8a0cdc19d81c718a22cdc34d874104ae0a64ad854398bd60c4c2e8863306b651622f5d9490bd63a846dc96150baa06d41a382e31d8917ae38a87230bd62b6e95f82fc8bd709e4748870d32921e3c3f8994709ce585cb3587150e461744399965506660d741a3994105fe5824a1c893b127a23d44018adb1a42341434d85eb0a72653e29e934519cd2b6e748875f0ba217f43088613035a2b6c56f8e451c8604dc073887aac2f17440208ac72c2e2b72ca4d9490e461c54ca682fcb293174431987210ba61c343bd84af29fa56aaa2cc2790e1a1e3ca2c525f8fe2497a9d2d9490a7a4e92ca4ccdd0a8231babcfcd0d0a7a33ba9a2c5d50ba64d122f5c5d11a422b1cb3586610cd21c8c96d8505023e32f40dc92ef0e9217ac1c380d127f65e7c22058a5b14a1762ca3c2790e1a17ec9608e90b28b3b9476b83f51abd5e261ba84aeae7303b4045567f82724e62b37c2cb066e0ba2b33ce551d12089c6b74ea39caa3a8c1728dbaac8707cc98056118ba2020c0408636a8b3607c748c5d11d214d16b009344a8731744bc453798ad2339a787c345038d3a46748860f0bfa34da748c5d12e7234aa747c6bf1d11090e2ea82432dfd34ce71a96671c1921ce0d68b848bd30b2c39a8207035a4f7443982e889df0f0c2564353801a5b8213ccd270ba234cc33586590baa09e4a6a8c4d06a613bc747830f0bd206ccca24e8f9a4e) (ReplayFast.packedGroup 6 0x174455b89550c2e01aa76fc3b308b24da427a4e6381ce03846aa4e2d809a012c7314e27827204dc74d4dd181d259a2699c0390076367246ccf0d2cee3bb240cc3b9296910566ef83ab1ba1027e71d8edf049e35dc04f84150efa59aa310c5d1329110561278e3b1dbe35dc6cc8e11013e0b94b158e04813f236404f84152c3e1c8438684ad31b6582220ac3c11d26587c46c8e050e421c34b0888190959027e71a8e23076a36643108d4d01ca34cc04f8133026a3844c6d8e26813f236470292a51c0e012c71a81e50076010c4038829013e55046f1409fa54a381c02785d50ba6027c13e80331b8203ec20a4d339c4618846a680e51b3238d41da88d91c0a079401d804f0086198433586591a661bacb08825912fa38b413e94a71b8138b64be8d4d1b32378cb2b881702da202c25196648c433664711804f0086198432c85d50ba603b404b803301f654a40938133025204d47088dc11c4e0f0c25198db0efe0e147168e0d1a661bac310858f0b2614542688e30aa53388c46c952901d638341af9608ac770b9c70b5639812e013c2e985d5008600cc33086690e421c8c1c284ef0772059421e817d021554a671a88d91c0a079471183b52a52013c2e985d50086025c01980fb101a3662a94c7210ba61c3402680491c4237041dc85e92c75236671a804f0086198433486590ba217542e995291c460ed4b068e1103d658f46cc953509de00e40998e0d1a661bac20c80eb01da025c01980fb2c86389c46c875f101a2b3cc998aba91b30f0c7118e0d01d634cc71a83b500861744b1c84ff0a1e4b0c0458e2103da0134b2788d8ac87384471a87150e1a139c3b087892c7158f671a960d1c2254a438a870d0946389c3c487612a6a58e633086591a661bac31a5607809e010c33486590ba60f0c2518141070a5ce420c5529ac1a1754b648e1103d6109c71083ab009a174c1e0838507ce3a4c6a68d992a6a04cc70680e32495346e390870d095920666cc85d3070a0f9c6a680431a3620b440c80b101c6383417298db1c21346e6cc804f2d9a370413e816c8c430f9c7118e35076a19a42e880eb03d2117c45a882b114a0434b668127026637040458e110bd207c40fb964f1c0a346c6838621035a54a4bd24e8f9d1e3c7aaf1c1f91d4552d639085d30e1a53f41c24edf849e174c76f8e2107720e141f394b51d265a9c6a654b58ba60ee41c285d12586030433086690e421c3422184cd09ae3704af183e71a9a5b0440b98a31b314c060a699469dbf093c76f9300a94f04a4c6a53e59aae35441728d46a783198433484409dc3174477053018ba6388c1e08e93070a35341f396a69dc31b8c9e04edf870e0304330866929693b6e2e983c51db315841c244ef8e42174c38684ef07093aaeb0f80430cc219a439087230ba2015496193e50886135c0854113897a044a749c5d307825ba273bc7310cfe629225dd6071cee12e425d8dd09cef3b9c25f8dd6854f014408482a69cc31dec3194e4b8cd219842214da9877a17a2127c24f1b51387641b880e9bdf0c4c28a4d83809e529a081c12b020658f26aec6e52abd0aae13482aa995f0f1c28a48378ba258e2180c5d10ba632ba127c24f106e3a4c0f381e31cee54d4725424f849e20dc74982e51c964afc180424f906e3a4c1278ee0854f17542e9803f3269093e70e8ed932aa3b6c1278d83106e54d473b80471d2604cc01c85d5257e58ac0da8e611dbe0884153424f9c3a3b64caa8edb00a220dc7498133007217549808e772c86392c020827d1bde0b8c95f962b036a3aac7308edf0442093cca88d5d26f63b5ab21c83705ca3a4a980c8371d2654d477052a583de0a1c9804ee185ca392a76dc3a307660e9cca68eda9daf024407180aa9c3b38746f788371d264a9409980390e2a1c84391871b0baa1c3417282e31c963aac02095352c564db40da92bf049e39dc76f82211cc23574071804b2cae205c405801f2c863b5c21393ea9c3b387441b8ee101ce038473b8d5d284b54d40b196549dc320dc74981331dc2062a952c5d103ae07ac0f38edf1cee1b8c1e486369dc320dc7498847109221ac1728e4b106e3a4ca9a8e7703ce04cc01c85d52c5606d495f8edf0442398400f82a51dae099c2138d829b9f249c3b148378ba2373ccaf8e771c3a04c4c7a8847106e3b7c9528ee0a7db1a044754837b2be39dc0f48e1d01ce04c4ca78039106e202cb2193ec9d9b07a400f4dcf80723b64ca98dcf1cc26574caf8e771c3a04c476681db00960994a12995b1dc109263348659049205a42099548b2bf583472582e706b23aaacaeced932ab03a470e4dcfb2a63b640f893011b9e03ac06f8e77050e360aca9c3a332b9373eca982f31b9e04a4ca798d4b2a707c4980826132a620e441099551cee0a1c0638d82b2ab0784caa53ed9b9e17442e983a332ba4fb4b178edf07563b5c1d084b5123958be0ff8781325d4fb61d187150e461c6c2e8870d1db60ea4b1793ecb2bb174476c83b326ce3b6c3c09694b2b7174435d86bf1dbe1df4319595981d20632cabc3bf08796556b068e4ab2a70bccb308dceb2a3012c0ef8806b29f012c0248e6105e6373ab21c3a32c860eacca6c5e91dad65260fe86e10c6d4fb69f68ed6b28f053c977593f8e6a1ccc5ba4d7d81b6039c6be59338bfe17f431a58f581ce062ac5dc6c325ce))))) (q (q (q (ReplayFast.packedGroup 6 0x5e426b8d451b1e36146ba83ab2ace07ac0ef8d7f2d3a35ea26bc459049e001425184ef00420f9cb53956b1a91116632c824f000a128c2778669004210641f3809f1b66351c2ca8db5085603f6b538d728043093c00284a3013e3a4c01080fd1b6616846d640fd804203f40b1824f000a128c04f845909ae16846c58df92d22209c9c1970c89af027c1278e9308b23744098802101fa058c2ea9501000a128c1e18ef71c9e361c6f98595008e3bec78184cd0c42180c77f81e507563aaa22cc09f0262008407e816301e6093c749800509460f0c02187210e46013c04b92a525de03ec085813f0bd2022c716860303ae07f422c880d074e0eac77f4459813e093c00298db0baa540474980e9070b0e1472740218baa54041278e93000a027c01080e91ba236b472798db070b0b9474b402181fa058c1278e93000a128c27783e7013e0e146d68d9708b235cc010951088b31754a80824f000a0e146ce8e931b5a03f40b18d33094613bc1f383c3013e010c3908723009e025c95298db25de367c6d1810b0096076409b85e91b560e9cab64385849e027c0218385009e025c97780fb2cf10e1607e8163013e0e142068dbf049e00141e18e930cc219a42f48440881b03fcb3c4385ad5a027a089c3a7118d03f6079824f1d2600141e180430cc219a407e98db26e64d8207ec5d52a025952035c3a7266d01961d59336802720a4422805e800b346c1278edb156e0014032960d002501960028ab7049e346cb0f950f013e17542e9806503d20794035840d070a0ee40ac82f301fa540473d8dc91cf2168c25e907481fb36747278dc51c9a168c07e811282b31754b2395011c7d01ae0028ab700d6001403281e5156e075c0f4838d00c20bcc0ac438dac1a390a0acc5d10baa075413092a52c1a36746a88dc51af254f475e966080d7583471f4065800a2adc1278d1b2c3e027cb248db92c1a0194030809f1c7e0bcc4128dde80273c340f28e50800b001440c8ee70026027c1278d1b2c3e3bcc0748f0d2cbe36c401c801f0c19004e002824f1a36587ca87809f0ba23c240098d6500d64b0c26b8dd72ace5902035cab7002600146b2824f1a36587ca87838f013e093c68d961f1e123bcc074965f2c82559c7558dd702f259b2009c09f049e346cb0f80051de603a455b950f0ba61034b2f9641070a0ee41c78eab02ca59b2002cab7049e346cb0f809f000a58842d1801301ce0d7c73d4013813e00142d18ab7049e346cb0f950f10320e3c09c81590072201c035882911562324755966d002605946b040139dca5b84ab380131ba60e3417996b086a70d4c0564159813e00141278d1b2c3e5902002cab7049e346cb0f950f10320e3c04f8139000a0f9c462815908b24e620accd1b049e587ca878819000a0f9c46285d3070a01d455b809f008605a42ab856302b25a3c6d388d9154e0cdc4ef48d9871e59fa462c24f2c3e027c6e896392c95001668d824f2c3e543c46c8819000918364238195013d116601c80371a8d0e3e71682f32c65001604f8139049e587c021838f118a232422c88b5117220ac9c384f90c1a00146d580392d2201ac6f880472c6609f46c240059126007c002838b0bfe2a542a98a169193027c09c824f2c3e3b9402684b9097a3bec6e981791be63aac6d648c5849e587c04f85d501d2039cb258e7b2a0205a46d68e4f05ce3aca1c7c13909ea231445088c901d2039c6e88ee51cf60e3c9529650919313d44648edf2d023b9240cc819049d236604f8139049e346cb0f85d10ba63bfcb2480e911b20ee49618385096a0f9c76f48d9813e04e41278d1b2c3e592446c8d6d1dfe03a4a878eed009a00dc9cc48d99dda013404f824f1a36587c77f80e92c9204e4a878db90072236255bc24f1a36587ca87809f0ba6389c7298ab71bd63c3477f8d6d2c9203a42068db9070a00e41dc8eed009a23662f6880711b220a415396911bfd37ae1278d1b1ca62adc04f8e272c3e543c2e98df71d363a5c6ab8da30b4603a42068039070a0ee474a804d0bda201c25e88291b965a441538dea9bef346c1278e53156e1c543868789013e389cb0f950f0aae3b649b48ef31b6235940748165101a03fc6fb53698ec2203c2d196411ac205a41718eb29db3093c2e987210e1a346ca7e83850772587c38a8789013e01347738ee50b464da2755c0ff1019394e72981e903d6079473795351c89394e75081e703c63a1ca9a8e52956f2adc04f80e1049e346cb0f950f1d565a3c6dc4eab849e346cb0f8eab156e027c07080371c4e543c76c96bb1d293aae55b87150e1a1e2468d8eab26d236c2a22c04d1b553aae55b809f0e2a1c343c48e27049e346cb0f950f1db23aac9b4c7610aae203a755ceab1dcd3b662e983b91db12ade04f8e27049e346cb0f950f0ba23c24b249641156e3a6c0f58eab1dce4b0c26b95671bad3aae0f5809f01c200dc2ea804d003e201c40b88292dc20b940068e512d9202aa55bc09f049e346cb0f96492c823c2407080371c4e543c02185a31d2e07ac55b8eab1dca013440388290cc219a4b668dd300a209f42204eab813e093c2e892c309ae559c6e94ab7813e093c68d961f1e120384054966d12aa3b9421b8eaa92ab03fcb5c495383fe4cf20f8c6610cd617442ea81f103aa4aac07b94448c1b01144aa85ff0c1a254c0354955808a) (ReplayFast.packedGroup 6 0x13bc3348419013e007c09883e70786010c05d92ab02b23aaca5382d71bd20a9c6e442678522099c00281410cc2196401080b10dd603f412784a309de19a420c809f003e04c41f383c3008617441c280bb25563874b2282d709f64b0c73c4385803e093c00284a30786027c78a8eed099a17a440c42d780720ed435f845f116a20acb46429184ce00140a086610cb2008405886eb049e128c277866908320f0c02185d11cf63bfc0f480bb25563994025829107563b9496184fb1c390a4604f824f000a128c07e865909de19a420c801f02623aaca538df3054e374a133c0050efe3c0c2e8824f000a13fc961865909461dfc28481410cc2008405886eb09de19a420c83c300863a3c68380bb25563bba058c005049e02c43c0966a816303f412780050786174405886330c6e13fc0eb81f925860a4404f801f2d1e0e9c1334291870a007a058c021049e00141e186610cb2174435d86ed0ef618e403980b084cf007c72682e51d2906fe07e809f032b007c098819481fb008404f80e901ce39ea058c09f003e04c4010824f000a128c27783e70162211c45a84571cf603160738194816319641278005094613bc3348419013e007c09880430cc220ac06080b1088103064158659049e001425184ef0cd2106404f801f0262010c33084cd088602c604b96c725dd007e010824f000a128c27783e70786027c2e88db31b42039c00f92c3099a17a427f8db51b2a165409580b10c661aec2328dad0326364c22b40b1849e00142e8801f258613fc27d809f094636cc2668db50b2a203c01084ef0cc219646dc97bf106d007e1278005094613bc1f3809f004236840738dab003e36b41d38db30b4202c422f88b91096017a058c021000a36842e886bb0d7e36ec7308db8803f027c010824f000a368407384a309de0f9c2ea8e931a8e007c6dc962f1b4604dc0608195108a4dec0588221044e0b5c6ce40c1849e001404f84a31d26351cb178da3026e03046b98db30b2a10ac6da40c1813e008412780051b42039c25184ef07ce4aecb60401f849e00147498d47013e128c0108da101ce13bc1f383c30086007c6d1814103e203046cf80f1018a35ca00fc3ab0042093c0028da103d23a4c6a38037013e128c02680e71b6613bc1f38137003e4e6440b85952d8236d42158d7281830eac010824f000a36840f48e931a8e027c251804d01ce13bc1f38043028203046b9804f26be07dc6ce8227249605b4095827d1b29030612780050786050402192ab1b3e178c6a384a30042368427783e70cc219ac2e880c12d82099c14888171362214c04581bf03ee06646ce4021849e001425184ef0786010c33486590042106407b8ee1082a36e407e8dab08b207ac0ef8da32d3a367a07ec021049e001420a8d470cb2128c277866908320f9c21380fc88b3027c20a824f000a135c6d181370042351c07080370786196425184ef0cd210647708db908b20134c4344d7813e00841278005082a351c07080370786196425184ef0cd210647708db901ee0f9c02198db26c235cc028804500aa5b046ca8dab102e04acaa84415849e0014010809f082a038406d8d4531b654d46ab82e51aa1105620a84d7013d105622c8659049e001425184ef0cd2008420c85d1104e205420a8d5f0c074b0c232846309fe387220ac827102a183404f81310c06093c00283c30cb2128c27786690042106477083e700862094b6080ad011a001c006880d118a5c3c20a80510bd24bbc0848df0882b10542138d74918b00144628d85099a3632462c42708563baa413c603049e00141e18659094613bc334802108323b841f3809f008635b441296c11bfe363c027842b04fa206678c970f1bbd2056026809f026219641278005094613bc3348021083203dc1f383c300860eac30694a7101a00340568d492a6a01446a8936105ca355a306c659049e001425184ef0cd2008420c80f70786010c0f581e503be18346ab969d1aa5183612780050786196425184ef0cd2008420c8ee107ce027cb6094bd04422bfc71f92a51af1180e12780050786196425184ef0cd2008420c8ee107ce027c6d98d671e2a183409880e11dd201341d586032d8202b4a5e8d8b001a0884952880d15fe38fa301c24f000a128c010809f1ace03846d984d78262205422cc021049e001425184ef07ce027c22c84d71ace03843068ee90c0620646fc460d849e001425180211ace1964277866908320f9c21396a71b15180e04f824f000a128c01084d71ace03841e1865909de19a420c8ee11e2a1164098803907ce0eac3018d8b2d82205c9bd882b003e6544b6681eb1cce37641798e9c8c07093c00284a30786196427786690042106477084d71e2a359c22c809f0086013c952827d1cce582c6ec44d7849e00141e18659094613bc334802108323b8404f80430b2a135c0278427254a54d471f8603085609f478c8eeb07565c0a301c24f000a0f0c32c84a309de19a401084191dc2135c95295351c7e109c04f859508b204c42158f191bf635a477580e10756255226bc60309ae1832412c0e110335a44310d4eb2d5d18361278005094600840b64603813e165422c824f000a128c277866900420f9c1e186611b1a35a4b608817088e20ac2f496cd1bb5135e22c824f000a0f0c32c84a309de19a401084191dc203dc04f8043099a)) (q (ReplayFast.packedGroup 6 0x16c79b4097812e08840238f8b0096414c143823b20ad016e04b822104fa011c7c580cd00ae017402d840b02d241ec84190451faa1684b47409784fa03340238f8b05ae3cdc076809704a60a9c05f42d7808e3e2c0259053050e415c130800700b656e2148c3bb077241ec1fa907284fb012c82980471f160a1c82b8261000e016c834829104fa56e479b427d8096414c0238f8b050e415c14880cd054e5524128827d209d0a9e025905303a65d5c066804d0d2a262c97989788523012c8298221044a57cc827427d85ce3f52133c5d7049741cc123c3b92dd5057e213907a819b011c7c5815f019a091c0238f8b10da37746ed8236848f011c7c5815f01de415c83780f120f603b479b80810096414c4368ddb0cce19c40d0923d03aa17bc84386eb047226d4579834f13e64abc4be823babe6089c827415f808e3e2c025905310da011411d8427086241ec12585ef073e421c11c824704ce26d44ab8a5528ea1d1c49889f302be060a133c2470096414c4368ddd008e3e2c6ed823b046e092c1cd85ef0872109c37586e720de012c829886d0be2011c7c580a106be011417f95f12ec6253c1a78950848f21b40238f8b1bba012c829823b0496376c11b81a104ce57fc1cd85f1048e0284022895d01165d8cb94423984721afc82b42678096414c0e5824b90da012c829823b1bba011c7c58ddb046e068421c842720f601340ea81ef03e657fc82b86eb210e1afc56792f315e5091e044839503a908ee0238f8b0096414c4368ddd1bb60a2c11b42398d76012c82980471f160a1c0f780ef058e08e4831835f211108e60238f8b10da37746ed8247046e08ec11c8266848f092c1238267a0d20b84827424f85aa042a124c7570af106fe17290188163183c34e867f0e7e4cbc4a496d127fa3bc4ae4409f813e00141ba87210e1a5e2404f80190e421c8c2ea810b016236646bb80dd1c1a540470280fd02d258ea07ec00506ea1c8438684b0816300fc2ea85d31b05027e04f80b101ca006471140b1813e038c06c80191aee3834215842700320084952964f1c6a38846e0800506ea1c5439085d11c62139425f8cb52a6a580a04fc0191a990236a9a96548033018c07080db0032027cb258d4500424a946b68d53084e357c2f1808d1a9200142138d5f06d610ac6a38d69097e111448e408d81c2027c00c964b004235b406d8d45254a354c2138d5f0bc602c4027827d011902c600285d100822ad42eb8d50811b038404f8d4b0032036c6a292a51aa6592c0108d6d084e357c2f1804f000a17440b582431aa2175c0468ab5023e4bba046c09f01c2006406d8d45254a354c6a88199000a592c0108d6d1a8e03fc2138d5f06d6015c01e808d002a22acb11409f81d2175400c9501013e393c6e8800506ea092475982e71b59027e00280db013e03f46c2836b003200846c785d52a0235e42eb803f00c6035c0588051032a0f1c09f808b06fa07bc44a8d7b1142588a0cac00506ea0cba058c0db1b0a02c403a930102fd02c606d8d75000a0dac00c80211b1e175c03180b11b1212f4b5b40b181b6001400c806101ae02c46bd96230bc622a442a953e8163014c05840fd8032036c04f80d70e2a1c8418083bb084a03f40ca84df0b6e556c3728d90832b00141dd83750e421c342f484ae81fb015400283750e421c3407e85e9095103f601f87150e42137c058d3612c31027e04f870d02ca00141ba87210961027e04b804f007e4bbc215811f030500861e48ee0803f165402f401981ce03a406b87210e4635f47318e7b009e025c01f92ef0032043c00f959d1d05007e0738e631afa03a473d80d70032013c01f809725de03ec00f842b1d09007e2ca805f108620ccb1a84b5097e0c0473c40199b4237241538de90032004cb4840199b9210ac74282a71bd2013c01f809725de3684002866b0cb216642ca8e7f1d063a241e3813f0bd2102405880191cf25524743816925663964b489623114e20b2002c24f013e00840028e631d2603f2002c09f003e04c4002818a82b307a40f581e5071a39ba058c5d105210016422824f000a007c04f88292d2202c425184ef07ce0304b6681591d2606541538dd30b4237620cac0b1049e0014251809f1be616846fc41598162093c00284a3013e359c6a58d490b2a05e46b440b1813e007c09880390042093c00284a309de0f9c0588e931cc605640df8195108a211c0608d551d9a357a0cac09f049e02c474980211cc606520dfc1590162093c00284a309de17443014159813e093c0588e930042398c00f8131037e0564133969a85231b7c7304267813e093c00284a30042398c00f84ef07ce03046ab82e52c5635420acc09f049e001425180b11d260084731801f026213bc1f38158837f027c1278005094602c474980211cc6007c09884ef07ce58bc0accd6d2d3603069bd882906a502c6010824f000a128c27786690cb2106407e80b102b2030477f8e8704ce079c75040c182b20084060829103d607a473740c1876a0eac0df8ee5108e0154060429181fa007cb47809e82b3196405880fd049e001425184ef0cd2106414882d702b2099e1c2804d074e099a16bc021000a093c330866b0ba217540eb96472c0e0a4c0ea4267813e007c0988eab294e37fc1538dde82b30a4413383a7009a00140a08659004202c407e824f0946) (q (ReplayFast.packedGroup 6 0x19fc197438d8082458c81c855f004a01e4021807d071a2b042b084ab09ce14541ff9910871b009439f8679065f1cac17382e5285d0096020807b00fa16b41c68b01004a2bc43f1832f146e2b1c31e872d0c02157c58488b90fea40e48b182e705ca549c9e348b9807e010c45ac553198d20ce03c804300fa22e22afc079007e010c03e873b0abe4fcc25584b10822122c2de8514865f16b41c68b01065e2b1c03d807d004a18f439d8af10fc600fc02080432a9e2b744198989035a63047fd915105c63d5c1f38077008201f422283f5069611f489e483384fa0cba300c5ad071a2c043a0954f15b90cbe2d6802515e20e345808b090e561f8c03d807d0c022a3c1e7853f1a2e24e449988e7263a0cbc31e954f15ba1a6cbae47e380f201dc03d807d0c1e4d8a197c5ad071a2c04395807900ee010c03d807d02be148c23f86fd065d18062d68025071a2c0457883e700ee01ec03e8ac70c7a183c2b88aaf08fa1fd4226922c804b16b435688330e762c243008025146e1f8c29f8a8e804b14e401288b527722a3c29e8aae906716b41c68833146e158403c804300fa12ac25893b92b1d22e6255958f096120ce2d688b916121f9c1c6882b80f2010c03e8833091620aa419c043106522e62d687e3151e14fc300c5ad071a2b1cb0b94ab12763bc4a6785fb2a9e180245ac54915ca4aa23f1c5710fc522a6454914d22ba0fd42d891569153010402183f907ee453c2d8914a912b00fc02080431ea63d3c7aa83f30b623d4241bc48d00861cec41b47e3871a1ec62a6863780f2010c03e988f09550e3602187391cae16b403c807700f601f49b185ad112a28dc54784ef155e1ec4578844d0cf601dc03e847d00865a0c533941111a63bc446884810f2a1cd41c685db299e2624106993b00f601f456e86372ebe0b7c81547b18b5a2a3c021968314ce13bc5578895146e504446a893d11a63bc4468853b0ea212043ca8739004a585c9da94ab158e2b745848735299e5d7c3cc87e30d1617ec16487b12ac21e0a44ac043007e5eb42d68ac7151e13bc44a8b09155e14f41c698d7035a61944c44895807e010c2af8691312120562e493888b5b4a842d697a700f2010c03e8709102921b627587430ecd212e9ce8ab8906f152c25848338ac612c2415c5150ac612aa413d28b282120760218e56903319e43d545ad80861f8494f94090e121c5c34985ad095d205638b87550a2a12ba3eac44d2efd1d5e34294268daf42b417390d28d8b1c9425846938086183638487170961180e2b084108be31a1c3c883cf2f02088cb6f45e98d2a09621c6c5fb2a9e0e322f3c34705ad15e609b9008819b03540664457aa9e2ad21c2c72d2b69057e2b3815f011603541c28439003a159c25484572ee21f542b8940d074211f4371954e88af159c00e84a905325d5c53380d5151e15a4557974508be28dc5788ac70aba19ec1c683a115ba18dc21f881d0d3611242bc97090d8a2c040dc93f4870b057c04583ff08ae135cc32838512d215bc4b545798ea24eec28487390b761e0a2aed54f0c7a13be2ab93ba89af29242b78a728953035435c8293051a19c40e9929088bf035435c846d276e4c9cc9183a0870b057c04583ff08ae0e1406a845f08da1fcc15b95f72659117e0af808b07fe115c1c2845f0eb6553c31e831324bd117e2b380d502be022c1ff8457070a061cb9786832e8a12fc35c801d07424a4421f881d0cba1124b84829303720be4179829924be12a442d885f25aa245422f856f0e8e29dc97a8a7888bf294c5268a590d3a117a25fca090ade2832254c03f00860544964855702ea12ac19984e709521cc425f856f0a7e294c526959314b112fe53b8a810d42179a254c9fb040e4f7222fc6050d890e1606a86b9003a159c1c281d307424a4421f881d07aa0a4c15b847c88b3172447e885927b90e1606a801d0ace5d5cb84828d040619c4106821705324a44afc954f0bf611641a9838512d11166a8e8a4888af035400e85672ee21f541d0954f03a60a343718571281a11f2222c55d0fd6505221cc125030d1056508856b14190ffe09285672b650e3657885fd15b90e164c4856d12d90d4ea67833530390cbea2584ae85af0abcbac42a78aae0a4602184fb095509f61a6820d0d26596a133c05300a21c9438b83048473014c02786710cca0a5a0afc05500a6013c2b380cd8d72207414b40978eba10b202dc04b008e21b48298f8b019a016c04b8f3704ce057c34695f30476413c843824b20ae089c4be89730472175c83d840320e5092e07797d482bf21b4125827d20f6012c8298267019a057caf9904f012e3cdc1fa89671436089c2eb90570db2421a13ec04b20a6099c066815f2be6413c04b8f3710da0eec36e86d72dd6415c8439073044e175c4b9415f808e3e2c436815f04ce025c79b804b20a621b4af9823b209e421c11c8abb1442175c14896eb20e5099e04b8f37019a012c829886d0d2a1a3c11d908704ce0eec148907b04722882133c0cd0d2a011c7c5886d2dd641cc0af886d0096414c066868f0476421c34a80971e6e08e41fa8a20812f03340238f8b0096414c436842720f6025c34a82510d1e413c11d90870472099c55d423b83e60efc2f78636812f21b40238f8b084e41ec066865f0cae37746ed954907ce0ffc841904500b20174b5f405b812e) (ReplayFast.packedGroup 6 0xfc02183d90a9e59ea22fc69d0cf2577a197c84b12e109f63f4834b25f1007603c8077008601ec03e832f0abe20ac2f3801d158206b40af827d0aae2254255427d8082010c2ab88a90955007619785570bce0074394802504fa49a449c88e712763bc439f832f008612ac14884e708be1d8c2b88a730a925f9c4a8445f803a1ca4012827d0abe345c49d8ef10a7e54942f3832f1492247ca67401d84fa1cbc41588b504fa0cbc2a18a890abe0f3c2f38689003a5fcc4fd401d8a862a244628a5f0902009439f801d00f601f410382cb300e2b5c2bd845f0ab922d648a832f0bce09f42af88b524d2245419785430bce24ec77894cf14e522d6012872b0e7e010c68b893911ce22d43b14915865e23142a1855f04fa17ec48a891f31e2152248fc5fb004a14fca928a490c1e63c452949158bf60cbc415827d31e222e2462c043091613ec25748b99582183c57445e7865e179c9ce88c5004a09f441585e7273a261415b832f0fe6157c03d807d0a7e549423689690dde518431c4543808612342a184b08bcf0cbc45c85e7118b15c44b54573891a150c2b9852e917301ec03e863d118a22e42f38970918b61944bd48b9865e010c012855f04fa20ac43188b589ce155c25548638c1e1a74340872d0e7e00fcc8895cb305a15bc496892711f620043608d1707ea297c27d8f7890571f5c19747e78ade4f8213ec32f0aae2af4197829114b2157c012803f00861724340882b15f21cec3f38837096218d4540847f0d3a0f3c736856f10fe251497b852b04fa05144bf8173040e0d144fb482b8abe0cbc1488a59004a1cc42b898ef15011ec61e7853f2881157e197803f0086157c45a8a268abf0cbc2af85ad917228622afc32f007e010c45a872d0b92009439f845709ce13ec2af89251266572c50f939d0fce25949348a2e8abf28240128793248622ec2b88a0d097e120499a934711de043c50e82c929c1115e3968043095614e42a18555141a28bca92867f0f4a282449d848b11ea12bca3085750e122874c9284da865f010c03d807d065e115c2af85ad0bf618f431c939d12ca1ec4517882b095614e44aa482b80f201f443147b1865e157c03d807d08ae16b431e939d12ca17ec508882b0e5a009439f80430e7620dc4198a0d082a14e43d884af09ce23143b147b18e7e11fc2459451141224949a845ad865e157c508845710561cb4012873f00f201dc021807b00fa057caa78a1d0bfe4d1c4a385ad11ce28bc3b193510e76139c7528a088abf157c3d885fb08ae20ac2ff891500f2010c03e84ab0c6e1454a698a76922b20ac22b87b10bfe17ec2af954f0a9a29da464c0492831231e01f80431f02484c1fa922c8f631ec42af802510561cfc22b807900ee01ec03e815f118e24549ce891f268e254441b86370a72232456b897712ab06b4c6b495194ee23260e988c8923f247c46c896a923f16b441b88d91309245603d807900ee01f40af802510561cfc22b87bb0c7a29e4aa788372aea2ba42d693468f63157c3d88a6c8b5b1cb40218947128a239c400876328ce139c29c84aa8abf01e403e84571056157c2d6851509ce1cb4012873f122a1d8c496892511ea490c48f93191535247e01293471212247c498c567019b0e1c0dc80cc922b17ec2ff94d3153516b6396802500f201dc021807b00fa12ac29c85ad280654944998a4324864c6454d815f268d16b60128043095614e41e7873f15521cec257847f0e4a122c521856f2882514435089252e4e2a6a2afc55f08ae20ac39680250e7e010c03d807d0b5a17ec31c88c50ec61d942738307122a5d842574915804a1cfc3929726918b115ca24892c90c74c6428a45ad8abe009422b882b0ad6231c43185ad30c223544a593472a9e00943dd88c48b5b009422b87bb0902553c2d688d9268e2316462957491b351244a445ad9056115c01287bb0bfe23142d64217842e64ea462c07b00fa18e4c2c8ad68abf009422b882b0ad6231c43188c5273a157c4c248c981aa5fd2462c8c512f5231e340869d0c1e1134abb9826918b09f45744863804a15acb5e8927105614eca34845728be051423f802525c64d1c415872d27fe1cfc03c804300fa626c28a8a4d322e12ba415c457065e00944078a270abe2be42a0873128ce24cc92187b1150215ac9ff934714b24c6456946018dfa4cba22bcabd152e1804197802500f601f450c882b08ae18e443189eb1581218e39594871272239c9a89319149120ae50c87bb00ee01ec03e863d157211f434e867b089a48b436087f5121620dc9218a730fc715acc1346018bf6115e54b8abd065e286422b8ac10abf1cec4154457a90e24cc921807900ee01ec03e815f004a4d1c22b432f804a1eec01f80430abe0cbcbd687f4865f00942af832f0bf60e343f18ac10c1e180457447e3804a0cbc1c685fb0fc62a5c3078601153d1f8e01283ff065d1806346886287ff0e342fd87bb007e010cbd683ff0a9214f4a9285ad14922ae4a698605156916b62fd860f0bfe294ca6995748a9329e43078a7287ff152431b438d8bf6157c03c803f008601f44078abd15f21cc4bd6993315a6534c52c8515284212ac2a48a80865f00fc02197ad00f601f431e855f00f2010c197880f15f2158425592390a2a14f49388a80865f010403d807d0c7a458c81c855f004a1cfc1c68ae91572)))) (q (q (ReplayFast.packedGroup 6 0x104425584e70f421eec03c807b05221ce43fa85150c7a12d41f6923b24261094451921a87db057400d807900ee01ec03e838d07fe64449b54291808600fc208844902ba006c33c883309625a0c24683ed312e17ec14843ed80361aec486890b1002490c59788b51486639c51e4291808612c4246815d10665a0c00d803f08220f5420d86950cae010434984ab05220fb439885fd07e217cc21284271eaa45748a7953b1f390fb603b86bb003a01ec1638041152e29cc4d589710a7a0a74893429180ee006c35d801d00f60b1c01f829107da2a5c53989ab12e214f414e8f6087db006c01f80430e6217f42eb83f11eda10942f942918036010c14887310bfa175c1f885f3084a0fb481043f195362934a108a7687db010c908877f05ca46e2148c01b0d3a2a5c5248a7312e21d1c11588fe82bb00fc0218557198e010c2ab84ab09ce05741488543118a0fc49dd801b144e644450c429182ba1ce41488553094a289c22b8a18852315c439c872902ba006c01f8041008612ac14884e707da650419983f1097e289c57292692bde25fa25fd9110b590fc601f8043198e12fa1f6c01b127224cc473924307da1cfcae584d7304d0fb600d869d14b221fc540415d803605741f68729328260f4199853910950fb60ae801b0d3a00fc2a183ed0f620fc4ca0983d066634221f8c72b09de2a021f6c543118a28f4153c7331a2d0576153857102b90a9e277855700361a743d8807b0d7601f431e87a1008612ac14884e714b2218c524415d92664a5400e899f12f24c544ed401b82ba1ccc00e89b300360a9c54f940512664a544bc931513e10a9e0ae83ed054e294a1f6c01d02ba26cc352801b0f6215c453c417386761a142e481ad02e632fc1f694ab12764ef44c8891087db0fb41fc92cd0ca905ce19d868511c623b444f88fd10be24e411a83f12955057639989650036007402187a7129e257c4d5833b24d224ec77894cf0bf605744cf87e713325a0ca6989b92fce26b20aec03f0a9a057419f8172929f259439987a70036253c4b889f3142e25144008d170fda25ac4be896c942f1a94c3e8969262621fc4b549f38d4a1a14c3e89690fce1be44b5857112d9253e4b287330f4e006c3428043129e0cec4f9873f0e8e2af4b418a4893e71a94aef987d2626135a4a7c33b040a1a9400d8793278e4b1449d8ef1129e0fbc65f494fa78e24ec9de801b040a1a140d682348f4f006c342894f0f4e258c4f989e68f4f0cdc3d349f38b921a943428793040a49a449d8ef1277a244419d81ad197e26461f78234929f006c342801d006a253c4af89ab132225cc19d9269035a081c165893b12723bc49de887111ce32fca67822f323a59bc177837703d604cc616887a93bf1cfc3b34973803a010c39f874713725a0c4cc4965807e01041a389168df31d1c2b695de8037007401f804100361be4bd7899512ca277c1a7897293bf286433f801d132a00fc020971112e7244c4e7485d8d4e34f237cc01b143e25ec55c867f0b9225ca2b9c20b25f514de19c86f88037006c3998687003a15cc4d992690c6a1a9442e893306765b444f892430a6e29e4c3e887f14a515ce399833b0d0e1e4c00e89df10ce289c4ca8a1908ae1a9410284fb2da24b1425f83cd0ae5277e19d8687003a5ebc51389950d4a2174b6889cf26261052433c5532771006e399801d0086006c4d992692d061a943a883131266294c92f92430e8e2a7c2b687be80371e8400e801b00f61fbc036868d132a1ce442e94d7139e075443349b1867e53524bec3330a8d25e61a794c892e700744d986a50f2600fc021927f0d2a27c4105834f29920cdc63b88850a7224441e6841a8a8f00fc2a3817492cf1fbc036495d86865d624abd32f12a34b64c1e491f87de2442481c1532f1922a615b87ef1dc520ae7f490290b4640ba3c6c12505f517a64a488fb312d15269de93dc85af1124c4b415f8d3a1b0a012d31513f5007600e8025008620acb41873905ae297c3a3815f1292251447d88010a921e3455488a9130a08349ce8ae90d3a19dc2f485fb0bfa553c56b45e9807e010436086c3089a0a642f48a2e91532524778801d299e17ecaa78ad70bfa34bc574454985ae2b020afc07b00f201dc03e815f003a00949a387bf15ae1a749da8ae885af240c16b432f8e661e9216bc549065e19e4021801d2d06152445482d7122b1ccc9e249038a92007402196830cfe22a49e382d786665b6c16b833712c522a603d807900ee01f40af8025127624cc47d9243268e22a4481869d165e25a4106934c920700749da97d912f522a60128977149a4e745978acc8a93007439c80432d061d4403d807900ee01f40af8025007e1a1c48a891f268e29343a38b2f0e6649a419d87bf159a24ec49e864d2f5a3bc49de8803156a287465f94cf035a4ffc2fd8235115215241fa848d12062a6a48ac01d00f601e403b807d02be00949da954f0bf6245448fc945100249a248acf07116b2ae45978a4891530074012869d0d4229e49da8a768aab15549dd48958092529a425c03f02e91e3600e802500865a0c39c93bb0f1a150c29c85530aaa1c5ca338a8914be28bc1e794410d3a1a845748ad70c4a1522415cc1300391fb639894048abb1574521856b1479179e3f787828abf0514c4f455d8ada15bc53645498e7214243f6878287b3) (q (ReplayFast.packedGroup 6 0x631c4bd40258036631c01a84bf003a01dc03d82c7004a25c4c8f8962804b01ec01a807d0ebe18f425f802513ce0d3cb9640258082183c0d691288037006c19e8025006a2ba425f86a50f761e4c00e8077008201ec22c8af90e7e1cbc26b8985058e081433e8e4122563fb41a087f5224616b416e890f121a242c2a3891b248e490c544851b304d135e00d845915f20cf401a8ae90caa12fa22cc33d004a00d400e8077007e010403d8459058e13bc19984d72eb6150c7fe44ef897e01dc01a801d00f6116416384ef00362ba45608677067a1a943a8927f13f6082c1a689210e8a221456b86b1293113be00d863689af01dc01a801d00f61164163833d007e010419982e32eb6150c189855488b30cf401284bf00823fb41a0912305c60c4c89043418082006c892834f09dd0cf600d803515d20cf425f4025803600d457484bf004a0cf614c8458804b006c25f84d7130a00941058602804b006c01a8ae90682135c4c28ac10cee0094021833d0aba242c0af85d720460b9c17291d306b246ea2aec025097e1a9400d831324fe27ec1a787c105c2155219ec01b006a2ba426b8985158219dc01284bf0d4a010402190012eb26334173833d0d8627ec485834f0f81135e00d81ad15810d06012801b097e00fc57c873f0d263d941a08985045615748c6434180362be4bac84d706811a4e00d803515d212fc00e807700f619541634025803600d457484bf003a01dc01f804100f6009414c82c706ba5d6c2a18af90cab2b0400d95950c6f0d3c301d27f13f5150e00d803515d212fc352803f00861fc45548ac10a8619dc48586c70892113451784178d2a105a012c01b006a2ba425f802508b30a741ff8984804b006c01a8ae9097e116457c85ad1216490cafe834f004916b62d6801b006a2ba425f86a511721b0a2d6c01b006a2ba433d867d145e2614bac821109ae27ea22cc01b0fe211645544543803600d457484bf0d4a490c4308c0314be00941898125069e34549694459803600d457484bf0d4a00fc021968314be300c4a488fb158219dc3638449089a180c5174341867a27ea01ac4bf003600d42a1845906822be439f855d869a13be19f89fa868300d400d84bf068208143528793007e01040218ac10fde172434181ad00da3d648a9868d145e0fbc1fc881122c25a0c277854d11aa297c55488f71511116601a801b0a860d04020845915821fbc9d94459803600d425f84590a8700d41a083330036150a01ac035068200fc3f4855d0b5a089c1a58f688b5b0d0401a87e90ae71574020834b228d157601f804127e11556020913705ce403201ac035066661a400d803506660d042a1c33507e227ea01ac01b13d600d4560445995f21cfc1a68024806b006c4f58959097e0d0410286a50f2600fc01a80410d0606b49ee845910b6227c65f94cf0762150c2aa912b1ffa3d641ac9137217e04cc0f598948aab006c4ac803f006a01043f7835b06ba2be489090ab1e96185c18598948a870f3401f80410086451c8918f4d0dca1b6c1f78417145d0d061a0801b13d600fc020891713090d0600d8341130a1a3c2a1896715f1150e00d803f0082135c48989fa89af1cfc19984bf069b0b2ca9b4341869a1a2c19984bf0d4a1fa41a08963069e082c16589212a6e221439f874510ca25fc9d78976897f007425f89b300362704c34801d00360d2c4e044bf803a006c4e089ab097e06b426b44bf92e61aec00d801d138201dc01f8041008601f425f83332b8e26542a18f2b1fe63ff41fa83f91fea3fdc2dd847c8a87007419995c7132a20dc4cf89ab0e6a172402182e305ba56444dc96830aaa266442089a4897f007400d84bf1381135ec63895e897f007401f804100860d2cae38f4d227626541fc8563228106fe17081be88af1cdc3f287b2882b0cdc14843ff868e5d621f8c03f02a205aa108c03f0082084419e95ee871b0d1c1634291869e15ca0aec34704a9006e00d801d008605741c683f11266490c14889951422300c5049683144e57f41a7987d139d0a462b0829087e30e34148853928ce158450c438d871a0ffc1f8893b290e1fb455e43f180ee01f40ae801b0d760f9c23e803f071a11343d087bb07fe1fd47ba804324160fbc02091591e021a74148853907e219e43c9801d11f6244436086c70bae2af44d582632bf90ffe1c6801b0d3a0a4429c83f11806113433c801d00865a0c4cc8733307a24ec49988fb252a1b1c4bc829d13aa49fc4b443f1889a19e400e8949128a23ec40086c70fda1eac14c83332eb226ac14e8970871b057400d869d0f76010c1c689410e725a0c52187b1103a29b21c6c15d003a2694148853900361cacc1e8933248657f41a7931513c10a460ae801b0d761e843dd807900ee01ec03e829107ce11f41c687f50c7a231c1ff83f1101d0ffe2a0844d24510e3614880430956139c0ae801b0e725a0c258848d0aba0e345978a430faa28f21c6c94b25c6200cabc8a6c85230574021829114220e3439c9683096228242468a0d07db1ccca10438d82ba0a4400d8833144e1ca450c80b10c6e1052148c15d00361a7435d87a10f7601e403b803f008601ec03e841108920a442b3940d0aba5a0c3fa88330c7a1ca41f6838d07fe0fc6307936a87db19e402086c12072458c48682e710026502148c07d00361aec0ae8043007e) (ReplayFast.packedGroup 6 0x26aa2eec037007600f42fd8abf0d0617749d68234938f19e4a7c8c0293571ccc4d541f18cfa07c24e0c3cf288108c601d803d0cfe08c24cfc6a110fd23a633f899f11d126e607982c68b8b1fc43a883130f0e1c443c58ee32e5202942e249b38f020da24d6c7f10a124dfa4d5c03b00720cdcc0d49a5807600f439a85de933f3c4401d803d04631cc42ef41f1806e00ec118401b803607c24ccc01b26bd265600d8b809323006c93c4989803651d2378c01b0de1261600d98d092ff006ca58497d80365cf24bdc01b2ec525de00d973e8933006c24c44978036125a4b9c01b271925c600d936092db006cb0040a5803602924b5c01b28c525a600d94f292cf006c942496580364fa24b1c01b2825257e00d93e292bb006c9f5495980364e4a4a7c01b26b5250600d930a87af006c1eb491f80364c32489c01b25dd240e00d92aa91db006c9534033803600ca045c01b011523a63989356918f046c0c348c5b21a650245cc01b078e4d5245ac3b31bc101ae026806a8183038406041738f2205ca453c79125891f1e3a387c6913315ac4f648898e6660fa3eac7310fa90fa629d83e886a7081c1a948678e6659ba431c5d5191d2186352888890970f54c96483b8d72642241bc72b2b251a56396869490670e94b5a40d387c2034a125c2870495125624a983890431254571405b8092016a40ec2b303920a323f6c68d2b851f563c8949083231e540c847cf8e8a601a3d9c7952cf91e9e39a88e88f3f1cb4c16474b8e665c1239bc73f2e391a5639f971e815b15acaee403fae16166c9c2400f87ea226440b80ad000e003c01f406b81d201aa1ffc3f507fd086e400888105965604322832082c30abc1b0415580361ce40aa816102a21e7c10d930c8d271d64bc14655809e01542d697d68c6f0154028874f09fe180e24584e08b5b195c32e84408ae73d1488283f521f51576029804f00a20bec1af828c887716748834433887610ca008c26503b600422aac01b2ec6138a18cc01b063115267b38f810ec23dea1c4c821114e030c00783888a8f0dac1d2837c8a8700dc06c87fe862b0c54a984351822220ec1a8451b8ea21e22277c48b0e9e4b7226bc2fb29860bfa25fc73f0e8a33aa22cc7390959105e1e38d5c87ff0384b5743f1875a0ed490243eb8e8613acae543e9889a50442b4931d11b6618a1ecc67d040a0a741174341866a081c16581ad0e6a1a0c49d893912663bc49de8871252a32fc117991d2cde0bbc19283b103ce04cc7554211825e04b48e140b78d2a084c05b825881a7086406980a680fb006c045936103fa1e1203dc01b01ee02949b087848087006c02893a88083189c373403f807a0fd41d6943c804b0a749e1401d8e6660f200dc041004a006caff8b0915e2084450196d3003657fc0208af1003a271c01f8989053a0844501820b004a2c2419b893b277a4f74563403f807e0a641ff403f803657fc1088a0300822bc400d8025161219e419b8043004a006c5848733007e1eb403cc53900ef0d1c0ba404380360f645578341146e00744e3820b127623ec012801b161219e43c8801d138e1a7c03c8077007e010c03d807d0d8e1b0c9b192df0c1e0fac1f48b010fe23dba1a0c03f0086118c1a043d9804a006c5848679003a271c34f803f0086560449d88fb0d8e11242268a3706830f5420b421180360104aff8af1004a2c2433c8733003a271c34f83d906822abc1f88989042228dca02844d2dc50fc6012801b161200744e39719158d0f6600d801d138e0a6414e895d13110d06012801b2bfe2c2400e89c700f201dc01f804300f601f41a08a3708c6084420889890a720cec10294ab2e2e4d8a1a0d5ff067e49fc00d804115e2009458486790f2200744e3869f00ee00fc021807b058e262419d820524d239c48c48f5d123e24ea19ec6b50e961f3a036c4810a510106020833f003601b4be88ac680db5f4403680410666006c501834713120cf4547854d12050cf6105802500362c2433f87912f5e28dc29f993d02e60d0463b406d80360074be889c680830f6401287ef00da197c01f8041122e009400d97d129aa2c244c48a030e660cf21ecc01b07b25f4458043d9afa24c5401f8041122e006c4c4872f14060cf6165801b003a271c102802516120cec3438791007e01040218ac7035a44ec7a6833d146e05cc1fc87ad30860d0649d826b0a910cf6012801b16120104433856107b22abc8a0853d151d0096ca1802485bb1cd4a5d41bf8e862102012c34b00362b1ca0d87e516021cb43f48af10c1e19dc00e89c70d3e01ec03e863d004a262419e829906be1b0c487889f0bb600d60df91b305ce402a012c01d00ee010403d8221053a06b416391288037006cc63801b004a00d44bf87e5068249d201ac4bf006a0fc400d802505ba0a740d686350fca15ca1f8c077006a007403d82c7004a006c02083f112fe1f94895900105ca0c4c8c343f1897e00d400d802505ba01dc00e807b058e01040d6912b0fca0d04891833507e227da1a0c34b00350b7603b801d00f60b1c0208ab912e22af414e87e522560b741a5918c85bb00fc11582e71e59009601297bd0035009603d803500fa006c3af863d0e7e12fc02082dd004a0a6414e833d12e2258c396860f069e0d34b8e82e105c63fea19ec3492eb10b7639f801b006a12fc4f8834d066a))) (q (ReplayFast.packedGroup 6 0x4ac0c58843108a2284414838b2d9a0dac80f411194c632946308cb10ad6618446a894b0afe4d1c3528cc3052e2efa082c54d0ac64f6c245872508fe15842ab89f113ee1cfc24e84a109161c9423f85610aae153429c88bb020a280c5e194b70221280e35297b90f7e0d3c98a95f8820b1cac39f810491771cac4a2880128ce500c63341118e561cfc24e84a108fe14e408881058ada04143df89332a19044639585610aae153429c8c1d18ca500c0888938898b335414bc1d3052d044647385570a9a1cfc392847f2e4e335416594c4820b22ec395873f09d615b426284c328ae13043df85a70b4a18fc323812b074e03a43d288ef12720414473956b02224d443b3901f107207acb3949f78e561cfc64d8c55290e24e449988e7252a0cac606897905962ecca629727193d27c6395873f0a9a158c9ed848b0e4a11fc2b085570a7254940568c57280624e4499929513e20cac60749f191ce1cac39f897905962ed4a62972719551b2e350869d294117e6b1f96850d9617e24f3c75d0eb64b0a4f2c1fb03ee0952457c0112d111f1633d88fb2eaa24422bfc73f0ad61efa10dc3370435124e249857f2a111ede3258647301512a62b582170f861f1446a94dc893707ac24d445781b24e14a8942978d625c041cd80d5052e086410a897b0066047ca704345869e53c210bc56b12961f0c2b5894b0f8a1edc2c7856b1296115cc7f87bb09520d14aba8747263233242b587b70b1e252c22b98ff0f7612a41a2957529ce18d4352864d0e8e1bfc4438217115e0c8419989e68f6f163c2b5894b08ae63fc3dd84a9068a55d43528747177613962c4883a8953252c49e856b0a7a536a1a2c4e50f6e12a41a2894b0ad6279431294e3321d27963db83450ad6252c9ea87c28f6f12a41a2856b1296115c9a984e531ca2faa272c56b1296531a254c3450ad6252ca7384e508ae34d450187c50d4a12a2272c56b1296539c49e853d13e10d163f4868b09ca15ac4a58457110e1edc19995151e1e15ac4a5888729ce13943e287c30e8e1a2c3db83332a2a63fc1a289e493e72cc4a678c3889cb158c27249f18f861d1c4f844e58ad6252ca71856b1296539c2728539127a27c622b87c30f8a1bcc31f86a50f4a27c2272c5390ad6252cc7f893d13ee280c3e187c50de618fc35287a509ca27cc98c8cc8940715ac4a594e293f71d3442e8625070e1e0c27384c093ef15ac4a594e30ad6252c3e28539129624f42b5863f13ee53643e149f78ad6252c22b8cc331ca4f3a4f9c6a50c4a4d4cc8749f1895234d24f3c7e5253927964f289e6915f22bc5cc49e5a76a27924f3c6a5171e2e6c9a98b9893cb4c6460b48afa6323052272cbbf26a62fc2254cccd26322fd222bc6a118610d261e78d170a7e575a016c56713b615ac2b48567005a3314570812503460d24187831101160e4c27e95ba869304943ae8ae125b61c94272839913cd068e0658186816f07b4bbe402d8eb612a42b585690ace1ac441d802d072a0e6c0d18ccb0d3e02dc631844d0cf627945ab927f1836082c1a48cd108ae17d42fd86c125ce560222bc75b0d625e0c4f681d10396022c0658187030a047c0a78032869315a42b58b5724fe306c3ad86b12f06159c1cd89ed072a2564631867b089a0f3c29d8a6514d2163c28b834908ae333c4f888af121a1b04307937c915f0f3c29d879525ee22bc92398c90e0217342e7852901223b5c0a3978e93e31e54363890d25ee491c3808e751ce20c7c29449e58ace20ec34f8205053a19ec22683cf0ad2163c3ca85170d8e243492385c926f90b46065808a816f12a42b3856b107615a40d18ccb005a0e6c1ca86b110961d6cbc189ed01160c3c0e585f505fa17ec0fe81f912f60b4405b8cbd18362d5c14e8352834700b41cd83950eb61ac4bc1843103464eac42580d113ca022a0d1c431005a0e6c1ca875b0d625e0c0d189e1011627b608c972913cf06244bd49e188e258b2475c09b017d10c60e586292f6d084e10980b3083f053c9e541a3805a1d6c35897830862068c76a81d11282047c0a6818087c35ca44a741a38eb61ac4bc1802d07360f844bd8431083e19c432e883b18c614ec1ca85fb0bde32f4947894f0dda0c143f4811f19a225040d198d6805b20ec3ad86b12f065e545b4970127f607cc4f0802d0c4a189c6678cbd316e318c29d83cf11d60f744a0897b023e5eca475d8b718c61a0439685fb27f6111c21e80cb0892022c475811906ea0dcc019897b2f6500b64f097950d625c040f993fb0eb65e0c01683d5109610f41e4808b2e52565c4bd402d8b1e098441d8ccb0d3e2784bca86b12e0207cc2fd8b690eb65e0c631853b089a19ec4f389ed0cda00b44a049ed887a0f24ab949e799961ca439d95cd19a1278635893fb16d21d6cbc1891e90771d6c3589783107512a62b585690ace27843ad86b12f0612a45e0883ba60e0e7c09281d127f6259427244a98eb61ac4bc1954f247e074c98c839b09520354b84883b0886086405289e592f65ca24f0cbed31ca33124edc6b5247927569618440939f0a74ba049618f2a634a474c0bd2eb651722eec333067e0d1c2ee88e9139e2582474c8e9295624e443889ab13c917761a3833f06960ccc01b803b13f2260c10385dd046a216c44f89a5157d177619986450cfa1a245738a2d0bba616a4e7c7332716) (q (ReplayFast.packedGroup 6 0x450a1f0c67b089a1b221a8c37f0a1a12ba16fc69f11f90b66ae2865f24810b3eba48948854f021ca3941119e9243fc1fa910a81230b7c08880910a9a158c9ed847f0ac214e41a882a718de30a43428733066e0b2c3d68939102a339a153c35105be0b6408880910a9a158c9ed847f0ac214e41f08733054e302c16782cb0c82190cc5e43e186a20b7c16c80910a9a158c9ed848f0e2e11fc2b085570a722acc63d8c350d0a0f3c399833705964f843d68567127224cc4f6975f263a343429486b1028a061406880cb123e4a4c0e894f701160efc2fa437989da13a499c435185b2155c2b180911a32153467d85611932504446882df18a604449ed847f0596205469643438cf61134c57432b8d0a56a4a0842a7a822235449e82a685bf1c9419542d9822202442a6856327b6122c23f85610aae14e46318ca71966334453586850e660b3c60d896b05b2235449e8d1685b30f3c294814525d90b3e39982cb066e1eb449c81911236172c0164267875e0df2088c111091602442ab87250922123c2b08c630a9a329c2b18cd119661a1453586fb0de63084a028567005a24ec2f0815d17821a8c4b0820b0656306a0aed2910ce225040e69708822302442b085570ac615343a18111101e33e464b82671a8104463798091093a11fc38785610aae158c2a685390222326467d8d19282215a44698ef111f64dfc68c87ef258234fc2fd867b089a34b445686c9299e176c0548299171606940ae41118e921bcc048849d091e1c5c23f870f0ac2155c2a68111156631ec66e8d0d27fe0d242b38145258227b4316862b05a20612088c091093a11fc38785610a9a14e4088937e84cf15a461041118de61fbc0888c6f19ea1a14a0292c1089a24ec2fd8ce71de222c447d98d7299e5de436481a516c602a414c815c82231bcc2b48c21146a28e464992c10cf260f42fd8c85127624ccc6b8e7711f64c740d681a90a4a23dc5a3864b07a20f4c93f86c11816114c0a38105abb60de2048c111098a04142a6856327b6122c392847f0ac214e4399809107c2099c6518c6b0ada501449c893324861efc32386a512362f2c16594b71849024608884c50a9a158c9ed848b08fe158404882cf0e8e32742b58c2118b10b3e3998539015a0b3c2b682db18ce501449c893324864d1c3df86470d4a246c16582d919c21894aa78bc485b7254460142cf8e6602b464e4091898a044429c94671266490c0488c03127623ec33f849d09161c3c2b0854d059e18bc62a42cf8ac211fc24584c5022214e4a338933263a490c0488c030d3a1274387986128ce24ec778873325820c4c2fd94cf25d22ce414c82cd868e0d82048c1110a721314a338933263a15342b193db093a122c24787170e4a11fc2b080910e8e63dc650986118b9024629c94671266490c49c88bf0cfe1ccc05687d505960b3c04882cd0ada52bc9a387bf0d321a9416c85f3070e1324260812f06a10b665e394e5038d0b361958c0c812314e43ea82cf05960b34a33893b1de208c449c867f0e6617ecc6b8e77299e0b6c16f82d90bce05a40b3809118460d0c5ae40918c4a5acc45d90271e663fac7ec804d06d60384b2b80912f1d22ee3be86df1fba40242d190068bcf406c3be9002898b04442a6856309161c9423f85610aae131216dc2db102913169ed85390bce1d1c399993718ca500c49c89332486280c5e184c528523072262ca710e660b2cbaf84c48bcf315c64d8685079e1ccc3d283491266051498e92950a46159c1958c0f12f249dc5da43e18de61d1c65182678ad6516ca108c2118bd04462a685630916155c2b0870f08fe1274082811107c2099c64a98f70bcd1e0e16588148bcf158c2b0848b0a9a155c387847f27b6041408883e104ce31843a38c91265e251c98a8c090596205464143e18ada15ac65242678a9a158c2ab85610e1e11fc245849d020a044429c83e10bce502c46988d511f6252c9a382670f063332133c26710fe300c3529575052e2fc23c1ccc90cf618be22698970bf64b022f3cca5150e2a2c67987470cf6113434e932f1292252c47d88030d8e625c2d485a501ce07a41db84a182724ce21f0c1050a9a158c2ab85610e1e11fc38b848b093a044425088d530c232941f089491de233dc67285e70f0e1e0c2fd862f151a0c649eb94cf16c1179e2a685630aae1584387847f0916041408884a111aa61843f78cf68943127424587170e1e158c4a584a107c31d1ca2783e08943252c9a38ccd0942330a1f0d347093a1c5c38785630a9a0f8467b8ced094318942f343e18e8e4d1c24e87170e4a11fc38785630a7223dc46888bf09421fbc3c189fb0c5e2b641f08ee289431d1c3df86a5268e2bf469a829717e9044629c880f1962336c63c874713ee0f3c4f888d111aa22fc4a59441268e1a746858d110fde27ea082c54d0ac6155c082856108fe122c08889f70e7e12742508539133e251c4a2894b117e239c97b880313e213ac2d385a5098603a445d8a0902062402504ca0926a217fc6724a098e5a33924fbc56d0ade336a45dc73f13e213ac2d385a50982130c07488ba93e3336c3e68c78933f27c45568cdb10fe267c3528d0b052e2f624f8c73f0a7215b49a387bf0d4a27c45468ced052e2f324f8c73f0ada1efc325934709d6514429188db11a2169c2d288bf01d2548426188bb874e) (ReplayFast.packedGroup 6 0x4124173905a8daf1b5c17182e5215d2dc65b8900b03ca3fba5b8c1e303d63fea5b7c2e305ca412a5b4c17921292d960478a9692d7166c2d191a08fab1f544b54b5b808e3e2235ac6b50fe915e65268578969b03940748f4895af2b5c4074b3f84725bda571c0e915c504a60998131025240f2596c3ad06f9182630d86130c123472506c04f1419005e00b80be963307748604b09a706544a580cb0101c203a47af4b019e7603948644aff92824a5a57ccaf915fe039406f8f2095ff3d0406c8f9095f3038407480db1e452bc609b812b1f9d2ba614a895e95cb013c076808a95c7036c7e04adda9723e3c7d54ad78c0a5f72569cad32f52467a569c5a30b3e46623cdc3c10f352b3e1e58514959b19e439598ba8f3703d43cd436f86de1102336c53d0be9196e32d866d08312b1e9e387312a2d2b063599782957f0d0cb269410957b03747c8463b8c761abc0454abb80aa0ee40454a118b46284255ccab90b42168c9184ab9a44e167c9104aa98c1e17f45bd48af825622ba4a8c22712a12a9ebdd8842953f0dc42584a97b16a030a54ac12b02723f4a544d039156e422a3cdc017253501960268064800f4dec00380aa8cdf03d423e4443aab6584c1e384ae87ff1a34c6c400f801e0ffc221859b1b5d110e6db83ff801e2a2454b858f07fe110c77e85a31e160ef43bf8141156a2adc6ee44438b1e16642cd8ef5077a1dfc0a08ab5156e37521ffc00f07fe3a7c2cd8e9887ff003c1ff859b155219bc0b48167088519be1718eb48887166c6b180e1026237d407f96a287ff003c0988efd0b4616847858f13088605a40b38d6b1bfa03fcaa183ff09463b72221c2e31d81003e5448a970b1e38947198a950b2638bc221800f01ca03ac6a78e0f02d20d7c6cd8e1905c6384a221c4431b862ad43bf8e130266366a221c1291b35003e712866f0cda198c32d879b153e370c09f8ab50ef6110c2b084a302ee032c6cd90fd1c3e37944ca800f01fe353c40681692a92012c9598e08953f1e6c7128a9f075a128c70f4a9f912a366a3cdc3bd0f361e645538d9b156a370c55b81411c26079c0f58e0f153e38da55bc515096a20d255ac3bd09a62abe09f85149553166c2ca8ef8954f1dec3bf8e3703d6384a54fc6e10ef61fd254dd3090436251254bcf051c7a166c78e4a959c66165c7144a8f81ca1ffc9c196a49513198c336843c95030914ba94a7994f22a040f481db22d92a0653c916503be461253cc1dd03d6079c8b44a77a18a077486d4a7385c60b9c8974a6da306470435f91ca89c31d642704a678ad652cc2bf47a785960cd41a998190f4d0fe6099880c87eb0fe41fa8f7d07e63dba1fac3f507ee483a1fcd20b1eea0fe491442df84160b7a289c38100651446288851294cb1814ae94537840e14da1a0c93b1de20d04a674a5f8d0e533252cc795089a0f3c363890d25ee62749234999809e266252ac3c12abd294e0ce81b0949b04d409c813b1fb90006024955d018600043ff428983360a2402983c52be6615c1eb969894931e44bed4a43810a60ea51ec5c905961e5c3a497470bc128de35c98dc8a27144c517c96306cd289e87c83f91e81267e3dd8a1f133e2d62510cbb50ade2f0a50fca1f0ad615b45a44a1f96c615a45ab4a1d8b46428250cc34f174d285e60d856918512616299898494230ecc27c4a0d81de022a504d02d1fd6168c8184a0394063cc40748f28940703940708fe293f70f54358844093e3014402982fa93db014c0f9808a89af049426b419f833e06d24cfc56f169525d62378469011525aeab2922a845708ac4a8c5d707c924d60418089058d24063a798de9177425485086bf21511f9606a95f68fab166c2cc9222856757cc0db82b3051d124e24981c68f47435485882e51fc1149e1e7853b0a4d1d4e1e7987a8b07190c37b87a30a45153e89c91ad05ca403a1f2c3e50ea50fee3f8929c87cb0f945ba83fb0a9e160c4948b4c8b07160c4d68b728b07160c5bb95250ae22d6a2a7c3fb07ca2dd42a78b5b0a7e2cfc5ba858316ee0cdc4948b4d0e8e0d34ba28b188a9f15c41fdc3e516ea2d941fd85410a7a2cfc9298b5a87f74c545968b6507f60f942c18b7712ea5f345ad856b0a9e25142549347069e2dbc14b8b188a9f2dd4400993f066e1ea21fdc3e516ea0fec5b9854f0ea74c54596454f8e56160c5bb873f0a721d4c5a684eb327215b45ad94570a9e169459f84490d0a52bcbb8834f16311d4e2c18b770e7e0b2c19b95370ea50fee29c83e507f6160c5bb8b7116ea5254c9f82db169a4c5459684150ea7639458c43fb8a720f945ba858316ee0fec19f88a9165a2c64364c34f0e950fee3f7929c87cb0d2c1fd43e387c60f9401943fb87f6571c59f43fba4ea12cc32e865f0cea1a2ca6a8b2d07f61f945b943fb8fd6160c5bb8b710e76158c5b282cb0e5e0fec5ad81530a690fee226873f0d3a15ac2bf853b079e5f0c4a48c4708fe22c41fd4583a912160c3f08b648b071f54a4487df0fb22dd43ee8b730e56160cbe9893911ce22fc5b884eb26a257442fd8b6f2f421d4c1c395212f962d6a2c1d4890fb22dd429c853d0d92160c5ad47d5ad562d32364c53d091a2d6a191c20b069e0c8a317c3cf0a55189635c927c8beb16a449a87aa8bcf13ec99245e18bfa533a25bc74325aa239ca6285e5096e1d8a262d01705ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ac0f480ab1cf204c479990231f0e39ee419808f2ade030a73cd5f510164a8c3ff881f1142030c4198fb6815757d48138f711f7204c40554e639cc63e0273bcf712d4e3ee2732cdab01e239e2728c29d166d390635d8e40956f40dc55b90889c8318cca6881f3260d387e4bd82fe9b87036c0c6403f81d200fa462c69d1189019e0988066870b1d041c248b58b4622d26d8c73b1c3d15e60988578958f19fc5634a11827228424f0c6ab13c10d462478350939f19f44e74161868e0582145c1d92a7d0286050828a9b2336447254a9582622a520d7c1d9035d105e2de8416892b0f7424a45f18a7e17c203dc3c700f531de2c4950892fb1cb4a8c40b18e5e02c23acc7333069019e07080668d6b1a6cbc544cf8eb225f224bc589092d10b61da8c7685a3071c2fe8c3c818310b40278e77028213f406081ff05a1030673b842d06b61ad427f84fd028236c428984cf1c8203042ca816300be4af472846b589fa050407884270b12240c96b44cf9b6e2adc2b384d10d6a4162060cdb70a26276c6e18d67043a22ec422817b02ee03041fb8e64885b133c9d38589024a10b256ec1872e6e042401946b59b6e390455b84d115b9162e35a87f50eaa162a73cc589030139de7368366854b1cacca040dd81ba031c9cb82a49cdb13fc35d87c91cd930c66188c8e9ceb4e9c739c589087d133e26784d5030d39b61a587f49ccf07ac43c4e65a45640b4b87907c9cc75a9c7e54e599fd655ac8234c2d83ce21e253cca792be630b272bcf831f4e0b947cc4e539f2e5a9c7a44e5191765a446db4e4f8b426562726c3d52e8610f2721cf952d4e3d12072c0e50c4139069159555235135e67e496a71efd239635c8d788bb723942ed499f933e287c5b64e3780aa00cc48f836d09610a2e14592b499134df4a8e93791a091dae3b58c889c674b940af4e318e7651acc74834b2a9205c2714cc7b18ca15bc62b4193ad96064a2b9ca270ae50a3e32b865f051d378688d90cf0d7e441a513cde1144d389e4bd97989c4b389407480e72335389686780eb220d388609b812b20c1387eae3894d2a91375e1ea8dd69c1f0cec19a8c0893f7383c88249d593f6275270cc1f52be6511c2824e138e5e4d421f1c3e30a69383e7a090f92a763e42704c039279137fe60e853f186537f6abf86c69bf719dc33e83e493ab0f54aab89d5082132266448c809bf307d49b688b89bef0f2c995454380c6150a28cc5192235376e6ed93989beb155c2e14aa995520f92153c3c7054d37ae1d883ab240d37a60988137201937961f285fd16f937861fb83f31e7d377e0b1836495bb2b748454ddd8786091cb4c84409a8b5b346a2905c9bb7036c0708f269bb3150429d8bcc99372f645e1853f1749150e03593991936150a6ebd743088137561ea96f69ba71c34391872112b92b7635f907c957b2b7455e4dd19f8e5a9c7be4dcf9b8a28cc29d8a8c9b930c0c2204dc5942a2ab429f8a7080fb03cc03e4dc39eca3e0435f8f749b7f01d403885149b6f36dc80042a7854e14526dbd0390d7e40b26dac2e5217d36ce0f393389b6348a48d386bf247136bec6691aa9b570f1c23e4da781de01f26cfcd55200135ae316808a8a27447c86843db8d36071a195c53d065502fe04c80be814f0f6c053441b8cb219a420d43d787ae144c6b6410b8e461c840854c9b80d635ac9cc4c8f991e326c89081e52309366e04495628b57355c56b86790b561eaa6cbd0f71c220fe46cc4d9383fa28326c8c4cd2781363e1ea947c84bb1964335825c9b1b07d4aa292bf2a61362e11e824d0ce5362632c866b04b531f632b97ee95e31cbc48c8dce8ed7183c3028c7c82532bc409447698ed21bcc3b54d87840e56626c1c19d036935fe33b872d2b7a572a305c9f10c16022a6bec2ff12f60e0436242519282110211fc251047d35ee19b81c69af30a4c33884409aef2e1c19b8b329aeb00e46b9c131267135b6019891f06e535ae1d883ab240535a629e854118d51b5e36b8fdb1fba0b847ef4d67843a358e95e96909a9f358c6a7901105ca44f26b2c34712b20d826b1cd4f05c60b847fa4035806a45126b0c6790cfa624a6afd88b07c9357633c95cf1aa5355e958974b1a3d35560988eaa9aa71cccca04879826e21e26a7d131200e0b9c8d74d3d809a012c0238fa2988f00e401e80371e5d2c060d99545188d276e5808d3c8a8748541d29208825304a42a18fcc8f93276c3e497a69a93183c5bd4c8f9936323a6a2d6cd05ca4132580c0e7160134f658080eb01c63d02699c039007600dc7954d2f90e658441f24d15800a09546aa8e731d0e08ac7214d09877a4fe2683c3d508810fc61d383f08c0f184430c86071a392dde5bb81e303d6457a362c7110d8933ae095813720b933560498a968217042c4894cc7ad225b3481d4cabad9a2dba035c0e9031a211c424880b00d60fc25c0c04917012b760738adc957b2af456e4af182622bc208ac12b022a062a55ec0eb1579326e0f481e103ce30c489a4543825a3f72055c08f006e202c2a18817053a02aa647cc31185931de1d3910098cf067c0da8c478baa1c9a618d2bf14f130b60f181eb22512c2601e93388a872c242a14ba7848e0db49564b81809a012c8284b7596ea437c0f290ac96ef44cc0f291c896eb078c0f590bc96b701245ad4b7380a607bc0454b6f96de) (ReplayFast.packedGroup 6 0xb1c0ce97088003557400087ff103e000c22d40dd96ca3b52008c71316b600440bc816e8023387435f88230ee62af45478e7904d2031c40f938310862a548869043025e004486292bf217211dc0f080dc952b3af40c546bf8d7e208e0bd8db102e11afe73c87731c3a600c6098abd1d3a2a5455398f9157207a435f859d1f2240fc13480c701ba04bc40f8221002257cc86146bf83d23e4c8818269018e1afca118822954f3b5c2ce8f91154e42d276bcf93216e2a9e13481e1044a037254acabd0ee6168454a859f03162a9c7dd4e9d8b5a12ca6e4d6f11b91398e09d903c9c8700f401d90b29c5f04dc095905e96b71c4cc018e86952f036c54b8e630126428a54bc0db152e398c09b91c2951f3b5c7e1491781ea11ac73f4713922e05ba2b9c0e902050a26389871f05fd08461088e9d1c5e44147a28e43221a3e545ad90db076600dc2b98a8f03d60a2276bcfbd0b463e5250bd5f9142d245e48b817494ef46842cf90ce922f29dc48b843b080a12aa53bc91714ee05d2529d5f314a65c2276acf251e6a036caae979e94ef05e40a780bb14ee3884255955907063b041af8d7c9d8339fc1b04a7788ca3a1248bc91714ee3b0421d4ecda34a467c2cc90cc94ef3b340ba428983c629dc55c828921713b3648b8ec102f6053cba980bf01063b32553c269154d3b3671083611d6612ac355824708820f74a404ec19d2e05d275ec139025641fa74ec21115f2062c42193831d3a168c83c955d1f793a7674e96a51f853a7e7a196a71f2538f638587130f112a262358a88922f245c71e8e211d3e3ace18987f49d3f10ec0bc8e210fea0d8415c81751d333a7c22c84ab078a561271ec9171d0d27961a7934a922f5d4448b843b02f60dbe15f86ab2dea12acad5824706dd245e71e95ec841f0afc347891704b6279410781b29c7b11ac2388e7e8a6b62a429a4ad39d3238f23b9cad32a161dcc864431581ee5bb4163978503de0c523b9c59d21951db63b9876d0e4d17a62f498fe9d57020cc65452d8a5a4c5a752c33b16613a0e0e982fa9cf33a0c73c859d0b3e43b274fc0b90286022a74ecf731e8616847bb4ab99572442488b859d22213106c7487f492db083c620896c9d37036c54b4e999d3216642c890f09d3347ec2ca90ee9d2f03d405f4e95825a4102749c66f02e93a3e1b0831306ca57dc92087f49d1324d4aaf4e879d0a05d208ac4bd02293a16b0984aa90431a1c4104e839cf247c42d090ee8dbf1b7c37183689cff0c44187808a9cf70cec1f24e79a3f647cc2d190f09cef1cfcac187649ceb1cb43b24e6d8d3a4a1c29545938b921e5c1659747197d10ee21d85928d17490434595c70cba195c6d8960f0cdd1e0e3cb87829ccb1a74c12448f891e12aca42895e9c3b38747364e3da1e647f42cf9200918b1ccc4624e219c7a62c2701ce031cc908467108211208539b68ef90e70b4647622c9c5931cda16642cd921c8b27443488a8597220911de8668225217110ee2c9843a88e711dc239808a9c3b38742cf85a123ad39b691285a3245d399688c92330b3248da71ed87922261674885443b9cca10ec8874e039c0638f22c9c5910b2a164c8814e658b3e168490f4cd581b63352731c1390b46427466a8fbc9cb303d44754e418e62577a71ed11d0b3e48d270ed0e50b3a438a701c5910b2a444a4fbc9f71a3137feafc8c349bf3197433286ec958b3874c0f4193958a039c0c94df79a22335c29f8c749bd761ac65f4de9ab4a498ca7345f99bfe2ffa2f1d0772116178c82a419bac52066c2fc4dd99bb22e8c29e8bae9ba71a1c6e94ddb87960f1c3754dd3840e20126e8c6ab088d36f607380e11ec536de1e583c70ddd36d600283b1074a3bb26d3c30f06cd35e692296dc9ae3013c02a843e9a7b07440194c47a43255ec8be42c1a6a6071a15dc2bb0582022a2c1c7ab0b061ea25c0c7930e8a50d49a34ab78d0a0a42544c4710115278634697c09323278432e927a923b498c1a248218cfe0f9237bc53d0ad6181c41088db0dee1bcca2848218a7a63cc303c56b0a7a169224acc4b069e2fc2055c0ab092a0d741ac82431d45155633b95b08a27013c6d344a58cf20a4224ac607068e02ac1ac86bb0496155424a82fb068e55240bb816c892b181c068834701560d7435d824b009e1554aa4848b02ce128c2528513092a26422aac821009e03442aa46078c0e39d245dd8b31176442c2ca922a9177164c2d0911c907319e498f46098cf25b8c40c46078a0222ecc2e883901560d740b183590b121aec1e380f716e64c1c27f8df71bf234cc09483c7030e2adc5448e59084e18243038ad717024ce42ca80e11ef922eec2e88390d7602ac1e3955f09a204fc02888b903ea075c07b8b73014a134c0b1835d06b20f9c0bb8d331a7a37446bc8e631ca616546f48e770756376a41cc6bb01560f1c2b0955e8b57109c6e94265a7a209941348fa48b17072c17d40ab89fe390405545139ae2380c71e8dbd01e303846b340c19fd636d487040ab8d76144c41c94d31b5603c406b80c10946162c27f83c72ab6112429c833309ce12d40b385631cca2ad405585ab188d20e62b080c08a2703040b48e6d018236dc0b388bb0a26276c6b3458b89fe1aec06087af0b150e2648e8389107102ae62380ab1eca46548c98e7b1f59311e7c0921b242639ec7e540ab988e)) (q (ReplayFast.packedGroup 6 0x18ae3158d6a99d70494a8292da94e729cc7f882e1200931f6302860f17b917b61d985ec981f16642cb90e297af06b43418234904f15a422688269703476c2d190e896cb16943b184490bf65b125adc11f049d2bc61a78d7931552b5e2fd9350832312042b48190958318141a14abd8f261a9410292fe957312f42d24ab796a22eec6648a5f1829176e33b85da954f013c02a8dd0953f12047364a97a68e316a54ac29d07c92a3e01883a095131d6cbca9693073634f2540c72b3079106623a868d083129de28485530b7d295639587331a81294e14b81c6949319f414e82050465289e3078c1e9443183c6bf4a1d8b962e02508d4372eed27ee3a387d48a531bd429449f79aae5d32348c6b1072a18acbc3462d8e9a18b434849e58ade644240cc6271031236639f8747182d0a5e3ad82968bcb1d04066c69b0c0a5dec06685e4852f2b0414b45298e021bec38188d90a51248639f97b8923b0b2c578491791ce1cbc33b860f30222052446c5c910451e1e3fc888c89071734241891a8d970d3c36547198e321e1a3abc7330ead239630794ce82bb0a5c0ae48d98f2e62e2462c585113522d6353875b0c4e5bd41dd96ce91370adc06a9809103a4a3c544486ba78e4f1434383e4908f181456644b98cf21cac34e99412bbe24ec49c88f511ce12e2191c34f30420c8a25cc605121212e43b148238e66292240cc3952f2920160bf842b0305104e33284128fab0d3c48e89208f8f226c424477391aa24f440c4713868a1bc693189e4898b13148d846cbaf72498c19146bf8a1e14344b143018cc20c04223469183965a4a345c6ab1ae21994a0786f08ccb197433286e68c5f1c643c241c5838a0a322a5c70f0e2e1e1229ac54b0a691676a3b98a08b2331149618a9e8a5b27c470f44359d9a164421a448fa1b63f9c17290b888ef123c23b44f9943a4242247c7d5032511de3ea9112855742442cc90a68127024c15540a78432029a21aca77234910a616995e0860b1194b0e423b85f608ec28d42d983420a1410f42a998fa5bd20c9d11d0b2e442a063c6d71502091401496fe8007346c00198c32b8e123c98b40c582a205ba04cc91f28f600ca001c16f02a205bc06282d9028a000c10880991bfe267c1658207064a491449f80c724d23462063d269271d026600180c504220264874805f108e4e1c8f080c70326026487491e105521d7c5088e8723b50aa63fa91ea83271aec23288b523b5031e00180c504220b640a28099018e37fc4cf82cb040e0c94922893f032652ac9c84193828a000c06282d90132031c4cf9637032625dc25241938326288406a95b3056e09a614682f306c1064e6ff8a5f04d1031e108814523ca43a402f8843270617e4b1b821124ae326c06a8fb101b6031a062d75105b2051404c8003060a03146ff8e2930ca064c8ef90e70272017c4239387055216743af939f142247448ec8a5506630c4c1b042a9a1ce1aec15f88b523b211ac2388ec0832758dc64d8ab704d103168f291e121d258dc2fc8139018a619423b40c580be212443582210d760afc8c580e70326031415481e1066209a2182c305085237fc19b89f6885314b488a922f0272017c4239387086a10a43af84f9273e0ea49068247242d10d602f884910d6211c9c3813904421aec15f91a501ce064c06282a900d207a413484f90e5610d43528e768a5b17e419b826930ca326a214c7f5246d0c166588337181d0b66a3c809981320b640b7817b0006159c04c852d02f205140a6814f3186304c40795c7060a10a2295c72d0c1e1a74c1393fd12920c1c47d959f06c110a66598c3519ba31ec682874309020f3c3c188d10a550c16ae38c13101e600c39f93170e4a1c5c48f8d0f05fe0c1421483070372074436587bf1292251c4a288f511ce4bdc3178ad72ef639d467e462f995a335c63a84810c5d0dbe30788d8813305bc98a836f0132000c0bc821120ce55ac80a436f813205bc0bc817b06de12940ba82b90d160c4c74c468b8fea40ccab5908486df05d415f83612f560dba2cec7f523d10dbe48b836e813302640b7453186c21b6c1b144a586c23acc1b24429903a294c29889410066247c747896306fe6222201c40308510cc61a78330813302640ba426998663464165834f04d111deb1b85f9193637dc165834f04d20cdc4624435866e30d20cdc67f0e622f5a06ec7512da9026604c81450ace054406e815302f205ec001819b2ab212ac108843501760e0c73f8d7c886b58dc2fc8977048e239492b8c9a833702f4c3296370bf2326c2559559069e066c6fb82cb04d20cdc252426999b61f1c658419b8d560afcb9582472dea1fbc0cd8dc88423084419d93a284232dac19a8c32833b1ccc165880481bb037474240c5818a039cb7740dd922e57b2001c175000610ec3458712802332240d68a1e800700445ad8e2106be1c4cc018799033a03745478047042205c454b84b301e64414886908d21b6195c32e86910b5a037c1d9813b0006091ca888e432172207c0f1880a842338840ce835f0f3205e40a6821108ee10bc21a98e904d111de2d687b908b71c24b6c419d82f638c206ec16f00222d6c710835f0e261e640bc8e9d085e10d4c74824704d22be40ce85a10b3e33ac06e8fba84d303cc6c580be833b27ec513859d1d3d04be0978e62800707d4c2b96ff2be6) (q (ReplayFast.packedGroup 6 0x59644198df08ba70d6c11545b180361c5433087d30fe9133600d85d10e2a1c8c0ca83cb107a4d12115c09f0aae198439086590e1a13342d8822b0dd208a40fc84431b1108ae00d85d1045618ca2d8c5b102d23834002803d1c763c7c6dd8df90762056495f8e6b009635ca2d8c557013e133400d8eaf2bc664ba266c6610cb21bb400d8ac51e363c0c2cd8e3a813f027c266808d099a027c1af95350451133604f8243099a13461ae8ea2899b0d6404f40199a9a352c6a380191aa9105e07b83c712e10a2e00d85d107ca64cc6a48b7884573abc36f41f38cd6196412b800506ea21ca04fc563032a155c00d81f30516134404f81f91b1202cc11541f98baa06d204fc1950aae006c14584d10cb219840fc8ddb03e61334b19809f1b6a105c6c285b10837385c6cc82e31c21105e00d8141075b162428a438f80360da2145c01b0aae0a2c1b4c7c90fe90a2e0f9836903f2196433086e903e606542668db50aae19ac1c782291c46362499080b902ca36ac95f8e1d2c8e2b6a0fcc1f3032a006c2e883cb154a5a540fc965483e717540f98347036907ce0f9819505160d6c0b48e0d099a00141ba866b0cb2361412c8d2f02ce0c066da8de70b62359ca22428b82d238340b384cd1b6a37e495f96471c5a2b6a0f9c557003606542668005007a1c5439087230e36174438683cb0c662a94b4a84d103ae07e40f9809f1b82371c0b4816712ba10ac1d6880726f60a2c99c9610851737cc9f2425daa92392a0d9cdc51b9e4e542a08a0e808f1fbc7034045933e0cd4afc401b8366006c0ca8e2f0ef6011c029825d00aa01446e09535008a36d412e8dc105163812022c0551b6a001401e804500a2027c99c425d84ba07ac0ef8e5a84bb3a840ee8e68808f006c0d980471c5e0974180816f032a105c0028375284a106a180ce2f0366065412e8561082d097607e8561032a00141ba81b3008e198433485d10ba65a0c286850f188a25646c8843d2a92387c0b5422b82ca042a0fdc25d0455006e07e81b32a6a07ec0ca87810282011c002803d06ea19a432c83010eee26541c78db50cde1dfc1e384090036010c6ad8e3f013e26ca3bfc195036607ec0a0800506ea19a432c8777132a1e043bf86610dce28dc163466f83660c04a9a8047017a0972180c1b32a6a07ec0ca878102821dfc0238005007a0dd438a85d10ba61c3418096830a1a3114289838f1b6a19bc6ad8785003203dc00d80431c7e26ce50d9338845700147648f1f1ade08ac72a47859b220652337c0f3002d0c060d981950f0205043bf87150cc21c34af383010a1a144c6c84301878e16dcaaf42299d9236ec1738e54836703f42b080fd032a08a402381b3078e175418081b51b121fbcb2941ed800a00f400c8da3317e4d946d041b3832a08a43bd800506ea4d9c70e80470efe00f42e885d50ba630c4b418c45060206d40d9936d03da08846c48e2d016600cc07d8d97317e368c6d08db92cea36b22d8c005007a38c2180c19504521dfc02396548453011c32c81950cc236541e389b30dd208a47498229032a1c5438689b30f0a050432c8d95008e19a433585030b6205bc0ba8e9704ae0c040fb8998845326cc0ca87150e1a1e146ca83c70cb2198437480470cd616dc3378e28844b08941148d509b2b26cc38a870d0f0a1964023866b1b2a38a612d8e231bf136560ca89b30e2a1c343c280472c1a196433582572a9236424d9c047136606521d6c005074a0eb47724a1b826204ac6ca404781fa1c5438683131436011c0108e28808f19a402385d10ba6065450d85b709fe311471783c70cc21fbc2b09572808f38bc0ca877b143613fc18981691c1a17442e98c451b6a001401e83750baa10ac0238347186206d46978e319b464ce2717c3130e2a1c343c2962b1d4538062b0847c94370c4c50d87150e1a3804714c35d0f092c26002837501fe35546cb4a1b800a0dd43348659324e05a470e8e010ba2174c0ca831309fe31142ea8347186206d46978b09009a3bb4ca2952f14352c266d1800506ea4d9c5844da38262368a70fc17b1b21368e09b8da29c0306543bd8e010cc219642e8953503f21bb4ca54e01862606543bd8ea29bf319ac32c8259000a0dd46fc4adb9c7636ec6aa8e0090e738144398adb07c9356e12e8e1f000925460028d5b1c9225447624e0d803238340718d4c9be70014b2b96631be5388e2ea95329c3b006471180eb1c19361670e936f03c23912023c04d008e361270fce051c2e35341158e349c3b4dbc7374dc7809601246e34e0780ea01bc23e4b1983ce2c626ffc0371e7137e6a2c966707c91346330865909a1372e03a807315490a2e703809f000a00f4b19880910aa593c1454dc19b9638440968dc09b9704ac09b8dca956f2adc6654441827e2ad465784409bef37e4c504dc9a3f2168c8ff44d189a237226e8c91f095937266ed8aae9b630becaf881d489f313e4852412f825e38bc74a90d89b170954c20825a873f0e7c2704d7f980a324c1a78baa9af32d7c14e8bca9ad739445cf427f8d4a09fa0f2c1eb03ca44b269ec5ef2871346e68d947e981f14040a14b81832a12bc385809a84a7547c6078b8084830904129867292cb00cc4b298709a371c2438784de8003011c0004a4d8b2e432a2bcc579149a346a097c139025d33ae3ae8cea9a37436409981371fc9) (ReplayFast.packedGroup 6 0x9f42be8c630d3a19e42248337082a357425c8ba0818b155c062427d8ab2650c6318c570ab2304c62f931517f6156c4a4834b04fa2e841a784ad18ba1fa4bfd91cf066a2ce2256c94911f615646098c5f095a183c62c44ad939e12b213ec8fb11ea4c545fd8c1318be619406a82971672316c2e586a104fa317433e98750c0a611c1e69897070e54e22adc55b0d4a1a845d0829718b5156662b8c61262a2fecaff8c630ab2317433c96d3082a24cc5d0924324ce0a5c62a95a318b5156e2bf926718a9156698a8bfb2bfe318c630833705961ccc505855918be1cfca9b8ba10d5a0adc2ad89451002560493487a90cea2ce429c834702c25304a5f8003061e0c446ed8ae48ab7282c44d82970ace2a5a2acc7ef11525fec5d085199042105225cc5fb0c0a553c62d44adb18e2ce221ed3472ae9106646a88031186589c2d385a50ae64cd2207c2cb0e660cdca7796d287431ccc19b96d3059621d21c2c68727890e0e3a3887f0ade1204981436f8eb65a4a089c14707f1001e2a985e72a56044c3f587e10fe210642b8800717c62f345f88bf916422efc5fa836f3045001ea9581130fe210642b88007178a2c545e48bcb037b49a478888e4800f044c3f087f10832001c2a980c5173e2e3c2b781bc818b0cfc06241bd972a2e645cf80b11735065e385871d0959044e2bd855a800f154c231857b000e15642bd855308c6044c3e485c28227044c0cb89290e3215ec231952b163a0f945918b1314ee15bc0588b1e832f15c437441138ae20cd408989a1179a1c345e241138afa10f4231857b1ae2154c1ea81131c9a5d0c05a80bb070e16fc53b84e709f6503c285808b032e0e6c0414197832e06f45f18be117ca2f7c5ee8bb70e8212e20dec1bd07060e145fb8bbd090215bc49b43838d421a6c5f94197832e64cc0decbed17ce2fa44f28bb8832f2f8463e8bde822710f405482070442118c2bd8d710aa6163c1f383830702103c2c5984b0176170c2df8a770a16022c0eb8e7f12f6020c1d08e61282e10fc33185110e2a0d740b18183023e0be40198201032e069408981bd13ee1a1c39982352e2a4f120dec51900be210c422884f105206f4b488ffe8a33146488b41138e36423c84f8fd7213604c4089471b840e27dc343819c8e2b0d840b7824b02ee0bea2c5c5530bcd020e73f81cb010510f62bd855308c60f54aa584112aae5be41c0884b087a170c2df84fb188a142c55d816d02ea05dc1ad858a8833154c1ea84190fe61c5238cd52b16411c562a983d50d1a1aac9a093b12bb203ccb6b850b283d1c361a093c68dd354ac58a46df92da4cea339c72b2ba919be1e58665281d19ae0b381848cd31d44289824b0e221412333c71105f9006635280188cc31a1c3428b3a82e708140b9465982624e62324c3130f1505762bd83dd02b9090633d86891709001600282408807001420145d5800a1db22e9c0051cb11746002876e8b6300145d3423f800a08fa2d5c00511d510ce002843285eb001417a459d800a248a2c9c00512fd028e00280a28acb0014b73409b800a026a11bc005046d108e00284228a6f0014af54511800a5532268c00529f513360028672897700143934451800a2fba223c6870d0a2d1a21ac20b280d106e379983c875b197c33386e6871f1a842ff95d282771cacc1e893911ce24ec47d86792ba220dc35a974f2eee012c0ed845102750e361e786790f2260f41a4948f12750d4650883018e820c02182ca65038d04ee09d85ec86031a6cc1442b3aa9e071a156c73f0ec90a2e38887188237046c607425d8a76209a12dc56f153d067619b819c84b31a9457842578b3a10fa121c4e7086908ae18286ee84531cd42c9409f83ce027a00dc0890035089607388ae83f71ce41a841f98a7e4b8c99786f3079e1bf4be4852283e719ec52c41ed80a6262207dc0fb2f85065656e818482b3360c159410b8fe2144207ec735147903ee32487b681671d24460409f860e29e2046c0e71859020e4f88e268043376464d401b81060e3200cc6870a6d001600280fc800f1fcc2e14005800a155c003801b00e201d41d68194800f006c6e5805500a6014438a87210ba233c46df84bb14b6291c5258a510bfe59c4b27400580320014046809f000a001c00c835f004254d40fd4019800a090c00c84d08043006c33086690042655c72f401986b20012003c00502d21754a8096550baa54041af8228800b001401e866b0cb2133400c80b304b638340fc81f31a2a254411283e529fe0ec40ac828b0bae1aec6a88d9d055a04c443480072c6102ce00c84cd0456155c12b8c3104b207e495f822124ba059405989130216065407d8da91b6a38b41c786bb03da106a12cc2570032595212bd60d099a198432c82570dd603d40ca83c71cfd095e33586590032095c115809f0cc219a412c965308120eecaa4844684b308ac00c866b0cb2095c04f87150aae006c33087d30fea159412e4019899a08ac04f8557000a0dd433086590f5e16c4375816902ce38342e980190b5634bc6c2819504b20c022d5c01903f1096638a871b0b5500662e981691c1a059c04f87210cb21984266855704561ebc2d886eb00361c54335871b0e1a088412c8b01257e30c40ca8d9b096a00642d5cda90b5500666da8e2d003219bc6f18b091b3119be002803d1b46202c3ff88171142)))) (q (q (ReplayFast.packedGroup 6 0x6cc400801c8c770da42ae87b71ae2159c3ef87ef160a203c02a804f2682628451583df150a4b8c61087bf0d4a1abc4de43ed80aa013c31a8aa10fba2bd42c28e7314fa0fb452b43698aba1edc31d87a10ebe0da231dc55d0f6e35c49a086af0fbe013c028817f02a218ea357c053009e5fd231dc72b0f42159c027805102fe05140a981b30d5e18ec503876f13b91abe3958a3b0ede283a31dc7a100a2013c0bf81530366051439585670d0a500c499931d0c761956105819c8c77272c98d89a28abb1edc6b887c90caa18ec3c2855c8c772ab43af807100de014c027807300ea2bb43fa86af0f9618ec56c87db0c0a3efc8bc91f704e21dfa2aec9ff0fbe159c58686b30aba2b644e29347128a2204105834f280e0514c1b47ff952627741a789a28f9319543e447d3859609623e4c7c915fa1f743e947db80aa013c2268d0714651f4e3db8aed161a2ab402a804f0c6e298c6018949128a3bc497b87d3146615846eb83d506ea51745618cbf130d1f4e31b8a63155a50449338a8c8f931edc6b8856700aa013c3f48afd155a1f6c42e8b0d15b24d1c4a292f70c6e298c9a08a3328222a341ef98a08f7301540298ae10d62528a3dbc57b1ae11ebe1a397668f0b0544c1b477f8aba271236fc04f00a262b2295c6770a551ace02a80530c471a9cb804601a7ee1eaa26dd5590956091c26d44cf992a3334a088cf68487090c8cf91a10b2a432a215c4eb0ad2504429d88d1263a22fc46d8c372a41100e2cd8a4c87bb19ec066439d817a363a0c8c53d03210dee62583351705033606692d5121e03541bd974f0406641a1bdc5cb0d36181406688f125aa491c48783cd25950db61ef941d0f3a5c8ca3786df08050dae2b097aa85cf15ac46989490c02148a12dc0bd24d508fe28584aa8457079c0f586c281a7372487a409b8136034a112d30729a63aac4f6421d868256020ccc75d269a074c91f86b32b4208641ce84cf12f6048ca7040a7816a029a04cc561013105961e7825a811302240b28fb2811302241738f8682cb3e5c0b28faf00a63e940288f8d06b23ed4112800482cb3e1c1728089a6da3e7a040c1dd1191019e3329920800b4344002905902565a7c8004005a002019c7d6817d235243440408089000a468c2cc805e800b4344002813f07b90226040821d21a1020686880671f5a05dc6b1909480cf020484a808920b205e48d490d120020d940b38163234e3d942ca80668113434406d842a810b20fcb504081a0024344015c13119a9004e1df8d3d0bde2a3a002d817230e4344002919d01d207fc0cc822b03ee44ac01d808101120214481916b0096075c01593371092004c0b28d9f2129004e72791a6800b461c0fb81ff033200146d79193045643448d5808101120214481916b002608fc23e83e706da46541b5837b2c450db68c381ff033200140fb80890102004c868823f2ab6469c115912b00760214481916b0096075c212842723523eb42ca80db00564e6211fc1f703fe36bc8c9822b225600ec0408089010a240c8b5804b2356075c00986bb26ba1aacb0d80bf0f0a552484a8fad2a22207c44988a51016588c311812b027246543af9059156a468a002c0132c261aac002422ba356004c1da83b1075646748c991952c260db41154199a30e43447b281f7225600ec0408089010a240c8b5819903fe46ac0eb91910efe3eb411f802b0f5d08fe1da83ab047d1ebe070916b00964ce23bfc0e122d6023cb45881f10a655c211fc77f2339004e009802b21a1004e0099059047e4254868858f02ee3eb46e1884327065a946ef8f64847f43440099059047e468c09f858f0f5e1edc7d68da713311ede06d95528f5f155c86891a7233a393c421938301d2170c00990592a2205f47d6423fa002139c2ab801320b2163c86885c1047e59e407f8b6880cb07ac032478581c2036c7b295491f59004e868858f200204ac00995468eff109c8ca442ba0024e0410e43dd81d2036c8ce89991f5908fe07480db233a10ac7d6402b82624002002c0f5080a0f040159845000a0f74ad540059d1603d420283c10056001411f918d22560b9c80047778f164b44407476f8e7e52723b6c5a323891dae2cd8599237d1c9e05e828088f711eca9647238a16141c4a747218aae170238dc6050bfa30ea38cc5fb27dd1c569b89431129d1c36386833b066e2ca2386cc27066a2d82374c687070a5c5411745eda68e24242b3943e81d703ac18585ec8b7f25341f2457f8d36211a2adc27d182615fc3a387bb069616fc2ad86ad318e158c3da8b3d142a06b451084e700051ab61a5873b0f6a4d0c63a45bf869609f4609857f0f76163c2b685bf0e76631c2b184b326862d0432b865f18fe288c0d695c5180a37a419a8d7f02b2000c8a090af054e168489e45bf8afe13ac2b68747265e251c47399110696631c25983e50cbe1cbcae28763180217ec3b58de92a9e28622bfc7471452289439d98c70ac60d2c22287b926862d0c407865f0c6a32042b695c5265e15ce6808c068ab71f5c6384559af2a0154544427d84fa12b463087eb095a506c63044ad84fa15ec13e84ad0fe6155cc3744ad84fa15f46318a0b18ba19e40628bfb095a317c18985c507f6042c1998291174112b662e827d0afa03145fd84ad18c619e4505841517425cbc993814d02b912e62ab85be895b) (q (ReplayFast.packedGroup 6 0x15bc50e451189021e0a104c6f10b75052e18c851080e701cc86c90d70b2e437204ac095041608240a544798b1e348c67a8569199501063538479008118f619c82070dd118ee236857b31ca5cbc993814d02b918e62b693512a064d1a31bc3332da118ae39986f88bef36f486780e31e8d178e09f83688b771a94c8545b9866a1f522d7c5af0b7616e425c45c58fe6507a1b6c5c90cfe63ea00bc01706d9066600b81988b6b005c38a4593802e1c8a04cc0170131020e00b808282bb005c0ae455d802e28ba20bc017082d094600b82508a13005c6e844dd802e18aa25ec01712c912b600b86be8953005c4624499802e226a001c017000511ce00b8472892f005c73f443d802e3b0215dc01705750f8e00b83e280fb005c03e442b802e35f2201c0171ad90f5e00b83d687db005c6b243a7802e2bfa085c01702150e7600b89748713005c4a94377802e17120aac01702a90da600b88b880f7005c03d4349802e164a18cc01712f50b3e00b849884eb005c24b426f802e25ca132c01712e1029600b80a48493005c99e4239802e25a20d9c01712cd06c600b89628303005c4ac412d802e253a08ac0171281037e00b891e8067005c019408b802e022a044c017063102064b5919680eb25ac8cd40738ed61db48e0407180e247f42d191f480e31664c94406fa102411c2d1907c80ab13ac3a1841880a3433c20190c8809f1a746fe4017802e15ecb9b4017802e0c4c4f840478ada1eec601843c804719dcc7e4017a4ce008c02a801714b61cfc0448a630e56291c0278051148215ac29e949d028a05fa00bc0890046005c556880f24ce29c42b7952503660224556802326822a840588a98802f499c00b808915fa008c3a3805501022a1439980ac802f499c27580230ada1d1c00b844900de169402388dd0c961a9434e92f711ee268c3578a7c80df005c29c806f0696571ca568e0680df037c27580230ada01c4037807300ea06cc9a08a7d322229d206fc02300aa005c29e853b01b206cc23284eb004615b45769911158503661a595c70ab5015602a80510b12025a044c01700de01d439d834b2686519423e4053859e57f2023d28d0f7d008e00b8023008e16d4b9b4047808e005c044846500a5022602a8089009e57fc0238b051566005c0288e0714762a9c1ef8a930856025c53540478046005c02395ff002e1ee4559846501b1022601180890fde005caff80890f722acc037807508fa036606c8c1316190366aff8af5002e112433c8acb0e6263f42fe890f121a227c40085d9278e519cc7383750a722a4c1ce957d27410226aff8b050ace2acc01180170892015402880530fd22c343959341147650142a0893d1006169427384eb09ba29aa029d5ff0046005c0378075188211f2011c0230492014a040ca850902296a029c0230af6008c2ab8053002e013c02893330b8229ac2848b050dbe06043958a93028a12041a484631475014ea0d8b0c804757fc9338a9300462c340408017156614f402a921900a242142248acb28ce24f440180530c6e29ac2b48ab880a72acc0388075160a014c535851513d1014e039807500a618f431c86cd0d25014e02a80530bee311c570408180462c3493380170ac228ec5658731161a2acc549853d1596519c499931d1272239c49d88b10b92256c027808908920154029805100e601d41e796e5154650441bb80d914d618dc9838b0515c218e43a085ff0eca178c3d9917f025a0202011d26715262acc06f8563004601ccb83898d03622b2c0d6916081bf14ec9f98a3a802f015402799050472005c06f8369283635c42b38aed15422bd402a8785306e1acc4fa814514fa14f44679347095255d41a7923f136d037e1b4804f0112014c02880df04de0454838827120a9037e06f8369047235c42b3804f0112005c037805500a601cc4e58785320a161434f8265140e2acc5498005041607cc16396a7147602f47b582711eb5045600b807301be01bc1b4804f00a609bc1328005058e0d1c1b180551ce664143c2807100ea37bc1b4804f01120154029811504e20d3c8bb917b097a276208ac36900aa013c87a91ef23fe2b8c08a426f81be0da46b8804f00e2015403a99050b0a39cc4d49837134626740a28e650a7238846f789f0847316346b841d9853a001206fc055009e2cfa00bc369002e037c13781d900aa013cc5086711362013c02a98a104720f7c3ff8275140e264c3528e730f62276213acd710ace60dc19b81450ead09be06f826f00aa013c9a098a1147608e44cb834f0f0a274a137c36903b3163446f40df86d247e402a91ef074e013c04480df00a645cc028907126da45240ec88952039005e1b489ef009e01546b898a10472271400b83ed0b1a2c3200bc04f00aa62841ef8a8d0f2a08e44e283cd268228cc3558d710ace0224038806f00a60144039807520e247e4769917323de037c13a826f074e5cac4c380170d123dac40883f711aa148c240838920390fb61a7878513fd0da66b8858d1ae216142568d710f6e157431d836907da1e1450387a10fea1e44549863714d6120439996d3059660bc3dc44ad8f6e15743d0863b0fea35c41b483ed095a01540278073306e158431b89d51baa02f44dc8163094912b62c284ac8d67054cc1b44ad8ace1a7431b86b3128a2cbc3df8a47095a308452046b38f42) (ReplayFast.packedGroup 6 0x70c02581df23aa406c1d580390cb100ae3a8875f21d646d409b808d231a1ce409f90eb005647ac03d851300fa47747d98f69011e00fa0eec12521d600ac8f58ecb0b1e166c2ca859923ba47a48f183c7027e2abc39c849d09aa0bd40ee91b483b707ac0ef81db236903d607480f523b9078e09e90ea83bb1d7c09f90eb00f6023400240f581ce038406d918d1ed23ecc23180f483b70bcc8b7402b82fa05e484c90eb1f6600ac80d41c3877a1e043b882f305ea0dc4b6141c181ce36ca0d7c0f506c904f6098901a81eb5524765823d049a108a072c0e52a8103ce1e48467011502be20085572abd018e705835d1c71010e24584da803f369400f956b1b99007e2c3801f1d6e078c72e80af027a3a9c0318ea90086075c0ef81db1d8639c412480a501de03cc7588e151b0235642d1827108ad010e6d2803900c63aa4057813d03c63974025801f1d6e161c2e785cd0b96070442b8855115606bc0fb80f51ce2010c75883b31012035c55d82f880870f0407b804281eb02bc0d781f70b9e172c0f18e5d0382213c4218da50072018c754804b003e3adc2c396fd1d620f040218e1501ea64ac6ac41af8b9e172c0f18e5d0382214442680631d5202bc09e801f1d6e172472381af0442070c1d983b71d623b0c05281ff1ce21e6c1138d588387173c2e581e31cba0704428884d0b92391c0d780af10ae23e442a8da50072018c754813d0096161c40480d707123b0c30e82a30d25018e6d2801f1d6e0ebc75381e31cba161c2e785cb00c6227444888551062070c1388d8102ee19c2057c1e31cba007c75b85cf0b963a340ee81c110a2225c05782671d5102be74681e31cba07742e785cb038221446d282e51c8e007c75b885711f20e2c761882926f6161cad69629044200c4ad583e7017a04346ac800d015d099e2e685c904cd078e17981e28717172c2e4876103d60edc30f42f987163ab20f1cda5074a3a32031c5cd0b920df200fcda51a86173c2e58e1500c6129c251849f05ea3aec74681e305ca391c00f81c10d123974c408ec2803f2144427882910865a446f68179003e3afa031cea900c6369474682f90e121c4417e83a5a57e0b9472342f99d520e940f18d430b9e172c25882f9027e161c2e685c910a2213c44b88770a8e2cb41be830d1d5a3ac41d8875f09a616dc5678ec283c707740f18e5d257e391a1d2ce15027e161c2e685c9093a3aec0318e8d074a075c03481e706fa39c444b8369108a393c75843a58996018c24e87170e4a1c3c70a8da50072161c2e685c9074a0df444b889110625a44b708ded001205dc40380db1b010e961d883a51d863ab42c885ef05f9018e70a8da50b9e17342e585c905e63a9c72e86af038221444298829112e207cb4896e106fa37b4006806302ee5a2c6c046af83b61a4e738835f1d8d1a266a185cf0b96129c24f82f51d1a07ac17cc1c11cba0bdc17c84ba8ce355046f645879c2a04c46d245838b762184c0743778eb60b5425d410b8626042c1bb441b9276252420d932e80a70d3c14e80528aa34e6409c812b2669149634d95b089ab13543a88cae892719dc3d6893910e224ec9de8ef1059606b4103895511122394c8e82ef0c22184c70443d387a20f4c3fb43df8ff659721edc8d312924bc429242c18ad6113402740ad8d660f6c5cf80ad171e0b041828b9309d61d0cca18b9d172a14f42b498e7083224f21edc2c10e5e02b45c78305172613ac2b683db172250845ce89eb07be2e621edc2c10e5e124c5cc855107b6071a2a8c305172602b45c782c10c7217fc5ca4493860a2e4c0568b8f0ada0b0427583dfb2222e521edc551173a0c145c980ad171e0b0439783df2d52055c0ad85590bf64d4449388010ce10e7e29e8582860b02b45c783050fc21fcc3f58b9f173a15c45c8856f073d0c160568b8f060a15c45c8856f2bfe2e7a182d41b060a2e721cfcb99058202c45ca43058ae22e44182800717190c160568b8f28020b02056c305173e02b4ca18b9c860b02b45ce8305295a02b42b18b9c860b0c1405687d717390c165cc8305172602b45ce82c1073e25243f1924f17210e7e1608605172612d477888f511f6611cad388a32b1a2e52182c4e5038d02b61cf8b93015a2e6433c82c10e56122c2498b910a7a1e9449d8939126623d447392430fc62e7c2c383052a120f6a182c7550b0e5424182449389265fc45c64493873e2e4c16080ad1732150422686b509250e7e1cf985117210e7e2c782c1015a2e6425a898f000e2e3429f813b827651840e3411d8aae4c12056c0ad172615d40568b930fe64cca056c0ad27a62e7a056cb9505821cfc395926d172202b423f856b096a639c49d893912663bc44739243268e071cbb998530bf61d943b194cf060e139c587839f023a0fb2338c2c1290e2e349349831161d0b0635f8b8f0ce22e6c35f8b8f0d122e645cb8b9d0d5e24cc921869305822e4a357cb950d262e4c35f8b8f31ce519cc158b9085830cf45cf856b268e0b02344c6bf171e19c434486af17391a263498b9317360cf45cf856b0d121afc5c7873312ae16243a2883b038d1a265cd86bf171e1a4c5c9853924e22e4429e86888d7f1a4c5c98b9b067a2e7c3578b9d0e665084359d26717211abe6098b9a8d2715ec5cd87f10aae49ba344cc13173919c69368b908a07140c25c45978902))) (q (ReplayFast.packedGroup 6 0x639458a42638e5e1cfc1318335069a2f1414b98e519be3274302863887d71cfc5ae8ce1066a06b41a68bc902b2450485785a10b3e44f489f98e5054d0d0e2fd954f2f4908962ac81c681b700f40ab873f18261a7499789491de223ec11283e52b8e3004c4c95a7053a036c056422582ae00f430788e52b4e571c592415b844a056c4f58c2e82b708940ab87bb0e7600f439f98c7069663a425986ad268619d467f8b6705960cd4a9b8bd5249e335c1e7815b0d420a5caba42258ac60d2c0ab92410cbe197432b98c52b8e603434e873b007a1cfc3c98343044a31c42df8207066a1cbc165801f249e334c1e78961120a56644a4851d304d0896c06873f0f26098c1f5889f11ce08940ef43eb8c1e243c4a3815f312e609cc0a82990892159cc048b168687603434e8c2b16561cbc472860f035a238c44f85db24862384487844902be273c2f68299015a10740e3424195d2000a112c47f30e506fe30781ad0d3a11342ed419f8e021c0c07d415b840e0b2c2e4872f0e7e1e4c6c38905122214749754157833e650c1fe97bd007a631c1a585630f6a06fc0ab8d0504c62db20abc03d2f7a0ff4ca1819f318e0d2c3da81bf0ac6304c11283e50e5e0b2c19a82070482127c65e853502b6055c0a283251106239c9a885fb0c0a15646904241891649c4673853b18ee1aec3198d210c0a479a112c3fd033e00f4ca198c70ac61cec609824107d6183c396844d0d7649c45b183cf0a764fb41ba944309ce140427e822516fe0d0cad781fe87d7650cc638241033e00f430785c907fa5ef41a587b5037e158c39d8b570e8613ac0ee879f08fe61aa120c19f007a0ff4bde9943318e0d2c3da83ef037f2cdc61f8c350e5e183c0d688e5089a176c778869f0d3624b405681c707d64c6460d419f93d61cecca183fd2f7a00f462698c7069611142b1872f05962e141208d131a4e171c1038335033e129c67a419f9a4e17245c283350b8e0b2c397853b037e4504665819f2bca4b6a253c73b091a14d4258814506ea0c94bff85de893f339c1f48cbc87fb650cc748c852f7a0ff4ca198e918150ff61a595c732860ff44f58c9287fb650c1a5803d318e2d1c1f7c56304c7496416588e5040e0cd4c004223a77a3bc42e48207066a32fca6793dd17ae1af41f798748273243c44f94ce81b717ec38d82b2807b493c609941b0fd218d43f5880f007a036c09c849f150629fcc63834f16be2f2cc728ca318063404671413981b6304ca0d87eb101e1fa431a803d0fb2546cbde98c70696158c259873b31d219d4131869d089a0f3c29d82e7116223ec1fe98990272129c11192df1875129e19a801f30e904e647d869d0b7e04e496f4263980e156c1a798e5175904e634e86450d8e098cc4b820315524d3458f40db9826506c3f5880f0fb233e4c748c970a765ef4c638b890696158c69580db035a4504af293cd06c100f6a0d87d918265ef43f486350fd6203c01e8cf9318e0d2cc748139192d1016a088569119904e61e78c511712036cad2801f110a221cc3a88d50d3e1a6ca088bf71a6e4c64667403daf7a304c01e813931d231aa09cd8c72836304c3f486350fd6203c2b598ff0272304c1a595c71902289451485728273304cc748b42807b304ca0d87e90c6a1a743f5880f0cf61134253856b042e10141e788990a7617a446a88b3007a0ec4a2082e707fa148c2d2927311f602a438080e1027262644b0829903d2080c11184f724b62602253cc1328361fa431a87eb093e631c5af84a72ffa63fa253c80f0ace15b465184a725c220ec25f44a78d3a252447d989931ca35e224fcc132f7a30921d3c0d109790a4e89b915b0ec2458a0d9c6633091048609086b9074e0a4c26984d9043206ca04dc6b90135127604691c688af05c40a2858288271ce42e887510baa1e221d2c3a50ada548a206c60f0aa905760ae9326881316242774405879e14ec226979b05cd0fd6441851f06490f9e49c894728a90f0e79982e51eb10f0616997ea86ef116c1bb43b98702154c25843b78d1a0f0c1e58412876758dc9d285eb19310ebe28084fd025901c603890ef189243ca1d5c1b106c10e965e7856917810e5e08f803285770aecc22438b8fea00321b8c6831c810ca649e856900a90be63a3848128a224cc3d5863f0c86510217ac29f05424cda16fd3512b1650ea151cddd07e9099e0558e0284ab0cdc006424d8fde0634771423d809a012c8bb423b8e2218ba113c79705bd0576c72815c844304fc26a41ff8e5a498204dc0a3013507de073800483c7193c29440458f7601120efc89f122d07763cb891c83b7116c11d41c3877216c20d7c50d0a1e022a0c6c3130fde1d442da413d98121f545d740f586525b6c6d840db98a20cd45c440c3891613f41cb84e0811f29cc2a7407d8e12199a01fd54f16f900ae05e825511d25e8c1e08180801b0034836956b20350036015901b21d600348f1813903ba00fc40d8fb2807f43ac0ee901b005610340bb90988057003487580e901c2036c8ee8f691f6606bc2028409095500368758125005600fc55780f503ba078c0c6901b108a20a4421938303ba43acb3c9691001a426406181771f6500fe0ee90eb07460f0c1de83c70796474c8ea91dd23da00f402680e903b604f49cc402b8a1a077409290eb1d9600ac179878101121de48b791ed01ae) (q (ReplayFast.packedGroup 6 0x16540588c050f2227344e88c01056219fca3380ad12661a9404a88fc8c6f02c41268c04816302c416a8bfd0c6e1f862a2827c85ab054c16a4637abfe302c2ca8733016250844d68bfe8a8b162425340b18b2a57fc6058c070e7e1cac2a28bfd038a2ffc494827d0ade02c460045e7817203e22a2c595180e1cacaff8c0b24da09f413197cd0a720b6a131c57117fd07162b5853d12ad06f60d881c5024104ee0de87f10fe61f84628862f189a202460587910ae2206c614893902761d0c24081df187d04ee3f0862f0ae230a429f8a010b1e04ec60d41bd8fe21fcc3f0952b04c6314459b862f189a06f461f42638b5e54ac3f887f30a8a2cc42e89269127624cc77892430ae2308c2f389f3187230542fd993310fe1a9413145458fe218dc4188545184920c63f886370e1216bca958b3324d224cc92198230bce305a31bc5af2a5618dc2b886b3106215bc2f386c090631554c1389491de2239427b46378c6e16bca9588310a8a1c32418c72b0cf21cfc34e93c52da224ec49c856711f6239ca068a272f2118de33c869d2a5620cc2b78637106120ce2d785e7164e06f46084831b04612042b78947106202f434e86792da21cfc3c981df1cf520c62d78174904f155c0b64123805e009c091852c903f2d745b3853d0a9d09e63f98278903718bca028d17186a15c46144817879605040454811824a4212405c5891c050e2ea33983d196d00f601e838a807f00f401f413d807a04f2267c03d099d0dee01e837a8e1b00f43864809807a2952403c03d156d1ffe01e89f68ff700f4b0a44a5807a1292108c03d042117e601e85f8892b00f424a47f7807a37623fac03d1c1d0b4601e82d0804300f401043b3807a0eca3f5c03d1bc91fa601e8d568fbf00f46b047dd807a35da3edc03d1abd1f6601e973a8faf00f4c8747cf807a5a1a3e5c03d314d1f2601e93d88f8b00f49ea47b9807a4f3a3dbc03d27bd1ed601e93da8f6700f457b47b1807a2bea3d0c03d0fe91e7e01e8d028f3700f45854799807a26fa3c2c03d15151e0601e8a868eff00f45734779807a34b23b8c03d160d1dbe01e89c28edb00f4518476b807a2f323abc03d17d51d5601e8bbe8e7700f45304723807a297238dc03d1a511c5e01e8b868e2b00f464a470f807a3332384c03d189d1bc601e8d108dbf00f466d46cd807a2aaa360c03d18311afe01e89fc8d7b00f44fc46b5807a33da359c03d184d1ac601e8ca48d5f00f467646ad807a342a34bc03d1a311a4e01e8c328d1300f46584671807a34d2333c03d17e9198e01e8d408cbb00f463c4659807a2f62327c03d17f1191601e8cc28c7300f4668462f807a314a30fc03d1a71187601e8cc88c2b00f469245ed807a2fc22f5c03d193117a601e8d3e8bbf00f45c545d5807a260a2e8c03d1895173601e8cfa8b7f00f467945b7807a34c22dac03d15d516c601e8c908b3f00f45d7459d807a31b22cac03d1811164601e8c8a8b0f00f45164583807a2d122b9c03d1641159601e8b608ac700f45aa455b807a2daa2aac03d1669154e01e8b7c8a9f00f45c14547807a1a5a29ac03d19c914a601e8be28a4b00f46414523807a32ea27bc03d187913be01e8d1e89c3163c23e843a89b73f7c80985a3202102062858507030101d62e083690b85014602880750b32020226cc4530c221b0226ac14d16b5134e358862d0d22212c04544c9809a012426444cba7de4d2404443e38bf65e5215dc6a7011618a415d42d58a9a167416a82d307c5079e0f38eb8897f08149de87c5149112f62e58e908967054cb5443f58f2e172c3a287cf143a246c1fa44a7824a24021ecc1ad1de24ef4a6783d90bf6553c056449f8e8a1784479932e83cf06b43418735040e0cd4165888511063bc49de8871197e4f74c8e82dd05de0ec40f38e0888ff172c3508960856717ec2ff82b2888b1e4c921948311dd107644f8dea87fb185c30a83f886971d041a5403d8fae00f21f7c72f2b6e533a1a5c6050a490d0e0d68cbf2ed608b2182c5fb0c0a098a053c14f019e029a131c2b30609001eba2800681d71a54aca93772e360c240754245929219f4ac34241848a26e20dfc2cb0e5e246a0adc69f3205055e1e583c90971036e16385652a9103660a08781159d01d603a90ce807b5ef41a598e90ac60364c34815b02ae06fc2b5803d01b630142958c0081b70364c63815b02ae06fc2b580db02ae00f439f815b037e15ac397853b033e0f3c06c98c730d21eec6098c3916621a0455e80ad31ca090206cd8c730d2056c0ab81bf0ad600f439f87990e76571c2b180d90e5e0b2c19a85bf0b9214ac5a0853b108203ec5a8847f0eba049443184bb05aa61742c4814f097903661318157037e00f40ad85632b8e631cc34873f18261cbc165834d068600f439784b30cae158cae3873b318e61a40df815702b61cfc3cc83ef01b263945d543ef803e15ac29d884101f611fc1f78bbb17be1d740d68c6722810fbe0ac9141035a0faec728cb68687007c58e8b41068614ec42091e716a24c643194263803e158c39d81bf007a055c0ad873f0f261a743f18949128e251477888e711021cbc165891b08fe098cc3985be84c7081cc3b8324837f61a40ad8c1302ae00f4c63924f2b8e12cc2b186570e5e098c6118b2917fa06fc60f426387d61eec1318b3b07ca617c295834f143e) (ReplayFast.packedGroup 6 0x4642ae819531c64dfa0cac11902ee05e40ca8caf156a10fa0cac2fd0956065c16c819516e603dc29996f90385065649a837f039a065221cc17902ee10e2247c2fd155e14143c782d3014a07f471b898485fb556499182fc88df30a429e862e88db203c6b486b50a761c5222ec563066e2c9a22dc6c1066a158a22cc1c7066a154a216c75b0be50f2e331833705962024196949f07962e22196c6630fe618d433c832d18a25b4c19b893b085a2fdc16b820b0d3e2e241a3952b0ae2007c64b896119f110b62169865171110b61968c510cc60cdc16587330797613c6e9432d8fe618d40a8833f065a0b5c93f8b8887730ce46e943b5892e0d9a1d1c485323a07aa122c69d048a300a1cfc67d1c650e4e2a6845881131d3c92f857509f6122c3a799150726140c237808886a7159c03a43098aee060a17fc28b079608ea151c21b1665050e46b893f073d049e23598e081773f142d18fc0816b1a7c25f406b80d600642d7835f06ba290c49a897702ea05bc05d984d16e602d417d82fd02ee18344f39904816b1c4439283b9063101ae2bd8df480d316043ee401985860adc22d80190af6164c25c4019806a0d64aff818d003217ec15b926706660a64034818d101e0adc0568b2b183a30d434986870d4a5b442b395fb024a0ebca8392da80d301a458b835317a101a640795ff30262db41a98d0480434cfc05a838104925bec18c875b2e5100660c682c3058a0adc22d803506b20d74216802100be212445b93cd0cca57fc40780190d7634cc09382a302ce01a42a480e100d6046404583a3273211741848b711ace425a035c05f109222dc42288290286022c1d1939908ba35145b84069831a19940938d330d561aec1d784a305fe0ed40c1843700d601a42a1406b80be212445b8845105201ac0308b7108ba331a035cd3300be2114414939900d6351450143b5823205f434542ff888205fa151c18d05860b1415b845b006a0d641ae842d0d564cc4aff833302da0bfc1d7846d0ace05ec15183b488db0bfc99880670d16091c30686c52e510bfe99884ab2ab24c8c12382ff04ae05f4033442da6621994355816902c65524c36817f04ae162408c8441157612aa010c2b7006a0d749e693312bfe499c1ac842d02d2123c3d185f907660d3c010442d85860adc22d803506ba4cc41ac910b085a4f345ba95ff00321aec3e08b4d106618c200cc6cd156225bc4d389e308da0062419c03b1bfd1f0601a835d031a203c1ac830b21c1049e16282c3031a1aac09385790252022c1d7866f02fa1102216c42d048e43f2236cab1134e0d3c4f143b5974a09f463d89fb012900d616182b708b61aec3e0846d06c61b8410893cd0dae353c02f80e9109222dc22e83b500691f06161845b08da0d7c258c211001911b616286ab0af61fcc25c866f04ca0d8a22dc46d058a1f04163846b01161b8c1ac8119100a05340a7816703ab119417d85591a1e116c0ea84b1106300c4b0e47c184221b94006479d88c233623b9c32929d90be62b782f88e1f1bd4a4946fd8e92064210dc21b128a0cdca8a934f24c918de2b5856d0d610fe638086fd25fd07ae0d6889f10e2533c65f82dd05de07ac1d883f88b2b0b5c38b8b1f0b2a24cc94a9315166625e4319d5ff1711165638b86792b024c5459943f38b5e1e8216bc3f305ae081414e93150b0216549ee8c3b0cfa0a4438d45958b0221649de8521127649a4384458186760cd438443f3abfe198c16b97191a550b5e16b8371a62a02b216bd5ff17ee199c34e8339040e0dc449992430cfa1ccc0ce814507e6203c37c8023024a0b5c0c143f3aeca008cc11857117950dc6934866685af57fc5fb869d0cce4c5405683390b1216142bd80231796203c3a388fe80471c3c98a8c172bfe333c0118a5f177a0a5c6608cb92bfe333c3a29315182e008c38782550c6a1a7452f8bbd0d0e16049e3990132660dc449d83cd0ace23ec16b932684ab1c3c01195ff199e4c5460b8a5f177a160465c93c7127624cc778924304aa33049a3856709310956c75954e80472d4caff8ccf0b024c5460b870f0e66165431a86792da60a4449d8bbd1de223ec12a83472fb224ac3d0827d0b5e330431a8581197218ccc99958900460fcc8f34595a62a305caff8ccf0e1e160465c867f05220ac45de4581a62a305c19b870e84ab4c5460b870f16a60d1c12a452184160d3c35287c084c74bdc400839e81630b2c611406d879e14fc3b9806c812b02c460295ff181616541268c070e7e1cac13188310c6e0254aef8687068e2c92131c333012b0254131827d0b021482131c8312bfe302c2ca80b1180a0934603873f0c6e1efc4a28801128e239c39580950f3a098c2758767060e0d8c0a983610a620afc16286d1164a16acb7994a484c7098c04a4637812a57fc60585670a4209f42b682628a434a0c04acbfd01623014aff8c0b0b2a18dc603873f0e56025429088310f7e577c4a2868725ee2004592839f17fe1fccbfd4831abfe302c352881b8d42294c0564521abfe302c2b7856b106209f204ad5ff181616545fe8637180e1cac0588c05012a09f4a108520812b2ff4aff8c0b103602542b5883192522ffa40dcbfd016230142ca853d0a432ffc19d87f330aa2c9204ac5952bfe302c5fe8637180e1cfc395949d28d214842438489033e0cec59295ff1816))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc0c686630e860cfc31782cb0e5e1a5c2e68481108207742f585fb30b500de0578011006e03840ca813f0d2e198c19f862f0f2e0b2c2c485850c7217343a184eb090225f43bc413f868e00dc0708195002202bc19985890b0a04fc5b68b8916c62d5c395853d0652650209fc0110b0a162405780e1006e065409f856706ba0d6414c833302e6203c0118cf905ae0cfc29e826302860cac06a8c511012237442f82070c7a5cc4c8d81ab01525a9c72988791f5d05ce00885850b1200dc0708195015e159c14c83330afe1cacca08939117e239c0b981c303aa1d0c0d38191067e30a20eac33f1869070e19f8c1a834f1bfc38284eb26a2130419f85fb070e5e540e34173866602bc01b80e1032a1cacca08011053205cc55883411a0905ce3958589066665042c280c1197a05cc6734195802202bc19986351a2617a43958347170a0e142c48585199633d40b9c53d06510386008803701c2162431a8299068e05cc3958195067e30bc5b394e90c7906560088347015e18d40b985850e561cfc2b3829906660cfc0ca94ed1266490c9a387bf2aea1a9414b880728422f220cac53d103e308c0608ce082e70d1c00885670c3a153c19f85d1059637a439784950213161414b85bf0b2e16da070c011006e0ccc1a3833f0212162434e856702e619e4b6880e082e71a742b38299032a1efc4a488fb02e6069c38b85550c0a0d3401f8572834f1a742b381950f7e069c38487b30f62340438d41a78532159c34e81950f7e252447d81730c1e13dc14c869d032a1efc4a488fb02e6183c1a685292a9e1ffa0b9c17302be19f42ad41098ace0a6419985fb0b1204240b9880f0ab60e7cc13417382e6609c4a4894711f6239c0af867d1c26158a0b9c717048a008a084c69d0cf22b34070c80f0c56008a01bc35d06b200dc27f828b25b500de1ac835d002200dc07083470212159c14c81a70bf637ec0b941a786ba0d643a893ee832b1bfc3a387c50d8209643eb41738d3a057c487890b113e490c3df87470ac6533c29141098666354c33c8567053224ec49988fb2486057c99785fb0e7a4fba070c0370022159c070835d299617443bf85b50ebe0d6419983470a9e0b2c12c85ed056a04242db93471a021852070c35d006e02bc008856706b20ccc1a38e1929961d7c14c8173166249a449d8ef1277a30e40d69137217e08b424d80e110f105ce399829902e60ad408495750e8a1a8441095de82e7086c1a78b1d01822f7a084c7512a9e3a0cbb093bf09b903be2e493dd10be1c1a01bc0af006e0cfc1a38b6d186a1a5c14c80c11a0900de084874d02e606541a380af06ba0d6401b87790bbe1c643d34037815e04fc008835d06b20a6419980ef11ba24346a9893b12664ef498e85670386081c11980c1045e00dc56481a70b121614399819d197a339c0a3853d27fe23dc1e9991b10265aba0e1c5890b0a2d5c5b1853d11ee4fbc325972481831cc40604195815e05cc09f835d06b20a641998347067e4f3459b862f140a30fcb8c81ad01de24543999149226e42fc374890d12760d5409b864d277a222c36384d9045655a41164173815e0a642f48d270e620d1c19f8b850b8e18f46264109815e004408487bd068e0cfc5c28c4d059605cc2c28cf482e717a4399853d2956162437e8cca821302bc084813f8cf219f41a385de821302bc0088333021204fc07788bd0b1216141a381950c961a6c6778d21198a14f40b993c6832b0a6405780110ace0d741ac83330d8606545bf8cef1a42331429e8143278e217c499931d11ee194c9ee41958bf61e2c273823b0bfa32f46738749266a043caf04173a58e23da09fc299021202bc30f869b0ff61b0a084c0af121e243444f80ef0c3e1de41a385e10bbd03be40083331aa503060d6863c815f0d74a4440a596561a4c0b98c2a80230d743e880af03060624084835d06b2004415b82c302ce065445d86e3029a0752021d0712ad64072008c13f015e060c0b1818701de010c1a3810906ba0d640b388bb078e36ac16380a507aa070c28a854b0a5e1d7c0fa81d70182004443c80e1078504fe057818302120d7411040af808604241ae80af027e08860b38e02827f04fc0b388ba827f04fc07b8caf014a088426540af823206141b480ef0212010c1ae8359015e0b4c17f824b2a6210e428a8e031c0211da17fc2af00360602057c11f06d204540c280ef0212010c1ae835908722dcc03e82ff0a2a380c23b80af084e03442014439897e06121b4c10906ba04b4149c6ab08d619bc23b41959c060da445d4011a39a004489b4109891e10e4021835d06b20d1c0ca8109283a0a4c25fc0d500350a4e125807d05fe203c5068d930a2a07d43bb8293133e06b464442ff8a0a1d44c7682ff0a2510e621c813f091e061c1a382c6891f0afc19f801888730d64bb642c781aa290a021c04306b233aa021c2c700860614077835909fa14045b9878c858f0b1c17ec16725010b1e1ae8e0306b20d1c1d788bb038607bc3c641c381ee0b1c2f195b28087070c0b383af1a36010c0bb93aa838706540bb8108832b0d640c3834704960bea084c18502120d741ac8347067e059c0a784390386006449a8a43032a1d4425f873927de01ec17e848e897f290c49a98ed0c920c5403e82fd83fa004c4c241c3830a0adc1a3833f029e059c21c835d06b2) (ReplayFast.packedGroup 6 0x21c449d88f5277a06b41a08bd705de016453d988d01ca2094016866c8087009c4da8b1d06822f7a014c3371d49009e01396ab008600a431a93150ba2009c2f4981331ca17b2021c04b004e5aac013812500524c5402385e90f421254021404b80524c5402380270d6e1e84a4f837a805300a40238313009900a6013833d0bd24c5401498e5092900a601384ff004e00a41ad858919d500a6013833d0bd2011c37892670b7e085c46a802909161ce402585610b62149c0a2816b08861624038404b804e011c378858915a500a693380470f9600a2023c929004d01162bd8182806b1cbc24087950e8624640ee88bd0bf65134a9040278052187401a856d004e1bc201ac0350bda187430a8045262a1742022c747068a0b2c4a489470e261e0c0a284810b7e4cecb5499130b6100d698a85d1059657fc2f48035052e16dc06a861d0b2e042492885be806b1cd430a4031a4860a5c0234029abfe17a2013c56f0ae216fa010c6b30ed61c341a640198e7e1d1c12a4001857e0adc161800100220d742c9827908ea155c36e86d304de170400c833f047e065c21080a30a6e20c410f4019800200442c982790da61b7423a82bf0aae209c0cb85d2800300640009805024a000200cc001075e122c00c8589118e049c096401982ee05ec3ae84de8003063401385930062000455a801902f205dc21f4019804e164c0c68001156a00c415f816f02d615840709753013a6282000c0270586000405b80f48003009c0188021057e0b14000801906be09941de80b312be03840bd806680330004013803100420634be882bf056e0d8c298828905f61b44af980570142499c00c816b02ea10cc11b84cd028a14e4bca83cd009600a480b90110b363f7a000c027006200840004031882e57b2010c2c3058a205c37083628003009c161818d030e05fc0a98031057e0b140a7814d0042257c2518539017e006435581450ab20002018c2c50a6216b41de826480030afc9e68af9031a5f4415b86e706be0a2417d81292c0a0b6401884cd188a0f34025802916e23f448088f8507e20002014d56b16dd008634685610502119401083d5314215644974027afa2009c09683112ed9009e05d8087006a1b9436886db057e0114013835f279a155c98a802902f205aa014c2bf0052353c04186d6805300a410884c48053034c12940278122158415f82c3058a5524ba98029004e2e0455d8250808b00d405d854d0aae019402240d381a601ca022c6e506be0afc0c181510032094c03987d9008a034e171882a80cb00d436d86e10da21b941af82bf279a02ec2a68561025e14e415f82b7031a0b0c16280f505120bec40c80190b5658140d084cd08660f342178af902fe0514699804b09b632acab5882d20b641ac0329064809701a43ec870d14ce1a846bd87b8806b0afc2358035262a0064037956b141100d62358363010e0b1405d80910ac2155c15f803507121b3c36c84af0e1616ac0b5817902a2036a01ac36305e20bcc15f82b7075a5edca5480db0ace05e40be803504ae4f9c27c80d3070e1f6418f804b015a071c13892f281b70afc23b84b081770afc162895f2ab21aa42e28002816f0b0c162835f102e105c1d694d4816715841db4085a6ea589413e40838b36006202ec6bb1371016e0fa824080af03b40f7828701b64a24050404d86c600441b3404b81763e5a024c6bb0f41004e35d83f280170354025800b218e012c0059171009a45d40b99093034e507402d808501960344aff8119024a01740098049069e015a02ec36f07360e5404188ec8017016c06a80cb01a2002c05b8119023e070a005c00b05e6016a02bc9a10902266a009c7b7009601343cd8a9114d228144e48adf0e660b2c24086a30e925a5a005c05b024a034406580d500b6002c02b805900ba013408c811f038602cc00992c303aa3fa47fc90352042062c2eb87c706f90756004805700b25a8c85d40b3a37a02cc81241c3839607442ac808b022a0f240f641a7867e069a042c05700b2021495b41a7a49a05ce0bb805a81670b948aa40498092012c0268173135e266c35080b282e70124025804d069e1a940e380b313ad03862b09796815f20843d240378ef206b42ef401182e6038419f80af006e0adc0c680110ace0ccc0d387d30ccd069e15b82bf031a159c0d38b1f069e0a8a0d3c18d056e0a6452f80c117c105ce057873f02e6038401b82b7057e00442b382990666069c0e1820730260b2c2c4872f0e7e1e4c15b82990eaa1614294876b090203ba0e1c7d50ae5069e0d381c310420a420e1c72b0b122c4ca1085851629069e2c48a5f0e5616140608bb728422f120b9c33f02e600da070c33f015e00dc00883330b120adc05686a50ace063446c87bf12924ef407082b7015a1a942b3818d11b21efc4a28801057e1ccc43540e1856e02b415f82990aaa08149ee84f6815f0cfc0708037056e0afc0c680af00220a64199880910d624ec9de81a7038607545b68b8916ae1d0c16581910b0a2d8a0eac333053202bc01b82bf056e0634070880910d624ec9de81c3034e004416580c11a0a34ac65e87430322161467341c3966e30fc9e180ac834f16240084173857e0062070c037031a02bc008866301c21a5c275817281c302bc01b801102e603840cac5c90ef105ce2c48638827f1d7426b40e18b0a)) (q (ReplayFast.packedGroup 6 0xc1c1bb8e7706bb15b41ae827c86ef17ec302954f0b210dae05b80dd0e2a1cbc39f87bb00921974169827d06ba4cbc4a388e706c60c1c9fe97770bf6534c2c8435d816e19742b5926d0b390b4e39f84eb1806251c4738767060e0d8a106c7f10626015a05bc0b705a60daa05bc3770e2a1cbc98a809505960dac1ae820d016e09f42b8859d090215bc3a387930d3a609c2228a1d128e242c2c881bf0c824d321bbc1dd06d7167c05b827d0e8e15c42ce856f262a02541a289451102251c1a7835d0b1e1db42c38793068e0fec38a836989020b2c39781bf086a120cc19435d816e09f42b8859d0ade4c5404a87470b060d742dc859e86bb02dc13e87470f26077438a829705a615ec35c859106131f7c06641dd8af6042a05bd315012a63942cf834f016e04940448715061260540a28945110210d205bc1250aee02dc000813106220c3c1b2830903ba05560b385c281bb037416a859c81bb1ce406e835d02aa09f21aed2c106261d4424581252b761e340dc85ef2fca16420aac1550cba300c4a384810e8e02543c1852481bb1974273850f0a1a13fc13e856d0e8e300c4a38945117e220418982d50b3a4cd408780dd012a0fb42c187f528da157c09e4355868e62121a4c7550d961b02094c00102510cfe256878883ef0d94026911906660c1c0fb8d6705d5067ea1995e8816b4ef4524829d016a0fdc00f835d1d01065e0cf819701150cf601e8000826b1ccc0e240e5826a0392127c491049d0cae29a94cf0ac901de2b080bd00ed0aeeaff804881c7038c0738f48808305dc02082ba862b16342bd800285ff0b5c38b42f18bbe0a7432742e586ea5a0a149c48d072505460a884630091009e149802680b71aec02d40198032009a000c001004d0b8e311802685770aec01342d98d76138205bc0b7004d00f635d803c849b093401340418082009a169c63b004d0b1e1b58026858b37dc01342c388f6009a160d329004d0afe40c8026856f2d9401342b58952009a158c8b5004d0aa624c802683b71aec0ed42a78552009a151c6bb06290a2e35d8e88850f4d64013420f841e009a140c473004d09e635d84a484e314c4013426f9322009a132cddb004d095e6db802684ab278401342538d760a9a00dc6bb003509461ff80268497507c01342458d76290a120c6bb126908fe218802684775edc01342378d76092a117c6bb1a7508b61588026844361bc01341f58fda009a0f6c349004d078ebfd802683bb09bc01341d5adea009a0d3c6bb2abd06869ae8026833f18a401341978c4e009a0c7c7ef004d063636a802682f71aac01341798d4e009a0bbc68f004d05d6346802682e71aec23e416f88e2009a0adc46b004d0546232802682631fcc013412f8d76151a096c6ed004d04a63758026824f1bbc013412380660e6c1eb4109a7ba2eda07ac5970ea903b637d819e81b70a241bb40d38b1e285a015c347005502fe33d82c0817719ec0ad40b7800256fa059c557047d02c63ae81228147000433440718e5a0e3a033c6f3092500e601c83de808714fc1c6403182625a8a014c67b2b35009e01380c50085009e0218929004e01c431a872b0086019c01880a3189a30542b798ef012a30e4a9580070cfe00a4bf640a38086009c03886350e56019c0518af319961d0c058952b1a4e2e1419c8341070902c6018806715e62bbc02185570b1e009c649853f0d0a12043c882cb066e1eb449c84831236173c715818f03c5028e01380710c6a1cac0218031014602c413e853f05960cdc3648bbb2e5e61940a28dd316a102c60338071004e18d4051872b006215bcc7782cb0436165c6bf8297190d028e02180272a5614640034071935a010a033c57d0087019cb55804280cf009c02180710c6a019c98a80a3189a0cdc3d0800d05961cac1a38b85013a374a051c031004e18d4395853d0e7e15aca4e809d828a6172033d315004e019c6898c2f082a63945ea40838b121d7456840718a8a010eaff8042809714f419b8772808701c4018851708f2009c29e80431996012c64985611a4e639c499931d2c4e0514194863502aa313419b8082809700c401393ff0e62349a021c0710062145c23c80270a7a0274c9c804318424b8c3df93470d4a012caba40438062009c038853d013a64e428b847904fa0e2c499931d26360514c3f8333068e0cfc0218c14813b1ccc0134071abfe32b498a8d130e8e009c67f85c9006212040338823185d015e1a38362806300c493680310916009c04e805718461144268927f0c6a33843948b5d06760e1449d8ef1299e5f9ca7a405799ea009c19b80711266148402b409dad5600c693393152bfe00c2041d7b1008500c60138c23066e02c465080310c6a1d0c3998cf5069a01c45e489332486619414b8b5d19d2374c9a381452e5e348a018cca1004e26b419e8cd719ea1d1c0aa8c23066e0d340388bc9006224ca038c027278e3382033c0270cfe33fa032c3e70f22111448d89330e1d015ec728bc880970a5c5dd4047828a0ee2021c02710421ccc02b804b082a011c0214057a78a009a025c02710420b2c399804b1ba6015caff8d2680af081c49c887112764ef41658733035a0d045eb82ef323a01643109540809757fc5c24047804e2084399804b008e2d74a1098e516a1012e0138ce128420faa023c0270e660b2c6e982071272) (q (ReplayFast.packedGroup 6 0x1b02066cbc70522071a036c6792e8a016c29f87ab12660f3c3c880cd2e5e0a5cc728203028a5b7c0368cc4819b15ec066972e8257112423186090a7e016a074c2ab214903660a2946c819b56ccb84814d02ba072408c839c818f19e459796d1004502de2b0805a812b19e426c946712763bc4118893d10061b1c30085a9053e0a8425040638c72198c3a1806309ce016c3bc872d24ce17342b494110902234445f88e709824d440ff80cc80c718e402d8063012a198c2a684ab2ab21cbc1ba8779048e1a043e782de812b0a4c031c62f0c72017c126805b0b9a504498e88db11a222fc24085690b1e0ecc33184eb0e8602542d384c3089603a409588e70f2e1dc43cd80012672018c73e81be80c707a40e0876880bf57fc02f80b700c618e493380c6819b187c1c383e2818f016c226858f0cf617341d980950ad20fa424084ed09d2198c45687392822234c47d83e90cc609743b8879b25824ae42fd8849157e0f8417a861f052e193a031c05f2bfe18bc93685450cc6016c2e683cf0cf6139430f8ac10d36172c3cb890d1216491c1138062816f02dc27f805f0b1e57fc05b80ab007a031c3ec81410b1e012405584fd03020d92063c05f0b1e57fc05b80ab00920d8a05bc05b00be11342c795ff016e198c0248253018e00f402680490cc603641ac8347245a001430282f12a9e187a063c7d900ae0364916860f0ef102deaff805f00b61134273863905aa02562c7805b0b9a0ecc2024063840e193cc3285de80bf57fc02f869f0c9e1a6c14b861e80bf57fc34b89292bfe18bc02f864f0416016c34b85710b9a0f3c3cb867b0c72120416589ad0cc61cbc3a181951209017eaff86972bfe016c0ee8663309e15c42e683cf0c5e1e5c33d805f125218e43a195e90ace0a5c35c80cd0c3d017e46b92450c5e017c2ef87d928d9017e46888e711a623eca4f97d9068e0834196861f0e5e4c4201ac2cb0069016e05b805b2bfe17aa02dd5ff262a025403180b7066e1ccc16596d312764ef402d8347168e0ee40a280c7027a017c05b8063262a025419b8c7b2da624ec9de805b068e2d1c06382cb0e660ee40a297f718de06443a482971919031e05b8347168e2ec40128c8480b7017c05b82b5262a025405b80630cf2086c02d8655018d016e0a2805b02d5031ec328bb080b7619402f9315012a0cdc031803d0ebe1ccc05b8c7b14722ec434f831304f2031c14c805b25d218240f2845308aa35d443c840e84374c5404a80b7066e018cb69893b277a0b2c3998679168e081c1dc8145043605ac0549549046605fc14c8268843702dc5d8976f1491018e0319315012904f6c4d827c80c702dc09e818f192e0cdc0008063168e086c16642b58a72620c1d9421b860e0d1c00080b7190a083c9e380b91272125c47382b12f39018e05b8733066e28e40318384827b1ccc05b805f18f6078c0268b47088e0c1c103824d192e56040ce8939028a239c436985d04f9017e02f80dd8aae04c4110405f8afa031404a805f016e0cdc3f88a392da600341a38b4700c70d04642405f86d602dc2be80c5012a5b4c499929512720b2c19b8c970e5619e42b88c6f146a28e42c7879109021d0c241891b0ca2173cbc9801f033a0d1c0a48147168e1ff43fc888f108a0d5c02f829d00c502de98a80dd135a037410d8095016e1ccc15a8337059609645d685710e7e2e8c22f813103c624a4588827d070a120409e4377868e139c0408767060e0d8215ac0b70e6603742b8821b012a02dc19b82b5068e003409886792da60a444998ba32486608c1b5c92904f90ad604a82cb01ba15c410d80b7056a2e8c588856f077209f40a29764856b02dc19b8a5f30262d0a10dc0dd2e5e03542bd814d030e057408c8153903a0e7209ec4451265037609e98e5012a037409e8125069e2e9410d85670ad6060c0a98ba2843702dc04a80dd069e0cdc09e821b128a4d1c2728ba884372e94131926d174504f613e82b50ada1d1c05b80950e6604f419b845e827b02dc13e821b012a1ccc15a813d060e0dac4a3894511ce20044368337278e320215ac747016e037404a8733069e2e9419b82cb06ee117c00082b5055264c4632859718e50dde2b797f918c904f63dd8095043602dc026804900020b3409e8a13167a49a41a08c70827b037404a87bb043601340248001059a02dc1a7813d04fa1ccca10836b128a200448a83850cc20ad4588436b84fa15b405b80dd012a1ccca10834f268e0dac9338ba286d7000415a836b18d10d761d38186843702dc09e87e10e8e0b5405b8733049a1a7433c845f0df215bc632413d866e025206ec0b7012a086c06e827d0eba159c1ae813d101e0ddc41d8c7286ef122c9848949128e23d4473807118e104f62b380dd04fa025405b856b10762a6c09e435d8ace0374253827c827b49b463440dd81ba159c2b7856d283a319206ec0b70436025205bc0b731ca0ddc4a28881262a02542cf834f086a0514c2e80b786ee251c473835d01ba093438a872f0e7e02dc32e8001262a09f42758767060e0dec09e833306c10dee06e824d0e2a1cfc39780b70cba13ac1bb894711ce1d8c2fd954f0b2207fc292437786ba03740009315012a16ec9a3859f0b220daec9882a886bb02dc1ae865c81bb4c5404a80b70cba1eec34e80dd0e2a012439f872f06d60ccc1a6859f009a) (ReplayFast.packedGroup 6 0x1ccc98a82f505961e4433c958112725d7c1728337007a0d1c319829705ad0276c728047013a4c5417a82d70c660d1c063c33700790276023832d319d011e06383ad0cf20274ac0893324860b2c20a8733018e15c4c118bcb30ca5cbc0238b5e818f0124063805b0a820aec04e86790e660cbc16d82cb066e24e4011803d10e20d1c2ca804d060e0bac41a881102ce626a063c2bb0092027434e86790e66158419b803d0df2008c055880a813b047415d8049013a031c02d931516661a74399856124a601a46129941007a15ac47f853d1272004441c86ff10e207da08ec09d018e016c98a8b332e8a0b5a063d315013a1a743998069328224cc921811d184a50749368567018d0476399809d00d2650449d88b112662ccc34e87e703f215ac0118567009220ec08e81c7089217c4095409d82d649fc39982ed00920b6c01183af00b6494c612856b013a20e21d7c16b05da012415d8679065e24ec47d83470d3a626414c836485db49fc2b88c252a560ebc02d416ba4fe01e402d85410a7e05ac024422b8d3a08ac30d8736807700ec17643b391ca06621d2c3a505e90ebe39998ef075b24a40114079817a01e21d3c7390ac21422036d5ff00d9018eaff8062867b57fc19e422fabfe08ba0a8d5ff02a100f6aff803c802757fc009432dabfe0cb201bd5ff006d0e96aff83ca874757fc237439fabfe0e92069d5ff01a50e76aff8808872b57fc6b54003abfe000a1c9d5ff143d0246aff8090871f57fc3ec438dabfe32221c5d5ff16050e26aff8a90870b57fc59b437fabfe1e6a1bed5ff0ef10deeaff89c886db57fc60d436babfe33121acd5ff17810cfeaff8a68865757fc5fb4321abfe34aa17ad5ff18a10bc6aff8cf885cb57fc69b42dfabfe30a215ad5ff14090aceaff8bce855757fc65342a1abfe33ba14fd5ff0cc509f6aff864e84f357fc31c426dabfe18ba134d5ff0c3d08b6aff85de843b57fc2e64211abfe2c8a0f7d5ff16c5079eaff8b5683c757fc5bf419babfe262a0ccd5ff187d04e6aff8cbc817357fc5f240a5abfe339a047d5ff1a4101c6aff827880930124126880f027201240388199011e4c54056822d165649a449d8ef10566533a047d5ff101e066409c804900e24c5461a86a5011e2cac10880a5035a066c02d83750ac20942047d5ff011e01c461a86a50272012400081e324ce06641a382cd060e083c05c80bd087a016c2fc82b1079e071c0f7826d2f69023eaff8071186a1a9439f8199027219fc39881e312425c4c4a2833304222004047413980e24c543494049abfe012413e8071262a1a4c0cc826916550126038931503ce1a4c0cc8299002201243a68739043a2cac10881392e3200342fd80ad06be0cfa024d5ff053201c498a8c350d3a06643498731101e012439f840d060e01320f3d5ff00e24c5461a869d03321a4c3989267038e17f40f38b2b053e0a6497480770bf10a7eaff8071262a071c0f38b2b04fb0d1c10e804906c90876aff8071262a1a4c61a81e324ce01dc02d81f90ace129cafc41e7833201c498a869324d23c442f04139abfe01c498a8c35033219dc09c815e83c7499c03893151839023e3938d1700b501c6aff831d24ce01c434b86df0596087432c834f0416078c13e875f011e08440f38320811f0c4c1a382cd1b1a023a13ed5ff063a066440780490e7e604c00097e3066608441668949041e1d4c05e805a83c70d3c18e8199009a0c1c189880f0d2a604c0f18210843b57fc16581990e6a499c36f8697052e1ab42cb98e50d1101c610e827d053e0cdc0cc93c71272239c49d88f50cfe0a445da848b0eba15142c484e5101e01c45e9429f866e06649e3893b11ea0a7c1a0988d148a4c6454e429fabfe0a7c1a382af04f208b214fd8e5169509f6aff821d066e06645588cb304fa2db414f83130e7213fc62185fb05ca2b1a14fd5ff068e32cc19b81990cfe00f41168bdb013a195213ec27d03310876aff81990cfe0a7c55882a1043a2db2150d5ff24ce33742408337033219fc2e482a10e861d244078d0d049a01dcbec805b17b60f3cc9e822712650a860cc867f11190a7e19b82cb033219fc93385c90e8e0a7ca9b882309022d64c328bc2853f1d1c19b81990e620a7caff82cb24ce1ed40cc85c912720a4c48d848114dd0a7e9e38198852706b41038683059624ec49c93bd07461e0a0f3c1990d9a079c2ad427d8cfe0872134c33b24d224ec77883d90bc2071a0ccc2930f3e09a412686790e6609f498a829f04224f144999295248624ec47d869d18560f9466982cb082a081ca36982317a261dc654819907ea33f214fc79f04d2093413e867906264c54615841502c22f42149c2d504d104fe2c4883b027d09f6aff8d0484d357fc68295ff101e1e7c98a8c2b066e604c5e8826907ca0d1c01e822c84d34c5461582cb0f3e203c395833730262f443c89269077224e44999243052e33f4a6293470ace1474a0e8cd284bb4b0cc9342538a8214ec3594231a9be4b1c3e641ff8d0a07fa10dc5410c0107fe2a0867283df1e441b640e5889a03920f4cef10655079603b805e83b301dc02d41c9840e082c2b941c188b60cec22e419580660f5c201837f02e501ae2c7836306c216f4035407583de08dc3358074832302b40ec855482d715c4612415d82ca016a0a0c79f0ae214d209ec6b310fe)))) (q (q (ReplayFast.packedGroup 6 0x5fe4c7286b0800b0aec98a8049002600240028709003e158492986b50ad600ac17f87170026002492986b50ad60a5c338849f0e3500ae1a3949f00f202f422b8666803f0aec98a8009000a1c2402480130d3a016c226802b00ae527c00f866705320af41a79899092e47e44869267082e0eec97b95bb099d00ae024805b0cf64c5400480050e12004c34e87930e2e081c93386b508da15ac1e782e712221bd4076401f85760d1c1b24005857600141a383650532076415d8005293e004c39f931500921a74004867b089a02fcc4c804f1216159c921941d2bfa1acc00ec34f0ed5001698a80050fbe012402d801d0bf6181439780130e7e1a743c98009003e553c01f81c7040e0b2c93386af0ad614ec1e783f901f5007e01582bb262a002400f819080570aec98a80050092016c39780130e7e0a64008833d017e0b4c386926d0381007e00287df00921cbc009873f001200ac00f85728057012402d844d0576004c1a7834d23f20ccc1458364803f016c22680130d3a014c933805b00261a7400487f70ed615ac3f183cf01da61d44a4401d8092001402d80130e7e0aecad3890f11ce0134183872f0ec9001615d80130ac2494c397801d007a0044002801f0056605c9fe402b8576012400980090ace099c31b401f801217ec3f4860f2a9e1f6a00ec2bb262a0124009800906661c341b1856b060e4ff430784f7066a0f92009c009262a09b402f829f06fa183c2b0801304f224a415d804d0f4e0c3c188822d0056551495f84e28027002402f829f04da1e5c165837d24a608742e4872f0e861204477897d11c613ac47280492a5608b2004c01300da0d1c02380090ae2031400e80b51272007c494952b00b60204021835901721d0c2884043b0ca01b200fc69f002601b41a38047001215c4062801d016a24cc39586790aae24a4a95805b0a7e0f3c00f80810416089c021831f1d9d02062ab813b06da0d8c1b292fd28020c3c1a9401f801a007c113813a8027011c0048571018a007405a893b11f61cac49c88e70cf201b41a3931105be0a84bec83370566003432a801324b101b6023801d001215c403681ef018a02d449d8ef111ca0292036c047001215c4062801d016a24e43c8892900da0e140f382cb0e86120440a83e480db002449480c5003a0e3c0238571016a24cc94a893b277a02041b6946d028a01b4063835880db0074036800881030024062801d071e01b400480c5003a0e3c0618481008e1d0c0048571018a007405a8933252a24e4438872b0cf21e4416589ab28da56944118483028a051c0a485cf01c60dec04040e3808e00242b880c5003a02d449d93bd018f2924054882681870024062801d008e15c405a893b1de20eca05ac679054a2a041c7807900b614fcac082de81031e1c1ab401d803a24cc92180c33046011c04086050c1e17ec05a954f31ca32d205ac047003a24cc92180b5302a030cc1180810c1e00244948bb6816b007449992430186608c02380810c0a186c30c85fb304e159c49c88e7127623ec9de869d001203142c7872b0cf21e440e3830501565dd414e820503e21b1c22484b909ce277c2ab89290b8607044eb9919016a0c2c12f40c3808e02043078009018a15c460f8679008e020400480c30ae2031c30782911789031e02380810c0a183c2fd80090ae2553c66f40c38102002433c801d1272239c023872b127623ec1998571262203143868337038e17ec055c2130ab2053408f8044813b0cdc6064081808e00744999243304e159c49c88e7127623ec39f869d00121cac33c85572f21007602382a5066e011c54082a5066600240628571003a016c29f870d0af6027422484b90102141c2f3843c813b011c1528009018a2a0400e805b0a7e15c43958c1f0d3a183cb9085db125a0b84156401d803a011c5408079054a1cfc00480c50ae219e42bd84632e8a12e41b8870d09ce162c0e0856f009e644454a401d808e2a0403c82a5001203142b884490af612e4273870d0b1607042b799111e2d002604e82bb06ca011c15d8009009a0c1c00e80490e560274169873f0d3a4c5433c8299081a02ac27389df124e2004ac08c108157027402380090e7e1a7415d80490e5619e400185391502255c49d856711f64b3c23b409d808e0aec004804d060e1a74024872b0cf20ccc00882a52da2001449c856711ce0ab44ef86190c36139c27985990326380c0b3816901d2060c0c280e31fd603fc1798427047a203200ec00905760124023801d06c6027449389251002490c54098270a72159c45d8365082e380a04ec2bb06c600f40248009008e1cac39f81c5262a277cbbb84e700e20c3c18881252f9e1c3415e808b018635ea00ec0490012011c34e82bb0cf20ccc05596d10ace0bf4701400985764c5402480470e560074199834700220a94002893910e2239c1b3830710da02741ca840f10ce20d40f080c7024a02ac823908101ce00c427880091ae9031e0f3829d06b10276023801d06660a9449c88e70e560aec0088367060e5ddc024886d31ca0a5c1b5401da62a0aec1b18307007a0124023838f018e01c4a4f83710d3e0274a43801d023b01e402d409d8cf21cac14c834b038e24ec49c88fb11ce1b0c43685fb29a60db2023c047262a0bd419b809d065a0e9400682d7068e18ca04ec047013a008c93382f10902) (q (ReplayFast.packedGroup 6 0xb240878259064e07040a487470902130c27384ed0a363a6c0fe805d1e79003e003800b00e20a640048589009215ac007853d08364ef40098b13066e271a009c2990672081c4e38108801f15ac34e81c90eaa15cc0f98747180619f402d804f1292112477893bd0ac20cd41a18528801700242c48007009215ac98a8517000a1d7c199800b0a7a003c3e9801a801f1a741b88555027a25249de802509ed002e005800700220ccc0048589009215ac0028313262a1d7c0078371002619e417c826302862c9c46e890d10be0a74102991b02be43347339180802715ac28b869d0aaa1b0409e867d053a1d1c4a590cd009e168c20c400f800a1d7c18980070022002c0078049001216241a7801300371d543cc85730ede300c6808528802700143af8313000e0044005800f069e01240048589066615ac34e82f913362c4c4a18067176d003e878918f011a46da005c3330012162400380490ad64c5434e85390ac2016c0fc89c10d821f4c3aa4009800e01242b580050626013400981850306034408f811900360024005800f07920f1cbc295851c7a104a007c0050626001c0268049001e07ec18c80910a1a104a005c007002205a42fb8539019603440058005062601340248751262a1d7c04581d725261774019821f022a0074014877b14da21e46f04029800a1d7c2bc805100e6023443d8453220d007621381730802101c1b9871d0845002600380110306046408f8185019603440028313009a01243a880090052022c00e817325261dec1d3402987920f1c01440099c4a0022014c0050e724b0200ec183000a0c4c02680490ea2022c949801d074e0b6200ec1150116004402480050eea037c0da820105ee12ec00784270329006e0098183023206140688007000a1d44189931500e2090411b8a0d1b2654c41b792930e3e087c0708171003a102c2114013800e01242b5800506264c5434e8145002601c40158299003614e441c83db11f63864c4c805b09a637ec36182d10fd60cd4262401b800e004c0388241053200ac0a7814d009215ac0028313009a4c5400d84e70ef6156400e844901ee2dcc6fd878d009e1d1c3e281c10ded00760028313000e01242b5804d00e2006c3bd8e1900520a6498a8545003900a6002875f222a48948e38b7708aa21e200ec56b0d3a14f43e2932f129237ec47d804f0d86168416887eb066a43a200dc00506260a8c21d4013829e05340a28007009215ac0028313009a1d443af801102ce058c2fb80090892004c121976d003614ec02d8739013212ac233851b2526092200dc49d2229004e199856b000a1d44189931509ce13fc3bd86f70ab21f149978349128e059445f805b266a043c2154009800a1d7c21d877b14da378404f8878800f00143a88313041a0fec3f8857b1dc61c84085801b048a01d4051807d030a01ec0aa40058012004c0028571018a001c38486b5003a00ec38b803d0cce0d3c105857b2a56016c1e792490ce25184011856f1da200a201ec009000e00ecc3287168077002400380050ae21ad400982d731ca5cbcba28023028a057200ec0050012001c33d867d00b654ac38b4015852e1912003c01500860014062857100261a74004803d000e251cafe9823003a04f2003c03d0e5e0054003803b060e004c39f8005018a1a7400488bf11ce00fc2b78557008e014c273806b0ec64cd41c183330bf6043c1c380452f2a05143ab8323038d014e0099823129223ec2b780050af600ec39f869d0b8212e40a8805b0fbe0594bc881450ec251c440240478af60ddc166976d097211a40c0403f800a15ec473803d0e5e001c01d830700261cfc062857100121abc01080ab06ee0b340ab976d030100f601d8307000a00f4bb6857b01aa054c25c403d80760c1c002850b0a0e15740d885b30b7a602200ac0070086001400480470012001439d8723018a1b04009858f052e1d541a780eb0a45001e021803b00261cfc00280c50f26002401e86c1061615ec00a9815000e1d5402d86b907b90056002857b0e5e002439d8723018a1b042b886b10c0a172c009873f0b1e1e4c4a48947128a23d447381bf11025dec18085e50ec6121c2448755075213d41a784350376232c0a48014807b1cbc302803b060e004c39f8005018a15c434e8793001215ec01e86b3059612dc4a398150ed6001c0b086b9061100f6002872f00261cfc06287930012608c2408597128e0b2c0ef84f680770014004803d0076011c397803e80770a5c01d40479252191201fc03b00261814b99835112624ff201ec03d0e5e00ec004803f0bf6553c3f4403f800a15c4009800927fa0ab42b781e9125900f6c32803b8026001406285710b1e002401e8043007e00ec359834f0d2a0502021c929000900fe01e8005018a004c00486c1069e1a54291403b807a004cc118947007e15bc1a3852b0086082c1a784810e7e22fc2648871129223ec002858f2a56016c33d80290176059437a87031c36359c9fe822b0c3200ec2a84043800a031400484f6807f004cc11894711ce252447d803d000a031434e8009007e1cbc2aa89df0cfa0a7427386c7089215ec25c403f8012004c002858f3046251c4a28881069e120439f856f117e13243c985b90baa0da201ec013000a15c4004876b12521cbc3aa856f27fa183c294402b810e01fc122843c803f) (ReplayFast.packedGroup 6 0xe141058655044e25840a4814707a2004cc6b85d903520412009c0090e66001c024800b001a5c640cd80110a7a1a7c057893b11f617244998679070a089c32a851f012a11541658ef1134a24f440180050e7217ec30992c1007e4a62006c005001a26b4024400d8012002c006821101721ccc1bd80110a7a02bc1a08370802300240079315001607bc00682b3053a00f2007c2d500090036002800f0112003c006801101aa162400f8186801f007400580090092003c29e854100b6004c92981ee8027002400597f30092003c2a0805b071e354c929853d07460e241a080a4801f0124bf9800b00120e3c33c87ab12664c7494a97f900260514007962705be51b40f74013aff20124bf9800b00120e3c33c87ab127a200c499929512764ef4006801104c25f1431282030036646c017801300b20ad40c595a51086222c1ab4013805e5fcc0058009071e19e402487ab12764ef449e8803001a004431282032ff25f1400d991b313e24cc94a893910e2004c0078d6700121cccbf9836d0596002c1c782ef035a04e2009c00d00225f1c17b800d0022189410180492fe6002c004838f0cf21eac4999243263a0014015822f00b60c5c009402b8cf201243d5893b277a24f4401991b127221c44d582cb005606ac01f83790c0100fe33c84531aea523409b8758805f003400880d503661f9404d97352f8a0124bf9800b00120e3c33c87ab127a200c00285f50b4e113427383a700b500ae02486790f5624cc94a946d127a200c49d93bd046a0e8407885f501ca169a00dc9390f220e140f381ef0e660b2c240975f052e078a007c38f03ce51b41b6400d803a00acbf9800b00120e3c33c80050092003400785fb0efa1dec1b08003053214e43d5893b11f60f8405b400fafe6002c004838f009219e4007805b0a8211343d5893b00e20a6430486990d3604bc00d808f038e088c0f1401b8092016c22680050e9a5e1c3489693034e06c414281cf1d6a006c11c400f80e200ac017800e807b0b7c06080a4805f12b4002402b800a1ce427f92c1005e5fcc0058009071e0034002877d07560efc204400b800a002c15783470661002e002820d009200ec189931500160d1c004836105320ae409f836d00560cdc304844d03b100be002831b023500ae34f800930ca0d62005c02b0076002c024402bb0ca1ccc33c800b00921e944999243263a00141aa834700124c54189807700b61134a08822f05660cdc34f930f0c11002e1a383fb00090026015800b005e00ec1a39267004a19e42c780090e660b6c98a8c0d082a2ecc15780708077150408e402fa4ce0024017803b262a2ca201dc02b0076300c4a2880124d2002a01dc02f24ce00940049315181900be01292670012002c33c802b063a1c3434e87330df22d246a98a3f0682327200fd7350241002e933802b0012007c3588c030f0a1e04002875f262a1acc00585651a0214d2005c005062600ac004801f0d62300c4a488fb00161a741668535053219dc363401f80121a74002874f262a0c4c058812525b61e343598429059206e400f876b005e159c1ae402f84160d3c2dd820912920514432828302fd007e00484b5003d002e01d80090056112401782750d5e1d14226805b00164c5401e402f805e00ec00493150d621d1c015844d00b600f603b8020805f00bc002803b001200ac2c78313009a1dec31b98652a9e1594357849f0a6900ee015844d24a6016a017c02b089a016c929802b089a016c2248009005e1624005876b0076014414e80770ac900ee23b835f19d500be015844d00b600241ea87850f021124002875f0d62300c2b0945d0aca14d498a8d010d6500ae0038048804b00143a88313024a13fc0ed8602803b0774002401b829a045c0c1843702fd003e2b080028017035435c8589118e061c425879d037a022a004c69d000a0c4c00380490ad600240b098e5052e002c14c86250406003c02d87df0a760f3c0fc89c105ce11fc322400f800a0c4c3a883c10c4a086400d802f000e01c43f280d5103a0a5cc72800f003a00ac1eb400b800a0c4c3a8800907820a5c06a98e5000e012400587c5017e016c053801b003a009401d81b1002500ee00283130232143c0ed402b88ce1094947808a804b001418987510782029c00d802f07ad007623083911ba9006e1cb852c8027035440e829731ca00141898161000e01c4be387e52be6003c233846101e6182a007c3d504ba3752005c00901aa207400283130ea20f0400380490ad61a7433c81f90a7a106c41c805b11f6051405386c7313e112408f81191baa00cc1c8808b03625da2004c007000a0c4c02680090426002c34883ed0232343c06d85590ef65db2005c00506260b3415c813f0532001c024856b00ee016c0fc87c5017d002600380490ad60014189804d262a145c34e80090b12002c0388299001e0dc400d801d11f66264009805b004a1584c2682d10ab20534014c11f049d00960038071009215ac00293150a7a20e40a280250c5a071c3a28134804b0174935401d8ad6145c34e8949027a14f420d401b8b121a7400285fb0ef60c5429c8013121623ec921841b0279004e36189cf0cf21552007c007001601c414c80090b1201242b5800506264c5434e800f069e082c2dd821703e625244a288c310ca220413f827b2d4e06e4a98807d05f6))) (q (ReplayFast.packedGroup 6 0x200413192691651010e002800f000e063c00c9315268e1efc0e386a503a602b2019c005002e012400793150d821acc0008947128a239c97b8031a6a250442fd825500b500760029267002e1cbc0078007031e006498a80010092043c00e8025015a1a943df8947117e000c199834700561b04a4586b2800700144a388e7002e4c54007800100920d8400183070ac221b402d86c125c6303200ec005023e043c93380170e5e003c003818f00324c540008049003a0d8400183070a72158402d801b290e0f9c49988e724860ab49a385fb04490076002811f021e499c0078007031e006400b931500920ccc1a3801d00b6008c05686a50f7e251c45f802b0042522c360402b800a003c003818f00321a943df8945002e4c5402497ed0d0e098c5944023800a158402080330702094200ec0050666499c00b872f001e001c0c78019262a006c34297ed1036577a00dc017262a003c02486c128561aca00bc005262a003c003818f0092008c00e80190ada005c38482cb00360d1cc328667068a08244a2814525ee096cc4284ce80370014003818f002e4c54384800f0046012400e856d059601a412c86670032006c01587be8037001400b801d000e063c350801a802f005c02282970099005e0028031034a005c00e8049000e063c399800f004650842b680190002011a018c005002e00740248007031e1ccc0078023284215b400c8001008600c4023c177068e00ecc338303065e24cc92184b30f7e1a945e54031800a005c00e8049000e063c399800f0046508498a8069008a01340e9804700623092026c005003a003c003818f004601242b68733002e006498a80692bbe1a9448a8b1f015a26ec1a08be0808f00142a6804500020104c9882ce808b001400e800f000e063c01180490ada1ccc00b8019262a01a4aef86a1122a071c5bd8ad50682347200bc005003a0124003818f0e66003c01194210d0a19fc02d8821000a001c0c7801719c5010e0028007031e1ccc0078023009200742b68019262a00040218347007661941f3832f10e224cc92183610f7e0c1c35288670159010e002801d0092001c0c78733001e008c2b68019262a01a4af995df0d321a940188159015900c60028007031e245449c8871001e008c024801d0ada1ccc00c95df0c8e0004165882310ce0bbc2428133021a20bc43e830d00c200c458c401d800a001c0c78009262a0bd400e8633071649a41a08320803b0014003818f0012007498a82f5073a003c011800100920d1c01d9865059a1ea4195830706220c3c49c8933004e21c498e929500b6219cbf09411034a051417883032d5101060028001039a0854160403f800a0124003818f262a003c00c80d3069a0e7a017c005068e05dc003818f005d00f600781c10e664ffc3864037809214f411887050e56533c44481eb0ec2113cbbf402f82a2001400080bd1b160a9a015c7b10f661c5c38d8d010e11009e00280010ac20a043d74025800a08640678286803f504402d401d866e0cec17a927f0c65001e002802700020d9c00f80050002009c01280070092007403f80cb01f209bc16281691a123882013c005004a00040d0805b02f6012412b815b004e049c710812d078a0efc0b381690b5a13e44ed817d00de040c0884025800a00041b2401f82de125a00ec00500020ed200dc2970ce1004e35884eb0d690046aa786ae801b00140bd400986fe4c541368797001e09e41659267043a1204003829f0e861cbc004822d071e081c1be80370b92205434188ef10b6220c471886f323a0034a6782dd05de051c1fe4009800a00240988007053e1cbc00782790e86499c10e8481262a09b43cb82cb06fa172448380490ad2018c03c805480130014004824d053d0026002872f001e09e43a19267043a120498a826d0f2e0b2c00482690b9623bc471801100b612f4024855704410026002872f001e09e43a19267043a120498a826d05961e5c0bc800904760b8c2fd838706fa172448388ef1186238ca9094cf009208b416180410166142c125824680131cbc00782790e86499c10e8481262a09b4165879706fe074c13e820b0026084c116838f001200dc47781bf06fa238c42c886f11061a0c11480ef299e647416e82ef001a0ec414d81128027074406f84d503a200cc397800f04f21d0c933821d09024c5413682cb0f2e048c08a85590736016c2fd840306fa0dd42e486812e8e50ea008c0050ac20944163837d06ea32fc116400f801e13f43ae81250b12068c04b8189092e0e64296400f8916020a006c26d045a0e3ca36400b8e8217fc1f740098b920df2003c24d000b001c0048005001e0872002c00700120014116931503c900160038009000a4c541364005801606b40048005000e1ce4012827909021cd41bf875f063a0b2c19a80fd00be09a42b0800d113e21c420e94cf05de0b7439285fb0c22184c1838e090a36035c0d781cb0a09003619a8207001606b433b885b110608d4a3680a9028a05b2005c00700120df2003c0110e66001c024853d001602bc49d88fb001a1a7c00983e5053a626402d85610cf21b1c224820506764ef411980a908220e0432d939b139e17ec00287390ea24b0420f814a8027002c0049315071e0024005800d0e66001c02497190336004429e80af12763bc433c89a511f61a7c26c85c91266) (q (ReplayFast.packedGroup 6 0x1a140ff821b0bf611240ea801103dd003e002800300124c54006800b05be0cdc1c480170e86001c0c7839d005e07bc00a80a4801b004c0018009262a003c024836d05560b2c19b853d0286525c922893b12663bc498e949b028a0074001800f00124c541b68337292e00341ac80290032006a00ec00502f6001c0c7800300120e7400780010c860f341e7805b0ac205440fa8138801b4c54007800306da0cfc004986500190066002800300124c54007836d066e001c000820b0e960064351827304ee09ac1b5801d1f523e841a3835b2be6395a00ec005057e4c54000800701a2032c21b817d0ab210f424b82e329ee0a240c68347014207b200dc0050052000c0049315001e0db419b801300020aa40c2818306b20344065811904161d2c00c86a304e609ac1b581c322cd00660018009001e229c09c4013800a000c0048791002e4c5400780490ace507415480d3073e0b2c19b8013055614f401694970b961d0449c8933037e4a5428e97de802700140078567283a000c0048049262a034c19b8007031e0e7400b87430ad20e24009805b005e0e4c1c68015852621aa009c0050006159ca0e80490ad20e2400b8743001e002498a80d3066e001c0c7839d0002521c49c88e710da0c1c166839300230a4c052400d82720d040f3400b8006002400b9315009214f4025832931ce0662001c005262a003c02480030ace15b42b5941d0d620274154803e800700140078007031e006498a8003001a007400887bf128a2204005801330ca627c2b181c101b1004e002800b0036249400e800d00060b2c00b800f262a000401187550c8a604c104823f066607040a28361056205fc1888ae5041d002e0029267001a007400d89250016003c003818f003200443df894525ee005c397800100620122005c005002e1cbc0078007031e006498a800100921ac4009886d060e0b3417d80210aca074c29a800b0d5d0046002801b124a007400680030596499c00b872f001e001c0c780190f26012432586470d321a943508033313e051400a9351003e17ec0084015801e005200fc481033d006e002801d00060b2c93380170e5e003c003818f0032490c22293470f7e5f8c380801b0d320a5c019401d800a000c0078007031e006400e8927124a200492194532b01007600280070006005c19b98130596499c397800f031e00640008049003a00ecc3282cd24aa0f9c032830706220c3c438876710da0ba4175802709e62ecc4cd8bb7020202142438149035200e200ec005000e000c00b83373026003416592670e5e003c0c780190092208443595df126619343509295064a0514014989f02fe034400f855915ae007200fd315001e01245dc94210199003600180170e5e012400689451002007c19b94ed007621aa00fc005001a251c47388bf021e000c93380170e5e003c003818f00324c540008049003e008c01282cd06c20084199981329161d52012c005002e003c024830705e60ab443685fb04761912011c00500060b2c93380170e5e003c00080490046604c1998361060e21b4a1685228047003c07a876a803f00344a292f7129223d44a380030596499c00b872f04c20a5c3e4802b01aa001408f8001004a005c0078049051a06e4bf480230a46007c29a400d800a047c00182cb24ce005c397800f000e063c00c931500921f0c9a387bf2fc619343238699001a00ac42d888300660104c328159052e1164322855309de035408a832509d64f741f78617035a11040498f9a8067005c00780490eae1dac3aa875b09d600d2015c005001e001c0c780190f26246c00d82970ed612043aa401b8d5e1204322400d800a003c003818f00321efc323863f0c9a4d1c08f810f0006499c00083372b020674411893b127224f40838ef11006003417982cd00561f9400d402b800a001c007818f00321efc31f95811272239c45f86992fc64d1c00b872f009200742759421098e2f1c1c393510bf610b200ec00f13362c4c1a08bb68037001400082cd11ce005c397800f009200940e9802300b6150415b84eb193e32d45278037169d00360028003000e003c0c780190f7e18fcac08939127a200c47383370d325f8c9a3926700020034be38005002e1cbc00780010092006c2fd82ad26a20c1c5d9853d176e0b344aa8b128037001400b9315001e0124094823b08922ee406684eb0c0d00360028001000e05dc0c6828f04762c6c4d7834117b9000e0029267001e001c0c78019002e4c540008049001a197c0ba817700b6000c087801b290e00f4499802b248602b402182c0800700140249267262a00340ba805b04a619d400b800f000e0074001833306b60bec02189451296200448a86c100aa1aca00ec005000e00340c68657002e1cbc007818f00324c5400084e7052a0074138843d060e0ef43b3842d2b82249200ec005001a05dc003818f001e366c0db84e70092499c98a817500b6094c0c68675002e1cbc000833306b60bec6478043128e25144a588e71002200c4ef89150b4a169c18586bd0d7e112ca46400d800a499c0078007031e000400e8295001a099421e8aaf00650076933801d0066000e0029267002e1cbc0078007031e006498a800106c2000c18893470f7e010c0e386a5047602b406481968067005c3979315000e0124199834706b60bec02189450066) (ReplayFast.packedGroup 1 0x800501b900069338005002605ec003818f000600241ce8017262a0004024800d09d61d0c005838905be0cdc007805b290e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38847 : (runProg 6 (evenMask 217) (s38847,get4 s38847 0) p38847).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h64 h74 h78 h79 h91 h96 h103 h106 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38847 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3331,(R (R Z7117 u64 64) u74 74),(R u1 Z4 1)⟩,⟨Z1018,Z4417,(R Z7791 u95 95),Z1018⟩,⟨Z1961,(R Z5526 u114 114),Z1961,Z1961⟩,⟨Z2669,(R Z6290 u64 64),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z169 68),Z3591,(R Z7286 u64 64),(R u68 Z169 68)⟩,⟨Z1154,Z4638,Z1154,Z1154⟩,⟨(R u57 Z2095 57),(R Z5695 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2759 53),Z6477,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3805,(R Z7472 u80 80),(R u1 Z396 1)⟩,⟨(R u91 Z1391 91),Z4726,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2272 106),(R Z5840 u114 114),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z2926 57),(R Z6669 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4179,Z7639,(R (R u79 Z753 79) u80 80)⟩,⟨(R u106 Z1743 106),Z5187,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u79 Z2440 79),Z6061,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3098,(R Z6883 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3386,(R Z7149 u74 74),(R u65 Z25 65)⟩,⟨Z1076,Z4499,Z7835,Z1076⟩,⟨(R u103 Z2005 103),Z5561,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2691,(R Z6322 u80 80),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z213 65),Z3642,(R Z7387 u64 64),(R u65 Z213 65)⟩,⟨Z1192,Z4660,Z1192,Z1192⟩,⟨(R u106 Z2167 106),Z5792,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u53 Z2817 53),Z6526,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3841,Z7501,(R u79 Z532 79)⟩,⟨Z1469,Z5071,Z1469,Z1469⟩,⟨Z2313,(R Z5856 u114 114),Z2313,Z2313⟩,⟨(R u121 Z2942 121),(R Z6716 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4223,Z7679,(R u65 Z849 65)⟩,⟨Z1815,Z5249,Z1815,Z1815⟩,⟨Z2469,(R Z6122 u74 74),Z2469,Z2469⟩,⟨Z3158,Z6959,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3446,(R Z7197 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1110,Z4592,Z1110,Z1110⟩,⟨(R u103 Z2026 103),Z5577,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2722 53),Z6353,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z281,Z3721,(R Z7411 u80 80),Z281⟩,⟨Z1224,(R Z4686 u114 114),Z1224,Z1224⟩,⟨Z2210,Z5808,Z2210,Z2210⟩,⟨(R Z2880 u64 64),Z6560,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z3880,Z7527,(R u68 Z592 68)⟩,⟨(R u96 Z1530 96),Z5134,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2362,Z5872,Z2362,Z2362⟩,⟨(R u57 Z3001 57),(R Z6787 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z941 u27 27),Z4246,Z7720,(R Z941 u27 27)⟩,⟨(R u68 Z1857 68),Z5284,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2503 u80 80),(R Z6174 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨(R Z3233 u64 64),(R Z7026 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3536,Z7244,(R u4 Z153 4)⟩,⟨Z1129,Z4615,Z1129,Z1129⟩,⟨(R u103 Z2057 103),Z5678,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 Z2742 117),Z6418,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3763,(R (R Z7443 u64 64) u80 80),(R u4 Z345 4)⟩,⟨(R u26 Z1299 26),Z4708,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2239,(R Z5824 u114 114),Z2239,Z2239⟩,⟨Z2903,(R Z6626 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u79 Z639 79),Z4133,(R Z7563 u64 64),(R u79 Z639 79)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),Z5170,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6006,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3072,Z6825,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z982 4),Z4394,Z7760,(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5300 u114 114),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2613,(R Z6232 u64 64),Z2613,Z2613⟩,⟨(R u96 Z3300 96),(R (R (R Z7073 u74 74) u80 80) u95 95),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,(R Z7123 u74 74),(R u1 Z9 1)⟩,⟨(R u53 Z1036 53),Z4478,Z7806,(R u53 Z1036 53)⟩,⟨Z1965,Z5530,Z1965,Z1965⟩,⟨Z2673,(R Z6300 u80 80),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z173 68),Z3596,(R Z7291 u64 64),(R u68 Z173 68)⟩,⟨Z1162,Z4642,Z1162,Z1162⟩,⟨(R u57 Z2102 57),Z5699,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2763 53),(R Z6490 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3823,(R Z7477 u80 80),(R u65 Z424 65)⟩,⟨(R u26 Z1409 26),Z4730,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u106 Z2280 106),Z5844,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 Z2930 121),Z6678,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4186,Z7644,(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1787 u39 39),Z5191,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6082,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3102,(R Z6902 u80 80),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,(R Z7160 u74 74),(R u65 Z29 65)⟩,⟨Z1090,Z4503,(R Z7839 u64 64),Z1090⟩,⟨(R u103 Z2011 103),Z5565,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2699,(R Z6332 u80 80),Z2699,Z2699⟩⟩,⟨⟨Z228,Z3649,(R Z7397 u64 64),Z228⟩,⟨(R Z1206 u32 32),Z4666,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u106 Z2183 106),(R Z5796 u114 114),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u117 Z2834 117),Z6537,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3860,Z7510,(R u4 Z548 4)⟩,⟨(R Z1495 u95 95),Z5107,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2320,(R Z5860 u114 114),Z2320,Z2320⟩,⟨Z2946,(R (R Z6733 u74 74) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u26 Z873 26),Z4228,(R Z7686 u64 64),(R u26 Z873 26)⟩,⟨(R u4 Z1827 4),Z5253,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2478 u64 64),(R Z6138 u74 74),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R Z3181 u64 64),Z6972,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3472,Z7204,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1116,(R Z4598 u114 114),Z1116,Z1116⟩,⟨Z2030,Z5581,Z2030,Z2030⟩,⟨(R u53 Z2727 53),Z6362,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3729,(R Z7428 u80 80),(R u79 Z315 79)⟩,⟨Z1235,(R Z4691 u114 114),Z1235,Z1235⟩,⟨Z2215,Z5812,Z2215,Z2215⟩,⟨(R Z2885 u64 64),(R Z6566 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z619,Z3884,(R (R Z7538 u64 64) u95 95),Z619⟩,⟨(R u96 Z1541 96),Z5157,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u106 Z2379 106),Z5962,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u57 Z3013 57),(R (R Z6792 u64 64) u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u91 Z948 91),Z4251,Z7728,(R u91 Z948 91)⟩,⟨(R u68 Z1863 68),Z5288,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6186,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3243,(R Z7035 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3546,Z7254,(R u4 Z157 4)⟩,⟨Z1137,Z4619,Z1137,Z1137⟩,⟨(R u103 Z2061 103),Z5682,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2747 117),Z6442,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3780,(R Z7450 u80 80),(R u4 Z352 4)⟩,⟨(R u26 Z1310 26),Z4714,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2247,Z5828,Z2247,Z2247⟩,⟨Z2907,Z6638,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z698 78),Z4154,Z7576,(R u78 Z698 78)⟩,⟨(R u96 (R Z1658 u80 80) 96),Z5175,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨Z2402,Z6018,Z2402,Z2402⟩,⟨(R Z3077 u64 64),(R Z6847 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u4 Z989 4),Z4401,(R Z7765 u64 64),(R u4 Z989 4)⟩,⟨Z1925,Z5304,Z1925,Z1925⟩,⟨Z2636,Z6246,Z2636,Z2636⟩,⟨(R u96 Z3305 96),(R (R Z7079 u74 74) u80 80),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R Z7131 u74 74),(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),Z4486,(R Z7816 u64 64),(R u117 Z1058 117)⟩,⟨Z1970,(R Z5553 u114 114),Z1970,Z1970⟩,⟨Z2678,(R Z6306 u80 80),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z180 1),Z3613,(R (R Z7306 u64 64) u80 80),(R u1 Z180 1)⟩,⟨Z1178,Z4647,Z1178,Z1178⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5703,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u117 Z2787 117),(R Z6498 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3829,(R Z7481 u80 80),(R (R Z514 u15 15) u27 27)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5061,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2285,Z5848,Z2285,Z2285⟩,⟨(R u121 Z2934 121),(R Z6688 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4198,(R (R Z7659 u64 64) u95 95),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u103 Z1792 103),Z5227,(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2455,(R Z6098 u64 64),Z2455,Z2455⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6940 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3420,(R (R Z7166 u64 64) u74 74),(R u65 Z33 65)⟩,⟨Z1099,Z4507,Z7844,Z1099⟩,⟨(R u103 Z2016 103),Z5569,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2710,(R Z6338 u80 80),Z2710,Z2710⟩⟩,⟨⟨(R Z254 u14 14),Z3675,(R (R Z7402 u80 80) u95 95),(R Z254 u14 14)⟩,⟨Z1212,Z4671,Z1212,Z1212⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5800,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6545,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3868,Z7516,(R u4 Z557 4)⟩,⟨(R Z1499 u95 95),Z5111,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2344,Z5864,Z2344,Z2344⟩,⟨(R u57 Z2951 57),(R Z6742 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z911 u90 90),Z4236,Z7694,(R Z911 u90 90)⟩,⟨(R u4 Z1834 4),Z5257,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2485,(R Z6150 u74 74),Z2485,Z2485⟩,⟨Z3205,Z6998,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3500,Z7220,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,Z4604,Z1121,Z1121⟩,⟨Z2046,Z5585,Z2046,Z2046⟩,⟨(R u53 Z2732 53),Z6382,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3737,(R (R Z7433 u64 64) u80 80),(R u103 (R u79 Z322 79) 103)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4696,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2222,Z5816,Z2222,Z2222⟩,⟨Z2894,(R Z6589 u95 95),Z2894,Z2894⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3919,Z7544,(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5161,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u78 Z2384 78),Z5974,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6800,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z958 91),Z4375,Z7744,(R u91 Z958 91)⟩,⟨(R u53 Z1888 53),(R Z5292 u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6206,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3261 u95 95),(R Z7043 u74 74),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3566,(R (R Z7264 u64 64) u95 95),(R u68 Z161 68)⟩,⟨Z1146,Z4624,Z1146,Z1146⟩,⟨(R u103 Z2066 103),(R Z5687 u114 114),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2751 117),Z6453,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3786,(R (R Z7457 u80 80) u95 95),(R u68 Z367 68)⟩,⟨(R u91 Z1370 91),Z4718,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2259,Z5832,Z2259,Z2259⟩,⟨Z2911,(R Z6652 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4166 u114 114),(R Z7602 u95 95),(R (R u78 Z702 78) u80 80)⟩,⟨(R u65 Z1700 65),(R Z5179 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2429 103),(R Z6028 u64 64),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3088,(R Z6868 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z1004 68),Z4406,(R Z7782 u95 95),(R u68 Z1004 68)⟩,⟨Z1933,Z5308,Z1933,Z1933⟩,⟨Z2659,Z6266,Z2659,Z2659⟩,⟨(R u96 Z3309 96),(R (R Z7086 u74 74) u95 95),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,(R Z7135 u74 74),(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),(R Z4490 u114 114),(R Z7829 u64 64),(R u117 Z1065 117)⟩,⟨Z1974,Z5557,Z1974,Z1974⟩,⟨Z2683,(R Z6312 u80 80),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z206 65),Z3635,(R Z7361 u64 64),(R u65 Z206 65)⟩,⟨Z1182,(R Z4652 u114 114),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5707,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2806,Z6512,Z2806,Z2806⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3835,(R (R Z7485 u64 64) u80 80),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u96 Z1438 96),(R Z5067 u114 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2299,Z5852,Z2299,Z2299⟩,⟨(R u121 Z2938 121),Z6702,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4218,Z7674,(R u1 Z814 1)⟩,⟨(R u103 Z1802 103),Z5231,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2461,(R (R Z6110 u74 74) u80 80),Z2461,Z2461⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6947,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3427,(R (R Z7172 u64 64) u74 74),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1103,Z4511,(R Z7851 u64 64),Z1103⟩,⟨(R u103 Z2022 103),(R Z5573 u114 114),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2716 u114 114),(R (R Z6345 u64 64) u80 80),(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u78 Z268 78),Z3696,(R Z7407 u80 80),(R u78 Z268 78)⟩,⟨(R u96 Z1219 96),(R Z4678 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2194,(R Z5804 u114 114),Z2194,Z2194⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6550,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3876,(R Z7522 u95 95),(R u4 Z564 4)⟩,⟨Z1509,Z5129,Z1509,Z1509⟩,⟨Z2348,Z5868,Z2348,Z2348⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6779 u80 80),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z917,Z4242,Z7709,Z917⟩,⟨(R u68 Z1848 68),Z5280,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2492,(R Z6162 u74 74),Z2492,Z2492⟩,⟨Z3209,(R Z7021 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3527,(R Z7237 u64 64),(R u4 Z145 4)⟩,⟨Z1125,Z4610,Z1125,Z1125⟩,⟨(R Z2052 u39 39),(R Z5674 u114 114),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2738 117),Z6402,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3756,(R Z7439 u80 80),(R u4 Z335 4)⟩,⟨(R u26 Z1290 26),Z4704,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2235,Z5820,Z2235,Z2235⟩,⟨Z2898,Z6606,Z2898,Z2898⟩⟩,⟨⟨(R u78 Z633 78),Z3967,(R Z7556 u64 64),(R u78 Z633 78)⟩,⟨(R u96 Z1643 96),Z5165,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2388,Z5989,Z2388,Z2388⟩,⟨(R u121 Z3039 121),(R Z6805 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z973 4),Z4388,Z7755,(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),Z5296,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2581,Z6218,Z2581,Z2581⟩,⟨(R u96 Z3294 96),(R (R Z7067 u64 64) u74 74),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3583,Z7279,(R u68 Z165 68)⟩,⟨Z1150,Z4634,Z1150,Z1150⟩,⟨Z2073,Z5691,Z2073,Z2073⟩,⟨(R u53 Z2755 53),Z6466,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z384 u80 80),Z3799,(R Z7462 u80 80),(R Z384 u80 80)⟩,⟨(R u91 Z1387 91),Z4722,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2268 u42 42),Z5836,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2918 57),Z6660,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z744 79),Z4171,Z7621,(R u79 Z744 79)⟩,⟨(R Z1734 u42 42),Z5183,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u103 Z2435 103),Z6046,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3094,Z6876,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z1012 68),Z4413,(R (R Z7786 u64 64) u95 95),(R u68 Z1012 68)⟩,⟨Z1942,Z5312,Z1942,Z1942⟩,⟨Z2665,Z6278,Z2665,Z2665⟩,⟨Z3319,(R Z7092 u74 74),Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R Z7118 u74 74),(R u1 Z5 1)⟩,⟨Z1023,Z4418,Z7797,Z1023⟩,⟨Z1962,Z5527,Z1962,Z1962⟩,⟨Z2670,(R Z6292 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z170 68),Z3593,Z7287,(R u68 Z170 68)⟩,⟨Z1155,Z4639,Z1155,Z1155⟩,⟨(R u57 Z2097 57),(R Z5696 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2760 53),Z6478,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3806,(R Z7474 u80 80),(R u1 Z398 1)⟩,⟨(R (R u91 Z1392 91) u95 95),Z4727,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2274,(R Z5841 u114 114),Z2274,Z2274⟩,⟨(R u57 Z2927 57),(R Z6670 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u95 95),Z4181,Z7640,(R (R (R u79 Z754 79) u80 80) u95 95)⟩,⟨(R u106 Z1749 106),Z5188,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u103 Z2441 103),Z6070,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3099,(R Z6889 u74 74),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3388,(R (R Z7151 u64 64) u74 74),(R u65 Z26 65)⟩,⟨Z1079,Z4500,(R Z7836 u64 64),Z1079⟩,⟨(R u103 Z2007 103),Z5562,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2692,(R Z6326 u80 80),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z218 65),Z3644,Z7388,(R u65 Z218 65)⟩,⟨Z1198,Z4662,Z1198,Z1198⟩,⟨(R u106 Z2173 106),Z5793,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u53 Z2819 53),(R Z6530 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3854,Z7502,(R u91 Z535 91)⟩,⟨Z1471,Z5072,Z1471,Z1471⟩,⟨Z2316,(R Z5857 u114 114),Z2316,Z2316⟩,⟨(R u121 Z2943 121),Z6725,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z859,Z4224,(R Z7681 u64 64),Z859⟩,⟨Z1818,Z5250,Z1818,Z1818⟩,⟨Z2472,(R Z6126 u74 74),Z2472,Z2472⟩,⟨Z3175,Z6964,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3469,(R Z7198 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1113,Z4594,Z1113,Z1113⟩,⟨(R u103 Z2027 103),Z5578,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u53 Z2724 53),Z6354,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3722,(R Z7417 u80 80),(R (R Z303 u15 15) u39 39)⟩,⟨(R u96 Z1226 96),(R Z4688 u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2212,Z5809,Z2212,Z2212⟩,⟨(R Z2881 u64 64),Z6561,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),Z3881,Z7528,(R (R Z595 u74 74) u80 80)⟩,⟨(R u78 Z1534 78),Z5135,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u106 Z2375 106),Z5914,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u57 Z3002 57),(R Z6788 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z943 u27 27),Z4247,Z7723,(R Z943 u27 27)⟩,⟨(R u68 Z1859 68),Z5285,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2504 u80 80),(R Z6176 u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R Z3234 u64 64),Z7027,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3538,Z7245,(R u4 Z154 4)⟩,⟨Z1131,Z4616,Z1131,Z1131⟩,⟨(R u103 Z2058 103),Z5679,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 Z2743 117),Z6422,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3775,(R Z7447 u80 80),(R u4 Z346 4)⟩,⟨(R u26 Z1300 26),Z4709,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2240,(R Z5825 u114 114),Z2240,Z2240⟩,⟨Z2904,(R Z6628 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z686 78),Z4134,(R Z7566 u64 64),(R u78 Z686 78)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5171,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6008,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨(R Z3073 u64 64),Z6826,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z984 4),Z4395,(R Z7762 u64 64),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),(R Z5301 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2623,(R Z6234 u80 80),Z2623,Z2623⟩,⟨Z3301,(R (R Z7076 u74 74) u80 80),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3353,(R Z7126 u74 74),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),Z4480,(R Z7807 u64 64),(R u53 Z1038 53)⟩,⟨Z1966,Z5531,Z1966,Z1966⟩,⟨Z2674,(R Z6301 u80 80),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z174 68),Z3606,(R Z7292 u64 64),(R u68 Z174 68)⟩,⟨Z1167,Z4643,Z1167,Z1167⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5700,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2781 117),(R Z6492 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z436 u74 74),Z3826,(R (R Z7478 u64 64) u80 80),(R Z436 u74 74)⟩,⟨(R u26 Z1410 26),Z4731,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u106 Z2281 106),Z5845,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z2931 121),Z6680,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4187,Z7649,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1788 u39 39),Z5192,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u79 Z2446 79),Z6086,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3103,Z6914,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3415,(R Z7161 u74 74),(R u65 Z30 65)⟩,⟨Z1093,Z4504,(R Z7841 u64 64),Z1093⟩,⟨(R u103 Z2012 103),(R Z5566 u114 114),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2700,(R Z6333 u80 80),Z2700,Z2700⟩⟩,⟨⟨(R Z249 u14 14),Z3651,(R Z7399 u80 80),(R Z249 u14 14)⟩,⟨(R Z1207 u32 32),Z4667,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 (R Z2184 u74 74) 106),Z5797,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6538,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3861,(R Z7511 u64 64),(R u4 Z551 4)⟩,⟨(R Z1496 u95 95),Z5108,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2321,(R Z5861 u114 114),Z2321,Z2321⟩,⟨(R u57 Z2947 57),(R Z6734 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u26 Z875 26),(R Z4230 u114 114),(R Z7687 u64 64),(R u26 Z875 26)⟩,⟨(R u4 Z1828 4),Z5254,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2480 u64 64),(R Z6142 u74 74),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R Z3182 u64 64),Z6976,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3475,Z7205,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1117,(R Z4600 u114 114),Z1117,Z1117⟩,⟨Z2041,Z5582,Z2041,Z2041⟩,⟨(R u53 Z2728 53),Z6370,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3732,(R Z7429 u80 80),(R u103 (R u79 Z316 79) 103)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4692 u114 114),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2219,Z5813,Z2219,Z2219⟩,⟨Z2890,(R Z6568 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3885,Z7540,(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5158,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u106 Z2380 106),Z5966,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u121 Z3026 121),Z6794,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u91 Z952 91),Z4252,Z7730,(R u91 Z952 91)⟩,⟨(R u68 Z1864 68),Z5289,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6190,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3245,(R Z7036 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3548,Z7255,(R u4 Z158 4)⟩,⟨Z1138,Z4620,Z1138,Z1138⟩,⟨(R u103 Z2062 103),Z5684,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2748 117),(R Z6446 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3782,(R (R Z7452 u64 64) u80 80),(R u4 Z353 4)⟩,⟨(R u26 Z1311 26),Z4715,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2248,Z5829,Z2248,Z2248⟩,⟨Z2908,Z6642,Z2908,Z2908⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u80 80),Z4158,(R Z7577 u64 64),(R (R u78 (R Z699 u74 74) 78) u80 80)⟩,⟨(R u1 Z1663 1),Z5176,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2404,Z6020,Z2404,Z2404⟩,⟨(R Z3078 u64 64),(R (R Z6855 u64 64) u95 95),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z990 4),Z4402,(R Z7767 u64 64),(R u4 Z990 4)⟩,⟨Z1928,Z5305,Z1928,Z1928⟩,⟨Z2639,Z6250,Z2639,Z2639⟩,⟨(R u96 Z3306 96),(R (R (R Z7081 u64 64) u74 74) u80 80),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R Z7132 u74 74),(R u1 Z16 1)⟩,⟨(R u117 Z1059 117),Z4487,(R Z7817 u64 64),(R u117 Z1059 117)⟩,⟨Z1971,Z5554,Z1971,Z1971⟩,⟨Z2679,(R Z6308 u80 80),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z186 1),Z3620,Z7329,(R u1 Z186 1)⟩,⟨(R Z1179 u95 95),Z4648,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2121 121),Z5704,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2788 117),Z6502,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3830,(R (R Z7482 u64 64) u80 80),(R Z515 u15 15)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5064,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2287,Z5849,Z2287,Z2287⟩,⟨(R u121 Z2935 121),Z6692,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4200,(R Z7666 u64 64),(R (R Z783 u15 15) u32 32)⟩,⟨(R u103 Z1796 103),Z5228,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2456,(R Z6100 u64 64),Z2456,Z2456⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6941 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3422,(R (R Z7169 u64 64) u74 74),(R u65 Z34 65)⟩,⟨Z1100,Z4508,(R Z7845 u64 64),Z1100⟩,⟨(R u103 Z2018 103),Z5570,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R Z2713 u114 114),(R Z6340 u80 80),(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u78 Z262 78),Z3677,(R Z7403 u80 80),(R u78 Z262 78)⟩,⟨(R u96 Z1213 96),Z4672,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z5801,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u117 Z2845 117),Z6546,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3873,Z7518,(R u4 Z560 4)⟩,⟨Z1500,Z5112,Z1500,Z1500⟩,⟨Z2345,Z5865,Z2345,Z2345⟩,⟨(R u57 (R u26 Z2953 26) 57),(R (R Z6747 u64 64) u74 74),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z4238,Z7695,(R (R Z914 u90 90) u114 114)⟩,⟨(R u4 Z1836 4),Z5277,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2486,(R Z6154 u74 74),Z2486,Z2486⟩,⟨Z3206,(R Z7000 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3501,Z7224,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1122,Z4606,Z1122,Z1122⟩,⟨Z2047,Z5586,Z2047,Z2047⟩,⟨(R u53 Z2735 53),Z6394,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u103 Z323 103),Z3738,(R Z7434 u80 80),(R u103 Z323 103)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4698,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2224,(R Z5817 u114 114),Z2224,Z2224⟩,⟨Z2895,(R (R Z6597 u64 64) u95 95),Z2895,Z2895⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z3950 u114 114),(R Z7545 u64 64),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),Z5162,(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R u106 Z2385 106),Z5978,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u121 Z3036 121),Z6802,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u91 Z961 91),Z4376,(R Z7747 u64 64),(R u91 Z961 91)⟩,⟨(R u53 Z1891 53),Z5293,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6210,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3263 u95 95),(R Z7048 u74 74),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3568,Z7269,(R u68 Z162 68)⟩,⟨Z1147,(R Z4626 u114 114),Z1147,Z1147⟩,⟨Z2068,Z5688,Z2068,Z2068⟩,⟨(R u117 Z2752 117),Z6454,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3787,(R (R Z7458 u80 80) u95 95),(R u68 Z372 68)⟩,⟨(R u91 Z1375 91),Z4719,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2261,Z5833,Z2261,Z2261⟩,⟨(R u57 Z2914 57),Z6654,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 (R Z703 u74 74) 78),(R Z4167 u114 114),(R (R Z7604 u64 64) u95 95),(R u78 (R Z703 u74 74) 78)⟩,⟨Z1706,(R Z5180 u114 114),Z1706,Z1706⟩,⟨(R u79 Z2431 79),(R Z6030 u74 74),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3089,Z6869,Z3089,Z3089⟩⟩,⟨⟨(R u68 Z1006 68),Z4407,(R Z7783 u95 95),(R u68 Z1006 68)⟩,⟨Z1935,Z5309,Z1935,Z1935⟩,⟨Z2660,Z6270,Z2660,Z2660⟩,⟨(R u96 Z3310 96),(R Z7087 u74 74),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R (R Z7136 u64 64) u74 74),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R Z4491 u114 114),(R Z7832 u64 64),(R u117 Z1067 117)⟩,⟨Z1975,Z5558,Z1975,Z1975⟩,⟨Z2684,(R (R Z6313 u80 80) u95 95),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z207 65),Z3637,Z7381,(R u65 Z207 65)⟩,⟨Z1183,Z4654,Z1183,Z1183⟩,⟨(R u121 Z2128 121),Z5789,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2807 53),Z6514,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3837,(R Z7486 u80 80),(R u79 Z526 79)⟩,⟨(R u96 Z1439 96),Z5068,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2306,(R Z5853 u114 114),Z2306,Z2306⟩,⟨(R u121 Z2939 121),(R Z6706 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4219,Z7675,(R u65 Z840 65)⟩,⟨(R u103 Z1803 103),Z5232,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2463,(R (R Z6112 u74 74) u80 80),Z2463,Z2463⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6954,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3428,Z7182,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1104,Z4512,(R Z7852 u64 64),Z1104⟩,⟨(R u103 Z2023 103),(R Z5574 u114 114),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2717,(R (R Z6346 u64 64) u80 80),Z2717,Z2717⟩⟩,⟨⟨(R u78 Z269 78),Z3716,(R Z7408 u80 80),(R u78 Z269 78)⟩,⟨Z1221,(R Z4679 u114 114),Z1221,Z1221⟩,⟨Z2196,(R Z5805 u114 114),Z2196,Z2196⟩,⟨Z2859,Z6553,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z566 4),Z3877,Z7523,(R u4 Z566 4)⟩,⟨(R u26 Z1518 26),Z5130,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2350,Z5869,Z2350,Z2350⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6781 u80 80),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z930,Z4243,(R Z7711 u64 64),Z930⟩,⟨(R u68 Z1851 68),Z5281,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2494,(R (R Z6166 u64 64) u74 74),Z2494,Z2494⟩,⟨Z3211,Z7022,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3530,Z7238,(R u4 Z146 4)⟩,⟨Z1126,Z4612,Z1126,Z1126⟩,⟨(R Z2054 u39 39),Z5675,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u117 Z2739 117),Z6406,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3758,(R Z7440 u80 80),(R u4 Z339 4)⟩,⟨(R u26 Z1293 26),Z4705,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2236,Z5821,Z2236,Z2236⟩,⟨Z2900,Z6610,Z2900,Z2900⟩⟩,⟨⟨(R u78 Z634 78),Z3970,(R Z7560 u64 64),(R u78 Z634 78)⟩,⟨(R u96 Z1645 96),(R Z5166 u114 114),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u78 Z2389 78),Z5990,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6817 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z976 4),Z4390,Z7756,(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z5297,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2582,Z6222,Z2582,Z2582⟩,⟨Z3295,(R (R Z7068 u74 74) u80 80),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3585,Z7280,(R u68 Z166 68)⟩,⟨Z1151,Z4635,Z1151,Z1151⟩,⟨Z2076,Z5692,Z2076,Z2076⟩,⟨(R u53 Z2756 53),Z6470,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z387,Z3800,(R Z7464 u80 80),Z387⟩,⟨(R (R u91 Z1388 91) u95 95),Z4723,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u106 Z2269 106),Z5837,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2920 57),Z6662,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z746 79),Z4174,(R Z7626 u64 64),(R u79 Z746 79)⟩,⟨Z1735,Z5184,Z1735,Z1735⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6050,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3095,(R Z6877 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z1013 68),Z4414,(R Z7787 u95 95),(R u68 Z1013 68)⟩,⟨Z1945,Z5523,Z1945,Z1945⟩,⟨Z2666,Z6282,Z2666,Z2666⟩,⟨Z3323,(R Z7093 u74 74),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3341,(R (R Z7119 u74 74) u95 95),(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),Z4419,Z7801,(R u53 Z1027 53)⟩,⟨Z1963,Z5528,Z1963,Z1963⟩,⟨Z2671,(R Z6294 u80 80),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z171 68),Z3594,(R Z7289 u64 64),(R u68 Z171 68)⟩,⟨Z1156,Z4640,Z1156,Z1156⟩,⟨(R u57 Z2099 57),(R Z5697 u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2761 53),Z6482,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z401 1),Z3808,(R Z7475 u80 80),(R u1 Z401 1)⟩,⟨(R (R u91 Z1393 91) u95 95),Z4728,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2278,(R Z5842 u114 114),Z2278,Z2278⟩,⟨(R u57 Z2928 57),(R Z6672 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u95 95),Z4182,Z7641,(R (R (R u79 Z755 79) u80 80) u95 95)⟩,⟨(R Z1761 u114 114),Z5189,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6074,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3100,(R Z6891 u74 74),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3390,(R Z7155 u74 74),(R u65 Z27 65)⟩,⟨Z1087,Z4501,Z7837,Z1087⟩,⟨(R u103 Z2008 103),Z5563,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2697,(R Z6328 u80 80),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z219 65),Z3645,(R Z7391 u64 64),(R u65 Z219 65)⟩,⟨(R Z1203 u32 32),Z4664,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2174 106),Z5794,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u53 Z2821 53),(R Z6532 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z3858,(R Z7503 u95 95),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1472,Z5103,Z1472,Z1472⟩,⟨Z2318,(R Z5858 u114 114),Z2318,Z2318⟩,⟨(R u121 Z2944 121),Z6726,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z864,Z4226,Z7682,Z864⟩,⟨(R u4 Z1822 4),Z5251,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2475 u64 64),(R Z6129 u74 74),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R Z3179 u64 64),(R Z6970 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3470,(R Z7199 u80 80),Z88⟩,⟨Z1114,Z4595,Z1114,Z1114⟩,⟨(R u103 Z2028 103),Z5579,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u53 Z2725 53),Z6358,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z304 u39 39),Z3725,(R Z7419 u80 80),(R Z304 u39 39)⟩,⟨(R u96 Z1228 96),(R Z4689 u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2213,Z5810,Z2213,Z2213⟩,⟨Z2882,Z6562,Z2882,Z2882⟩⟩,⟨⟨Z599,Z3882,Z7529,Z599⟩,⟨(R u78 Z1536 78),Z5136,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2376,Z5954,Z2376,Z2376⟩,⟨(R u57 Z3010 57),(R Z6789 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z944,Z4248,Z7724,Z944⟩,⟨(R u68 Z1860 68),(R Z5286 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2505 u80 80),Z6178,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨(R Z3235 u64 64),(R Z7030 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3540,Z7250,(R u4 Z155 4)⟩,⟨Z1134,Z4617,Z1134,Z1134⟩,⟨(R u103 Z2059 103),Z5680,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2744 117),Z6426,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3776,(R Z7448 u80 80),(R u4 Z347 4)⟩,⟨(R u26 Z1302 26),Z4711,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2241,(R Z5826 u114 114),Z2241,Z2241⟩,⟨Z2905,Z6630,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z687 78),Z4142,Z7567,(R u78 Z687 78)⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),(R Z5172 u114 114),(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩,⟨(R u78 Z2394 78),Z6010,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3074 u64 64),(R Z6828 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4397 u114 114),Z7763,(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),(R Z5302 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2634,(R Z6236 u80 80),Z2634,Z2634⟩,⟨(R u96 Z3303 96),(R (R Z7077 u74 74) u80 80),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3355,(R (R Z7127 u64 64) u74 74),(R u1 Z12 1)⟩,⟨(R u117 Z1053 117),Z4482,Z7812,(R u117 Z1053 117)⟩,⟨Z1968,Z5551,Z1968,Z1968⟩,⟨Z2675,(R Z6302 u80 80),Z2675,Z2675⟩⟩,⟨⟨Z175,Z3608,(R Z7303 u80 80),Z175⟩,⟨(R Z1176 u95 95),Z4644,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5701,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2782 117),Z6493,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3827,(R Z7479 u80 80),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1419 u27 27) u32 32),Z4732,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2282 106),Z5846,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z2932 121),Z6682,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4188,(R Z7651 u64 64),(R (R Z780 u14 14) u15 15)⟩,⟨Z1789,Z5223,Z1789,Z1789⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6090,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3104,(R Z6916 u64 64),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,(R (R Z7162 u64 64) u74 74),(R u65 Z31 65)⟩,⟨Z1097,Z4505,(R Z7842 u64 64),Z1097⟩,⟨(R u103 Z2013 103),Z5567,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2701,(R Z6334 u80 80),Z2701,Z2701⟩⟩,⟨⟨(R Z250 u14 14),Z3671,(R Z7400 u80 80),(R Z250 u14 14)⟩,⟨(R Z1208 u32 32),Z4668,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 (R Z2185 u74 74) 106),Z5798,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u117 Z2836 117),Z6541,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3862,Z7512,(R u4 Z554 4)⟩,⟨(R Z1497 u95 95),(R Z5109 u114 114),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2334,(R Z5862 u114 114),Z2334,Z2334⟩,⟨(R u57 Z2948 57),(R Z6736 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u26 Z882 26),Z4234,(R Z7688 u95 95),(R u26 Z882 26)⟩,⟨(R u4 Z1831 4),Z5255,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2481,(R Z6146 u74 74),Z2481,Z2481⟩,⟨Z3183,(R Z6981 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3489,Z7209,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,Z4602,Z1118,Z1118⟩,⟨Z2044,Z5583,Z2044,Z2044⟩,⟨(R u53 Z2729 53),Z6374,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3733,(R Z7430 u80 80),(R u103 Z317 103)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z4694,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2220,Z5814,Z2220,Z2220⟩,⟨Z2891,(R Z6570 u95 95),Z2891,Z2891⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3886,Z7542,(R u79 (R u78 Z626 78) 79)⟩,⟨(R u78 Z1546 78),(R Z5159 u114 114),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z5970 u80 80),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u121 Z3027 121),Z6796,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u91 Z954 91),Z4373,(R Z7731 u64 64),(R u91 Z954 91)⟩,⟨Z1871,Z5290,Z1871,Z1871⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6193,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3258,(R (R Z7038 u74 74) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3550,(R Z7256 u64 64),(R u68 Z159 68)⟩,⟨Z1140,Z4622,Z1140,Z1140⟩,⟨(R u103 Z2064 103),Z5685,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 Z2749 117),(R Z6448 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3783,(R (R Z7455 u80 80) u95 95),(R u68 Z361 68)⟩,⟨(R u26 Z1312 26),Z4716,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2249,Z5830,Z2249,Z2249⟩,⟨Z2909,Z6646,Z2909,Z2909⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u80 80),Z4162,Z7586,(R (R u78 (R Z700 u74 74) 78) u80 80)⟩,⟨(R u65 Z1689 65),Z5177,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2407,Z6022,Z2407,Z2407⟩,⟨Z3083,Z6860,Z3083,Z3083⟩⟩,⟨⟨(R u68 Z999 68),Z4403,(R Z7768 u64 64),(R u68 Z999 68)⟩,⟨Z1929,Z5306,Z1929,Z1929⟩,⟨Z2646,Z6253,Z2646,Z2646⟩,⟨Z3307,(R Z7083 u74 74),Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,(R Z7133 u74 74),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),Z4488,Z7821,(R u117 Z1062 117)⟩,⟨Z1972,Z5555,Z1972,Z1972⟩,⟨Z2680,(R Z6309 u80 80),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z192 1),Z3632,(R Z7342 u64 64),(R u1 Z192 1)⟩,⟨(R Z1180 u95 95),(R Z4649 u114 114),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u121 Z2123 121),Z5705,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2789 117),Z6506,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3832,(R Z7483 u80 80),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1429 91),Z5065,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2293,Z5850,Z2293,Z2293⟩,⟨(R u121 Z2936 121),Z6694,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4206,(R Z7672 u64 64),(R (R Z784 u14 14) u32 32)⟩,⟨(R u103 Z1797 103),(R Z5229 u114 114),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2458,(R Z6102 u74 74),Z2458,Z2458⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6942 u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3424,(R Z7170 u74 74),Z35⟩,⟨Z1101,Z4509,(R Z7847 u64 64),Z1101⟩,⟨(R u103 Z2020 103),Z5571,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2714 u114 114),(R Z6342 u80 80),(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u78 Z263 78),Z3691,(R Z7405 u80 80),(R u78 Z263 78)⟩,⟨(R u96 Z1216 96),(R Z4674 u114 114),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2189,(R Z5802 u114 114),Z2189,Z2189⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6548,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3874,Z7520,(R u4 Z561 4)⟩,⟨(R u26 Z1505 26),Z5113,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2346,Z5866,Z2346,Z2346⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6759,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4239,(R Z7696 u64 64),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1837 4),Z5278,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2488,(R Z6158 u74 74),Z2488,Z2488⟩,⟨Z3207,(R (R Z7008 u64 64) u95 95),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3505,(R Z7226 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,Z4607,Z1123,Z1123⟩,⟨Z2050,Z5672,Z2050,Z2050⟩,⟨(R u53 Z2736 53),(R Z6398 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3739,(R (R Z7435 u80 80) u95 95),(R u103 (R u79 Z327 79) 103)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4699,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2225,Z5818,Z2225,Z2225⟩,⟨Z2896,(R (R Z6600 u64 64) u95 95),Z2896,Z2896⟩⟩,⟨⟨(R u78 Z631 78),Z3954,Z7549,(R u78 Z631 78)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5163,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u106 Z2386 106),Z5982,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u121 Z3037 121),Z6803,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z966,Z4386,(R Z7753 u64 64),Z966⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5294,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6212,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3291,(R Z7050 u74 74),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3570,Z7275,(R u68 Z163 68)⟩,⟨Z1148,(R Z4628 u114 114),Z1148,Z1148⟩,⟨Z2070,Z5689,Z2070,Z2070⟩,⟨Z2753,(R Z6457 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z373 68),Z3789,(R (R (R Z7460 u64 64) u80 80) u95 95),(R u68 Z373 68)⟩,⟨(R u91 Z1377 91),Z4720,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2264 u42 42),Z5834,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2916 57),Z6656,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u80 80),(R Z4168 u114 114),Z7615,(R (R u78 (R Z704 u74 74) 78) u80 80)⟩,⟨Z1712,(R Z5181 u114 114),Z1712,Z1712⟩,⟨(R u103 Z2432 103),Z6034,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3090,(R Z6873 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R u68 Z1008 68),Z4408,(R Z7784 u95 95),(R u68 Z1008 68)⟩,⟨Z1937,Z5310,Z1937,Z1937⟩,⟨Z2661,Z6272,Z2661,Z2661⟩,⟨Z3311,(R Z7089 u74 74),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R (R (R Z7144 u64 64) u74 74) u95 95),(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),Z4494,Z7833,(R u117 Z1069 117)⟩,⟨Z1976,Z5559,Z1976,Z1976⟩,⟨Z2689,(R Z6318 u80 80),Z2689,Z2689⟩⟩,⟨⟨(R u65 Z208 65),Z3639,Z7384,(R u65 Z208 65)⟩,⟨Z1186,Z4655,Z1186,Z1186⟩,⟨(R u106 Z2163 106),(R Z5790 u114 114),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u53 Z2808 53),Z6518,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3839,(R (R Z7487 u64 64) u80 80),(R u91 Z529 91)⟩,⟨Z1447,Z5069,Z1447,Z1447⟩,⟨Z2308,(R Z5854 u114 114),Z2308,Z2308⟩,⟨(R u121 Z2940 121),(R Z6708 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4220,(R Z7677 u64 64),(R u65 Z843 65)⟩,⟨Z1805,Z5233,Z1805,Z1805⟩,⟨Z2465,(R Z6114 u74 74),Z2465,Z2465⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6956,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3430,(R Z7191 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,Z4590,Z1105,Z1105⟩,⟨(R u103 Z2024 103),(R Z5575 u114 114),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2718 u114 114),(R (R Z6348 u64 64) u80 80),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u78 Z274 78),Z3718,(R Z7409 u80 80),(R u78 Z274 78)⟩,⟨(R u96 Z1222 96),(R Z4682 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2198,(R Z5806 u114 114),Z2198,Z2198⟩,⟨Z2866,Z6554,Z2866,Z2866⟩⟩,⟨⟨(R u68 Z580 68),Z3878,Z7525,(R u68 Z580 68)⟩,⟨(R u96 Z1528 96),Z5131,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2351,Z5870,Z2351,Z2351⟩,⟨Z2999,(R (R Z6784 u80 80) u95 95),Z2999,Z2999⟩⟩,⟨⟨(R Z938 u27 27),Z4244,Z7715,(R Z938 u27 27)⟩,⟨(R u68 Z1853 68),Z5282,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2497,(R (R Z6168 u64 64) u74 74),Z2497,Z2497⟩,⟨Z3231,Z7023,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3531,Z7242,(R u4 Z147 4)⟩,⟨Z1127,Z4613,Z1127,Z1127⟩,⟨(R Z2055 u39 39),Z5676,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2740 117),Z6409,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3759,(R Z7441 u80 80),(R u4 Z340 4)⟩,⟨(R u26 Z1294 26),Z4706,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2237,Z5822,Z2237,Z2237⟩,⟨Z2901,Z6620,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z635 78),Z3971,Z7561,(R u78 Z635 78)⟩,⟨(R u96 Z1647 96),Z5168,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u78 Z2390 78),Z5998,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6819,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z978 4),Z4392,(R Z7758 u64 64),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5298 u114 114),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2583,Z6224,Z2583,Z2583⟩,⟨(R u96 Z3297 96),(R (R Z7071 u74 74) u80 80),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3586,(R Z7282 u64 64),(R u68 Z167 68)⟩,⟨Z1152,Z4636,Z1152,Z1152⟩,⟨Z2082,(R Z5693 u114 114),Z2082,Z2082⟩,⟨(R u53 Z2757 53),Z6473,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3801,(R Z7466 u80 80),(R u1 Z389 1)⟩,⟨(R (R u91 Z1389 91) u95 95),Z4724,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u106 Z2270 106),(R Z5838 u114 114),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2921 57),Z6664,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4175,(R Z7629 u64 64),(R u79 Z749 79)⟩,⟨(R Z1736 u42 42),Z5185,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u79 Z2437 79),Z6054,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3096,(R Z6880 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z1015 68),Z4415,(R Z7788 u95 95),(R u68 Z1015 68)⟩,⟨Z1948,Z5524,Z1948,Z1948⟩,⟨Z2667,Z6284,Z2667,Z2667⟩,⟨Z3325,(R (R Z7094 u64 64) u74 74),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3351,(R Z7122 u74 74),(R u1 Z8 1)⟩,⟨(R u53 Z1032 53),Z4420,(R Z7802 u64 64),(R u53 Z1032 53)⟩,⟨Z1964,Z5529,Z1964,Z1964⟩,⟨Z2672,(R Z6298 u80 80),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z172 68),Z3595,Z7290,(R u68 Z172 68)⟩,⟨Z1161,Z4641,Z1161,Z1161⟩,⟨(R u57 Z2100 57),Z5698,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2762 53),Z6486,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3809,(R Z7476 u80 80),(R u1 Z405 1)⟩,⟨Z1394,Z4729,Z1394,Z1394⟩,⟨(R u106 Z2279 106),Z5843,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z2929 57),Z6674,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u95 95),Z4184,(R Z7642 u64 64),(R (R (R u79 Z756 79) u80 80) u95 95)⟩,⟨Z1765,Z5190,Z1765,Z1765⟩,⟨(R u103 Z2444 103),Z6078,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3101,(R (R Z6900 u64 64) u74 74),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R (R Z7157 u64 64) u74 74),(R u65 Z28 65)⟩,⟨Z1088,Z4502,Z7838,Z1088⟩,⟨(R u103 Z2010 103),Z5564,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2698,(R Z6330 u80 80),Z2698,Z2698⟩⟩,⟨⟨Z225,Z3647,(R Z7396 u64 64),Z225⟩,⟨Z1205,Z4665,Z1205,Z1205⟩,⟨(R u106 Z2176 106),Z5795,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2833 117),(R Z6533 u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z546,Z3859,Z7508,Z546⟩,⟨Z1473,Z5106,Z1473,Z1473⟩,⟨Z2319,(R Z5859 u114 114),Z2319,Z2319⟩,⟨(R u121 Z2945 121),(R Z6730 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u26 Z869 26),Z4227,(R Z7684 u64 64),(R u26 Z869 26)⟩,⟨(R u4 Z1825 4),(R Z5252 u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2477 u64 64),(R Z6130 u74 74),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R Z3180 u64 64),Z6971,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3471,(R (R Z7201 u64 64) u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1115,Z4596,Z1115,Z1115⟩,⟨(R u103 Z2029 103),Z5580,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u53 Z2726 53),Z6361,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3727,(R Z7420 u80 80),(R (R Z306 u15 15) u39 39)⟩,⟨Z1231,(R Z4690 u114 114),Z1231,Z1231⟩,⟨Z2214,Z5811,Z2214,Z2214⟩,⟨(R Z2883 u64 64),(R Z6565 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z618,Z3883,(R Z7530 u64 64),Z618⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5137,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u78 Z2378 78),(R Z5958 u74 74),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z3011 57),(R Z6790 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u91 Z945 91),Z4250,Z7727,(R u91 Z945 91)⟩,⟨(R u68 Z1862 68),Z5287,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2506 u80 80),Z6182,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3237,(R Z7033 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3545,Z7253,(R u4 Z156 4)⟩,⟨Z1135,Z4618,Z1135,Z1135⟩,⟨(R u103 Z2060 103),(R Z5681 u114 114),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2745 117),Z6434,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3778,(R Z7449 u80 80),(R u4 Z351 4)⟩,⟨(R u26 Z1305 26),Z4713,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2242,(R Z5827 u114 114),Z2242,Z2242⟩,⟨Z2906,Z6634,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z688 78),Z4143,Z7575,(R u78 Z688 78)⟩,⟨(R u96 (R (R Z1657 u80 80) u95 95) 96),Z5174,(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u96 (R (R Z1657 u80 80) u95 95) 96)⟩,⟨Z2401,Z6014,Z2401,Z2401⟩,⟨(R Z3075 u64 64),(R Z6838 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z987 4),(R Z4398 u114 114),Z7764,(R u4 Z987 4)⟩,⟨Z1924,Z5303,Z1924,Z1924⟩,⟨Z2635,Z6238,Z2635,Z2635⟩,⟨Z3304,(R (R Z7078 u74 74) u80 80),Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3357,(R (R Z7128 u74 74) u95 95),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),Z4484,(R Z7814 u64 64),(R u117 Z1056 117)⟩,⟨Z1969,Z5552,Z1969,Z1969⟩,⟨Z2677,(R Z6304 u80 80),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z176 1),Z3611,(R Z7305 u80 80),(R u1 Z176 1)⟩,⟨(R Z1177 u95 95),Z4646,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5702,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2783 117),Z6494,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z493,Z3828,(R Z7480 u80 80),Z493⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5059,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u106 Z2284 106),Z5847,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z2933 121),(R Z6686 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4197,(R Z7656 u95 95),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1790 u39 39),Z5226,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2454,Z6094,Z2454,Z2454⟩,⟨Z3105,(R Z6934 u80 80),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,(R Z7164 u74 74),(R u65 Z32 65)⟩,⟨Z1098,Z4506,Z7843,Z1098⟩,⟨(R u103 Z2014 103),Z5568,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2709,(R Z6336 u80 80),Z2709,Z2709⟩⟩,⟨⟨(R Z253 u14 14),Z3672,(R Z7401 u80 80),(R Z253 u14 14)⟩,⟨(R u96 Z1210 96),Z4670,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5799,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u117 Z2843 117),Z6542,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3866,(R Z7513 u95 95),(R u4 Z555 4)⟩,⟨Z1498,Z5110,Z1498,Z1498⟩,⟨Z2342,Z5863,Z2342,Z2342⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z6740 u74 74),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨Z887,Z4235,Z7691,Z887⟩,⟨(R u4 Z1833 4),Z5256,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2483,(R Z6148 u74 74),Z2483,Z2483⟩,⟨Z3200,(R Z6991 u64 64),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3498,Z7212,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1119,Z4603,Z1119,Z1119⟩,⟨Z2045,Z5584,Z2045,Z2045⟩,⟨(R u53 Z2731 53),Z6378,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3735,(R Z7431 u80 80),(R u79 Z321 79)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z4695,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2221,Z5815,Z2221,Z2221⟩,⟨Z2892,(R Z6585 u95 95),Z2892,Z2892⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3907,Z7543,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1568,Z5160,Z1568,Z1568⟩,⟨(R u78 Z2383 78),(R Z5972 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u121 Z3028 121),Z6798,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z956,Z4374,(R (R Z7740 u64 64) u95 95),Z956⟩,⟨(R u53 Z1879 53),Z5291,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6202,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3259 u95 95),(R Z7042 u74 74),(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3563,(R Z7262 u95 95),(R u68 Z160 68)⟩,⟨Z1141,Z4623,Z1141,Z1141⟩,⟨(R u103 Z2065 103),Z5686,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2750 117),Z6450,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3784,(R (R Z7456 u80 80) u95 95),(R u68 Z366 68)⟩,⟨(R u26 Z1313 26),Z4717,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2250,Z5831,Z2250,Z2250⟩,⟨Z2910,(R Z6650 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u80 80),Z4163,(R Z7596 u64 64),(R (R u78 (R Z701 u74 74) 78) u80 80)⟩,⟨(R u65 Z1692 65),(R Z5178 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2413,(R Z6026 u64 64),Z2413,Z2413⟩,⟨Z3085,(R Z6862 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u68 Z1002 68),Z4404,(R (R Z7781 u64 64) u95 95),(R u68 Z1002 68)⟩,⟨Z1931,Z5307,Z1931,Z1931⟩,⟨Z2649,Z6262,Z2649,Z2649⟩,⟨(R u96 Z3308 96),(R Z7084 u74 74),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z7134 u74 74),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R Z4489 u114 114),Z7827,(R u117 Z1064 117)⟩,⟨Z1973,Z5556,Z1973,Z1973⟩,⟨Z2681,(R Z6310 u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z202 65),Z3633,Z7347,(R u65 Z202 65)⟩,⟨(R Z1181 u95 95),(R Z4650 u114 114),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u121 Z2125 121),Z5706,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2805 u114 114),Z6510,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R u79 Z520 79),Z3833,(R Z7484 u80 80),(R u79 Z520 79)⟩,⟨(R u91 Z1430 91),Z5066,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2295,Z5851,Z2295,Z2295⟩,⟨(R u121 Z2937 121),(R Z6700 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z811,Z4208,Z7673,Z811⟩,⟨Z1799,Z5230,Z1799,Z1799⟩,⟨Z2459,(R Z6106 u74 74),Z2459,Z2459⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6945 u64 64) u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3425,(R (R Z7171 u64 64) u74 74),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1102,Z4510,(R Z7850 u64 64),Z1102⟩,⟨(R u103 Z2021 103),(R Z5572 u114 114),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2715 u114 114),(R Z6344 u80 80),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨Z264,Z3692,(R Z7406 u80 80),Z264⟩,⟨(R u96 Z1217 96),(R Z4676 u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2191,(R Z5803 u114 114),Z2191,Z2191⟩,⟨(R u117 Z2847 117),Z6549,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3875,(R Z7521 u64 64),(R u4 Z563 4)⟩,⟨(R u26 Z1507 26),Z5114,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2347,Z5867,Z2347,Z2347⟩,⟨(R u121 Z2973 121),Z6761,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z4240,(R Z7701 u95 95),(R (R Z916 u90 90) u114 114)⟩,⟨(R u4 Z1838 4),(R Z5279 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2491,(R Z6160 u74 74),Z2491,Z2491⟩,⟨Z3208,(R Z7015 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3506,Z7235,(R u4 Z144 4)⟩,⟨Z1124,Z4608,Z1124,Z1124⟩,⟨(R Z2051 u39 39),Z5673,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u117 Z2737 117),(R Z6400 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3741,(R Z7438 u80 80),Z334⟩,⟨(R u121 Z1279 121),Z4702,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2233,Z5819,Z2233,Z2233⟩,⟨Z2897,Z6602,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z632 78),Z3959,Z7553,(R u78 Z632 78)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5164,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z5986,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6804,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z970,Z4387,Z7754,Z970⟩,⟨(R u117 Z1903 117),Z5295,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2576,Z6214,Z2576,Z2576⟩,⟨Z3292,(R Z7066 u74 74),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3581,(R Z7277 u64 64),(R u68 Z164 68)⟩,⟨Z1149,Z4630,Z1149,Z1149⟩,⟨Z2072,Z5690,Z2072,Z2072⟩,⟨(R u53 Z2754 53),Z6462,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3795,(R Z7461 u80 80),(R u68 Z379 68)⟩,⟨(R u91 Z1381 91),Z4721,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2266 u42 42),Z5835,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2917 57),Z6658,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4170,(R Z7617 u64 64),(R u79 Z742 79)⟩,⟨Z1724,(R Z5182 u114 114),Z1724,Z1724⟩,⟨(R u79 Z2434 79),(R Z6042 u80 80),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3091,Z6874,Z3091,Z3091⟩⟩,⟨⟨(R u68 Z1010 68),Z4410,(R Z7785 u95 95),(R u68 Z1010 68)⟩,⟨Z1939,Z5311,Z1939,Z1939⟩,⟨Z2663,Z6274,Z2663,Z2663⟩,⟨Z3317,(R Z7091 u74 74),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R Z7147 u74 74),(R u65 Z24 65)⟩,⟨Z1070,Z4498,Z7834,Z1070⟩,⟨(R u103 Z2004 103),(R Z5560 u114 114),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2690,(R Z6320 u80 80),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z212 65),Z3641,Z7386,(R u65 Z212 65)⟩,⟨Z1189,Z4658,Z1189,Z1189⟩,⟨(R u106 Z2164 106),Z5791,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u53 Z2810 53),Z6524,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3840,(R (R Z7488 u64 64) u80 80),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1450,Z5070,Z1450,Z1450⟩,⟨Z2310,(R Z5855 u114 114),Z2310,Z2310⟩,⟨(R u121 Z2941 121),(R Z6710 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4222,Z7678,(R u65 Z845 65)⟩,⟨(R u103 Z1808 103),Z5234,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2467,(R Z6118 u74 74),Z2467,Z2467⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6958 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3443,(R Z7196 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,Z4591,Z1108,Z1108⟩,⟨(R u103 Z2025 103),(R Z5576 u114 114),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2721 53),Z6350,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z277,Z3719,(R (R Z7410 u64 64) u80 80),Z277⟩,⟨(R u96 Z1223 96),(R Z4685 u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2207,Z5807,Z2207,Z2207⟩,⟨Z2878,Z6557,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z581 68),Z3879,Z7526,(R u68 Z581 68)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5132 u114 114),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2356,Z5871,Z2356,Z2356⟩,⟨(R u57 Z3000 57),(R Z6785 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z940,Z4245,Z7718,Z940⟩,⟨(R u68 Z1854 68),Z5283,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2502 u80 80),Z6170,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨(R Z3232 u64 64),Z7025,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3534,Z7243,(R u4 Z152 4)⟩,⟨Z1128,Z4614,Z1128,Z1128⟩,⟨Z2056,Z5677,Z2056,Z2056⟩,⟨(R u117 Z2741 117),Z6410,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3762,(R Z7442 u80 80),(R u4 Z341 4)⟩,⟨(R u26 Z1296 26),Z4707,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2238,(R Z5823 u114 114),Z2238,Z2238⟩,⟨Z2902,Z6622,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z637 79),Z4122,Z7562,(R u79 Z637 79)⟩,⟨(R u96 Z1650 96),Z5169,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u106 Z2391 106),Z6002,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3052,Z6823,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z980 4),Z4393,Z7759,(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5299 u114 114),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2585,Z6226,Z2585,Z2585⟩,⟨(R u96 Z3299 96),(R (R Z7072 u74 74) u80 80),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3589,Z7283,(R u68 Z168 68)⟩,⟨Z1153,Z4637,Z1153,Z1153⟩,⟨Z2083,(R Z5694 u114 114),Z2083,Z2083⟩,⟨(R u53 Z2758 53),Z6474,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3803,(R (R Z7467 u64 64) u80 80),(R u1 Z392 1)⟩,⟨(R (R u91 Z1390 91) u95 95),Z4725,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u106 Z2271 106),(R Z5839 u114 114),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z2922 57),Z6666,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R u79 Z752 79) u80 80) u95 95),Z4178,(R Z7632 u64 64),(R (R (R u79 Z752 79) u80 80) u95 95)⟩,⟨(R u106 Z1740 106),Z5186,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u103 Z2438 103),Z6058,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3097,(R Z6882 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u68 Z1016 68),Z4416,(R (R Z7790 u64 64) u95 95),(R u68 Z1016 68)⟩,⟨Z1959,Z5525,Z1959,Z1959⟩,⟨Z2668,Z6286,Z2668,Z2668⟩,⟨Z3327,(R Z7105 u74 74),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38847 ok38847)
