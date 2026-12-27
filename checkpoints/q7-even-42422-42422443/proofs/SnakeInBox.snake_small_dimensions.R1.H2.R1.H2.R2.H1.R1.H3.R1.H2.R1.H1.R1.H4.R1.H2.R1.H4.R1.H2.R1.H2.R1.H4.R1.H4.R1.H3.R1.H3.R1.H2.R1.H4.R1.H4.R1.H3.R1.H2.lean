import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s22301 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100064484081718) (lf 90119) (lf 90119)) (node (lf 11068532857727317475340) (lf 100062269489206) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 134154513055892) (lf 1022439173955239998) (lf 134154513055892) (lf 134154513055892)) (node (lf 17114783959) (lf 1153035867104346182) (lf 17114783959) (lf 17114783959))) (node (node (lf 1646761) (lf 1035947769988956250) (lf 1646761) (lf 1646761)) (node (lf 135802102669463) (lf 1144040757645852730) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587351) (lf 675618015605342222) (lf 17114587351) (lf 17114587351)) (lf 3227913)) (node (node (lf 1243022086067363844) (lf 100063880069164) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 8338874188302428700867) (lf 1022398488668962828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 972859988789952534) (lf 909421) (lf 909421)) (lf 3227975)) (node (node (lf 3422871587) (lf 8855401021365870575662) (lf 3422871587) (lf 3422871587)) (node (lf 130305886822541) (lf 1022418280818081818) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192074417) (lf 855785088431357984) (lf 132507192074417) (lf 132507192074417)) (lf 117656804573189))) (node (node (node (lf 1597579) (lf 1144014369366392839) (lf 1597579) (lf 1597579)) (node (lf 8781442908838841073806) (lf 981884781036519478) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609976631447) (lf 1022439175163199568) (lf 122609976631447) (lf 122609976631447)) (lf 141303956185273)) (node (node (lf 9887652990688889487364) (lf 139646903238756) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524279119897) (lf 1080976068271964236) (lf 66524279119897) (lf 66524279119897)) (node (lf 843875) (lf 78071499849742) (lf 843875) (lf 843875)) (lf 3277077)) (node (node (lf 2214797335) (lf 117654455762988) (lf 2214797335) (lf 2214797335)) (node (lf 15503909063) (lf 1022399588314824718) (lf 15503909063) (lf 15503909063)) (node (lf 1958115) (lf 7969822184643240591382) (lf 1958115) (lf 1958115)) (lf 3440987)) (node (node (lf 11275640964) (lf 9371981913024715604014) (lf 11275640964) (lf 11275640964)) (node (lf 999913480043151502) (lf 124807723647008) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 958547) (lf 1044953867785797664) (lf 958547) (lf 958547)) (lf 131948911886343))) (node (node (node (lf 188423) (lf 8321974279) (lf 188423) (lf 188423)) (node (lf 11879702673) (lf 9372026953419035902006) (lf 11879702673) (lf 11879702673)) (node (lf 16711885015) (lf 639588115048153100) (lf 16711885015) (lf 16711885015)) (lf 1711436586065690716)) (node (node (lf 2214731791) (lf 1144046255808168048) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124557991190806554) (lf 1080981566635507798) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 131407277777063) (lf 1153035863346249742) (lf 131407277777063) (lf 131407277777063)) (lf 3375405)) (node (node (lf 6107389979) (lf 1144040757645852716) (lf 6107389979) (lf 6107389979)) (node (lf 15638012103) (lf 124804502126612) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 855768595756744730) (lf 7315693645) (lf 7315693645)) (lf 3391851)) (node (node (lf 8486322024707362447494) (lf 131948912001076) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14027432081) (lf 1022431475628900388) (lf 14027432081) (lf 14027432081)) (node (lf 2023635) (lf 936838888621211684) (lf 2023635) (lf 2023635)) (lf 981880385204600878))) (node (node (node (lf 598057) (lf 1144026464464650316) (lf 598057) (lf 598057)) (node (lf 11363716796102272647188) (lf 1117010363385823290) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1126021967331868874) (lf 1153011673955860492) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 17249067257)) (node (node (lf 1204243) (lf 1144009971319816236) (lf 1204243) (lf 1204243)) (node (lf 139650796011694) (lf 1117019159478976612) (lf 139650796011694) (lf 139650796011694)) (node (lf 66527500755017) (lf 1153018271562596372) (lf 66527500755017) (lf 66527500755017)) (lf 3277113)) (node (node (lf 4228128783) (lf 8855256906177794457646) (lf 4228128783) (lf 4228128783)) (node (lf 1663115) (lf 1022413882503069718) (lf 1663115) (lf 1663115)) (node (lf 16175194287) (lf 140747823874074) (lf 16175194287) (lf 16175194287)) (lf 3187075)) (node (node (lf 15637749927) (lf 126450683117620) (lf 15637749927) (lf 15637749927)) (node (lf 1728707) (lf 1022431476434206768) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 1153035865627951152) (lf 2040053) (lf 2040053)) (lf 117656670355508)))) (node (node (node (node (lf 286739) (lf 100064484425782) (lf 286739) (lf 286739)) (node (lf 26941189316623) (lf 100063880101942) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106587159) (lf 1022425980218163268) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 1153049061915164752) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812045835) (lf 1117012563415990362) (lf 1812045835) (lf 1812045835)) (node (lf 135802505322647) (lf 136347764326458) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587351) (lf 693632410088325134) (lf 17114587351) (lf 17114587351)) (lf 3178765)) (node (node (lf 1237015) (lf 119852807700524) (lf 1237015) (lf 1237015)) (node (lf 11953832472922519257092) (lf 1022407284762116108) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909411) (lf 140747554947094) (lf 909411) (lf 909411)) (lf 3211601)) (node (node (lf 11476983971) (lf 8855419035764380090414) (lf 11476983971) (lf 11476983971)) (node (lf 1062963875027648652) (lf 1022425977399590938) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 132507057660081) (lf 140749836845088) (lf 132507057660081) (lf 132507057660081)) (lf 95666437472300))) (node (node (node (lf 7158066364012550996100) (lf 117656670355514) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189365777) (lf 9371927874227233570870) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804116066455) (lf 124809066020952) (lf 135804116066455) (lf 135804116066455)) (lf 9445854497302812229816)) (node (node (lf 9887797121270329483268) (lf 1117019159478976517) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416639145) (lf 1144026463994871884) (lf 12416639145) (lf 12416639145)) (node (lf 1859747) (lf 1153011674090078222) (lf 1859747) (lf 1859747)) (lf 3244321)) (node (node (lf 3825410069) (lf 1144031961552699436) (lf 3825410069) (lf 3825410069)) (node (lf 5436416071) (lf 1022408384407977998) (lf 5436416071) (lf 5436416071)) (node (lf 1859787) (lf 8191210135125922136086) (lf 1859787) (lf 1859787)) (lf 3342685)) (node (node (lf 88858040197222780681601030) (lf 1116988373421981742) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1071978770662473870) (lf 15234465824) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974899) (lf 140752387293216) (lf 974899) (lf 974899)) (lf 136348502523948))) (node (node (node (lf 1237127) (lf 139647037456442) (lf 1237127) (lf 1237127)) (node (lf 16174686353) (lf 963882476215304250) (lf 16174686353) (lf 16174686353)) (node (lf 1777865) (lf 1153002877862707212) (lf 1777865) (lf 1777865)) (lf 14093884496544902529086)) (node (node (lf 3288473613) (lf 1144050653854679160) (lf 3288473613) (lf 3288473613)) (node (lf 69823216705591) (lf 1080983764853358682) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805189808295) (lf 1153043559927758862) (lf 135805189808295) (lf 135805189808295)) (lf 3211569)) (node (node (lf 10403094669) (lf 1144050653250650156) (lf 10403094669) (lf 10403094669)) (node (lf 14564335817) (lf 1022418280415428628) (lf 14564335817) (lf 14564335817)) (node (lf 7315497005) (lf 999883785980084250) (lf 7315497005) (lf 7315497005)) (lf 3457393)) (node (node (lf 3288670247) (lf 963882476215304244) (lf 3288670247) (lf 3288670247)) (node (lf 16174948497) (lf 140754334023716) (lf 16174948497) (lf 16174948497)) (node (lf 2056371) (lf 1153018272770555942) (lf 2056371) (lf 2056371)) (lf 1080959577006932014))) (node (node (node (lf 1253511) (lf 117656670470230) (lf 1253511) (lf 1253511)) (node (lf 34638441930775) (lf 1035947767908483130) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956382669815962) (lf 1153029266142167052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249018097)) (node (node (lf 10134659219) (lf 131948911951916) (lf 10134659219) (lf 10134659219)) (node (lf 12819308721) (lf 1144050653250650212) (lf 12819308721) (lf 12819308721)) (node (lf 66527500738601) (lf 693636808134836246) (lf 66527500738601) (lf 66527500738601)) (lf 3440955)) (node (node (lf 4228079639) (lf 918829986595946542) (lf 4228079639) (lf 4228079639)) (node (lf 51132727140427) (lf 1022431474689376278) (lf 51132727140427) (lf 51132727140427)) (node (lf 2089199) (lf 999889283538255904) (lf 2089199) (lf 2089199)) (lf 3416479)) (node (node (lf 12416589993) (lf 139646433263668) (lf 12416589993) (lf 12416589993)) (node (lf 14698569923) (lf 1044959919931719728) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 1153049059767681072) (lf 8121147447) (lf 8121147447)) (lf 8926298164)))) (node (node (node (node (lf 1204357) (lf 1080963975187660854) (lf 1204357) (lf 1204357)) (node (lf 105015240155303) (lf 918834386253217846) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232641372183) (lf 140752723673156) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164280) (lf 1153049062854688862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13624254603) (lf 1144034161180262490) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 8855401037858544992332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248755921) (lf 693632414114856974) (lf 17248755921) (lf 17248755921)) (lf 3293453)) (node (node (lf 118209782145171) (lf 136347495383084) (lf 118209782145171) (lf 118209782145171)) (node (lf 918844288368394372) (lf 1022424876948422668) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811051) (lf 7305658333195195957270) (lf 811051) (lf 811051)) (lf 3342673)) (node (node (lf 55528357404707) (lf 1035923578652753966) (lf 55528357404707) (lf 55528357404707)) (node (lf 14027382927) (lf 1130525562596212762) (lf 14027382927) (lf 14027382927)) (node (lf 9445818464107210014928) (lf 972881979022753824) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 112159112134700))) (node (node (node (lf 303109) (lf 126452763508794) (lf 303109) (lf 303109)) (node (lf 62125695672361) (lf 100063880446006) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076770979996205891734) (lf 124809468690524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1024123)) (node (node (lf 1171471) (lf 1144040757645852677) (lf 1171471) (lf 1171471)) (node (lf 136901614297241) (lf 9371927891819419615318) (lf 136901614297241) (lf 136901614297241)) (node (lf 107598678076771388835266596) (lf 1153018271159943182) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195173)) (node (node (lf 5973155865) (lf 119855089664044) (lf 5973155865) (lf 5973155865)) (node (lf 5973286981) (lf 1022431474152505358) (lf 5973286981) (lf 5973286981)) (node (lf 1663147) (lf 8191291199919214952470) (lf 1663147) (lf 1663147)) (lf 3424613)) (node (node (lf 100617059377319) (lf 1116992771199516724) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513271052884082760) (lf 17181728800) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 111830139851395718072385586) (lf 7010591500505180471332) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 139646432804871))) (node (node (node (lf 335879) (lf 981896878013235276) (lf 335879) (lf 335879)) (node (lf 3959857203) (lf 1080976068271767610) (lf 3959857203) (lf 3959857203)) (node (lf 16711884953) (lf 855760899175350284) (lf 16711884953) (lf 16711884953)) (lf 140204310257855)) (node (node (lf 5436219409) (lf 139647037456508) (lf 5436219409) (lf 5436219409)) (node (lf 4228309039) (lf 9150621008329054142554) (lf 4228309039) (lf 4228309039)) (node (lf 9076870067985174806694) (lf 8191029990041315360788) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375413)) (node (node (lf 10335977612) (lf 95664222928942) (lf 10335977612) (lf 10335977612)) (node (lf 6107537483) (lf 1022439171136667668) (lf 6107537483) (lf 6107537483)) (node (lf 8523751535) (lf 1153012774407028762) (lf 8523751535) (lf 8523751535)) (lf 3424627)) (node (node (lf 3825541157) (lf 1080981565829988404) (lf 3825541157) (lf 3825541157)) (node (lf 132505178579089) (lf 1022431475763118118) (lf 132505178579089) (lf 132505178579089)) (node (lf 9224480056518695862450) (lf 1153043561538371622) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 95666438111278))) (node (node (node (lf 1253509) (lf 1117010364258517078) (lf 1253509) (lf 1253509)) (node (lf 93696104730989123407855654) (lf 1144034160575987770) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826911) (lf 1153049057351761932) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 14161207443) (lf 100059450884140) (lf 14161207443) (lf 14161207443)) (node (lf 2105521) (lf 9372026979807314968678) (lf 2105521) (lf 2105521)) (node (lf 136905372803273) (lf 693636812161368086) (lf 136905372803273) (lf 136905372803273)) (lf 3350935)) (node (node (lf 6375858203) (lf 1080959575597203502) (lf 6375858203) (lf 6375858203)) (node (lf 44535388872717) (lf 1130525562327777302) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856716849) (lf 999890383049900064) (lf 62129856716849) (lf 62129856716849)) (lf 3359103)) (node (node (lf 3959791659) (lf 1117024657037197364) (lf 3959791659) (lf 3959791659)) (node (lf 16443449541) (lf 1022425979412856888) (lf 16443449541) (lf 16443449541)) (node (lf 7986798679) (lf 1153043562746331192) (lf 7986798679) (lf 7986798679)) (lf 136348368306228)))) (node (node (node (node (lf 1204359) (lf 100063880069127) (lf 1204359) (lf 1204359)) (node (lf 105015105904783) (lf 8486466144289054965814) (lf 105015105904783) (lf 105015105904783)) (node (lf 119311441748119) (lf 1044959921408114758) (lf 119311441748119) (lf 119311441748119)) (lf 136905775325369)) (node (node (lf 11476885643) (lf 136348368306276) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 9150566957436944203852) (lf 1515577) (lf 1515577)) (node (lf 17181688016) (lf 828740400520101902) (lf 17181688016) (lf 17181688016)) (lf 3244303)) (node (node (lf 963870386017198214) (lf 112156897542188) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12027736542807803314182) (lf 1022439170599796748) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941731) (lf 8191147084731138834454) (lf 1941731) (lf 1941731)) (lf 3227993)) (node (node (lf 88255274414891845003001860) (lf 1144009971320258606) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14966907023) (lf 124806381305888) (lf 14966907023) (lf 14966907023)) (node (lf 9445818464106941382832) (lf 140750239547424) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 8926298156))) (node (node (node (lf 1351813) (lf 131948912001031) (lf 1351813) (lf 1351813)) (node (lf 11216124826914795094032) (lf 1035927978175676470) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426882073) (lf 140754334498910) (lf 66526426882073) (lf 66526426882073)) (lf 2089211)) (node (node (lf 11745239183) (lf 131950321827952) (lf 11745239183) (lf 11745239183)) (node (lf 11585104751532957909034) (lf 8855473100950141190230) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 108203214782563847118798886) (lf 8191210130727875624974) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162407)) (node (node (lf 12416393365) (lf 136347495727148) (lf 12416393365) (lf 12416393365)) (node (lf 7047159881) (lf 140752723230734) (lf 7047159881) (lf 7047159881)) (node (lf 8389533805) (lf 140747555438614) (lf 8389533805) (lf 8389533805)) (lf 3408231)) (node (node (lf 127005875364007) (lf 117653516009524) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271052884049936) (lf 1022413883442593828) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2007251) (lf 7674728330355460833316) (lf 2007251) (lf 2007251)) (lf 95666437570606))) (node (node (node (lf 335889) (lf 1080976068271767559) (lf 335889) (lf 335889)) (node (lf 12282388627) (lf 981902372551442490) (lf 12282388627) (lf 12282388627)) (node (lf 52233044189211) (lf 7231862344203410636812) (lf 52233044189211) (lf 52233044189211)) (lf 9445881521099197104318)) (node (node (lf 11879456909) (lf 95664222879788) (lf 11879456909) (lf 11879456909)) (node (lf 12819292335) (lf 1117012562677792858) (lf 12819292335) (lf 12819292335)) (node (lf 57731273498697) (lf 855765297221861396) (lf 57731273498697) (lf 57731273498697)) (lf 3408183)) (node (node (lf 6375612443) (lf 1144009971319865390) (lf 6375612443) (lf 6375612443)) (node (lf 14698520779) (lf 1022401787874983958) (lf 14698520779) (lf 14698520779)) (node (lf 8523735087) (lf 8191210137324945391642) (lf 8523735087) (lf 8523735087)) (lf 3408249)) (node (node (lf 7046897705) (lf 1080983764853276724) (lf 7046897705) (lf 7046897705)) (node (lf 6107619411) (lf 140754334040102) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 8191210149419573297200) (lf 8121131061) (lf 8121131061)) (lf 100064484048948))) (node (node (node (lf 1384593) (lf 117656804884566) (lf 1384593) (lf 1384593)) (node (lf 101717107957911) (lf 139646433263674) (lf 101717107957911) (lf 101717107957911)) (node (lf 8523604055) (lf 6789077437138304417806) (lf 8523604055) (lf 8523604055)) (lf 3514795)) (node (node (lf 1220629) (lf 100062269456428) (lf 1220629) (lf 1220629)) (node (lf 5570601027) (lf 9372063014101892137072) (lf 5570601027) (lf 5570601027)) (node (lf 1080992019110232232) (lf 828744798566613014) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3227973)) (node (node (lf 6375858191) (lf 7896125293534955274286) (lf 6375858191) (lf 6375858191)) (node (lf 100344827939109294114947084) (lf 137999044313114) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111225344864161882050265136) (lf 936845484885409824) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3473791)) (node (node (lf 95668988559498) (lf 1144050653250650164) (lf 95668988559498) (lf 95668988559498)) (node (lf 134154915823812) (lf 1044959920468590648) (lf 134154915823812) (lf 134154915823812)) (node (lf 16712130791) (lf 1153043563148984382) (lf 16712130791) (lf 16712130791)) (lf 139646432870405))))) (node (node (node (node (node (lf 155655) (lf 918834388467810358) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 1035927976698921014) (lf 1433647) (lf 1433647)) (node (lf 134154915709076) (lf 1130525565012131902) (lf 134154915709076) (lf 134154915709076)) (node (lf 17114783927) (lf 1153049061244076102) (lf 17114783927) (lf 17114783927))) (node (node (lf 7379454317793767374980) (lf 1080983766262743130) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015642841239) (lf 1117024657037197370) (lf 105015642841239) (lf 105015642841239)) (node (lf 2089183) (lf 8191029986742780477454) (lf 2089183) (lf 2089183)) (lf 3260681)) (node (node (lf 10268876947) (lf 1144014369366392876) (lf 10268876947) (lf 10268876947)) (node (lf 1613893) (lf 1022399588180606988) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 82469546360854) (lf 893027) (lf 893027)) (lf 3293511)) (node (node (lf 87650737709102135901454371) (lf 963865986091106350) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1062963875027697860) (lf 1022421579353014298) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507191877809) (lf 972878680487821344) (lf 132507191877809) (lf 132507191877809)) (lf 119855693643783))) (node (node (node (lf 1335443) (lf 1144014369970962486) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651726) (lf 8855419040162426601526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118211661586583) (lf 1044959922079203408) (lf 118211661586583) (lf 118211661586583)) (lf 136904835801273)) (node (node (lf 9887797105876965343236) (lf 139647037456484) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11511025036863824265240) (lf 1117004865827799116) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 811043) (lf 999877188910317582) (lf 811043) (lf 811043)) (lf 3293461)) (node (node (lf 3825410071) (lf 1080981565829988396) (lf 3825410071) (lf 3825410071)) (node (lf 8486466154191170060422) (lf 1022401787338113038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 8191183113528157863958) (lf 2056431) (lf 2056431)) (lf 3490139)) (node (node (lf 1368103) (lf 9150666020136072118318) (lf 1368103) (lf 1368103)) (node (lf 1071971074081079438) (lf 124807857881120) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 958515) (lf 127550328897568) (lf 958515) (lf 958515)) (lf 131950455947308))) (node (node (node (lf 319495) (lf 139646432919557) (lf 319495) (lf 319495)) (node (lf 16174686383) (lf 1116992771468492854) (lf 16174686383) (lf 16174686383)) (node (lf 14564384921) (lf 6493893502061884063756) (lf 14564384921) (lf 14564384921)) (lf 14020088513050675347548)) (node (node (lf 3288473615) (lf 136348368339064) (lf 3288473615) (lf 3288473615)) (node (lf 1564735) (lf 9372026971011221946454) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 8560262105793049591822) (lf 135805324288199) (lf 135805324288199)) (lf 3440941)) (node (node (lf 14698111123) (lf 131949717749804) (lf 14698111123) (lf 14698111123)) (node (lf 14027399365) (lf 1022407285298987028) (lf 14027399365) (lf 14027399365)) (node (lf 7315693613) (lf 882790193923620890) (lf 7315693613) (lf 7315693613)) (lf 3457387)) (node (node (lf 8486322024707295297670) (lf 136347495383092) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712329) (lf 1022435873675477028) (lf 1712329) (lf 1712329)) (node (lf 2023603) (lf 1153035864822644772) (lf 2023603) (lf 2023603)) (lf 95666437914670))) (node (node (node (lf 79791760605869320014184452) (lf 1144026464598868044) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11363716797751741415444) (lf 117656066375738) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1126021967331868826) (lf 7674638245168773726220) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 17249067249)) (node (node (lf 1543675923) (lf 100059182432300) (lf 1543675923) (lf 1543675923)) (node (lf 1564857) (lf 1144040757645852772) (lf 1564857) (lf 1564857)) (node (lf 66528037642341) (lf 8191210134026410508308) (lf 66528037642341) (lf 66528037642341)) (lf 3309881)) (node (node (lf 6375612431) (lf 9150404811357684154414) (lf 6375612431) (lf 6375612431)) (node (lf 14698504387) (lf 1022418280549646358) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 1153043560733065242) (lf 17114718439) (lf 17114718439)) (lf 3219847)) (node (node (lf 11879653541) (lf 131948912345140) (lf 11879653541) (lf 11879653541)) (node (lf 1728659) (lf 1022435874480783408) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 1153040263674527792) (lf 8523817079) (lf 8523817079)) (lf 117656804573236)))) (node (node (node (node (lf 548883) (lf 1080963973643681797) (lf 548883) (lf 548883)) (node (lf 34637770711055) (lf 1144014369366425654) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232775721031) (lf 1022431477776384068) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 1153043564893814872) (lf 2039929) (lf 2039929))) (node (node (lf 9597722763) (lf 119855693922394) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 1144050653250650170) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967054545) (lf 7010456380421731205134) (lf 14967054545) (lf 14967054545)) (lf 3195149)) (node (node (lf 5838675991) (lf 6711361580) (lf 5838675991) (lf 5838675991)) (node (lf 11953940559313576148996) (lf 1022408384273760268) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909387) (lf 8191093041535610290198) (lf 909387) (lf 909387)) (lf 3244369)) (node (node (lf 12013854883) (lf 9150566940944269787182) (lf 12013854883) (lf 12013854883)) (node (lf 14966989003) (lf 1022431474957811738) (lf 14966989003) (lf 14966989003)) (node (lf 141303419314385) (lf 882809985133166624) (lf 141303419314385) (lf 141303419314385)) (lf 8925904940))) (node (node (node (lf 1089541) (lf 119855693643834) (lf 1089541) (lf 1089541)) (node (lf 62125695688749) (lf 1035927976699265078) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076798002144061571270) (lf 1044959922616074328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9187586568371679461560)) (node (node (lf 13758472331) (lf 1117019160485757030) (lf 13758472331) (lf 13758472331)) (node (lf 12416639129) (lf 981902373222563926) (lf 12416639129) (lf 12416639129)) (node (lf 57731139018789) (lf 1153012773601722382) (lf 57731139018789) (lf 57731139018789)) (lf 3277089)) (node (node (lf 5972893717) (lf 119853479051308) (lf 5972893717) (lf 5972893717)) (node (lf 5973286983) (lf 1022413881966198798) (lf 5973286983) (lf 5973286983)) (node (lf 1859755) (lf 1153025968278323222) (lf 1859755) (lf 1859755)) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 9372062977818008420398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 124809468690464) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 140753058463776) (lf 811091) (lf 811091)) (lf 8926494764))) (node (node (node (lf 1368199) (lf 963882479369502796) (lf 1368199) (lf 1368199)) (node (lf 1080961229026295952) (lf 981896874993221690) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 2040025) (lf 8191029985643268849676) (lf 2040025) (lf 2040025)) (lf 14093884496544902398014)) (node (node (lf 5435957261) (lf 139646433460229) (lf 5435957261) (lf 5435957261)) (node (lf 4228341807) (lf 1117012562409193562) (lf 4228341807) (lf 4228341807)) (node (lf 9076870068535266394310) (lf 1153049057485979662) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244337)) (node (node (lf 1269909) (lf 139646433460268) (lf 1269909) (lf 1269909)) (node (lf 15638077641) (lf 1022424877485293588) (lf 15638077641) (lf 15638077641)) (node (lf 16175177933) (lf 140747823382554) (lf 16175177933) (lf 16175177933)) (lf 3482023)) (node (node (lf 3825541159) (lf 981896874993221684) (lf 3825541159) (lf 3825541159)) (node (lf 14027432137) (lf 1022413883576811558) (lf 14027432137) (lf 14027432137)) (node (lf 1859795) (lf 1153022670817132582) (lf 1859795) (lf 1859795)) (lf 1080959575597105159))) (node (node (node (lf 1384583) (lf 1080981567239487574) (lf 1384583) (lf 1384583)) (node (lf 31339772698647) (lf 1080983764853276730) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605901) (lf 1153035863212032012) (lf 68725718605901) (lf 68725718605901)) (lf 17249018097)) (node (node (lf 10403094675) (lf 136347495333932) (lf 10403094675) (lf 10403094675)) (node (lf 17248542905) (lf 139646433460324) (lf 17248542905) (lf 17248542905)) (node (lf 108807751488355205487591464) (lf 7010456384819777716246) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473723)) (node (node (lf 6375563287) (lf 963865983540740142) (lf 6375563287) (lf 6375563287)) (node (lf 51132458688581) (lf 1022435872735952918) (lf 51132458688581) (lf 51132458688581)) (node (lf 17114718383) (lf 140748494503968) (lf 17114718383) (lf 17114718383)) (lf 3441021)) (node (node (lf 15637815465) (lf 1080990361923141684) (lf 15637815465) (lf 15637815465)) (node (lf 14698569875) (lf 140752723509296) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 8191210153817619808312) (lf 8523800679) (lf 8523800679)) (lf 6711312391)))) (node (node (node (node (lf 1335429) (lf 1116992771199516677) (lf 1335429) (lf 1335429)) (node (lf 97318524477583) (lf 8855355989767643299894) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151174) (lf 140754334285892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13872496543863466033208)) (node (node (lf 10403045515) (lf 126452763508836) (lf 10403045515) (lf 10403045515)) (node (lf 9076626847213796245654) (lf 963882478765523020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140752388292816) (lf 8191048001141289992206) (lf 140752388292816) (lf 140752388292816)) (lf 3326221)) (node (node (lf 819738705199775878) (lf 8321974316) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1630279) (lf 1022425976460066828) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 8191102048734865047574) (lf 614443) (lf 614443)) (lf 3359063)) (node (node (lf 55528894341157) (lf 1080959575597547566) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966988943) (lf 1044959918455324698) (lf 14966988943) (lf 14966988943)) (node (lf 9445818464107210014896) (lf 104459779162144) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 112155286667271))) (node (node (node (lf 565253) (lf 126450682773511) (lf 565253) (lf 565253)) (node (lf 62125695672337) (lf 1144014369366769718) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061472918) (lf 127558583386204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1040507)) (node (node (lf 9961448974183116652550) (lf 1144040758115811430) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16711622825) (lf 1035945568885309526) (lf 16711622825) (lf 16711622825)) (node (lf 1892455) (lf 8191183109130111352846) (lf 1892455) (lf 1892455)) (lf 3227941)) (node (node (lf 10268893333) (lf 1144034160575987756) (lf 10268893333) (lf 10268893333)) (node (lf 7047028805) (lf 1022435872199081998) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023323630321834) (lf 1153035863883120662) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381)) (node (node (lf 100617059360931) (lf 100063880069172) (lf 100617059360931) (lf 100617059360931)) (node (lf 1513254010118275088) (lf 17181925408) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023669) (lf 1153022670682914852) (lf 2023669) (lf 2023669)) (lf 95666437521454))) (node (node (node (lf 598023) (lf 112159112331340) (lf 598023) (lf 598023)) (node (lf 3959873587) (lf 1117004865827602490) (lf 3959873587) (lf 3959873587)) (node (lf 16711885001) (lf 936825693675978764) (lf 16711885001) (lf 16711885001)) (lf 9445881521099734106334)) (node (node (lf 9731956877) (lf 819750793317302316) (lf 9731956877) (lf 9731956877)) (node (lf 69823216672815) (lf 9150666044325327929434) (lf 69823216672815) (lf 69823216672815)) (node (lf 1908841) (lf 1153003977911222292) (lf 1908841) (lf 1908841)) (lf 3424565)) (node (node (lf 2214813719) (lf 1080959575597154350) (lf 2214813719) (lf 2214813719)) (node (lf 6107521091) (lf 1044959918052671508) (lf 6107521091) (lf 6107521091)) (node (lf 7584210991) (lf 8560081968405024210970) (lf 7584210991) (lf 7584210991)) (lf 3539315)) (node (node (lf 7046766629) (lf 1117010363385823284) (lf 7046766629) (lf 7046766629)) (node (lf 16174948553) (lf 1022435873809694758) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 1153049059096592422) (lf 2007157) (lf 2007157)) (lf 95666572329006))) (node (node (node (lf 1384581) (lf 1117010363385823239) (lf 1384581) (lf 1384581)) (node (lf 93696104730989123407855638) (lf 126450683117626) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451415) (lf 1153002877996924942) (lf 69825364451415) (lf 69825364451415)) (lf 3195139)) (node (node (lf 12013756563) (lf 918834384642424876) (lf 12013756563) (lf 12013756563)) (node (lf 17248493745) (lf 1117019159747559526) (lf 17248493745) (lf 17248493745)) (node (lf 136905372803241) (lf 8191048005539336503318) (lf 136905372803241) (lf 136905372803241)) (lf 3547567)) (node (node (lf 4228046863) (lf 1116988373153038382) (lf 4228046863) (lf 4228046863)) (node (lf 51132727140365) (lf 1044959918186889238) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454063665) (lf 1044926379994693664) (lf 62129454063665) (lf 62129454063665)) (lf 3383707)) (node (node (lf 3959808043) (lf 131949717749812) (lf 3959808043) (lf 3959808043)) (node (lf 14564237461) (lf 1022431476971077688) (lf 14564237461) (lf 14564237461)) (node (lf 7986798647) (lf 1153049060304551992) (lf 7986798647) (lf 7986798647)) (lf 136347495333895)))) (node (node (node (node (lf 1335431) (lf 100064618840118) (lf 1335431) (lf 1335431)) (node (lf 105015105872015) (lf 8855401025763917086774) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881991) (lf 140754334302278) (lf 122610110881991) (lf 122610110881991)) (lf 141303956283609)) (node (node (lf 13624369291) (lf 136347495727111) (lf 13624369291) (lf 13624369291)) (node (lf 31339772813353) (lf 981896877275037772) (lf 31339772813353) (lf 31339772813353)) (node (lf 140752388292816) (lf 855761998686978062) (lf 140752388292816) (lf 140752388292816)) (lf 3178773)) (node (node (lf 963870385950048390) (lf 1117004865827602476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12027736550504451858438) (lf 1044959917515800588) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 2056429) (lf 8560081966206000955414) (lf 2056429) (lf 2056429)) (lf 3277145)) (node (node (lf 92370051022980) (lf 8855473078959908634670) (lf 92370051022980) (lf 92370051022980)) (node (lf 16040648847) (lf 124806918242336) (lf 16040648847) (lf 16040648847)) (node (lf 9445818463007429755056) (lf 999907975236206624) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 6711246855))) (node (node (node (lf 1613957) (lf 136348368306234) (lf 1613957) (lf 1613957)) (node (lf 11216124826914660876304) (lf 9371981917422762115126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1549287205854838808) (lf 140753058463843) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 2056411)) (node (node (lf 783705509597364358) (lf 131950456045680) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11585104751532957909018) (lf 9150621006130030886998) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108203214755541699262988326) (lf 1153025967741452302) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211559)) (node (node (lf 14563877013) (lf 139646433263660) (lf 14563877013) (lf 14563877013)) (node (lf 13490512069) (lf 140754333843470) (lf 13490512069) (lf 13490512069)) (node (lf 7584194637) (lf 8560289131788860375062) (lf 7584194637) (lf 7584194637)) (lf 3424615)) (node (node (lf 6715398561535624495238) (lf 119852807700532) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12396716465226405969936) (lf 1022418281489170468) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2007219) (lf 882795693092667428) (lf 2007219) (lf 2007219)) (lf 918829990421299246))) (node (node (node (lf 598033) (lf 1117004866700378188) (lf 598033) (lf 598033)) (node (lf 31339638464533) (lf 117654455763002) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961290) (lf 7674584201973245181964) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 9408965512754617893054)) (node (node (lf 14026940557) (lf 1080959575597105196) (lf 14026940557) (lf 14026940557)) (node (lf 17114325175) (lf 9372063002007264231514) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642343) (lf 999880487445200916) (lf 66528037642343) (lf 66528037642343)) (lf 3424567)) (node (node (lf 2214780943) (lf 819750793585803310) (lf 2214780943) (lf 2214780943)) (node (lf 13758980235) (lf 124804636344342) (lf 13758980235) (lf 13758980235)) (node (lf 16175194343) (lf 1153025968546758682) (lf 16175194343) (lf 16175194343)) (lf 3424633)) (node (node (lf 11342766245) (lf 1117012562409111604) (lf 11342766245) (lf 11342766245)) (node (lf 6107586627) (lf 1022418282294476848) (lf 6107586627) (lf 6107586627)) (node (lf 8389566565) (lf 1153025970023153712) (lf 8389566565) (lf 8389566565)) (lf 8925954100))) (node (node (node (lf 1646737) (lf 1144031962022789206) (lf 1646737) (lf 1646737)) (node (lf 105015777091751) (lf 1080990361923141690) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967070935) (lf 7010438366023221690382) (lf 14967070935) (lf 14967070935)) (lf 3383707)) (node (node (lf 1243006692703223812) (lf 1035927976698888236) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 13356277955) (lf 1144046255204171888) (lf 13356277955) (lf 13356277955)) (node (lf 1117020816129196200) (lf 855766396733489174) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342661)) (node (node (lf 158331889188880) (lf 8043699246124900122670) (lf 158331889188880) (lf 158331889188880)) (node (lf 112713566560397) (lf 1022407285701640218) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510795824) (lf 999895880608120864) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539327)) (node (node (lf 26941055082509) (lf 139646433460276) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761350267028) (lf 140752723574840) (lf 118761350267028) (lf 118761350267028)) (node (lf 16712130775) (lf 1153049060707205182) (lf 16712130775) (lf 16712130775)) (lf 139646903238708))))) (node (node (node (node (node (lf 155659) (lf 918834388602028086) (lf 155659) (lf 155659)) (node (lf 26941189349415) (lf 1080963973643714614) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 1044959920871243838) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 1153040265822011472) (lf 16577781975) (lf 16577781975))) (node (node (lf 1138699) (lf 1080983766396960858) (lf 1138699) (lf 1138699)) (node (lf 100617327796375) (lf 131949717749818) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967070935) (lf 8559964868217642598414) (lf 14967070935) (lf 14967070935)) (lf 3293449)) (node (node (lf 1220755) (lf 112155286781996) (lf 1220755) (lf 1220755)) (node (lf 55530236715075) (lf 1022401787203895308) (lf 55530236715075) (lf 55530236715075)) (node (lf 893003) (lf 999881586956828694) (lf 893003) (lf 893003)) (lf 3375437)) (node (node (lf 11208532131) (lf 9371909855430677545006) (lf 11208532131) (lf 11208532131)) (node (lf 936861435992506508) (lf 1130507970409906202) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507057856721) (lf 999900278654697504) (lf 132507057856721) (lf 132507057856721)) (lf 136348368306183))) (node (node (node (lf 1597587) (lf 112159112134714) (lf 1597587) (lf 1597587)) (node (lf 8781505959783715618958) (lf 9150566945342316298294) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976533143) (lf 140752723771472) (lf 122609976533143) (lf 122609976533143)) (lf 9445854497302812360920)) (node (node (lf 81000834017446539126980612) (lf 1080990363332509798) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 94300641405253634983526424) (lf 8855473095452583051340) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1892579) (lf 1044913185855111182) (lf 1892579) (lf 1892579)) (lf 3326229)) (node (node (lf 5972893719) (lf 1117010363385823276) (lf 5972893719) (lf 5972893719)) (node (lf 1646665) (lf 124804099473422) (lf 1646665) (lf 1646665)) (node (lf 1958091) (lf 8560117995003019984918) (lf 1958091) (lf 1958091)) (lf 3539291)) (node (node (lf 56628003282983) (lf 1080959576402952238) (lf 56628003282983) (lf 56628003282983)) (node (lf 1071978771065159822) (lf 124808529051680) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 974947) (lf 17180622880) (lf 974947) (lf 974947)) (lf 136348368306220))) (node (node (node (lf 581639) (lf 139646903238714) (lf 581639) (lf 581639)) (node (lf 132503030849681) (lf 9372062982216054931510) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711885015) (lf 1152999579327774732) (lf 16711885015) (lf 16711885015)) (lf 2089087)) (node (node (lf 5435957263) (lf 136348502556792) (lf 5435957263) (lf 5435957263)) (node (lf 34638576148527) (lf 1117010363654537302) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608413863) (lf 1153040261392826382) (lf 128108608413863) (lf 128108608413863)) (lf 3457325)) (node (node (lf 14698111115) (lf 1144046255204073516) (lf 14698111115) (lf 14698111115)) (node (lf 14564270277) (lf 1022408384810631188) (lf 14564270277) (lf 14564270277)) (node (lf 8389501005) (lf 936833390257373210) (lf 8389501005) (lf 8389501005)) (lf 3285391)) (node (node (lf 1384489) (lf 8321974324) (lf 1384489) (lf 1384489)) (node (lf 1974481) (lf 1044959919126413348) (lf 1974481) (lf 1974481)) (node (lf 2056419) (lf 999889283538714660) (lf 2056419) (lf 2056419)) (lf 1035923580733145134))) (node (node (node (lf 1106053) (lf 981902375437156438) (lf 1106053) (lf 1106053)) (node (lf 1499191) (lf 1144031961552699450) (lf 1499191) (lf 1499191)) (node (lf 1126021967331803290) (lf 1153018271025725452) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17249067249)) (node (node (lf 1812111379) (lf 112155286732844) (lf 1812111379) (lf 1812111379)) (node (lf 1564849) (lf 1144046255204073572) (lf 1564849) (lf 1564849)) (node (lf 62129454227529) (lf 1153035863748902932) (lf 62129454227529) (lf 62129454227529)) (lf 3359035)) (node (node (lf 6375858209) (lf 819750798014988334) (lf 6375858209) (lf 6375858209)) (node (lf 14698504331) (lf 1022424877619511318) (lf 14698504331) (lf 14698504331)) (node (lf 1958119) (lf 1153049058291286042) (lf 1958119) (lf 1958119)) (lf 3375485)) (node (node (lf 12416524453) (lf 136347495727156) (lf 12416524453) (lf 12416524453)) (node (lf 14698602707) (lf 124806381666352) (lf 14698602707) (lf 14698602707)) (node (lf 8121147495) (lf 140749300269104) (lf 8121147495) (lf 8121147495)) (lf 119855693643828)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080963975053443126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169894) (lf 7896125297933001785398) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232775720983) (lf 124807723843652) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 1153049062452035672) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403029131) (lf 1144034161046044762) (lf 10403029131) (lf 10403029131)) (node (lf 7010591510958326464662) (lf 139646433460282) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248805081) (lf 7231817309306648477710) (lf 17248805081) (lf 17248805081)) (lf 3244301)) (node (node (lf 5838921751) (lf 126450682773548) (lf 5838921751) (lf 5838921751)) (node (lf 13758931139) (lf 1022413881831981068) (lf 13758931139) (lf 13758931139)) (node (lf 909355) (lf 1153011674626949142) (lf 909355) (lf 909355)) (lf 3260753)) (node (node (lf 12013887651) (lf 981880384600621102) (lf 12013887651) (lf 12013887651)) (node (lf 14027415695) (lf 1022435873004388378) (lf 14027415695) (lf 14027415695)) (node (lf 141303419314353) (lf 891817184522125344) (lf 141303419314353) (lf 141303419314353)) (lf 100064484048940))) (node (node (node (lf 106501) (lf 8926298170) (lf 106501) (lf 106501)) (node (lf 62125695688745) (lf 1080963973644058678) (lf 62125695688745) (lf 62125695688745)) (node (lf 8191327264458147414166) (lf 140752723837016) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445854497302006923448)) (node (node (lf 13758505101) (lf 126452763689062) (lf 13758505101) (lf 13758505101)) (node (lf 16711622839) (lf 8855419057754612645974) (lf 16711622839) (lf 16711622839)) (node (lf 107598678076773038304280644) (lf 7674638246268285353998) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326241)) (node (node (lf 3825475609) (lf 1035947767908483116) (lf 3825475609) (lf 3825475609)) (node (lf 7047028807) (lf 1022418280012775438) (lf 7047028807) (lf 7047028807)) (node (lf 2056395) (lf 8191237156723686408214) (lf 2056395) (lf 2056395)) (lf 3375461)) (node (node (lf 88859811120682653817520134) (lf 1144009971320455214) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843418185) (lf 138003608223776) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 1153012775078117412) (lf 811059) (lf 811059)) (lf 139646432804869))) (node (node (node (lf 1630343) (lf 963882479503720524) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 112156897542202) (lf 1466419) (lf 1466419)) (node (lf 1777817) (lf 1153003977374351372) (lf 1777817) (lf 1777817)) (lf 14093884496544365527102)) (node (node (lf 3288604689) (lf 139646903238780) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705583) (lf 119855089746010) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394278) (lf 675621310113693716) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260721)) (node (node (lf 1269901) (lf 95661404356654) (lf 1269901) (lf 1269901)) (node (lf 15638143177) (lf 1022425976996937748) (lf 15638143177) (lf 15638143177)) (node (lf 16108069068) (lf 8191093043734633545754) (lf 16108069068) (lf 16108069068)) (lf 3359091)) (node (node (lf 7046766631) (lf 1144026463994478644) (lf 7046766631) (lf 7046766631)) (node (lf 16174948557) (lf 1022418281623388198) (lf 16174948557) (lf 16174948557)) (node (lf 1859763) (lf 8191210143922015158310) (lf 1859763) (lf 1859763)) (lf 1080959577141149742))) (node (node (node (lf 1646727) (lf 1080981565829988359) (lf 1646727) (lf 1646727)) (node (lf 34638307680279) (lf 1117012562409111610) (lf 34638307680279) (lf 34638307680279)) (node (lf 191321265094732) (lf 8560262104693537964044) (lf 191321265094732) (lf 191321265094732)) (lf 2105593)) (node (node (lf 10403111059) (lf 8321925164) (lf 10403111059) (lf 10403111059)) (node (lf 1515697) (lf 9150666050922397696102) (lf 1515697) (lf 1515697)) (node (lf 136905372803303) (lf 7231817313704694988822) (lf 136905372803303) (lf 136905372803303)) (lf 3506491)) (node (node (lf 4228079631) (lf 981880382318657582) (lf 4228079631) (lf 4228079631)) (node (lf 42336231399437) (lf 124804636835862) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958063) (lf 828753594659684384) (lf 1958063) (lf 1958063)) (lf 3473789)) (node (node (lf 15637881001) (lf 1117019159478976564) (lf 15637881001) (lf 15637881001)) (node (lf 14564352197) (lf 140754334122032) (lf 14564352197) (lf 14564352197)) (node (lf 8523800663) (lf 1153030368606601272) (lf 8523800663) (lf 8523800663)) (lf 126452763508788)))) (node (node (node (node (lf 1597573) (lf 1116992771199516679) (lf 1597573) (lf 1597573)) (node (lf 105015240155279) (lf 9150503894947532996662) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038939215151126) (lf 1022431477910601798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 113643491687329514818043960)) (node (node (lf 11476787339) (lf 126452897726564) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 9371909871923351961676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14899937488) (lf 1153006176531857422) (lf 14899937488) (lf 14899937488)) (lf 3162383)) (node (node (lf 963853893275631750) (lf 139646432919596) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 56630687899719) (lf 1022431474018287628) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288176133264657432618) (lf 8560036930209727168534) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424599)) (node (node (lf 88253503491431971867082756) (lf 1116988373153382446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040730767) (lf 124805575901216) (lf 16040730767) (lf 16040730767)) (node (lf 8892402629997261095088) (lf 999903577189629984) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 117656670355500))) (node (node (node (lf 1155205) (lf 126452897726522) (lf 1155205) (lf 1155205)) (node (lf 11215841098488869093392) (lf 8855473083357955145782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798001593970114710) (lf 17181728860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1007707)) (node (node (lf 96216999387275) (lf 1144040757645852679) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622809) (lf 1117010363385938006) (lf 16711622809) (lf 16711622809)) (node (lf 57731273252903) (lf 8560117990604973473806) (lf 57731273252903) (lf 57731273252903)) (lf 3260709)) (node (node (lf 12416393367) (lf 126450683117612) (lf 12416393367) (lf 12416393367)) (node (lf 5973352521) (lf 1022439170734014478) (lf 5973352521) (lf 5973352521)) (node (lf 1941613) (lf 8560262110191096102934) (lf 1941613) (lf 1941613)) (lf 3539301)) (node (node (lf 127005338427555) (lf 1144014369366392884) (lf 127005338427555) (lf 127005338427555)) (node (lf 12396716465226405969936) (lf 1022408385884373028) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056437) (lf 8191210142822503530532) (lf 2056437) (lf 2056437)) (lf 819750798618968110))) (node (node (node (lf 598021) (lf 112156897542151) (lf 598021) (lf 598021)) (node (lf 3959840787) (lf 112158508154938) (lf 3959840787) (lf 3959840787)) (node (lf 16711884953) (lf 999876089398689804) (lf 16711884953) (lf 16711884953)) (lf 9445881521099734106302)) (node (node (lf 11879456911) (lf 95661404307500) (lf 11879456911) (lf 11879456911)) (node (lf 8523341879) (lf 1080983765658763354) (lf 8523341879) (lf 8523341879)) (node (lf 62129454243941) (lf 8191048004439824875540) (lf 62129454243941) (lf 62129454243941)) (lf 3473717)) (node (node (lf 2214813711) (lf 1116988373152989230) (lf 2214813711) (lf 2214813711)) (node (lf 6107521035) (lf 140752723279892) (lf 6107521035) (lf 6107521035)) (node (lf 8523735143) (lf 1153018271965249562) (lf 8523735143) (lf 8523735143)) (lf 3252619)) (node (node (lf 3825606697) (lf 117656066375732) (lf 3825606697) (lf 3825606697)) (node (lf 16174948497) (lf 1044959919260631078) (lf 16174948497) (lf 16174948497)) (node (lf 8389599349) (lf 8560118009296671146032) (lf 8389599349) (lf 8389599349)) (lf 1144009971790233646))) (node (node (node (lf 1646725) (lf 117656670666838) (lf 1646725) (lf 1646725)) (node (lf 93696104703966975552176150) (lf 131948912345146) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6376087639) (lf 5682272792713718054926) (lf 6376087639) (lf 6376087639)) (lf 3227907)) (node (node (lf 14161240211) (lf 963870381587218476) (lf 14161240211) (lf 14161240211)) (node (lf 140750240546992) (lf 9372063008604333998182) (lf 140750240546992) (lf 140750240546992)) (node (lf 1117024664621465800) (lf 1153006177068728342) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3178821)) (node (node (lf 6375530511) (lf 95665833590830) (lf 6375530511) (lf 6375530511)) (node (lf 51132458639373) (lf 140754333909014) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577312605488510992464) (lf 140748628738080) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3408255)) (node (node (lf 11745452195) (lf 1144046255204073524) (lf 11745452195) (lf 11745452195)) (node (lf 16443449493) (lf 1022435875017654328) (lf 16443449493) (lf 16443449493)) (node (lf 7986667575) (lf 8191246185913173721150) (lf 7986667575) (lf 7986667575)) (lf 8926494772)))) (node (node (node (node (lf 1204363) (lf 1144014369366392837) (lf 1204363) (lf 1204363)) (node (lf 7010555477762724118670) (lf 963870384137617462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110881943) (lf 1022435876628267088) (lf 122610110881943) (lf 122610110881943)) (lf 136905641107641)) (node (node (lf 7453250302387237781643) (lf 136348502524004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136309) (lf 9371927886321861476428) (lf 66524279136309) (lf 66524279136309)) (node (lf 17181638864) (lf 882783596853854222) (lf 17181638864) (lf 17181638864)) (lf 3195157)) (node (node (lf 1253401) (lf 1144026463994478636) (lf 1253401) (lf 1253401)) (node (lf 15503777987) (lf 140752723214348) (lf 15503777987) (lf 15503777987)) (node (lf 1941707) (lf 1153018271696814102) (lf 1941707) (lf 1941707)) (lf 3359067)) (node (node (lf 92370051022980) (lf 9150620984139798331438) (lf 92370051022980) (lf 92370051022980)) (node (lf 16040845455) (lf 124807320944672) (lf 16040845455) (lf 16040845455)) (node (lf 974965) (lf 999913472794427424) (lf 974965) (lf 974965)) (lf 126450682658823))) (node (node (node (lf 1105927) (lf 8321974277) (lf 1105927) (lf 1105927)) (node (lf 11879702697) (lf 9150666024534118629430) (lf 11879702697) (lf 11879702697)) (node (lf 1549304248486395928) (lf 140753059471464) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 14020088513050675347548)) (node (node (lf 1187857) (lf 1144046255673950320) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957843482) (lf 1035945570361720918) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 108203214782563297027211302) (lf 1153029266276384782) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227943)) (node (node (lf 14564139161) (lf 1080990361923141676) (lf 14564139161) (lf 14564139161)) (node (lf 14027399367) (lf 1022399588717477908) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 1153043560464629782) (lf 7584194605) (lf 7584194605)) (lf 3457383)) (node (node (lf 8486285992611741450374) (lf 6711361588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712333) (lf 1022421580024102948) (lf 1712333) (lf 1712333)) (node (lf 2056439) (lf 8191237164420267802660) (lf 2056439) (lf 2056439)) (lf 963865986695086126))) (node (node (node (lf 335897) (lf 1117004866834595916) (lf 335897) (lf 335897)) (node (lf 11363716797751741530148) (lf 1035945568885194810) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 104576584816600607743361050) (lf 738667310877016076) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 141304358969585)) (node (node (lf 14027202705) (lf 1116988373152940076) (lf 14027202705) (lf 14027202705)) (node (lf 17114325167) (lf 1144034160576266330) (lf 17114325167) (lf 17114325167)) (node (lf 62129454243913) (lf 140747420729364) (lf 62129454243913) (lf 62129454243913)) (lf 3473719)) (node (node (lf 4228128791) (lf 7896026214343152943150) (lf 4228128791) (lf 4228128791)) (node (lf 1663171) (lf 1022407285433204758) (lf 1663171) (lf 1663171)) (node (lf 17114734831) (lf 8191246166121964421146) (lf 17114734831) (lf 17114734831)) (lf 3449251)) (node (node (lf 11879653543) (lf 119855089664052) (lf 11879653543) (lf 11879653543)) (node (lf 1761491) (lf 1022421580829409328) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 1153029268558086192) (lf 8389566517) (lf 8389566517)) (lf 112159112134708))) (node (node (node (lf 1384601) (lf 1144031962157006934) (lf 1384601) (lf 1384601)) (node (lf 105015777091735) (lf 1117019159478976570) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827035) (lf 7231799294908138962958) (lf 1827035) (lf 1827035)) (lf 3178761)) (node (node (lf 10182836929063844724740) (lf 1080963973643681836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13624729795) (lf 1144050653250683000) (lf 13624729795) (lf 13624729795)) (node (lf 9150666052579047833768) (lf 882787994900365334) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162439)) (node (node (lf 1335331) (lf 8043744282121173909550) (lf 1335331) (lf 1335331)) (node (lf 130306155323589) (lf 1022408385213284378) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488242360368) (lf 1044931877552914464) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 95666437472263)) (node (node (lf 11068532859376786292772) (lf 918834384642457654) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 134154915823764) (lf 140754334187576) (lf 134154915823764) (lf 134154915823764)) (node (lf 16712130743) (lf 1153035866970128452) (lf 16712130743) (lf 16712130743)) (lf 139646432870407))))) (node (node (node (node (node (lf 286731) (lf 981884783385329718) (lf 286731) (lf 286731)) (node (lf 34637904994343) (lf 1116992771199549494) (lf 34637904994343) (lf 34637904994343)) (node (lf 48934106587207) (lf 140752723623998) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 140751447752784) (lf 16577781943) (lf 16577781943))) (node (node (lf 1006739467) (lf 1117012563281772634) (lf 1006739467) (lf 1006739467)) (node (lf 105015642742935) (lf 1144046255204073530) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587355) (lf 1153003977508569102) (lf 17114587355) (lf 17114587355)) (lf 3326217)) (node (node (lf 1253525) (lf 117653516009516) (lf 1253525) (lf 1253525)) (node (lf 55530505183301) (lf 124803965255692) (lf 55530505183301) (lf 55530505183301)) (node (lf 892971) (lf 1044917583901622294) (lf 892971) (lf 892971)) (lf 3457357)) (node (node (lf 12013838499) (lf 981880382990008366) (lf 12013838499) (lf 12013838499)) (node (lf 1062963875027697804) (lf 1022424877887946778) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507057856689) (lf 1044936275599491104) (lf 132507057856689) (lf 132507057856689)) (lf 139647037456389))) (node (node (node (lf 1597603) (lf 112159246352442) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 981884782647132214) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 140754334384208) (lf 135804653068439) (lf 135804653068439)) (lf 9445854497302812360888)) (node (node (lf 9887797121270128132100) (lf 1080990363466727526) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11511308765289750265880) (lf 9150621000632472748108) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1859779) (lf 140747018076174) (lf 1859779) (lf 1859779)) (lf 3211553)) (node (node (lf 2214797333) (lf 117656066375724) (lf 2214797333) (lf 2214797333)) (node (lf 4899528773) (lf 1022407284896333838) (lf 4899528773) (lf 4899528773)) (node (lf 1958059) (lf 1153022669743390742) (lf 1958059) (lf 1958059)) (lf 3195229)) (node (node (lf 56628540203047) (lf 9372026949020989390894) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978771065127054) (lf 124809065988128) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 974931) (lf 1044957166320730144) (lf 974931) (lf 974931)) (lf 136347495268359))) (node (node (node (lf 1171591) (lf 139646432919559) (lf 1171591) (lf 1171591)) (node (lf 16174686377) (lf 1144014369366966326) (lf 16174686377) (lf 16174686377)) (node (lf 136903762043033) (lf 6051198665889813790732) (lf 136903762043033) (lf 136903762043033)) (lf 14093884496544902529118)) (node (node (lf 2214731789) (lf 1144050653720461432) (lf 2214731789) (lf 2214731789)) (node (lf 4228341815) (lf 1144031961553010774) (lf 4228341815) (lf 4228341815)) (node (lf 131407143297191) (lf 140747018567694) (lf 131407143297191) (lf 131407143297191)) (lf 3457327)) (node (node (lf 119857170497674) (lf 136347764326444) (lf 119857170497674) (lf 119857170497674)) (node (lf 15638012101) (lf 1022413882368851988) (lf 15638012101) (lf 15638012101)) (node (lf 8389500973) (lf 84668569616410) (lf 8389500973) (lf 8389500973)) (lf 3441009)) (node (node (lf 2751782949) (lf 139646432919604) (lf 2751782949) (lf 2751782949)) (node (lf 1712273) (lf 140752723410980) (lf 1712273) (lf 1712273)) (node (lf 2056403) (lf 8560081975002093977638) (lf 2056403) (lf 2056403)) (lf 1035923580867362862))) (node (node (node (lf 1187975) (lf 981902375571374166) (lf 1187975) (lf 1187975)) (node (lf 34638441930791) (lf 119853479051322) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020317460381850) (lf 1153022669072302092) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2105599)) (node (node (lf 1812127763) (lf 119852807651372) (lf 1812127763) (lf 1812127763)) (node (lf 2105535) (lf 136347764326500) (lf 2105535) (lf 2105535)) (node (lf 62129454227497) (lf 1153049057888632852) (lf 62129454227497) (lf 62129454227497)) (lf 3391803)) (node (node (lf 1812127759) (lf 9371765740242601426990) (lf 1812127759) (lf 1812127759)) (node (lf 1679437) (lf 1022425977131155478) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 855774093314916384) (lf 16040911023) (lf 16040911023)) (lf 3391869)) (node (node (lf 15637749925) (lf 8322318388) (lf 15637749925) (lf 15637749925)) (node (lf 14430134419) (lf 1022439173015715888) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 1153043562209460272) (lf 8121147479) (lf 8121147479)) (lf 119855827861556)))) (node (node (node (node (lf 1138821) (lf 1080963973643681799) (lf 1138821) (lf 1138821)) (node (lf 91277957943849737030778894) (lf 8043699250522946633782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 1044959921273897028) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 140752387293276) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11476770955) (lf 1144034160575987719) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 8043744298613848326220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248805073) (lf 7674539167076483022862) (lf 17248805073) (lf 17248805073)) (lf 3260685)) (node (node (lf 118209782161559) (lf 131948912001068) (lf 118209782161559) (lf 118209782161559)) (node (lf 13758963909) (lf 1022418279878557708) (lf 13758963909) (lf 13758963909)) (node (lf 811083) (lf 6494001593950499291158) (lf 811083) (lf 811083)) (lf 3293521)) (node (node (lf 8338730055520019054755) (lf 9371927869829187059758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966988999) (lf 1022439171539320858) (lf 14966988999) (lf 14966988999)) (node (lf 132506789224625) (lf 936853181466918944) (lf 132506789224625) (lf 132506789224625)) (lf 8925954092))) (node (node (node (lf 172037) (lf 126450682773509) (lf 172037) (lf 172037)) (node (lf 62125695688721) (lf 1116992771199893558) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798002144061571222) (lf 140754334449752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445854496202495295672)) (node (node (lf 918813498284261508) (lf 126452897906790) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 136901614297257) (lf 981902374833176662) (lf 136901614297257) (lf 136901614297257)) (node (lf 107598678076773038304280612) (lf 8560081961807954444302) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457315)) (node (node (lf 5972959257) (lf 1117012562409111596) (lf 5972959257) (lf 5972959257)) (node (lf 5436416069) (lf 1022425976594284558) (lf 5436416069) (lf 5436416069)) (node (lf 2056363) (lf 8191246163922941165590) (lf 2056363) (lf 2056363)) (lf 3391845)) (node (node (lf 88859811120685952419553286) (lf 1080963973643681844) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62127843418129) (lf 127558583386144) (lf 62127843418129) (lf 62127843418129)) (node (lf 679987) (lf 1153018272636338212) (lf 679987) (lf 679987)) (lf 139646903238700))) (node (node (node (lf 139271) (lf 981896877879017548) (lf 139271) (lf 139271)) (node (lf 3691421747) (lf 1035940071326974010) (lf 3691421747) (lf 3691421747)) (node (lf 16711885001) (lf 792710503452639244) (lf 16711885001) (lf 16711885001)) (lf 115457101795695841518534718)) (node (node (lf 5436088337) (lf 139646433460231) (lf 5436088337) (lf 5436088337)) (node (lf 8523341883) (lf 1144034160576069722) (lf 8523341883) (lf 8523341883)) (node (lf 8781695141208057757862) (lf 6789077440436839301140) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309873)) (node (node (lf 1220749) (lf 918829986595897390) (lf 1220749) (lf 1220749)) (node (lf 1663051) (lf 1022431474555158548) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 8191102050933888303130) (lf 7584211047) (lf 7584211047)) (lf 3391859)) (node (node (lf 3288670245) (lf 981902372551442484) (lf 3288670245) (lf 3288670245)) (node (lf 14027432081) (lf 1022421580158320678) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 1153035864956862502) (lf 1728691) (lf 1728691)) (lf 1116988374025961518))) (node (node (node (lf 1187973) (lf 1080981567373705302) (lf 1187973) (lf 1187973)) (node (lf 34638307581975) (lf 119855089664058) (lf 34638307581975) (lf 34638307581975)) (node (lf 191323345494092) (lf 140746884349964) (lf 191323345494092) (lf 191323345494092)) (lf 2105585)) (node (node (lf 12013723795) (lf 139646432870444) (lf 12013723795) (lf 12013723795)) (node (lf 2105529) (lf 1080990362728530022) (lf 2105529) (lf 2105529)) (node (lf 136904835915977) (lf 7674539171474529533974) (lf 136904835915977) (lf 136904835915977)) (lf 3522875)) (node (node (lf 6375563279) (lf 95664222978094) (lf 6375563279) (lf 6375563279)) (node (lf 51132727140421) (lf 1022439171270885398) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974385) (lf 855775192826560544) (lf 1974385) (lf 1974385)) (lf 3539325)) (node (node (lf 3154485291) (lf 1144040757645852724) (lf 3154485291) (lf 3154485291)) (node (lf 14564352149) (lf 1022421581366280248) (lf 14564352149) (lf 14564352149)) (node (lf 8523800631) (lf 1153035866164822072) (lf 8523800631) (lf 8523800631)) (lf 131950321729588)))) (node (node (node (node (lf 1138823) (lf 100064484622390) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 963870382527004726) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038389123694614) (lf 1022435875957178438) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141303956299993)) (node (node (lf 13624270987) (lf 131948912345095) (lf 13624270987) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 981896875664425036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17181688024) (lf 792711602964267022) (lf 17181688024) (lf 17181688024)) (lf 3211535)) (node (node (lf 7896026202252887867526) (lf 963882476215304236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12027664485213765386246) (lf 1022435872064864268) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1958125) (lf 1153012774138593302) (lf 1958125) (lf 1958125)) (lf 3211609)) (node (node (lf 88255274378863047984037892) (lf 95665833934894) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729743) (lf 124805710135328) (lf 13624729743) (lf 13624729743)) (node (lf 9445818464107209818288) (lf 1044939574134423584) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 119855693643820))) (node (node (node (lf 1220741) (lf 131950321729594) (lf 1220741) (lf 1220741)) (node (lf 91882494582086001678942224) (lf 9150620988537844842550) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 1044959923018727518) (lf 1777753) (lf 1777753)) (lf 1007675)) (node (node (lf 9731956875) (lf 1144040758250029158) (lf 9731956875) (lf 9731956875)) (node (lf 1116994424628641944) (lf 117656066490454) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 108203214782563847118798918) (lf 1153022669206519822) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861)) (node (node (lf 14563877015) (lf 131948912345132) (lf 14563877015) (lf 14563877015)) (node (lf 7047094345) (lf 1044959917650018318) (lf 7047094345) (lf 7047094345)) (node (lf 7584194661) (lf 1044917583902113814) (lf 7584194661) (lf 7584194661)) (lf 3359079)) (node (node (lf 127005875298467) (lf 112155286782004) (lf 127005875298467) (lf 127005875298467)) (node (lf 1513271052884082704) (lf 747687706351681572) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 2007267) (lf 1153025969217847332) (lf 2007267) (lf 2007267)) (lf 819750798753185838))) (node (node (node (lf 204817) (lf 1035940073407561804) (lf 204817) (lf 204817)) (node (lf 12282388643) (lf 1144026463994478650) (lf 12282388643) (lf 12282388643)) (node (lf 52233044189267) (lf 140746883858444) (lf 52233044189267) (lf 52233044189267)) (lf 9445881521099733975230)) (node (node (lf 14026940559) (lf 981880382318559276) (lf 14026940559) (lf 14026940559)) (node (lf 8523341871) (lf 9372026973210245202010) (lf 8523341871) (lf 8523341871)) (node (lf 66527500755045) (lf 828743699054985236) (lf 66527500755045) (lf 66527500755045)) (lf 3359031)) (node (node (lf 4228128795) (lf 95665833541678) (lf 4228128795) (lf 4228128795)) (node (lf 1679563) (lf 140754333892628) (lf 1679563) (lf 1679563)) (node (lf 7449927727) (lf 8191183115727181119514) (lf 7449927727) (lf 7449927727)) (lf 3375481)) (node (node (lf 7046832169) (lf 1144031961552699444) (lf 7046832169) (lf 7046832169)) (node (lf 1728595) (lf 140752723427366) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 1153022671488221232) (lf 8121131109) (lf 8121131109)) (lf 1144009971924451374))) (node (node (node (lf 1253521) (lf 117656066375687) (lf 1253521) (lf 1253521)) (node (lf 93696104730988573316399126) (lf 8322318394) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523604059) (lf 675618011578810382) (lf 8523604059) (lf 8523604059)) (lf 3416479)) (node (node (lf 7748434236364146507923) (lf 981884780365135916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4765294659) (lf 1144040757646032998) (lf 4765294659) (lf 4765294659)) (node (lf 1117024664621465768) (lf 792716001010778134) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3195205)) (node (node (lf 6375858199) (lf 1144009971319914542) (lf 6375858199) (lf 6375858199)) (node (lf 100344827939109294114947140) (lf 124804904779802) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510992432) (lf 855780690384781344) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3441023)) (node (node (lf 11745452171) (lf 136347764326452) (lf 11745452171) (lf 11745452171)) (node (lf 16443285653) (lf 124806918537272) (lf 16443285653) (lf 16443285653)) (node (lf 17114800375) (lf 8560262132181328658494) (lf 17114800375) (lf 17114800375)) (lf 9060712500)))) (node (node (node (node (lf 1335435) (lf 1144014369836744758) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 9371909859828724056118) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 124808529150032) (lf 119311441649815) (lf 119311441649815)) (lf 141303956185305)) (node (node (lf 1155085) (lf 8926494820) (lf 1155085) (lf 1155085)) (node (lf 66524279119913) (lf 1035940071327170636) (lf 66524279119913) (lf 66524279119913)) (node (lf 827491) (lf 936826793187606542) (lf 827491) (lf 827491)) (lf 3227925)) (node (node (lf 1677910037) (lf 981902372551442476) (lf 1677910037) (lf 1677910037)) (node (lf 127008023044291) (lf 1022398488803180558) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 7010591492808599076886) (lf 1941675) (lf 1941675)) (lf 3391835)) (node (node (lf 11074289796) (lf 1035923580129165358) (lf 11074289796) (lf 11074289796)) (node (lf 1071978771065159878) (lf 138001460477984) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 958563) (lf 140751447654432) (lf 958563) (lf 958563)) (lf 131950321729580))) (node (node (node (lf 122887) (lf 8926494778) (lf 122887) (lf 122887)) (node (lf 132503030849705) (lf 1080963974449463350) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777879) (lf 140754334580840) (lf 1777879) (lf 1777879)) (lf 1711436586065756268)) (node (node (lf 1140973581) (lf 1144046255204073479) (lf 1140973581) (lf 1140973581)) (node (lf 11585104749883086422042) (lf 9150666042126304673878) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 131407277777095) (lf 1153030365788028942) (lf 131407277777095) (lf 131407277777095)) (lf 3309863)) (node (node (lf 1269787) (lf 126452159529004) (lf 1269787) (lf 1269787)) (node (lf 14564270279) (lf 1022401787740766228) (lf 14564270279) (lf 14564270279)) (node (lf 8389501029) (lf 1153049058022850582) (lf 8389501029) (lf 8389501029)) (lf 3228009)) (node (node (lf 8486322021408760414342) (lf 126450682773556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16174948557) (lf 1022425978070679588) (lf 16174948557) (lf 16174948557)) (node (lf 2023651) (lf 1153030367264423972) (lf 2023651) (lf 2023651)) (lf 963865986829303854))) (node (node (node (lf 598041) (lf 112159112527948) (lf 598041) (lf 598041)) (node (lf 11363716797751741530132) (lf 1080981565829988410) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 104576584825607806998102042) (lf 8191093036038052151308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249067257)) (node (node (lf 936845489248256140) (lf 95665833492524) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 140200551833775) (lf 1080990361923141732) (lf 140200551833775) (lf 140200551833775)) (node (lf 62129454243881) (lf 1153012774004375572) (lf 62129454243881) (lf 62129454243881)) (lf 3227961)) (node (node (lf 6375612439) (lf 8486322024702932336686) (lf 6375612439) (lf 6375612439)) (node (lf 1794251) (lf 1022408384944848918) (lf 1794251) (lf 1794251)) (node (lf 1974511) (lf 1153035864151556122) (lf 1974511) (lf 1974511)) (lf 3473785)) (node (node (lf 12416524455) (lf 1144034160575987764) (lf 12416524455) (lf 12416524455)) (node (lf 1794259) (lf 1022425978875985968) (lf 1794259) (lf 1794259)) (node (lf 7852564533) (lf 1153030368069730352) (lf 7852564533) (lf 7852564533)) (lf 112159246352436))) (node (node (node (lf 1646745) (lf 119855693725786) (lf 1646745) (lf 1646745)) (node (lf 101717107859607) (lf 126452159529018) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 7674521152677973508110) (lf 1827031) (lf 1827031)) (lf 3211529)) (node (node (lf 1243022085866012676) (lf 1116992771199516716) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 14161600707) (lf 1022395190134030348) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664621220008) (lf 936831191234117654) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3211591)) (node (node (lf 2617548835) (lf 8486466139891008454702) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 1022413882771505178) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312604388730732592) (lf 140749299908640) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 100064484048903)) (node (node (lf 11068532859376786292748) (lf 981884780365168694) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1098997070428668052) (lf 1022425979815510078) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114783975) (lf 140750642446404) (lf 17114783975) (lf 17114783975)) (lf 139647037456436))))))
set_option maxRecDepth 524288 in
private def p22301 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x189a77fc5db1dfb14fc77dc6310c7d13b625284ec9df317dc2ae46db821a1d7436d82729def127c39686c1095e07f477ac4d3044e164a779c25d03fa3bc636a86c58e961b126d9c1931b653bbe22583fa9ddb00d401d8eeb879a0e22712c1f31c4913b627685f918253b5e2af8e63878a165a71fc4ed0ab6164a324c63f1cc619225fec4730c8d19ee33d86e48e6b18dc0f982c505711cce5fe84d3113e127c39a87ab0a86090c71f88cd0fea177c0c984af0e5a1ccc3b9874b0dca1b5477582f505320ab412e8ed7107d3bae16c8817107e3b8e0f88e68976f09743a7c7330e961b5239acbfd09da019400980730fa206f477187f517fa13b4456855709a600ec44f849f006e00e42ef8735102e17cc0d3824f176e12e439c87690e9e306e2d883d70bc2100239ac89f0bbe2ff4269849f055a3bac17a87ab05860b6c2a181ef119a20fc257863304a2306c39a4eeb8bbe127c11387ab0a8607bc25787310eba1b0c0fe4ee9834e36b2773c7310eba1b0a771c7f5113e064c3d54ecf8a4e165a764ce610dd53b063ae83d71d9d3afe0e38bd49c83018c77180a88abb157432a4c1b9d660ae2609c55b09992ff62af83c50b212f66222862497931584121859296af0ab42fe86268f6f1d2c3994447888e00dc01d85c70b6a112c1ff47198aaa12da297c7550d02018a1dcc3b90a5b3b0403144479d923afc27985230f6e165c29684ed0b921714297856f0c16309c5d980cf0e32188c5fe812d0492020c223813702762dd45ab8041005e304c60d8329048606845ec8bc9031e07447208265054d30be398875d0ed5304e5ab802f019e0c8c01382fb18260cbc1218bd996ea01045fe812d037a2f6413581cb054d1c666138bb3019e182c6178335025e0ee438587550e3210f2108c21103793b9622a80828f6f3afc76483c90b7a16d43db86290b1e3b9471d4ec79d8e018a772cc2f17da171c2de852f0a460124023804b009a2dd459d8bd90442306c2188209081e1efa38bc7170d3b1d8c34e4ee39d9a19fa770c7190eaa3b7e354817a8f6f0f24311858f09e611440418523008e14bc0258221009216f42e4829317fa2fb45ba8b3b17b209ac10487b69cb704dc089468b9cb61a2a76ec32307513b6e22a8ed987aa020a76bc25104a626ca76ac75d0db53b4e2ef8ed18eba3b3e3a885b09d971d5438c46958ec21a52296c52d0a463b2a766c7630d153b2e023804d07453afe29185930b6a16f475f4ec98b7a148c2da84f10b220d243124ec78d0603ec3a286a09d8b0cac21e8e5f80c6397c38d4ec19d821a02761c335025e10f41dd87191d831d5438546b38eaa1aca451c8a11146020a75fc2ed0c4d3af606b80829d7704f40414eb98492091c0414eb783e20af2733c2bd1d6e117a201c35f1ccd0fee1fd85b908053ade37786f30e493ad631b82c9086509de2fa82768e2b1d7438a4eb38de61bba758c74b0e7939a631b82c91cd13abe31b8253058e0ae2324c7710dca18cc32485a905713ab62f684790c8d3aae71987649d5315dc113821e9d4f17ac2aa86469d4b14a42e5846684ef043413b4ea3877e0e8a750c35707053a7e1a380829d3b397c03146df8d521d5436f46e38e561b8a74dc3d908293a6621f842c9d2f10fc24b4e95898a13ea749c5510c8d3a462b085969d1f1d0c28a4e8d8aba194a745c6010ca519de33b87669ce318d41a885451ce119ee33d87650c7d3a261de84949d073a0c38a471d8ee61c72326c6330c993a1e1908e129d0b157432c44338bde192a1f1c0ed02350f861f083e3005110b621985c108593a0e3ae87769d030d841ae80289cff18cc31e8e6b1cfb18cc2f585550c9112f625084bc9cf712942b283210c0a134273cc2df0ca91d0625284a903791c8e3a086468cf319e43914e778ed21c7a73ac73b0eed39ce25384a900511c1e3a587069b6307640e98db09ce31dd433b871f0ee219ec3b2846b0c7a168422d4e6f8aa239b631986489cd7398c3b8473b8eba1cea734c2530571399e1f284608c8f18cc32347058e3a1dcc3824e658e3a398e3b987649cc31d2c363420f8c6607cc166820f0c9e1b1c3a58778854f0a9c03186e11cbf1d143414e5d84b217440788290833700e40ed819a9cb71d8c3534e138c0e384a72cc0370272020a72bc4c50682392a0cdc185033539566c6832d1b2d394e5d183291749394619d833d0705393e2b283570a65392e0258e4a9c9b012c0ef80829c9706fc01383229c9301341a080829c8f36ac2b98d9e9c8b0d2c310858b09f91ac63b186b09c87076c0258185037d390602581dd03811bf63b086fc9c7f18e42fb8e3c87970f2c0414e3d8ad60b7432a4e3b85660ad40414e398c6617bc16a864e8a07140c32187650cf61b943a682b90a2216c2281c5030a0e16c415c87510eba1ba271bc44b092d38be1ef863b08fa38ba71ac56d075138ce3b986e49c43127c2ef85431c41386e31d8e1a9c63050416044858c760f942428e2f86be1182716c5dd0a8e18fa715c6330c9619342ce85010c7d38a63ba8e278ed21b9a712c2510571388e24f8e21832612c270fc2bd0a0e18fa70ec6330e3a1c7c33d86770eca1dd431e85010c8d386e1af83e508d11d0628a87750ed21d0270cc5d50a8a18fa70bc63502820af270ac7730ee1384e25285670372134227bc6030cb513d627a808109ed) (ReplayFast.packedGroup 6 0x4640e083691016203c51a8a1b12c2138426e8d171b9e042c1dc44dd946a138450d81d7017a12d4104820709ba18f4096810b1a1118f6407880b00c61a0434187550e8a1b2c370863104760a8c71687650ee61b947128a0489bb349c65b8ded1b120e640af8df086d304640e084dd0c7a0da4693829d12a518f60d38ab9021a349c14e89ea89bb345c6e5829d021a2742206c119038213f42068aed147a268c55f810d1a29103608c8631038213f42ea84dd146a286c4b085e51a7e374c1048207081a10dc6d5860f02a61d643b487670dce387c50244df86520ee226ec1c109fa2bca1b4c10d1301025e0e080970c7a01dc08e836912c628dc409881512ba37a426e84df038237246f084b51bbe0c8c01080250176046c65880c50c7d257651c822f045a08244ae857309ba0a9c6f7495d9c1237cc66582a701760ca401083231c050da603b836907c6046c012801d064602ec4ae8d7f1aaa0554658495d9472391c77c85731c02330425a8209133918f604b81c10232020c05e836912c628dc40988150c7a37a426e84df0c7f375c31f8d1c8c7b04641b48815102628dc05e8a39045a082431e857309ba37bc699863f82460a9a31ec119102a204c05e8e091be634fc665812301a60a9c1d68a1508230d5c1c3436986d232bc6e34369947232bc6f9826b1a7d025e0e0836900ee025c77781371afe34740ad8153196238346aa409780ee354451c809708220f8c55e811a812f136c2b9895f184e30941048cc1012b02ec04a80970a65104603b85391a7e18f421b8dab0822257c1048153199638346b244118baa18c42f284108c7b354c115820912b90da60e08d5101060da46f484db09c628aa1b4cd5114720da426d895f045623ea1b4c1190baa14e4318836912be286410485e7081a10dc208c60f0eb21da43b3863e86d337cc08c8d3f024638242b88c3b0392010c05e85d50a7218c42f28411045608241028ccb01a631c4016895d086e183c3af87590e961da439e87430ece12dc28a863d06520da4720495d881a23d2208c5e51c1215c408c8d3f187617544ae8d53086e183c3af87570e961dcc39e8771096e10447088e930906259a6a9c95d1a7e10340ad8e469aa32bcc6578119026e3bbc2b98def0c1a3812657ccaf1a3737246eb826b1a3932be51c85731bde09ac6994af39ba637cc1358d3f07c6046408d8077157b3c146d5493f838213f46ea8077127e2bbc4d28a3f1e06069c1f1811b003a02ec521cd511aea0554655493f927e26a45218af3034e372451ccdd30ae6373a49fc077127e3bbc09b8abd1472136c68d8d7d02a6056c6a98caf1c1b024c05d493f9c1a24fc03b84db1dee0f8c08d8e471e0b007405d8ef9999605546b24ef5834e136c6e94dd5838213f408c8f031df23bd455e8a3909b637a255ecdc709b62af40868d1c9b8f371c6ea826b1a353c0e57789a5147e3c045604ef982323be44d48ac514862bcc780c1a7021a345a77cc1191df238364b2822b1201103669f8e0d199610342078e110732380a77ccef7127f267c115893e9def136c6e981a71306043469f4ef593522b145218af31a1f04340d38d0e9a2b069c68a4eef9bd2378c3068dd685fb0e9c1d282fd06453ba619184a705fe174204ec52b0a5202747394ee58aaa12e276ec04700960882731c6350c6e29ba6dbc543032607f26d6c04d08590ac62ab85eb0c9d0abe15882ae9a8f17ec2f08d43888218a2317c02106c23b72316c62d0b6618ba681c49d19fb114c7724ca1826e04d43144c9d8abe0d5c1d242af855e020a60dcd6919b6096c6c2401b80d6006c0ce478d993a33f40b38d428eff351c681816719411d461df85968cf718c433d406580ca090c2b08e628e670b6417a46c7859a0b1440f44478f1a1e24162878e845312842ab85f30efd0196223873300ca3be411487b30fd21f6c3fd853f0bb613b60f986c08453111c0328ef90e661774114854709da1f0c41688a103de1b0616686c089db111c39980650452064c77c84ed0f721f541678f0289db111c77c84ed05960b5c42244ed8072064c6db42298f123c14165878e80cb1ccc3188065002601cc161822904ca06ec27687510f661fa43ed87ed093e07cc12986c705711d46032807300261ccc1148265037613b416186311e0e1d443e1882d112607bc71284a10d8f069c2f985570dd61d2c363873d0abe083477a84b88ea31ccc1148f07049e17740328073002609940dd84ed058618c401b803b093e36b43dc87c503e20ae42f986e90eba1d4460d4dad8e6608a478381930026151c2ee806500e609940dd82c30c6207bc6d68e250dca1dcc2af8ef69b5b064c27680391dd220c23bfc1a7097108a61618f090a8e08a43d987e90fb21f6c0f785db05b61fec360c5590c9318c432442298a8e0b0c318802b0c1617746d6880110121dfc3da81f304a2389424f81930dca1dcc39686c10da212bc25881fd04ba09840eb8333045204a41534dad858618c46d687c3105a389437287730eca38b26d6c5fd0bba151c1618631032636b43dc825103e20ae437287730bc23c0271fc03700763bba6d6c193001e01bc03280bb002601cc6d681bd05ca38fa6d6c03919520b946d682091b5d3c263c58f0785863c162ee86310f121e3c3cc8e250a7e19ea781c0391b6d3c0624f872d0da212bc12e84d30532)) (q (ReplayFast.packedGroup 6 0x32726a9c3bd06ae0e7a6a8c56b0bee18fa209c5f10ef2104c3bb4d1b848208f404144139d621c5438c841309a610dc3164d1587be1182365c56b0d95343e16e8caf8ad6194a64ec53f095931c62a28642987f180432c4097812e11c4609cc1318772904613c47908ee286c201c4031445304e23887550ed2170450d8a1588ea288c31ec35f08c10ac652087691435025e04b8961146a18f41de8a130562285451e8a1b1c5e288c55e8a3e95e728f451a8a2d09ea135c7084abd8baa28e62a2846b1302286673286428563120c23e8a4114460b5c50c82b0942b28543b4c5690d9518f604b8961146a1da452082d7056218f41de8a1308fa288c50cce71147d285652082d70c7926061ec846b12c70d4422d410b994e05746434097812e042c4aec60109121d52234c3e508d2174421a80f30e85042e520810b102b11dc3b0410b821628fa3b8c67f0d9e08ea31ec2e11bf10da6216842b07ce044a17ec1eb09f1025e04b82fd0c7a28fa17eca1b102211c423c84751482288c2b482fd06be03541b4463d812e1dc440a8a3d12ba18f42418e1092bf07cc160495d8baa28d450d811912c2155c52082d705621de43bb8eb10e220ee449f495383c6067249fc5f1096e183c2078d3e902b07ac27e477194361dc4238881388f229043b9c5f70ea91dc608587698bee1d8e24187548217258452082d7146a042c15843a18a4a0e823b0ce2f1445025e40880968ebb37c43068e0a8eb70bec19147558ad218fa26fc04509bd1d4e0168e408e9b18dc73345038c62140a04ac047012918be00b862e8e970f4c76d4749819e3b0a107c559041d1d1631b8e30856318cc15846398c7239e239fc6371c491c6625087188423012c10847378c6e3ada219c633086512ee25084ba857b18dc15e44ad893e12b225bc4a1096d065e0188196833300c40cc419580620652184c03306110c2e019830a814b00b405240a7805a029a050c02d0141028e01680a2815300b405440fd805e03f2059c03f016506ae02181aa835b010c0d641a9808606a2080c02f020106be02181ae81ff00bc07f40fb805e03ea18cc04506310c5e02283168637011418d464b8c66192a25cc4a109711cbe3b4872e8d0b1dcc34247318ee61cda389c7730e251b5e3b986d68d6b1d1435a468f8e8a1a3a366c7450d991c363a2870c801b1d54006472b8eaa1cfa37cc7550df11af63aa86bc8d3f1d5434f47018eaa1c02394c74b1d1d060e3a581828e4f1d2c3a447118eba1d6a369c75d0da51bee3ae87308de31bc439446f78de21bea379c6f10e211b3e39586ce8d7f1cac35f46b78e561ada339c7630ce51ae63b187268d5f1d8c37b46718ec219c2343c7610d7116c63a985b08d0b1d342d841838d5e060a031c68700c519fe34280628cfb19fc03146758cfa018a006c675001919ce339800c8ddf1bbc379877b0c9d1c7e23b82cf02820aec2d78633057a144c2d4850d0c9e1dd43b4871f08bd0ae631b82b8858318dc16042bb8c6e0aea15fc637057d190e31886428c8318c432047678c623862327c6330c9d117e31a845e88b718d422d445d8c6a1172257c49f095d12c624f84b08e87012472d455d8c7215723a0c4a518251cf61df8c9c8dcf152c77644038c76100a372c6391d091b8631c8e8c8d9718e474543e380920f8a341c1e11cad196e0f68e448cb318e471e41bb809606ea0dec04b037906fe02581be8387012c0e14323809a0c8a32bc6390cad195631c86548ca718e432c463f8c72194a28ac6390cb513de31c84f68383012c0e044658c761192231c63b08c511a631d846888c318ec23044678c76119a0c7c4a9031d0c06253830089a3129426841158092045208bc049022d046e024811a8233012408c40bb808e02ea057c035015d044e0248112899f129426744cd894a1332265c4a50995068601c81a0833b00e40ce419f8072067a188c03b062113763188e2c881b18c4731401b8072006a102c63b1d4906960258740812f28fc04b85170a3a069410284d30c7e120c51e896102320bf41cf83230042009c05d81c3081a137468e8de702be35fa206cdd11aea057c68b4205834a1034102851d0a2e0da2102c079040a13f46f4440d8a36145c370436b83f636fa1b4c48305fa0da41cf420580f210320d2ca35143618c44b08a4102161b2a04bca3f012e15a451a896114820b5c73e810b8ee21dcc3b286310a29025e51a8a1b0be225842ab84a1147e203c40581190d06025c30586e514820b5c73e87790e961cf477284b7034a0c541028dd71bc22fb468e8beb02160a9c05e80c5012a32c2102ca1b12c2290416b84a10be239f43bc874b0e7a3b942ab820506d628b228ac8fd1c5a26ba1b5ce7d0ef21d2c3a187710ee61cb425086310a7e176c2568e7f0a2a0c0c1b5834f0706284a372c6390dc317dc24186528d970b5c23c82b0812f1a0c51a8a1b12c228fc4068119147a025c2ea807909ea17c42ab84a1187e30f46f48d3f012a332c1048dd30972070c39b80270ee60c8c3ab8e03081e183a338c67100191a0e31e84d30d03112c316463f8bee1784313463d8c7a28f21b4c0bb00420c8a04bc4fd127e025c0e0811901060da4340863f1bd11a065768a3d1346343c55f463f8232070468d863d946a0ee626b8a2c86d304640e0836915da28f44d18f01157d0da620681d7017a) (q (ReplayFast.packedGroup 6 0x38c0508cfb0d1a1a7c080825b1b02188c15b828104f2174278cc2850ba13c5e02d80611cc600240cb8f158d661a340504e63814a364402f805b07e6336435dc0a11cc603ea34bcf0300b6018410480870d7606a21e0c0e501f502961958d8d009a0cc46c583351b1e0ce46cb844300b60e4464d8f1506ce0dfc1e08c511d3e021c0f081e703d635bc6b38d77041207ec77e869701493c561958d8d0662362c789c3251e230bec1884f0f82de3502784c05b00c2082404381ab0d77029476686ba9e03362c17d83250b9f0f041884443864a01f42218d9106720cd46cb8d8f0b9e3c2409983fd0bc23c022e7c5cf1e1333ec2218d910656363419a8f091b1d3c0e1c88c9a8b9f17042e784431b220cc46c5832b1b1a0ce46cb8135084603c43ad84c5051e046a228cd9502ea33ea221c4431e06363c19b8d9700fa0c9422884fe9e1b1adc3514443827a360409b8cfb08863c0c6c7832f1b160ca46c6875b066e365c2628d6f04d615942598325063a0fc4261813b19b2038c03e805f00c22e745cf831107da0d5c2a585d10a6606340ce8d6701f605fc34d868703593c2e135817f03591a5e76686969e0704dc67d8f031caa3c261c783911b2a3c1e0ba8c9a9e0b336402f805b06ce0dfc628808701f6398c0514f0388a201f41928f0189fe162c6cc4efd810e02ca77cc4911b313bde2e685bf05253bbe2d285ad1ddb39b4772ce2905713b6e0f2819c9d3f00ec74f4ec3811602ba75bc1c903593a96388861088d311cc2344e8f985e12b22d4c5a905713a3606180c11af10ede06780c5192d0ec61d8805b076d3a2e19a8c22876b071c1da4e85982e2f4c25a8c2a9d0709f408c4e7d8bd639f473a87188eb70cec3ad4e7f8e221dda73cc565036e1342733c6d304bd37561278dd49cc71a3c3504e5b8bc6192a14bc1b9052d395e07681149c8b093c1394e4183e6385a71ec5650c0a0c842654e31869a13fa716c1930bbe12ba712c2d50865387e28982c09c3b0b5c3254e1b85ae156432646398c0615ac31c4e198bca3b42708c2cb03e61d12706c2ad1a8d382e1288e0982820afa702c19304b9380e1d583a29c0315a43294df7821a046469e4df3877a0d5c4d7c565135d37b62ee8dec9be317dc32b4def811600a26f6c5470c8528662a28a189bab12842f98ed09b8f07c47574dbf8b561ca2613c2991a8d09de1298276943704342fa8e9a942b094c15d4a13826e046240ac51308bd025e04b86671482205471780970cce29046df8a23012e199c520866d147a178c50a864a8ec315a428a452d83e2094415f43b58a5a0ed2365c6771df511a62f185d51ba9114e08383b8813f14fc2ed8642812f025c365863f1482309c3b08a3f012e1b2c31f8a4108a616e42d9809f14360c845094453812e1b2c31f8a4108d228fc04b86cb0c7e29042298dc71436304e302832107ba284e21f842a8c770d64230446988ee11e45118a1b0c7611a2229c0970bf2114c3658811101a112c6098628935f0c841cf44698c0a0d7c25283e5064211a4215463f8bfe158c31f409f8bda174c51c8a13077a0d5c51689af11fa14fc0c984dd0eda1d943db86c51c2a12c432383030a1a0e1404f82008d9711c4241847f1482286c3658a3f1b8f28f42f68dc70eea19dc2ea8efd1459375670e845b0a0a142c3218e6b0c8d1b2e2388483148211f4511847f143617b43658dc69ba7346c05c82229b9f38a43254dc78c9636fe1678a049b433a0c20a4af3886e183a51ace6b1df5061e0c3819c89df078427f445388a613bc312481382a634aa05ac1f7016a088a158c1e10375025e717809714460ac45118097146a2bcc3b98a411d4e204c51f4d519cee116a158c47508ee0ac249fc5d70959025e238809700fe28d423f8a1b023235442418a410aaa3a9c3bc87771d621c4449f4d51812e114c1e1849c9a6b183c61dc7310ead1da604980ba89c317842278628877303a408940978772025c61d80970ed2138264ec6770eb11da61dc8768812f025c1dc8af2812f0ee404b8c9d148228fc51a8ea70ec2204e2258e7114260ef424940978772025c4098a1a812f0ee404b85fb088a1da4520847714460f9470d842f01da04d40894c9d87721dca609ce3b078e126a1dcc097053228d42388c13147a17942418a411d4e1ddc3888a3f0baa0ee43084c1388e228d42418a411d4e1b2c23e8a228d9728fc2388e7108961b2a405c1ed09f11bbe16786ef0e3d1d766d08d3502ba37da04bcc9d1826025a270ca1b08ea1d8204bcc9d012e047403b807d146a202c4078df11aa228f427e8e110eba076427081371b5234f40a9815b02ba358c6648df9012602ec10a82031bce03346bec67f0d9e08e26a8c097193a115424b4c9d812e28d451f847109062904753847d144639c450983bd089a1272365ca1308270ef424e440386be345204bca35012e32743658a410806046450d847915e634f43b08ea707b2104c207844b1c15100e04b8c9d0d9629046a88477080535463658a41146a3a9c2018a158eea389c38f8a048d9715ac3658d510c7e286c2e08a1515e532762388a350906290423f8119143632746be8a3e927f28f451a8a2d09ea175c26b893e9afb28f451a8ea70eee1c443bc8eb10aaa17541dc84f5127d32762388ea7147e1de43db844b0c5a134c2f086290b820fe41818a2d0bb6) (ReplayFast.packedGroup 6 0x390c65485e10b8632dc7898ccb1e2b0d0427d4f138bc23c1c3068cbd0fe60fdc787c25b18e53c2609b841f022d0ee60218cab1c8632a40228cbf010201f41dc8cc5083e0c8c01281168773010c65581df196e0784665807d086e183431687f304b60ee46394e9583c23a52783c60d0956226a214c25b09561faa211c42308521742725c07f00fa0c8c72582ff05163c62782c1df037d25460c2819c899717742ed89508563134415884ca8def175c37b4f038b12160c2994f0187b2117a77ec5ef1cd91ade35b87568c8f28d4323459b9d7216662cd85170b313be62a583cd0b213996732845c8cab198432a4c9d8c8632743074ee1849e17d43424743864238f4750843509a21d0c0f0802303753b7e39887649d871db439385749d430c84302842a97fb17b45fe4e638a5e3b7a72ac3ab1c9f134c2ba4d9189c6183a35dc303095918ee3bb87110c1d11ee35d84ae846f11ec31d40a18142364411b4d93819208d40508d919d9a1b226c7c6bb0c1d3636736850d05711d1e30887110e8d362e241863e8b43093c34244158b4616742d085d31daa1c541398415053210dc3144d6f83e20ae26b3c4d3044e15da697c6070ba133660c281ba98a30ef4750435986b20d8c188472f8d76184237bc4e309591aee39787588d6f3854323461d8bba3bea0cac25b03291866727832281e304d4311861d0c32133413f811701df03c407785d08ceb159c10f44c3898619d21c4c1371e2d0e161c4851d07091ace07e82a30d331b8c35141a1864e0bdc07d81a1061106ae25a81aa8d2f033c38583b28b8704d40ef827f056d130e34381a9040602ea030c06100ba0164770843a897f0d1c2a5831088870bdc18443a781f20ffa1d0c3a1074d0fc602280411a5d0fb62b18514854b0c2437b8692852b0d6468a428d8b6617041fe41e38a2e14941c341a18dee1a920c6c4d51575061e303856703721332052c2950b860a3202bc17f00ae016435f86e30d6e06b415284d7033101561f683f10ba1003602d805f088602946c8800d1aee015406e80d501b2363c64d8c5106520cbc0438d8d1b160fcc66c8d9303420dcc051868d0d3e03ec07080e3022a33ea02ac0551b160cbc6c780a51df2364202ac00d1aee110c01d80551b1e0ca419b8d8d1b2e07ac7244055807600346bb80a51b22110c192805503d6020c24584be80ab39547898367001a35dc192803b0886013404181e31ace07a46c0805518a202946c8805f00b60fcc66c825b02021a8434780a3010e3c0a006c1871b1a0ca46c7800d18a20c9c6c5837f064a063418844bf9b2a01240238f0719f506360c38d8d064e362c1948d8f001a31441bf80db004202ba0c3cb9f173a02946c881871b1e0cbc6c583ed07e200346288055087e1d6c26185d1097e0bec02683250d2e0c446ca8035173a2e7c1bd8381074a14cc045818d005203cc0778d4102d633ea34bc0a51b2212346cc45cf81a63b0a0c3c3bd001a314402a8443006a036c72481e11ade0e3c1c88c9b0412061c66c814919363c3c6ca418780aa07b46c081e71ace036c02f805b04b6040434d80af0d2a021405940559b2e395419b83331b1e362c06d837f071e0e446ca8c9b015e0234787400d801a359c0c3802300aa0c160f3819c80ab061c070802500aa0c946cb8e55066e0ccc6c78d8b0722326c7828310830f00346b381871b2e395419b8d8f060a076c7818d6f1b2e0ccc6c58e5500aa3364221805f00b6021c0d082090eb6159426680b30c0e1a6408b869f19f6114607180fa860b39546cb83331b160bec19b8d8f009a00e422183250b9e020a0d0c0a51b22106c20f8450830f00346b3817d83ce068202ac00d1ace00e40528d9108860c945ce8b9f07e60fbc1fa8d8b06660c9c1978d971b1a363c0f3804d01063bf426181870ba100367848d8b065e363c1938d8d1e0207ec0be86bb19b2398c0f08d6f02fe02946c8844300b6015402980611b260dd4054868d0d66065c182810502963504044800d01ce33ec20f811704ca1a5a784c6bb19b202941f98d909cc700dc0528d91088639246c6832707e6362a35dcf0102fa07ec2218f0900123c546c683271b163a7c024804719f6326c07180871cc5002602f805b000e002435d4f1582fa3c04221804d03f63c2474f8d8b064a020c00880a51b22017c78a86a101f6038c67d8f17883e045278ac05b00c21a3c35a80a9060e065a784c05f00c207840f68d6f1b0205fc12d81011e1a0652780c17d03f6016c1928d971caa0ccc6c582fb1e021a34054836706213c060528d910666362c1f98cd90076110c02f8061064a1a7c35e80fb02020384002800901c6096c78b8cfb1b02136420f8e4d022e35bc13281ac82fb05f46cb8e55066e0ccc7808d8e82fb3c6c6c5832f1b1e035c64d808703f6016c78a80791e36362c1978d8f01ae326c0be8009064e36340fd8061064a065c1838efd096613147848d6e9dfb01e41e484f882fb021c1938d8d03f6016c03080a10d1a1a4434486b30d9e1a5478e819702fa05fc6b784c5037a080c77e4f1d864e363402d805500a6018419283050ce205f40bf8d6f098a06f427c82030ade08da78dc1fb1e3600140438c9b01ae363c0528d9100be016c1f98cd91b2603ec1b986a10d1e02a278dc07903f602946c8844300be016c5ce8b9f07e60fb41f88e6319b2)))) (q (q (ReplayFast.packedGroup 6 0x1af40d64f79809601342684f598a9e3d621bcc35106f13dde2a784db0bca12e27bac4db0bca18427b9c2c307d93dc616184f69ec312847b043eb84ae0faa7b7c54309593db612c80289ed706e414744af830e12bc7094f6984f6088a7b3c56d073d01f603f807d09fd3d96374845d1ec7143c7684f618be23b427afc1a305320a3a266c5630bfe13327aec56907013d6e31b87210e4a3b44759851105811a5e29786968ad7120c3b0438186ae0e0216fc56b05be13da15ece27057910461de84109a4700940a34cb38c0a1d0264cc0ed1e6531e663c8d8519f205d464c4c799966348c0b18c789eb3136c2bb4381877a0e921bdc37b070214ca7abc5170a4a0e0a30dc5530aed018e30d80629eab138c6b34f53809a0c7c0144f5189aa2bda730c137022919d60dc8674852f181c14b4d6789b62b8a6a8c5e50a9e136c25c8c3b0c211b765fe83d908e635443ba41ff89c614dc3db86c50e4e1bdc0ff83710afd12be0f6834109fd11960f98253034e09c41068e610db9118e0dc8607030e0a3c26982990c2111862b3821f1ace13321f5c1f50366063a1b2c53f0bb612ba1b1c3630286118c23283eb06ca00a21f4c1b7031d0d8e1f4836308c10f2e1e783ca9d5f3bec7558eae9e9f07b427f4ea98ace061c0dc84d31d513d363b2850d1e991d3623b81410c9a192c286850b0b4e1d3279acefb1cd6389270dc4dd1cd6386a1f2c5df09c63c6a11bc3e5046d1d1e3a38576946b28d47364ed987a63b62794c61d1d561cfa6b7c2511add3c6e14e85e90c213c560938f1a8dc7074437146b382521aca370c3390dc1185e0e686169a5f06946974eef8bc63cd2284c5091ddd1bbe23b86ee9dfb154477e443d867210f2345c1290d15128e0948f1486330ccc18c41ab839a06aa0cac1d10329060e25181829e4304cc7904f1383ce3c4a746c1ed1e511bde29b86f69cf3181c73c4e83818a3a321dbc0d1076d351e09a8e828e3317ac38c421183ba084266cc0d31a8d076e0ed8cd880ab00fc02a43ed8bfe0fb2659c15b02be32ca2dcc5f70b713d3671982b89e9714042838eec9e93181c2684ebb83d23aea7a3c56d01753d162b687689e870104092852e9e8314741d24f3f8ada0e8a370c1d9026214ba21ec1310c1a10f2366c0d50ed11a2e12d81008cbb1a2c0bd409b8d9a1aaa04cc09b013214ca1bbc54506a211ac1bb45b98cba1b82112c5b90b8218a210ec2250a4e087279ec77b0c993cee2dd82909e73152c0f5858f1d3e0e0a79bc5390c393cd62ea864688a3047c228455d8cca1572799c13504fa044a798c0e101f53cbe1b98f2d810e3cb230bc20b0c2d3cb605f80a28c371bcc1d94617896a06ba077c61b0c2e03ba795c3d106210c5e18586f50dfa0c5a697c023037606f412c8d2e9e5304f431182b68d5f1abc1854f2786820c8a244c60109121d82792c3df08cd0a26077811485070a0c14485d09e471a9c0bd4f2181d2045232bc6030cad3c7e008801901051a66007801701050a9619483b280171a640804005801600141ba82a50145024609383c0811f023c04885329e3b107478b4f1b805e05ec35386a90d3a3c66297800301f53b1e0178ec686330bdc25a83189e2f04dc72b46ff87ba10d2193c32705ee0c5c18486af8d5e1bfa6a3c56d1a8d0e5e1cb839b0a653c56072825b01f93c4e1a384fe9e1f04dc20e81149e13010c33f86e38dc60a8a38bc12b01f61c5c21d4f07837a3ba600f80ba8333071c0bf81989db70f7422085e107fd3afe0498e729d2b01240258ef6997b03045984c0f8ae62e924f2c4d5154d278625289e113ca136c4f1432f997a303c1978c22997f32fc75f8bc49cbf09fc0df4e4b81a6351e04580ba998b12a44a9418d894a2afc0c68ab492a325444f64cbf83a607345da4cbd866e0ccc6054c29818e033c58a4be58a4214a41cf4b3b96722fa40e48bd49673075c0e68bca88370cfc20d4abb8b1e202a55cc209166d2ace2b98be493e312945598abb09c62ae24a8c4d513e1226e2548eda8fe72fdc3068c288fd701140208b668d9316fc2e58431071e10ba339cc3d185a18345fd45138a2611722e1c4a90609106e25284a708360c8a270c34306210fbe01b83ee89932f145a9825b17f110a633986c888472e6c5ca825b16810fbe075808d1ce50ee6252828580fe01f427c41458e4a3acc15d4143828a050c014418b8aa2178c736411786823a5202ac04100aa321a078ce5f0875015659d8b39008a010c65f8cab022e131426384c9077201543128627083e03c202ac0431956170c65b8045197e045c2628ccb033632a402a8cc50c1a1fcc44d81930f4d01560218cab033632a459c8b3b008a32fc08b84c9077203bc2628ccb1e120a142e8805507de062a1dcc045197e010c6558117098a332c2648b3b167216ec2f085c3033632dc6548f13198a01541fa818b997a10a46394117808632ac0228cbf00922cec59c811705160a1413f8cb70316107c2118d47198a066c1dc8ca91e26332a0c5ccb7008632ac0228cbf0eb632f40c585e1033632a41dc8ccb1e2612ac66287eb07ea3c3a1dcc1e11e29062e0228cbf0eb632dc0218cab16763ba4040833f068213846628951199632f47838ca8822f010c6558045197e2cec59c83b9037e008c0c58f170846392c08b4f17808a32fc0218cab077206fc0118f09198a) (q (ReplayFast.packedGroup 6 0x15ac51e82c704a6120c4ae8d8b1a1e2afc57689a307b211d40d38e1f0db209da2b5c2db0ad53fc62418ff0841b155c1064ff783e20b347fac5590c9119e62f686789fe711ac638456b8c8a180c2b54277858e09da327c15519710b0623983d90cf2387c16087750a1a193a7f8c6671c0115ae2b58af89fdf0cf41914fb184a217747d845a38b463bea7f6c3df090d3fae0db8f489fd31ba4704467b8cf60afa7dec4a509f50de62a2846b06f13b963db8e2c8c9319247de85a31dc93ef6736859d0c913e7629c8efa9d9317b423c864e841b0b1439a81a71d9208327b5c2510e7e17747de4f5b811a00a27a6c3211e913d2e7a58f5b1e9a3bea7afce1303720e6410e4d27996e349c0ad8d889dbf0f640a0845e8e6f1cdc7558efe946b0b3c51a455b89a6156a513ca6f0576289a756c5591f3939fe10080c903f937ce4c18df3133d156e2ad866f1df12976337824314b91b7e096817b0dbe0a8a73cc5e31f4e39fc6c84e6b9c7a098a326ce6b0c9939a621a8321135e39e40888e808b531934325850d0b51388e1e6849c9c1f17bc3274a8189f6166253fc5510c99260623a898094fb17bc7344a7b8ed61c443b68eb10bca174c2dd85b309723d7c30846598cce19623a1c5650e8529ce2dd85b31ed529a62c3853294bb0f142cc4a4f9d6212da501c6670ec526fe2f2853909b63272321c5391eee3b7c321490d889620d62f08628906715a41cf48318aa23ab20fac33f064506ce0d981f5043d20be6be81d503ae18422cdc0ed0a17024c0a34481820e0fea131c833105e098c333866d0cde29fc5408a7d14f614e42a885e30baa12047d387790eee1c9c3888e2f14d239c47f485750c1e18442bb833503aa04c406880628903098c3338a8108ee3faa131cfeb140629fc131813f1c1e1d947f6426394063fbc3b28e150a161c747f8847114fe098c527846b1302369422d8a5d02ae169c240864b1501098e7f7876b0da61db43db89bf121a29cc53f8ff30bba388c5018831106a064c71684d304c6053c1fd84490916112c226859b14fa138c53d426389a605441c280f909160f341318a7b0532138c3168a7c9c470c0c7118a729fe7151c486464188d619027f8ca031c1e1d947f7ca7f1fdb26fc26e890c9c1f11c438e8e150a16117c1ec847f14b9142e285847f090629745fe8a8094073a5c7078a811fda37dc501844d092d37de16d8656940729746fb8a029fdb25747178a5d08ea29a2707ce0f1fd738bc5344cc99992056c69e4e0f94fe11dc707846b0c7a293a7f4c4e314e53f9e2f68e929fcb112c24e4fe388e62af27f0c47314713f7e2fb85149fbb0d1401d804701aa3aea1dfc357077e0e0a7d7cded03263ebc3b54fdb88ea28e27ecc365185e027a7ebc30301f21002727c7271c9d1d462a587509fab038c76345b1859e16c27c5c5431f15304e23f8c12897b17ac25e4eeb8a963baa1f4c25707d138b62a18e2c9fa7392404180470741130e02184c29e1300c47844fd180f213fa5dbc5431c5a064c5db4fad89ae2b92392c2531f5a1cd2288c7210e4a3b447598511057d3ece2a38fb28c7b0ef424c4487890e18f27e7c2c705813f3616289589f97199c4ae4513858e144a39ac2530e693a2623f8e889f9307cc15c44358c0a10d27e3cc2f0c85387e7138e771c3d3f162af83a29f8715442ba4d238042348a35dc4d30d753f061fe840108920c4270fce1f08bd0c2637a830889370f1424d4fb78cde3eda7dfc5d704a60a740c98d6f1f7b3ebc3744f1b8bb23c6a7ddc63703e214f43944d918bae36427dcc34508013ede1e28fb68ef710fc3a6c47f09251bb623884028b631bb438f440988f22aba15dce2f0b6210244ee8141081216c471789dd04a60b2415d86ed9d661dec3a646799d661dec376867907b211cc327850b08bd14c629882208b6317a42ea8e68881317642044509887e3a82204c5e90592094c28485b10e223b54369829d1e36097c309827301c60ce42048716886b0c8421a4fb788fa1262734c25305923d2c77d8e691eb53ed61e684989be711fc6f94f7d8c1e15d421b8f7c86b702ac1ad83869ecb136c38c4e45853a39127adcf4b146939a63b2850d1c6639a231ac1f31f61144e129863502823d6c7b285129f633ec415c4fb39b8e3ec675586429f5f1b4c12e4f539ea6134272cc5390c8507a60f48e589ccf399c3b54f919f22062a7d6c1a70dd23b54138446183ea1182289c51305813eae2718d8f0ded3d6e163825302823d6a7d4c4db096d3e9e2f18e929f4b15445fe4fa3894a13d461e45378a6e08ac7168ee79dce36da7d0c22705320bd27cfc1931c5a1d3c1304f9d85ae39b27cdc2cf1add3a461218e909f3309442f18eed859a15640f98eec8e1b1c341d94f97857e3e56719872c9f27050431b8e111eb61ba47b1845e9f231dd47138d6e9f1f0aac17a4f8d8ab23bba7c5c4d71c5912f62aa84bc8d8307c42a386c09f130b2c7944f8783ba092a244c2db0911157630182db0ab939061658e409edb095c7b64f85890e1d827c1c3210c0a159415845098c6614223a0c6070e8136362a88539146916c63748d8c8a1314242d88ed11d6636363bb8d8c8a13144428443d187a2393231dc63b0c953e0624387549eff24dc26b893c8b4317a42d04e19894238627bec3ab092911860da84609ef724ec26a8940835b) (ReplayFast.packedGroup 6 0xb9c2c94bcf84d62d825b3d00d13312ba625284a903c206fa273c2a30b7e14642db862717922a2c5748949040a3e5226cc4e709b235f25afc29d17f12bd65af8b73096a2d9a55dcb7d16b209ac5c042bd83262eea114c2bd04521294254800b0406070c55d8bd6857b1294254800b0406070c15e81a7179d0af611484a504c508a615e8253094a3f243758eb31d621dbc1148ae31dfe2bda15ec4a50952002c10181c3201e2f5c2df85b70546134c8078627057a080c00584a5034e2bd45718fbf1ce9403e25284a90016080c0e1900f179f0b9c5e7500f894a069c5718af70a7e3ca44f742a385de0a8a7d6c66b150d2aee13181a712ed0a8e55d8c3d00163c147d682e305da2aec15189a720132f5c8078c06934f12944d089a709aa266257acaf5148a069c4d54fad8a4214ac17682e3043d2bc68048ba2840b0814252856b1f5a2bc2745ce8b06720cdc60e4e8b9d1630aa805c32d065630aa804cb97096a2eba782c4a509523c127e6cc3d182212ac5e34abba016188431184a51576202c1a5849c9e573f344e34abb9e562aec8044f2ba01618847954abb894a0d2c55d500f840e2faa806c19311c1402e252800b03da13ec03f82b69f2b38b47ca8d6ea0070d340f58fbc857b129415e893a9d7b2c441b98c0a80173af480181ed00160ab475190098a42146417682ef0b2d401633b8efea0073af400582a38a42146417682a2a00312940f6834709f53ffe5b9815317253d465838b9903f62e527a6cb7b16fe07ec5824f2b8a323b5a77bc1d103aa2ee275ec00b0b7e173425284a91dee0a3c3378ebc9def002c290851905ca0b9c2cb83c500153af617a8247048606f26b3c5210a32164c5abc2e7180908ee0ea80cd047522d65e684b517e113961bf831089931294253841f06450ee645984d7118d0af64a484d712810abe01d84a706863cac15742a385de164a055c5bf0b9a1294254829104223bda005c4a5057a002c0558f5115d502ae05583b90992002c2df85cd09ca0a3c0cd82a3178913961dc82e718790ee626480ab00160af42df85cd07720a3c16c894b15d614dc4d643b981563dec1dc84a509ea3a542e585b71d7a078430f8e9f1ffe0ffa264c00b13f50a8e57581931295002e00580ab855a129427a82ef1acd002e13280ab200613945fc8b53025222c42648bc503a2002c15148b18952067a272c2bd0952139c0cf84e489cf129480044e5857a08142db900316ae02ac13285dd05e23e742118f4d0eca38cc2728a7904a235bc0f88157057d1396102860b094a135427284e7032622c445a8bbb177204b406682a6a00716fc2528ebf09e9383630f83fc9acf0af42db8b571acd02ae74a85bf0b9a129405584f51c1a187c7ff82e7051d3ffe7bd81070b9616dc0f08e9f07f138367ff84a509ea38347904ebf8cda2432055c0371d2a0414739900317f23afc5d7812d015640147d140ab810a0d9c0558b1b018e401e32e80a2a00b04b425484a7200a0c44040832506760d0c0ce8c1918462f1402280cf0062074473150058a4214a42e584a5094e16dc1fc843f089212442468323073d400e15e8ebf0409050e25484a7028540064f484d513dd3f1e7e384ac8dbf033436f4fff8b7e17341488ef705b23fe27fec0d3010530ce128825c95672acc6194ffb978e2fec12d8b549ff307840d24f7b894a01ec03c84f89acf3e8c102c4a51acd050e0a182049e9b12947bd4f41829604140a7809c9acf359c27184d515e9359e2528d6715d13bc62df85cd042a084c1474ebf8b7e16dc225862a981f2ebc6078b989ba709442ef81f1032636dc778825c9a6b172c2db8557868a0ff2227c4d71f450e26314834d05f90af625285bf0a4214a42e684a70b6e0af427a83b9055a113c16c82e71d7a18a4149834d09f201e42ab838902223c9c1d1867389160ea21c4c5210a520e2478783a88aaf02ec00e84450229113e25282bd09ea0ab42df85cd051e19b475e42bd95ca129457882bd055a15ac44d89f509ae2f140c98944857b2b942528af10b7e16dc33982bd0aae2b9446088bd094a2bc42df85cd0522113c2b584d71a6a2eba339cae5118222f42528af10b7e17342db862b0ad6135c3398baf05ce0a4469acc0502c2055c59b8b93157303b475f42bd918222f42df85210a56173415e8ab9034a0b6414881371ba6020a55ccae5094a2bc42df85cd0b6e0a3c2abc2e70c4e15ac26b8c3c857b2b942528af10b7e17342db80791a6a0b6417282e7134e2a1c313855703e615ac2f284d7175e2fa415e829315721da405d8b93003a05647878c36857b0b0c0d1828709722dcc39c8153057934d621b8ae5094a2bc42df85cd051e068c0d881dd134e0bd42ab8d350cda15aa69ac5e50bae135c69a84b89d87269c1658a869d7b16fc25285b709ea0784314834d09f12ae655c8bd49d4b15947a6453783de14da751c34b1f7939d64fc89e909ae27ba70ec3491d79370e752876a897b3a9c73a84bc9ad735ac62b81fb1afd32be6f08dc303f631aa638c5171e8111a61ec846895f315142ea84db1d8631c2279c4f109e6020a576c3bd074126fe2ea89be95a73a9c1314abf8abe013402383571d45158e2b185ff1ef12a0e16e8483195d28f61de838492bf0b3c70e8e2912bd268e1a9845e8ad72a0c2b58e2f0b622b4a2b5ce2f15a62be43338a830282))) (q (ReplayFast.packedGroup 6 0x11c01d85210a32303c2ca8f510f42054455c831b16b503fe5a080470076148428c84a9094e034c045802901c21a1c094812b17362e9c1a28fdd06222e64607859501fd1a1e02384a7095200ec045802901c22d045d28baf11622e542e585b70e0203445cc8771172e05fc72582030e56254407e869b0d0e06ac3708ba292a30bcc211472b8b9617340a680f68e032ebc4588b9503a62e9419b8701008e129c254803b011600a40708ec716811c062e585b7008a01045d18b5b0dc30cec26483fc8d6b2e6c5d785bf0b6e10dc306862b0a42146460785950ad51a56023803b0a5214642538345027a0c447fe83868d1f03243a940a7894e0d0c188836709ca2c1c2e585b7174e0ff44d38b770112029c3468ecb08791a261c98baa8c2f1a3c38d400787e62d04253831106ce2c1c01d86170d421a3c35a80a9014e03240038b99032a3f745cd46179682011c2288b5b15720542275c4e50686082c08e8b0717320324253831106ce0fcc26c8b41173604a4054868d0d3e04042e18422823b12a41828f5081ff0d9c5d28baf066e129406881d707761c2c34f872b01fe03ec228811d02522d6c0418b9b0992077c0f28af1172a2b7c27581931efd081e252895113c102ce05880eb0076172c2db80b31746013419d8207071e2eac0ba8b5b09923d041fe4207894e0cec188804d0162148429485cb0b6e0e9420d861707fa0fbc1038b768c2f14a428c8386816703ac52080b28637047c7ea420b894a0c6a059c4a5094e2e941a184e506222c1c1b3802d010e02fc051868d0d121a54059820304163fe45cb820917320c6e2c782fc84171a7c380803f175e0cb430b8ba707e62d042288b5b04162e6c09481d90a5d082e105827f1e09082e5d7832d06262bc45cb831b041610146a38b9c8c2f0cb435e803f0b9616dc21b86e107fa2e6c44d8b9503a63d0c5ad80e908a63ccc132827f173a185c5cb4a41862602c429085291c05155e2e584a70b6e155c18842078162148429484a50eb60e94212820689cb129c1a184e4903b176c29f8fc68e730124076881c8d27187c27a42a58b9616dc1fe40eb94820a945208a4501d614a429083a4854b123460840eb854a2d940238739169603ac5c3815317410a9655d8c0b008e1ce45a58a41181a00dc0748e73010a022c5888ebd0196028c34986f3054a3024595c33f09912aee5208a4589223042520c5cb0b6e0fe251dc0471bdd27be0748e72934f011c0754821894a129c7f7481d8952129c01a8f5a8ee3077410981a48e7303e42db86c38b961002313c6a70d3a1a2a2f8c2150ed1163629485190706173a26cc1ed0c463a8a0e6c043039a19f225dc1eb0b1a13e225cc0c1019a2caa15ec0371e810a8e26b84d50ad5099e0ad8b22840f2f24102c15302aa2c82005c00b040a0b0c10382d1058e25dc25c84a504c6271c25d82a3122a0af40c9829d16ce099a25dc2c714f112e6290852b094a390c662821e889f07ec6c9438984de2d8a15ec91514f20a8c254819f057a271a133cbbb178a099c5748bb4840f002c4da800b0712259c1038a47089e240c0f78227094a28ec51982a30b7e16dc0c98db70d861bec1b28f8b09a6189c522444f85e2081a1c4c20704860bc410382a30712113a103c77109b2002c2528a3b103a208451982a30952291c2ed84b9148219ac52284d70bca2fe45f482070346070c1018eff175e1db43b5812d019a3ac4388882f09760cac30744b98016291c3b884a5147628cc15185bf0b6e135410384b90bca17c45228a1f088218aa103c77117d20814161800b0a4214ac10f8bd5040e259a25cc00b094a28ec2a78a3309aa068c25c90050e711dc626c84e78cde129433684f489b3002c10282c3094a12a426c81c32012259a26cc2a3040a0b0c00585bf0a4214ac28c85b7043e2ba43138593089d081626c866d0016081426c84a5148a139c33784f489cf002c2528205147628cc26b8b5709b335f400584a5040a28ec5198a4509ae3e8c0058205146629142528a3b09ae136429085190ade359c2cb8ae91d4607140f384e7001628cc2eb84a51476135c40e882105462fac5fd8bc717ae2ec461680cd025a291c29f8eff0eda1edc25683311e12064c3b844e7801612941028a3b0bca28cc2eb84d7086e183c3ac86771dfe291a26cc2e5180d113e00584a5147628cc2278a44840b081417282f1180d0e262df84a50b6e0e243134229894a12a40ee81be84472f3c5e542058a5614844d3800b040a088c11082e716be2ba461e4205840a269c11482a3001639d455d8bef17ba139c5de8db100622e7409680cd094a27bc4f487fd09b12aee4d38205180a14ac2908edd0546002c2e585b716be271c47789e90ff6151c2ed8dc70dd61edc0a184ad13be0c0c0a0840108a62aea73ac00b0a4214ac2528e43043e0b9c5af82a30b7e148428c84a90b6e0c1431385931f45301610289fa97932d6c0b38b2496cf2a2c26a8fad17912aee0758b8304362aea075c0370952129c04980eb00512d7e1738bc889cf1484295821f15d23012102cd7d134e08145b384e70a32129476b84f489cf0a8c5af84e69afb0a8c2df8ebe96cf1294173866d0cde2d9a102cbc90cda19bc1024bc9854616fc28c85b709a62f24313820496cf13d460249a7916208a447089990a4214644bb895916ce3e545de84d3134e) (q (ReplayFast.packedGroup 6 0x7ec5ae80b5177d040e32e80a8814f001c00d80eb068e146425383110a520e1c10582070b96170c09585b707fa129458b8b0d161204bc0e780a70d922c0c3ad8041162602d6195811c814f03ac1a3820b161a170c58481cf0256012405382bc813705ec04d8234814f001c09780eb068e082c103839116260276022832b1cc5006e00380eb0b7e172c2db80a709ca0ff400d80b5013a031c0818afe813b03ac01d80a709ca172c2db834307fa041c082801b0226099405a84a709520124014808506220d9c003809d00ba04bc09c8b33162e226c13f839101462f0c5e98e850d1a05fc0d6409d81d600ec05384e50b9616dc1a183fd020a006c05a84a709520124014808506220d9c04e89a7166e2ccc57f8f210672028c202861708750276075803b0092172c2db83fd09ca16fc04e810387223c841c9842a816b172c2db83fd0036012405882bc8037029c2e585b707fa041408384a90036067c00380c1094a03ac364875b03d2077c3f584e5025602d458d8b1716062c4c584840f03a603c205ac0eb09ca04ac00380c1094e0d0c18883670076148425284a91e5a1a3429781c5197e040c02581bf0052020c06e80b502b63bdc13d8b628037029c2e585b707fa0414083814b000e03ac27285cb0b6e0ff425286c90eb607a40c6803b034a050c00d809c834b001c063802d094a03ac1a186c90eb61fac253831106ce139401d84a9008e035c0148083010a07140d2418d95fe2c0c4d3818c840f03340638b0c834b077c0d241e9a016305c19c8c1883bf04bc0908b6a834b19f476680a3160606360a98b04828704ac3f58b3716662c9c57f8b21165e0ce409781d3018e047620780f0814f029c177849c814f03ac0408143023a029c24e4081810201ac07f41438952067208ec00701fa04e474580eb023a2cdc5968b2703b200c47318045007a2cbc19d80fe823b0a9400380fd02723a2c01f811d028606345c68b9316f607640188e9d0e3610f20c6c14b0549050e01f8bf317ee2fe45c08bbb03a60524018867d161e3b347974139825e04b45fa412b806200b4584411d82aa001a081c1c5034a32fa07ec0cf197902ce01780311685029e053804701d634d407f40a7934e03ac02380ff010203f400385bf0b9a12942548103014e06f40df821b0521029e2548081033a32fc1788fff0a4214642ca85bf0b9a0a4c2e584310b6e18ac74580a7016606344f884d7142d02ce2df85cd052616dc31584a5016615ac51b84d5145d029e2df85b70c56029c3f585cb0862129408e82e7027204b4111812b053a03344548e6282732f341c48bee82573a1457a840f04d22ffa059c0b3025618345f8840f16c504ae0a98b6a823b029c0c689f1053a22d2081c9a7008e129c25480eb00760414014808b010a03fc040830f01fa050c2298f21080a0b9c13284a9033a16fc2db862b1d16001c29085cd0a3212941478771037a165410181030272077c095811d0546246454b8a4d02823d320efc5bf0b6e18ac3f98ab30ad504e658a8be11782075c227412b819e0dcc5898b17161e2c24022813103b2183401882a6823b12945528aa709c62a7a081cc2b17d22c6c5e28061089d03fe01d85cb0a32129c2db831107fa0d6c0828e7281fb011c01d85bf0b96146425284a70b6e0cec3ad8399062210bc1fe835b13dd02ce5c68b930c1a2e02053c4a513c2081c15184e313d5001e5d880b301d6172c2db8b25000e0d1c05380ff020603f427583fc8207188480040ff894a12ea07ec0eb176202cc59280a7000e0d1c2e585b701fa38347de40fd97362e640ea8ba501a22d04094802f094e0d1c1888047007614a428c84a903c2079c5cb8b950846010c07f8ba7070e022c01480e101fa1a843518e9d0dc6394c13584c916b503fe21b82a4814f129c00383470622011c01d85290a3212a41f98ba7014e2e941c3833501a6022c01480e902062d6c74f85c3024a07140f681e103d62e545cd8b97173200c4135817f01a2130a053c4a7000e0fcc5d3834706220d9c25284e50b160e4432d820b160e13e45d18b9b173204740e28045065604c43474007808e03fc1a180d7000e04ac0f483f3174e12941c880070ee22bc44588b95175e16fc2db8b9b0c5618340538ae1032627b2095c0ff0b9616dc24883fc800f0d0c27288b1172a172c2db8f510256001c1fe412b89ca22c47a88baf094a0e441a18ba901ae00ec29485cb07e6269c0538b7708ce2e6c09c8e4d15e224b422c868881ff2ebc4588b9503a600c4023803b0a42146425284a9174a0cdc07f83f3174e04ac5cc8c0f0b2a1ad4068826f1e862d6c0748e7301163d4449e83c103be397a1e0c519094e2bc419d835b062109be068804700761c2c5d48105077639cc1b9808b160d04ae07f83f3174e2e945d78047007616fc25284a9094e16dc3b88b970256032c583808b005203a45ad82f3173618ac055860d04d628dc24a839915e104ae458877101fe2e5c02183f3174e2ebc5d28337172a074c018812b1d3a1c6c179843d173504ae1f98ba702620bcc5cd40ff975e2e9419b8b4101fe2c1c065868704de04a40958b9b1fba2e9a137c8b1172a1dc45cb817f00862ebc0e98031007619f434e826f07822dda137c771172e0354023809315722d6c261826f0be22e72343cba501fe2c1c0658b41175e0cdc4588b9503a6) (ReplayFast.packedGroup 6 0x2aa045c0c100160cf41c780070606172c2db808b09920fe2045cb3502be2c82005c00b0b6e001c181804707de1b0a02bc5ef04a60b02005c08b003601741c98057001605645c9400b8952006c4a9808b07260e4402b80bd02b21dc400385bf0a4212945be8b7b17120c640bf80e5096a1c0c28a8b8304c61afc00582cd0355015e00d80bd00ae2e3a02ec34b0415015e0ab80bb042a300200dc0cd040e12e40678be10036057c1c98be680372d8439c839316fe05645f34007800e03ac00d83f3077a155a003c05701d6006c1f985570a5214641c381030162028c0038c2317d202b40ea8bf8800f028c02b805d000e07640eb8bda80bb0cdc196812b182a1aa402680f6800f040c02e8f15000d028e28c80b1020603ac00d83f30aae14a41c38139027a028c056c0b3008a0ca4056413d80ae006c07585210a56129425481c516761a540df8f69037902b6003805d024e021418d8b930e722dca051c139031a0ca4022801b027a146402b80b1020603ac1f985570a520e1c003805d024e0d9c1a2803b015a393405180850636050c5bf873916c1063609c801b027a146402b80b1020603ac1f985570a520e1c003805d024e0d9c1a2803b094a02cc0568e4d1672050c21f875b17bd02ce075801b068a001c60c841b099202ca0a1c02f066e15cc1dd870b0d3e3c6209cc01b027a146402b80b101d60fcc2ab8529070e0d1401d84a517c2308c0eb80ad1c9a2f440218139065a305421f875a8273001c075801b07e6040c28c85570a520e1c02e8127010a0c6c5c5873916d102c600d80eb0162188c80040b1820603ac00d8345094a02c427a84f9088207140f3875b0286001c02e812702f63c5435383290d3a04e20a1c05d17e62f04313812a8163015c075801b068a148428c84a50ade165c30f84fb00d602c209cc05d177e1a2c5f8412b8206001c02e812702f5040e02b8007019e03345f040b1800e0174093805701d6006c1f9855706ce02c4354870b07622f84080c0cd02f502c628c80eb00360fcc2ab8529070e001c02e81270076148434f80f701620e8a07bc69f0a3203ac00d83f30aae14a41c3800700ba049c01d852108360e94058c08b1e6239ca02ec0eb00360fcc1a2800700ba106c2648b5102be2cf202ec0eb00360fcc2ab8367000e015c5a380cd169a02c45a7832901ee0eec37986ad0e1e1b3c28c8529070e05ec02e812104722cf41018739167e05547258b1e81ef015c075801b07e62d1c252856f0ae62d543498b528163001c02b80eb00360fcc5a380cd0aae0d9c25484e5160202c45a984d9169204b40bd86a71d9a02a40fd8305168502c6075801b07e6155c07b8b49079e02c207bc32d00ae03ac00d83f3168e075c2728b01005a001c02280cd025a398a058c32d00ae03ac00d83f3168e075c2728b01000e0114066855706ce00ec09e80b1163e011c70e81e5168607ec3a9815102422ae459e40b181d6006c1f98345027a00ec7268b45096a2c0402b8b470aae0d9c290852b094a02c4796820904421a343e386bd010606ac0f2817f1685015e28c80eb00360fcc2ab852900ae0ef41c340b3986e057c5b94057829a0364254895301d6139400d83f30aae0d9c1a280070076172c2e680b3019e03f460f8b4f17822e2c023808b0ee23f740488e7317a22fcc35186a501ee096c378813708da020c22c81eb1842308c20e805704ca0462059c14d01d6006c1f9800702022cfc0598155163d02ce254895301d6006c1f98101168613945a7814d0166155c1b38345000e00ec2e585cd008e022c3b88fdd1ce62d145a480f70086071c09684c9169a0ca434b4101829a036407584e500360d141f9803b0a4214a42e585cd0202011c0458fdd1ce603dc09b84c901760e7c778841d023104060a680d90952254c07584e500360d14003803b02023aec081812b02aa2d64075801b068a1394290852909920e8a095c007024e03ac00d8345165a2c8c5988b27164207442648b2f008a0ca40424103800e04240814101800e01240808103840a099a080c007164205545ac40ff814e1142072c215017502d608080a78d3a3c8a051c4a91676254c65f408581ca3b1a040c5df1f3d006e00380eb0076172c25284a70b6e006c1a3831107fa041c1b385c3010a13940a480ad010203fc7de84f91c920124023803d0096182c2b781df01fa028c60e8bc3182e2f4c19480310769028e3a48b8b02a62da2042c01b0b96129c07585c30b6e0ff40828107068e0c4400385290a320e1c095820b040e029c0518be3177204bc0428ae9016a071c5e5408581d60d1c28c84a7062214a41c384a5010a0f3440540b5868e082c5f184a515d2044c5e586c916c2010c3ad80b517bd021607583470a32129c1888529070e082c0038207020a0d9c01d84a91d2a00a404290068147029c003801b01d60d1c28c84a7062214a41c3820b040e172c2db83fd020a0d9c083803b0952040c0248113005202140518ecd0d4e050c09c817a82870d1c252880b055e4002081c0eb0076006c1a384a70622172c2db83fd020e170c28c8529070e050c05380070416081c0958367094a1b240ef875b02062dac5e181fb01521a44367818d17ea08ec11a856f02b6054c1018f7b16661da45c6418d894a196c6164143841612940e28ef7039e072427c8bbb07a22ed2081c7eb0206))))) (q (q (q (ReplayFast.packedGroup 6 0x1f940a18d6e8357013c2e98053033e04e47f9876d0f6e11ac23481ad0fc221a40eb8e2c809f013c41f81cf111616c4029404f8382073c0cf81390356013c0e081cf035a1db43db87e51c5a21fa0d5c0530baa178c01b803b1fe61dac38881ab0c1d07060e981cf0272067c26981c103ae297407541d789a6014c235846910d2138c52e886a8383134c0cf8a5d0381074e01b803b07ba10fc1ff41c1913e138c45c41ad8382014c0cf81ad0f56090c337813900e601d42358469078a1e542cc8c1309f5073e01b803b07be10020d6c1ad038338bc3cb41ad80e601d427f879f0f3200dc01d80530272067c0d281ab886e0fea0d2c4e30aa215042eb85e3006a39e46c88fab08e61d7c3ac87270cee15d47f9837110ea10fc636419f9132230c09c80a110e2014c2ed8e2f1fc2221a0cac35108d61b7209cc035007604e451e885a8273065409c8852832b00d401d8a3d0bae127c02985e3032a10dc21f819f0eca1e4442f84dd0fb9067e42580530c6638543898e2f109e02b41ec8e9b0c963a9c34281090586215c126826d052e200a0cac03700760fea0c6c29d049e09720c4c1931fb1050e02982cf105504f626d889281d7220c271887e80a703ac0298861027300d401d8a3c80a703ac3fd80eb027222f471f88c7119a175409e807300ea38bc446835108d63fcc3b587650e221c7478d8053103e13fc0c388b30a9e0b6453d413d80e201bc039807509c6228a029c0eb1c7e231c2ea807100de00dc01d807300ea3c6c40f803f08b60f5c2d38052827303ac3fd88cd02721b9c4308e2f08d6223209cc0eb1c7e231c45085d70f5e37b43b687b71c5a134c1dc8187103e093c14e8fae826704cc6dd8dc506e2122c6e04133807200ec1ba83731b7a122c6dc412b806a00e401d8c5d18b2317c1b7848b18b5040e24f8ed281d703ac32c40fd82de059c68240f7994605ac63b40eb806e00ec072c5b30b82100206ac8170fea0a7446140b38cda125a058c86908e621fa056c84b08e6213a055cee71c59014e57983fe807f1bb401f808308e20b7c029808b014300dc01d843f07f5022e23b847510f5014e23882df111a11e443282df111a3a1c44085550bd6222c02988870baa20ac045879680a700dc01d8eda809f17543b38f9d109e1b9c441403f88e20b7c0248047009a00fc71a835f112211d474c887c807f0134023804908e238d41af803f0c121bfa01fc47908ee219a000c043007e0fc46898c83015a00040278c4b0142152c0cd80531a1634ec0588d1903f61e843cd80ab095634c41be8d2c816303547c340a187e203940588d310086344c05680a10336342c0278c4b06e21e4c42a81fb095634642c38d3a8163010c68980ad0142066c685804f18960fc419e85890b0a3c4468c8d3b1a5a07ec255879a814300fc64183f10166013c62580431a260fc40cd80531a1634ec055889710b212ac0508f111a59014e0f08341098a13e2000c001009e312a000c001007e320c0218d13042634640fd819b1a15013e027805300a2053c6828f1519a1028619e833b1a620dc469640018086344c00081b905be01143d884bd0f3900060218d130162390c685803f1906086c69482131a3200040fd8c4b029a33cc0ab8d0480030004058803f1906010c689821b015a145c1f8879d0f4202843d885151fbe18043d3868309b634ea050c043008a12f2000c0431a2602c47218d0b007e320c1098d19040602b4000804f00a215bc2a585cf189607ec05040b18086344c01f8c830426346405683f1098a34ec058854b0336173c6858c4b03f61e6c25580e59a5a02f619d8f1081630fc40218d13098a34ec01f8c8304360fb469482131a3202c42b980b3872234c2058c80f05aa22fa056c03f190602b405c803f190602b406b8d3101a6312c06a8d1900f2010c68983f1016207040ed84c7098a342c69d859503f602ac3d040b1807e320c1f88b7116de0e5c01f8c83015a03540218d130162035c698807907e2149c0c481bd098a34ec2ca80ab0f960b6c41c88bf0642083c2f6886c816302c401f8c8307e22dc45b78396816300fc64180ad01aa34a406b8d3100f2010c68983f10a4e062427b81bd098a34ec2ca80ab0f9622fc1668838815b00fc64183f116e22dbc056839b012902ae05585731a3102b601f8c830086344c1f88b7116de085c1cb40ab8ade00fc64180431a2603540ee82130495028e0ca8f0d0945022e2a38a3480bb180c3b1405b83aa1b7a02cc5510a7e3bba00dc105006a12a42538a3a8017031c060800b18522bfc00d8b030726057c58c401b818e002c00d8c2900ba2c6c0608aff0ee22c2c1c88b13096a01640238ab900b5016600384a500720164449405b8016031c0608aff18522c141c98159163101662558b088017001c181800b0b1a03f2005c0070182002c0458b2f05ee006c02e8b370952254c59384ab006a016c05e80590092028c1a4813701060c2c0ee86f516521bf418c40a3806a002c254801b12a60304593808b00b20124597800700ba2cdc02d80bd0606172c2db83c301462ca40ee808302660e9c58f40a3800e0bdc25586af063101660608b2f07860304590800705ee006c02e8b370956016c02c8b33081e0c5a02cc0c11642001c255801b00b202f425280a316520c6425a8703112a1afc75d8f0b1659028e02582291d76) (q (ReplayFast.packedGroup 6 0x8760028f52842f00147b64215800a0f2a109c00506c508460028ed8841f001475d420d800a346a105c0051a05081e0028cfc840b00143a541fd800a3ae20f5c0051d0107a600283e0805300140144083800a020a08ec125023906b678d81ad0ead07963268f9c8217042c0b981611a11004e128801283bf17b416040818a860202055c1f10155077623a8a1a83b7175432141d787b6268a0e9c667150500060208000839f0b2c7c941c18c0a1d0a0dec5df176d06b62ec85a0835719dc71382510c3a141c15c41a59dca1de20d0cd39198e056c6d2419f82aa32020a1c5170a3a0e8a071c0e3023e068209ec16102ba320a099c04b008e012416c80a505e6087206ac3bd1aa60e8466c81e2814705fc05140b1883a284a056c0051c7502862fe862a810b178c2f58ad080eb17841fe406f812618ba032c5fb0bc22f6201fc1f104a2064c2ef85430eda1dac3b287b70d8a1b4c7198e2103fa39fc6198261057e0ccc0ea8129010900e6127829d01d500ae14882110525005665282091ae5004e2ee8634801f177472c400580260014015800f119a22f479b802b001e004c00288bd007e1f543d7822b108a07cc3b686c51b6e2282007c03f0072003c01b87ce801f00e400a800f002608ac3d580370a723e2441d403b8a723e2201cc015001e00fc01c80650fa100e603980150a72004c2ec800f007e00e401d87b901623aba01dc539007208ac01d4039807e1ed47c48800802b005400280370ad600fc3e4801300e62034127829d0bd220dc39f87250dd21b6c0994015800a00fc3e482cb106d003e002803f1fe2003c3e482db101a20dc09c88a5002317fc501400f806e280c03a80050bfe005430083231fe2194400885390026177401f806f001e3bec3b6872700720eac05d83a0807300fc2bd857f0aa602843e740118ad2004401c807101aa01ce3018a0280e317dc32a4039807e1f4400982c305b6205c06a883f049e17dc330877303e63e044ae8471111621d41ec87450bea04347c984150dd1004600288b90906003c01f806f01761f442a9856900e2004401c82c305b6205c089883f00e622b431f82eb18f101ce2f984648073199c32940378bee197c3b1401380561fec333801300561d8c3fd4013800a1fbc01f87b300561fec009807300ea17fc2fb8603037a1fb43f884fd1dea1f62002ce3f0056001401b855d114100de002803710122264015803f00e201bc0398075053a17a43e1882d058a1c9444988a30cca362a002c037000a04f42ae8039102e02b4400413d800a00e401b802b119a2114056c53f1f1100e6015803f0faa15743da4005806e177c01f801300e6099412781bb000a1f3c14e8039176e1e2201cc02b007e1f5426984d7099a1f12002c07300e2099415b8037049e177c01c8785118620ec29f81f30e6a0b147d887a50dd61ba405681930f6e1b1436984b104c23dac1008e7f066604a414d80051d8d00e6132802b00722334422853f0d8e3ca201cc039107e0b147df87aa8073199414e80391b6614fc01dc03f04ca111c794878e806f00ac3fd855d02861fd40d587f10fb204f43ed85e90fea18c401f87b3006e00ec39a82530dd21fa424f8ec10801050e01587fb090616e209ec5d3005600fc3fd87f50f661e2c2ae854703de1f6475787da827307cc10640a1814204f2075c5df1c0902c601f81f303e21e22056c89910763e543d240a189c6135c452406584561eaa015c06500561fd471f88c30bc620fc1288eec80cb00ac01f87d080a70b3409c40358cee3e72015c035007628f401b803b07f610dc0158053039e074c0568e3f00ca216c73c885280a738bc2f085d300ca00dc01d83fb014210dc0298f9c815b00d401d8a3d0159014e032876b0eca1c4470a80530bc636440588fa680a701942a8887117fa221a015c0650056014c2e98f9c80a700ac03285390aa2073c02981951f3a175471f888680a7073c0e9864110c900ae03287651c2a00ac2e9859d0bba074c0e78e6f00a60b3441480650aa206543f2405380ca154401f87bd032a1f02015ce3f028638bc3b587110eda1c9c03285390aa215bc01f802b0f82221c3c1805301d6178c20285770aea183c308822d045e0eb409880f0828738fc0328551032a01cc2b7807509fe00dc01d83fb014210dc43881a510d1014e3b28e1500ca221c0298fa680cb067c0328545028613b43c7882d093e15642a2863303de3bec360876d0fb61edc3628729032638841b68200828701942a2803f00561df43d987890f861ee40a184dd032607c453e82510eda1dac3db86c50da61c447108e2d03fa39fc6198261060e0764094882f054d050e01f80370076178c2f687cf1db61ef2032c06502861b9c3c8414380ca1e7a09cc1f31fe9019603281ab028604e426e87651c2a00fc373885b0f76178c7564139806a00ec09c41ab8baa17743f8406580ca067e2ed85dd0fd101960a1803f0cd601942a587bb0d8220920a1c03f0f921b0441b41399dd61f72099c03f002621ac7c188a48207093c081412b88ee2b4a045c5510aed00fe71f803e80a71914045847910c9013e29c8646807f014c038806f006e00ec03980750272067c0d6804f0fea227c0c9883f0576205c01f813302560fea099c037007200ec09983fa809f06b409c8549009e174c77d87651c6602840d58e2f1056) (ReplayFast.packedGroup 6 0x91404143b98a7e0afa196c2d712e10b3654282cd134905be0b78c9a81fb07ac7b340f781fa03dc196815f08010e8e2368bad16f205c45cf431798722ecc0af8b7483cb0e8c18b8cc8838315440f24005800a070207ec13f01f9015e1648056868b14fc1dc4319868a0c62152c5610549099e29e82668947120c7ae40c3819a030a243c54f15f10876302821c88f7331c6d281551ac111b6236815902ca2e12236cc0302ae2e421e8cd751a2e056c655437f85ae0b3c19b40e381c6377219fc3d106fd0b8e15d8a20843f145c28f821e84db369c6bd85731b39078e1ab81e304da0e12037c2e30cce120c31f8fed020a11b42b4850b028e0cfc1a4806e88db0b8c33384831e420eb61d6846d02a6056469e43ad9a9634240b58da886ff2794551431782c6057c64342e385c6120c33383ad0eaa0dfc241866705c611ec1d684830cce15a41a482e3062e18fc31780ae88f7343c725437f86fe039218bc0db09310b8e241866705c637dc50942e38cce120c70082e50906199c68783ad078e0b8c3b4815085c7120c333863f075a0d242b4862f0eaa17042438e0102a2051c17180e1023e02fc18b83a2875b120c3338498874734246d48175194d0c5e0bd86a70d3a03ec1d14095862e025205fc3ad017d11b667a815f1ac50e9e1d38daa88cf34740ae8dda87b70f6c6cf44659b1234241358d7488b30d5c79f43b7876e37a21d6c0cd07590c062df8300882b34fc68e85731a650ede6e484b51bbd0ec61db841482cf059c22c815507611166647815318fd073e1ec81ce876b111c1858153076a067c2b98d3e88a311446a58d0902d23662228c4511ab6057467a445182ae204a227cce119ce15cc672442382aa32ea1f1c5dd14710f863c6842302aa054c63e43df87be0f8464a815b19e90f860aa8153190d059e67f8c9f02ce35120cfc3e31aa904261f08109033e1dfa223ce471afd10f60178e62811b023405743838a3214a41c143e1821233c20dfc287037d0f4627184db153d047e1e8811e86030dec07240cb9e3e0f82053c02903d20c02048c0a70121032606580c8823f047c666812319ad10ee05380fa8197033406540c9819603440648c52806300bc018802d188d10c60ae8ce286bb35dc6bd817719ed0cfe1d0833f06b910be6528d0702e6365a215c1d5039235b2211cc8d02b633b2200c16318e90d762b483a507420d741914041808210021dbc0cd076d106e29c84e30771105606183b6880f054c0ae815f1ab1026e066809a87a3049c1e840c381a2030a17dc0bd05f61862200c045008634421ffcd2502b632d21f8c3d90a250fbe1cc8dde87c735fc0a98d1c8217042c65d8d9902b634aa094c01f0046051a08fc129024e047c67c43e18d32051a1e5c2c712cd032e06580c7019e318a065cc4f019635e205fc3cb192e02fc62743df9a96329c0b38d0887b733040ad8d3287a304b40908cce879f011c069808287370e6c66e43b79d060edc65643cb818e030462143c18afe14042be43bf996235fc0ad8d1c87733bfc2ed8e8e876b357c1da8d9e8187030c64f43b582a634ca1d8c15b19dd0eb606180c918810bfe17f8400823b010408e43a3874631ca1d3cd3f02b6332a1d1c16302b633421cdccd302b631ca05ac127016903be0778114872f152c1df438d9b9607246eb424b8bda092a0d6c4a109b606b2055c25101563e840de40fd81ee03f40a98159190503de1c680fd01ed0e366448ce902ea35221c4c1291d8d0dc61c4837118de0dbc634437186e20dcc6ff43899bfa31ac1ba8e0683a307440ea8dae86fb07c42a385a3057108160a0871d1c66205470b4197832e0f4c1ea8205015a091c17a40578282015a1b6c1f10c9100fe3b687b7007e38b21b1c5471fed0d7e04b829d0ad503f60aa80fc85a707840c742c5858a0b4a084c1090efe054c0ad8c9086b7355c66a825b1a990d16128825313690b4e169891480e315a4038434386ae15941d143418092012c052433d80960784041433b878e0f0c041433981d61d3c710430b9aaa357c2b98d6485a7235416988f0858b0c2c16242cb85a20b2c16b8a0a866f25dc16a895a865b33cc0ad8c92863727f412789b68633282c12789c6862f08641c68532858b240c16288e086170b3416488d2860f177453e42f786be3c9215fc90b1c5e24ac15f85b11275071e1f18d2a832f0f541e980ad0c5a163c17a417f82fe071c0cb8f0d08a10afe3338483057d0b7e129827702820b7a15fc63f126a242c15f8fed12550b7e70f86d88583075473142bf8cce343c46c82bf05b623e40d382531c221ba476a827712ba248215fc4b30cae1b946f888f9126e13d449c82c509b637ea15ec43f1d110ade2e883f90606001a15ac4d51c590ace2f3873b0e22386425b84070c1d0abe14e85e90c250a9e22583c509390a961e482450172050c2cb4013858a004a14dcfb907f90a4e79582c905a62532109c04b030a084a13dc9c1121e08b67168a74836f0d447f9846b1cc9023e04780ae800b38f475281e1036e0c8430385651ef208b42158435022204dc0f58005075109be2eb847b0c2909b63ad83a284cf08ac30d425d87aa1272125c479021a3684125424d8a623cfa125c4791c7108ee3368235855a17f44864215856a0acc3368215093900160028e1c845f0014279422d800a39a2111c0051fa5))) (q (ReplayFast.packedGroup 6 0x263a189c313054626844cd899d0aa625fa189c9950afe264a114ce2f077a0d5c196834503e203644cb898d134a0df401b8483094626a44198e4b06260e1418186f70e5a1cc471982291c2e3dcc4cf437d931a26944d681410aa2131c38f86ef0cf217ac6f940d986ae0e1c33780d8868b0cb446f40d986ae152c2af8abf1dae3be406c8f39089a388a196c39f06fa0ef41ab83ed065a0e1c1cb8e4b06061cf47e2847f0eb616c44cc855b06890fb61cf837d07da23840a0853903e213e44ac43ed8b620df2196c32d1326050439b88da873f0df41de83570ad200dc24184a3073e392c1898411070a0e1c29a8303080e07c41f6856b132617540a08eaf0e6e3dc44b043ed83e210244ca8141068a1cdc26a82c307da2672204c5d50a621db43b287b71d6238cc37b822913223dcc70b440791b60afc20d88dc86fb101c717898f081226242af8357070e392c1c0847f12fa17b423882cf0c961dd4713867706fa235a204c2cf0aa2002c46b44079c5e261c1de8357006e128c4c58e4b070a0e1c181841b13110ffe2ea8c9c8443161411043e784863a4416c81b9043d0f2e2af83a486df2bb47a38d52851f0a3c1b742cb841a1cca147c47708f22ab20dacdf91b32057c695416f85960f2a0b5c5bb051d05a60b4816f02d503f61f381b501f907ae2b289af1d420c847f583e703d50f862f48e448777134c26d8e6a85c70b8c5334007800e0f82141c0070505023e003808e8513001c1444095800e025217dc00705f503be00380ee86f7001c1bd4099800e02621d7c0071e050e0e003861886ff001c72e4375800e17421a4c5470af50ade15b856a854f0a9c1a4436f95ae11d4561436d85aa3bf21a4cac708ea2b7219fc2430e650ade56b8a23057629aa0edc5d51cb21dac388876d0e4e14e44df81db090e3d647ba804303920ebc15b433386a214e43188e59036e36fc3b6432f88ee04ea180c5570453179411442b7826215f2153c477081108a62a78fa8841f061c13141d58c8a0dfa0b5c16902d607542038cea83eb10c466d41cd8bc618420b8c5e31b8505be0b281d482db05bc0b6817102ca05e4644416d82de14946a4816d194505be0e681f502de35020fac15902c6322a0e6c5251b29066616183fe81fb091407e416b82b205aa0cbc2531f9d04ee2358e711d2616741a885a71432116a08ec66d054d0376335819680570cac08e401b8b7a0c02005c54706d9001e0058007056e14840268529008e19ca003c20f00160adc0fa800709221464290859301ba0d240fe85bf0b9a1294254813b026e331401582290331001e00383030a323144248848b0a52172c00384a70b6e10fc7e081cd06ea2c7400d8512839b14540e68fa2841f002c28a84a509ea146415b849120063b5a0fac2b70016124461a400b856e1294253800b087e07d2005c333041e001c1818383056e1484294851900162ebc5d2836f039a1644246839e839b1454252833f15420a8c552400b97ca002c199820f000e0adc246856d0a4214642c8800706060cbc1c18515094a30f4612833f0a2a001c252836f039a2a84552870b05461be42218c1886670adc28a900309cd083e15b8ba9041e30c45f28b2b02be2db2107c48d186907361b783ba8333001c0198bb1187a2f5c0cc800b09ee0ccc35881cc81bb03741a4820e89cf14542908519094a13d427385968adb0dbc612451588960ada27bc127025a2d2215bc5c5056d09362b6824c89b312e47e243e18b0229a2091c123025a34221c6c12d07c1072e0e5838c87ff14540b0815719290f8609181311a01059e1ff8d86821304241f0836f02cd049609284f709b2360a2c2c51f1d9d049609781248aff136c27189908afb0cd407842018326150c10040ab81563e52157c5d9055d15ee31985778ab215d60f78722870f0f342a583868ac317544fc85dd15f902ae16180aa8abb138c533455798763dd222ec59f08b9154e2398e788a9319bc74845118baa183a171c2e3159511762d585a50b5a144422e454193660aec4fb453389c638b20efc25103bd144631b8510856f16fc15b45319dfe3bec2a382be881714e42ea85511f3a191c3b6876b1d621c4426d87190816183a297c5f504a63b42295cdeb1a5209ac6e645138a4220841d440a783d6029a17fc1f50eb60bfa0b4c1690a2636520eac16b1a8205dc6744087810e082429541cb839607546e442b78b6e17342e582b68a5707546c941698a2605a2292c52502ae193a292cd5902c2324a289c513080e33cc0b28cea82d705ac0b88cfa8a2b352c653816d1b31144e0ab81531a5105766fc815d1a79141e65c8d2902b636520d2c4e3034913ee2ea8f3489f31774128867a824b04940988cf889ef04b40908d2082d335240b48d04852316f42e4829089e717041fc44ed80f63f42275c903058e2452272c1b901490cb61968ec287970f2c19b44d982463402266c15b1a6d0ee62a383b889930b3c16a8a08898f0b3c16b8974898b147c11044c38bc61adc308408f81b6023a25dcce31bd6096c6da4173994605cc68244b98a3a14942cb4199800e0c0c5e38bd71ff63f340cc44b785ce0bbc148432d859e0cb225acc730412337a236c46d150109867108fd704c112c62a381f10cf510c62188cd089572b645138adc88db0d341a4859888033acc79e4245808e01341d0423f847e) (q (ReplayFast.packedGroup 6 0x11c423e847f10de219c55f8e711099036e122804f019e155406d819508fa19bc44240db848a11f4122804f019e19b423880db0a0a0d3c2aa804d008e3f14777856a81b7091402780cf08e23a9c3ba8e770bd6128406d88511e02050441340db809a011c55f84590f460d243e640cf8cda0914067848311a1033e3338245019e11fc43e40cf848a013c33788c90baa230426d85e50a72153c3c3806b096601b427e848d007a011c02487ff019e0a6417582f31aa20c043a3875d085e0ec40e483150872398a067c0cf053a208c09983410fae0b0c7948848819f011c0248166809f19bc336824508e20134023804f0ac6033c464847d08fe0d0c448887d10c62af446840cf848a033c46288bb08e2013402585651e92133c2698fa70eee1c4440d8f1b0fed033e12280db0bc6033a06dc471009a011c2b5847d0686222409d885c819f0914238804d0096011c23e847f068615947a484cf09a6036c3bb87750e2239dc06787e30fce26043ef40db9f4e396c16a8810819f17543088f1b06be201c09d8804809f11c424188af115622dc2f188a70aa2175402740059c7a0d3473d81e10c0a15947bc83dd086a04dc04180cf074202e400240cf87ba10d409b8e3d088218142b28f79069a39ec0f08083079238c2063ce3d1cf60784186810f067607aa060c0db015d017602e8e2f13b5017606789f91386030402e89550c7230fc16e89b113a60504163810d038e356a02ec9c303e6033c4fc80c1018e01744d840c79386050406081970dd21c540638382819f16c44e140c7886e10fc0ee89d28183270c71789db0cce16c44fc40b5889a1202058c1d502dd02766cc84231ab501863048ea90372384c2b3846103ee0c7c10e821702220a5a019c5b309e500b619a81310cfd00a60148d7e8057273c23c89de805300a41df8d1d02be379c1c98de100560e940908de5005a05ec63286ab06e61c32016c0291a3a057c6f383bf08ce067c5f680d319b2392c0a48399043233846ef808d06ce0dec071402b86520fba014c0b10052379c0b1815902ca32c46aa8ddb029603b47998ce1024200ac0a68c65018e02d2015cce1005e375c076825b1b5e0534632850b0426031c6e481cb0086398c68a83fb064a0d62014c0b11bc600a420284251bbe00cc6aa802b19c200bc030832b008a04840168e6280c3033c0608de1072632c2016c0b1005210140308de280570114090814918ca00b40638061005500ce0588de3005210946ef832b008a109c210840501d204845f6815502ae32c46ed8f33025a0274670845305060fdc6ee8033074a03c204ec1551962378c090809d050104b66eb81c5039607640e88185037e086c1438de909820ac204ec0cf005e0272014c0291bc20e4c0588de3005237840978f2101d2045409a8ce10236015465880c102c2376c14381cb025904be195838f1bbd04b601781211cc500a679080e9022a04d408d80b11bc6048419a8029004204bc02a8cb102c2376c14381cb025904be6f18335019e04d46eb8f2119c200bc03b812101760e646ef8045025e04b40cd81d0825f377c0228e130406378c19a82651b92072c33f84df0d7e15bc0d78285076d00a6074811500ee046c024812f1bb6055c0b08d551962024c7a28769036600a2097c0b11bc60cd40748115026a3c8408d8121050e37240e58043025b033c21e8ce081d302c46f1812101da35540aa81571962376c1d28393073237846ef8335008a04b46a38dd701d2338407080231d8e07140ce81d0825b378c19a80e919c203842028716816304b409782791bb6375c78e8f0f0162355407080e9050e05546708dc9039632c402183a507260e646f08ddf06520e221d2c0cf05030e4c6f04279826e379c0b18159196235540768e57090a142a097c12d1bb6351c64c841d1aaa05646f3412d82ae05946aa8f1d1bcd04865f6812f025a04840938de31bae347467084531e420a0413c83f508320dd2015c32b005603c468e84051e410e7e1e2874c870f11fc2228669093509ae655826b190d0e0e2418496870304341f041fd889a11240fe43578bea0fc20e7c475039d0cb64ae848300de125a144cca105110c360248dac83a72a4c1968a910a7229244e4830d152a3e240e98978865b29244e485dd061a2a5433189170a8e07c402e8eaf14190c4e2ea85e31b190c361868a910aa22924167800b122d0c365248fb70b622a3a102c3d908ea081217dc2f3021508a62ee8e6709b9069611483bd06ae03640d2838505f60c3418982bd0cda38bc196896c86270d5c1de81a5070a0c3417d80d9045218f42388fe506250c3624188330cce362c4ae875a85f708a44ba41a5857a0c34333866d01b238bc17d8997131a26944d688df130626a47d281a512ad0d1626e8c2f0a650cb64bb896b08e60c4a17dc30d0cce19b406c82291c960bec238831392de25c44bb805912e50bee1de835701aa0e946388e510a46149c17d8f56861f16d42e383fc861b036471783bd1c96128c1a285170a46149c7ab8565061e0c341c0847108fe127421b844b09ea0cb41898dab199605546b2815b1e2e34fa1c0c3bd01aa124c21f8382868b392c25183bd1c960e0423880d90452127421b844b068a0e1c4bb89731cf225c21c3c3b91332264c4ca837d8aa23bba1a2c997134a26a473c89ac865b261c4c4898b1cf2) (ReplayFast.packedGroup 6 0x29c4235884301de2992088c66d0cde199c0888a8b122a2a3454389c7068a29e2088c66d0cde0444487856b150a270426e876d0ed61d943db86d31c2a38bc53582bd04f629d452f84d3054600e45fe8a050ab2083a088c66d02220174544891109ba1d9470a81bf14da08dc4188a60837f19b4088805d1512244426e87651c2a3e9415e8a60822304447178a6f037e11cc15e8a62837f244c4e28fa70ef21edc0bac53314ed044608885d50a72178c2a88efb1dde1db43b584710e4e1c4414a855d1ef9044629c8551022211cc7774111857a26e4483834514b503665458a8701b2282a00bc175002d03f6337849c81b3271c14e824f01b22a3407e8437055e1d6433b8f3681fb03e454685390bd20a742ee83fb060606fc53c40d9951a245411489c6801f2404007866f11fa14e43338903022219b41be88fe801f003c71788f6801f03f447e800f120211ac06c88f281fb0cb407e88f5120624040888fe70eea19dc29c861d11c5044607e847911e903f6480800f090a23dc23582bd11e5003e07e800f03a2044448140fd81fa0ef4479823511fa07444818901090a0cbc47b40fd920208d447e824503a2240c07e8111822223d207ec0fd001f1dd433b800e81fb074448180fd019e23ec2f5822e81fb0744481823511fa08fc47a848511ee03f447d85eb001e1d9470a84771d25003e4808235001e23f211fc901046a23f411f82458eea19dc007423f83a2240c088c235106223f207ec1111cf60c8423f80fc846b38bc47b83c50cde07444818901093211fc47a84691fca23fa007c00f11c508be75688d282270a1c08942239c5a0662110c2c91dc638a4219421d83261bec3698260842f17646c78e2c806720d431686bb0065063623c84770319085626984db041f083c02c42139cae08467908150841b0eec133420b859e077e0a081de840f179c1ec8f63023107f62ec8251039d05760fe815d1b5107f60bb81651a11057e68f8d8102be37aa0fbc04f0d9906fe27181be83d7012c05941e985aa0b3c4fe41dd857606620ecc2c707010756128853303e23e5a0e3c909125e0aec47b419983aa06640e38a2c833306640eaca3303a3199c19641c9888a02ca0ccc1991461071e0e3811d145d071e7178a2108ee28c406c85d514223f847388a171d4e304c5154199857e15440058a00819f11fc0678494813b066404e415b82b632a20dfc72f127d06ce624825b18c104be071812e835f145c262406b80d619ac17a41ad88f2074a0cfc669093a0f541e98018831b0634147866f032f0f140cac471093106365588551054e06140058a58830b061423b8479123d06164998475125105be1ec82de82d719ac11a41678dd2058631b852e80571914015415985d20bea0aac5d903190526287845c800b38f473d81e10642001421682870aca0ea410d81bb0c0a0da403b8ee880eb09ac65b406b8492091c025866b04920bb4316806b044a041c03a4147859e0b5c02c41458b6605aa04ac395012904d61a681e7044504ce2fd8d4282630d3419e412f8c0e09641ba412d86ee1c144c04115989a31140ad8c5680d319d40fb806880170b3c005407d830e181c25784e51d0e01f4539837f022904861a983550ce1046623a8ede822311fc284402b88ee00aa087cf9b059e100207bc06b079202e415286830441020e2ee85d500b901fe7908a13023604641fd802500fe0c4202cc05912d6020c333866f12ee25d4717896d08e603da041c10f08fa25b4241897700b225ac04181a512d23f8c4ba410f80b225ac0878e2f08ea25b2087c94d12ea043c717896c821f18c404185d900b225ac1ec810f12d211ac4b184690e4225dc6fb863f12b63754131410f9f6a01644b583d90c62020c4b880f712ee37dc31f895b035a098a07bc9710a720df4041405980b225d2077c1db1826098a02cc08301ee03bc4b88e2f12da11dc02c896e81ef3f2c4bb40ef88fe19bc74b40e98cda38da041c97312ea00dc4bb844b0476256c1708337010625c477e81a51c5e25a44b684771ce1020e33680830939038e2d98f3a812b035c04a40dd828209440a28f0081b719ac2cc849d0492091c02540c7864211fc06780c70859033e23f800586420012065c13701dd01a67098463063a01a2036c44b0bf201b475f406184a60ae200ac01500c1031600a81fc8187005416540a7802a029a056c015047d020e00a80dc80db005410a406b802a08ba034c015042d019e00a8210809f0054106404d802a082a025c015040d012600a81e8808f00540414019802a02b200bc15f1935005600a8019002e011c0248e2f028e03dc24783de807b178c7a54015802a012402383df03ca01a4033806b00da11f40654015802a00f433788ba807b19b400a88c5048a11fc035804f0966033c336806d0ade13f400a84711d4e1de43938eb1091a3d947bb84db00963d641e0853b10f20ca4024803d018a0ecc38486b908de13346d1404b809a012c0238227049a21e401e82090fa500f60238049190a103c6614015848a013c067866d08e23a9c3bb87110ef21c9c75885eb09661234026804b007a011c024806b00da036c2b7853909fa11fc07185d51eca3dd426d8f59071a183c11380c3049a03a419587bf0f020b0400a40e98bd6102a071cea70ef21edc3d4889d056a017206dc245009e033c2388ea701b6)))) (q (q (ReplayFast.packedGroup 6 0xb4a067c2d705aa2592056c0f7019e02b200bc0170279017e2328d6b001d003602f843b0019005e0b28017023631ea031c3b300c61bcc21586ad020104f6283813d02e505e62ea85d9138902c604980bb016201e40524165802e05940bc8c76845316d42de86288447111424b4221801e244c15d894681d3154429c80e91fca11c41d583c3078e3f9c00c87791c9e1a02107c66d00890816111800e8097023c06e809f025d00462b7804a8007000c008408f811e004206cc56f01b1001e003801083fb08a400840fd81fa004208ec11d0021067e0cf801080d701ac008416b82d6004206dc0db002103de07b801080fb15bc03e41f9873e00420f9c387002107ae26c801083bf0cfc00841c387ce00420d3c3cb0021066e5408010831b16140084177897200420b7c56f09d902b6056801082c711b4008415b872e00420abc25d002104ce3a08010825f1d44008412799660042083c56f1e9d019e0338010820715bc78940ff897e004207aced7002103b6335801081bb157c00840cf89e20042066c56f09fd03162b784f4816b0f14008409f8cde004204bc56f0a9902462cc801080e71274223844d087e00a40668097089e049c048812700e5025e790814b0769024620a8e5701220c2a039c0cd01fd00fe148812e802f05dc00b403d8c8a063201bc46b0665004601e8011016a00f454388bf15ca251401f89f4802300dc0088631018a01cc3b28a75093e176c7f8809f05b60f6404b8ee11381031606e8ff10586033c7e580c481bb00dc0a087651c663fc416182db142a025a067c037002211d410287651dfe278c06e85050c39027e7e58a5e807b0044067809f1382177401b8477047615ac2f1803d121e3bec3238e1b0eda155410787b709a608b2067c5b1006d027e04b803d006e11dc71287750cee0044110809e818b00444e884dd124502d60088eff15c900f61dc8010806f38bc01e8265006e0adc5358ff105ba26240f982c300c23acc3b780b4806f38bc01b40738022270426e890e806f276401e8a6b006e2b5c1838010807b01cc2428a23018a29ac56b801113b2040c2ee82cf047600f42b540c580e6122451140739c5e288c039801113b229ac0818aad047615ac2f385dd15ae0b3c7a540b580223bfc564404d859e07aa025c2ad05b20bd4099823d048206e4026804b019d0046008866715f62a1471785b115a90046008847f092e10fc008407184a218dc2ec82068023004451f80ed15f60b6c038856b13e6180c06289a5016a2b042f381fd150903b65608479158203144d289f3150a0b342f6825112be04fc0ef82f715a9031656089f3018a2bec23c85ed150a0b3c4a18dcf1f3503160088a3f05b23fc205acf8515a9004613280b500222bea05ace2f15822b5402b8a848023025c5608ff1058600445428aef1c5e2b5423a816f034e0b744d240a581da03d414880a501c634ba04cc5e30bda06fa047c243048e0bc406280fd079a16242c18067092e023c0a580b5061e0e2c04c83af045e07e2047c247018a03f403385830b120f340838151061e023a08dc16319f5044e4fd8541138901462f68a1c808b111423f8496803f0f64125400582b63432001c3c50ef5000602180011ae2010c00080031b9a08fc0ab8d4e8007000402182e71ba10006000800304360012001c001003e3c8408d827f03360a2c3b08265047e0114001805106b6055c60d40458002007c790811b04fe066c145876104ca08fc20181b90226000c167888f0ffa05041ad401f803e08fc02281c31ab9046e022811b1bea08fc1228d5c8387070c6fa4245808a070e0ab8d9a823700041c8801f14261252089c043008a098c25e8846803f0e44000841f0929001614381130176007c00e83610386001408d4113850e01e403b81bb0046044a11fc4030b360002028c1470ff9000e001805119c637ac25d86b2828b2bac4a5819313f504ce2fe8145014a04cc1444237863212c2110c221060e23a211ac10b1e3a027205fc0c9072602fa0daca8b15fa01741288083129212c4717814115b5067e225819e82bb05740da422f804e1382114c0670a9107ae0d587750b523aac71541e985ca0b9c01441e19f1201720dfcac5156a3bfc530892510e600fc02e4197809e0bd2081ca6b04a22762067c2f50c5a0d2c17e40078a3e147428d8187000e19d204fcefb1dfe17744de40699c5e292c0e88a570206294c52a84770baa178c0678a51013e27f44db89050a8e137470d86470ed601642aa871105b2090c0348262819f033c081c09f047627f2067c1d114ae29542a8853914a6178c2ea8e2f149611dc323409f83a2295c52a81970aa2293429f85db093e17bc1328631019e098c26a8103080a1214525809f063606fc256872d1c2a1a1422b8e92837f074452b8a4d032e033c13184d50206101419381e91cf9027e04f881d0eda0c9c52740cf832e15bc081847f1c7a39ec067834b03c213bc1e381ea8207074c11481d114ae29540cb8a4d0bde18c41ec8fa50eee040c4db419783a2295c52a819714a62934117847908ee06fa117c53f09f5065e528866b03a2295c11781971c4908be5268a55200a1dd2114ce2f149507a613281d103d2295a0dfca4b090a074a088c5e1089619b43128e55093903be088866d0cde199c5458a8d150e158452b8e2f14e23f6c3338a8d1c5e) (q (ReplayFast.packedGroup 6 0x1c1c3db808b03e2032c00d836503fe38bc0fd808d06f205042b88036819707c412885331c1238bc00e408b81160122004c0e1005a020c7ce876d0f6e002402480c5011714cc012407189a6061c0774009805a03840418f9d0eca38cc15e80010e3a1dac1b3808b03e238bc1de849508e2002403e8e0b014500267ce87650e3a1db43db876b001214cc038801c8013179c0f88f9d0eca1c743b587110eda1edc31880cd0196023400d8141040e075c00484e306ca3dbc0c88d9104aa048419883088117011c01780711c5e00c2016c02d00e6018c7178106805b00b45448e2f0b622b62016c08b005a16c471789308117244c016c53d01b6132416782d7042a03c47d387790eee1c9c0458fc30e2200b2078c47701e500b6119822701b60b5c26482cf042a05e42f1860f086e27140e682a1053e210441e82d5098e0b0c1d58335005a125435f84711f4e1de43bb8eb101e2042c7af8262821715443198f77056606040d4410983ba29da06dc10903161de43db855101b6043c0ba40db9c5e036a084c4771c5e29bc7c889dc801b0f942ec800c820f013c05f805b00aa05040ea41039316021c0a3818a81f7015c05e8399021103ce7178a6e80870744021406b83a201aa067c1d1019d03660e880d881df07447aa40e583a2044a071c1d1028903860e881b481bf074425540d783a213aa06ac1d10589034e0e8831881a3074414940cd83a21ff2065c1d10ff103260e887ac818b074448a40c383a2233a05fc1d115d502e60e888ca816307444da40af83a2259a054c1d114c902960e88984814707444eb409d83a226aa04dc1d11515025e0e88958812b074450f409383a229c2046c1d113bd021e0e8898e80fb0744558407983a228a203ac1d1148d01ce0e88afc80df07444d6406983a22b1a031c1d11519017e0e88af680b707444a5405583a22b72027c1d113f501260e889c6808f0744477404183a2252201fc1d111c100c60e88932805f0744494402983a22502012c1d114f1008e0e88998803b0744567401b83a227a200bc1d115c50036127829d0bd21b4c76a815504be09cc0bf82708013050438e8e3308be00162d78e0880030014246800500020b9c00b8f1702d900060028e2f00de0bbc17382f1003604fc78b8093029604a4285800d000202ec058807902be02940ce81bb001212ec2958dd900b63652006c66d0009000600e80b91c5e006c28580e11e2e0014177814b023e053409f82f105ce01bc2488449089a00240648047000207d40e280fb1d8e1a7400686a702f609b409a8172803b006c717850b01e6001404981290092348c0a58f1705ce0bbc25b80e3007e039414d82ff01aa0c4200dc00505ce05a41d18a131cc23c840658025003a05442248e4b01a633640ac807d06450026034803d030a020c11b80ee800b001400481e5000a002418b83ad0126057424c80d707220dbc04b8094801300140578498800b122c002813714263c5c7308f210426008c22584490012030c725816505ca07a4143807314860c140668079011a069411584b5041232dc64a80a31951002613e82a9079e0272002c48b0896113422480050012006c228804105ca0f3c0f680728037112c2248009089a07dc08380728013041c0a9400588961134245801b07be0154693810b07b606840a5814d02460b940f480d107360454088807301be00bc1b981030262018c02b800507a2078c0548009010e12cc34680750d7a3ada00dc44b08921134245839d073200a41728073006201042e7814f018a392c10d821900361342020c15107e60442018ce2f09161134224844b00520b9403981e9073211c4094814b029a0c1408f8031017e05bc101821b05b2010402f81cb009e026c731813d195e0ca41b5416f82de1da2014c2f5035a065c366401f8aa21bbc531801f1411001608a802903f600146b540c19c1e3b2450e404f80de10dc02e8113089a112404185390236065c027876b058601cc38881c109a6275c2f38510815f398400e8137077a0304109408d811a02bc2e7801d1cc20f7a088c385022106b60b4848d08a1056624681511aa602ba021c0431082233c40c81d310ed054e1d383db02b2054a088c37100ad036e4e285b113b900ce24f86311dc2093c39686d1006603aa034ce2f054d015e02b806903a22aa2034c1d100ae273403482510bba015c7178a9d028212c448e40ad816a024202bc057047601a40d980db009a01a4056894f03660d8c47240db9c5e036c23b89ca81b701a471780ad01b611dc4bd40db83660d8c7cc891a815b02b423880db0cda088c0d640db80ae02b423880db1c5e01a40d98477059e0c4c54c40db85b2027c0b5808f033e3e3c1548067092a070c0b140ad80d216c403481b3009a0442035c0b503e6037406d849d00d6115405641d39d6a1ddc76a827680af01a40d981e7060e015c088ce2f1395015e23b806903ce044402b81d2822301a40f381b3060e0aec02e8eb50ef21c9c2fd81f30aa214e408841e780d216c47178a0e836701a471785b1153505f60be8090834f02d40d340ad815a0b820cfc08f013e0bd20b9c2c306ba361462a8d051ad209a40fd800e819f033c52382d1135901ae0cf806a82cb08d424e4033853200ca0a9c573005104f60d98c668237020c77d41019b4a11ec6b081530b9e084469c40f783ce) (ReplayFast.packedGroup 6 0x6f4235829d14d9004620680df0022004c1ec849f0bbe38b47ca872d1dc22822002c001016a134c00b8019000a03f47468927033e2adc1618f9514c50086000804a8033000400d8019003f012c02b401b8002047200cc0010a8a005c05a84d301fa10dc08d80190eda1dac3db8711055e081200cc43f037d005e000808f000202d406e84d3002a04bc07a877b0a6a005c09f80190012249c55b8e2d0e5a38cc7cd8a628033000408e80b50ef606fc2ec80571c5e127421b80190b4e178c0db807c8033176430783ff0ebe11ac3db8aab1c5a247a00bc001023a02d400a877b037e03d429a80dd025e015c0bb8e2f09a6005c0d381eb08e2045c0d78101093a10dc00c846b00fa3e344be4019837e00244938ab70132085a00bc001023a005405a80dd02fa1dec00b80f5025e015c2e7801b0032007c1a380bd1c26066c0d882d9043d007e00080b506e1006e00080b50ef601dc0ab80b70932054410980fb020a0fcc05340198002005407a80dd025e02d42e780570176008407f8370802f000405a818d01ea009c12b80f707d60fa40c7819b1e4e01ec7838142802b000404f401380120424573401184420022006c5d5039a130c3ac85010d95002e2ea81710ecd0026000800d00d200240768c2700020024076800d00d202fc032800b00ea013c127805b09a606f2004c00d00d2038c05f8001001601d403985e9009e0a742ef824f00b6150c24f80c3017200e419c81bd0daa1b4426984e909ae1b1436b8e3300be049c0d1827504e2033c0318009040618dc0f88dd301ce1a141008e7f030608e417c80890851003605f800d001601d402d804f00e600e436886d703b2018a006c0bf009e016c008800d0c6e018a008c5df001601d412783d70bc2087403186e91b8d003600080ed011e002c03a85f50bbe093c24f8ed11dc21ba436880eb05320bd41618d6f00c5002e000800b02d601ca005c04f0bb2001403485e71c5e01541ec80630c6e0944006805f09421a143968f610e42002c02b835102310036000804f0bb2001403485e71c5e01541ec806304a218dc006813309a602fc24f86850e5a38b402d400d809e176400280690bce38bc02a806304a206e40e7806e801700040ad80bf0606388402d4005887e0012004c04f00c614b402d40058002027c0fc40018012002c0008e2f00a900060058009009e016c005800900c60034004800500161784014806907b2177c24f825100221bec36981611c5a03ac03a84d305320004050401183e209447f4400d8016002405f400b8012002c2ed85dd0035002e0048011000a08ec01480d3002a003400981ef001602c4024801b0146034400b806080270afc00780c5005e004c00bc49f07b2059a005c0090022001411d8015001a14e4115801900160664012846b0272015c03680168033005411581ef0012001411d80d30cda14e40c985371de6134c14c8680802b0024008800d0a72001401f80970996008c336823b0052112c05780a507b200ca009c03f01aa3f22008c00d001238bc043809300760232006c005041e38bc0098009001a011c2ee8005006208ec004802f018a0d5c007400d9c5e004c002866d0012000424b849d001a0f0c23883ab078e015c00c82250452004400a801f005a174c2ee83f9011a0c0c096402d94723ecc03c401f80920f8c04940158152028c04a85dd1f65004e7178013000a19b40048001093a00341e183c700ae0064235890d0d0208ec046828d09a6034c07c80810039004e0048e2f006211ac00680568017006c0cc80250026008a004ce2f002a00242a8801f001600b402688e6805b00143368471044600f200fc0050cda011400489dd002a0b3c2a88aaf1d921dd47138f9b126100567178029002a0014336800901d2296200ac0f30013001411d8015099211dc2a880050c1619b401480010012030424e87790eee00341d583c707861c9c38a8057003214ec316801f09a6010c377857914c620f45048913046608c41ec810d00fe105c0928ec48053083c0024015802a00a400080b3000900a600a81c90009005623b813b00ae11fc006c005000219b420940098bde0142002c005001200d4016800d0bc6154429c818b1f4e0b3c23884771c5e24244dd803d077613743b6876b0e4e1c447be4009806a00a40028551005a14e401b800b1f3a1db43b287271c2a0db44188009140e06fc1618e2f002a04ac5364037800a00b448882cf00121dd40d588ea806b020c0164029805a020c0168005006a0b5c0144035800a00d41678058806b00b4014c009001b00d43ba4009800a15441b68a7f1cda062c4188477037e38bc51280c70109001600280d301c200b40418f9d0ed61d943888e330052002401b80d7001900de6e381f11c1238bc03c4029809202c46e38046801b0034007400981b2001601685390012001404d81e10139001601685d500123e743b687650e4e385401480571c5e00dc7ed8005018a016410680a8800b0d442358f9d0eca38cc3b681411c820524002803f0a1a3eea01bc009005a14e404681031f12024a014c02d001217547ce876d0f6e14e401486f706060af41de83850002053c1fd40298046006c7c48024801300b407080090052015a002c141000a06da014c0710baa00dc0648e2f006211ac7ed81db005e304c01440378baa3e743b687651c66))) (q (ReplayFast.packedGroup 4 0x14000801b010602d4717804b0ef612640468057014611c451c40038036001400a800b0002000c07281df05b20aac15481fd00ce001c0b1849c8007000405a800512ae002c00a8001000a126423880090ab2003c31980f5000623b429a89d513ce17b424f8574801f0014010805706a238bc4ee400b8002023a002c001000a023c04f80ac800b000400f8001000a38bc05a84d3011e027c07a8535001e002c0088acd126202ac53740118002001426980b51c5e027c04780f50a6a003c00580090bda05ac20683510022067c14c820b151229dc489819304de10dc24e4011801211cc2f682d9041629dc4898059093e15da005c0010bba05ac008800b14ce3f84012400b800205ac04f8013003a2b2c00580530532077c4c340138002177404f8018802300042ee809f0022004c05582c3033e0a6400b8019832a28e200bc031001624ba009c2510bba3e5400980310bda3d2a009cfe1002e179c02040118bba00447f0846b03120312008c09314da242424e85ed086e085a007c001013e02d40028e2f09a603f4746819f058601ac0088013001e06640c48f9508d627fa009c0110bba17d4127801300323f8400b802480330b8c00e4013849e17d42ee80131f2a005c0e38030802f0f6423585028027177400989091fc20312009c24f0312) (q (ReplayFast.packedGroup 1 0x2442698e2f00361dec07e808300ba00ac04c84370c75002600080b5000a002c0038001002a000c00d805d0532024424c84d308e20032003c0150006) (ReplayFast.packedGroup 0 0x8009033e0b0c0058015000a00040018007016a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22301 : (runProg 6 (evenMask 217) (s22301,get4 s22301 0) p22301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3943 := (m.poolC true [44] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h94 h96 h103 h106 h112 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22301 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4314 u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1101 u30 30),(R (R Z5425 u93 93) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6590,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z3037 121),(R Z7822 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z173 68),Z4630,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1377,(R Z5580 u93 93),Z1377,Z1377⟩,⟨(R u112 Z2433 112),(R Z6913 u110 110),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3353⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5100 u86 86) u126 126),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1706,Z5958,Z1706,Z1706⟩,⟨(R u53 Z2721 53),(R Z7197 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3645⟩,⟨⟨(R u1 Z825 1),Z5281,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1969,Z6250,Z1969,Z1969⟩,⟨Z2892,(R Z7435 u80 80),Z2892,Z2892⟩,Z3938⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4367,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1178,(R Z5482 u114 114),Z1178,Z1178⟩,⟨Z2228,Z6662,Z2228,Z2228⟩,Z3096⟩,⟨⟨(R Z249 u14 14),(R Z4690 u114 114),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1410,(R Z5694 u114 114),Z1410,Z1410⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6942 u80 80) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3417⟩,⟨⟨(R u4 Z551 4),(R (R Z5159 u86 86) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u103 Z1808 103),Z6034,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2742 117),Z7243,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3737⟩,⟨⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z5306,(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R u103 Z2025 103),(R Z6318 u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2917 57),(R Z7481 u80 80),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4175 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4415 u93 93) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1216 96),Z5505,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2271 106),(R Z6716 u80 80),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u4 Z339 4),Z4720,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1473,(R Z5812 u126 126),Z1473,Z1473⟩,⟨Z2646,(R Z7026 u64 64),Z2646,Z2646⟩,Z3527⟩,⟨⟨(R u15 Z615 15),(R Z5186 u86 86),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u68 Z1854 68),(R Z6110 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2759 53),(R Z7298 u80 80),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3803⟩,⟨⟨Z968,(R (R Z5336 u90 90) u93 93),Z968,Z968⟩,⟨(R u103 Z2060 103),Z6378,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2937 121),(R Z7553 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4222⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4510,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1313 u30 30),(R Z5556 u93 93),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2342 u110 110),(R Z6805 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u96 Z3297 96)⟩,⟨⟨Z387,(R Z5072 u86 86),Z387,Z387⟩,⟨(R (R Z1605 u79 79) u93 93),(R Z5854 u114 114),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2674,(R Z7117 u64 64),Z2674,Z2674⟩,Z3585⟩,⟨⟨(R u15 Z713 15),Z5218,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6186,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2836 117),(R (R Z7394 u64 64) u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3866⟩,⟨⟨(R u68 Z1006 68),(R (R Z5403 u90 90) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6470,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7677 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R Z4278 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4346 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1135,(R (R Z5429 u93 93) u126 126),Z1135,Z1135⟩,⟨Z2193,Z6602,Z2193,Z2193⟩,⟨(R u121 Z3041 121),(R Z7842 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4640,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1386,(R (R Z5584 u93 93) u126 126),Z1386,Z1386⟩,⟨(R u103 Z2444 103),(R Z6917 u80 80),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3372⟩,⟨⟨Z493,(R (R Z5107 u86 86) u93 93),Z493,Z493⟩,⟨(R Z1734 u42 42),Z5974,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2726 53),(R (R Z7201 u64 64) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3690⟩,⟨⟨(R u65 Z849 65),Z5288,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1976 u110 110),Z6266,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2901,(R (R Z7443 u64 64) u80 80),Z2901,Z2901⟩,(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4386 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1185,Z5487,Z1185,Z1185⟩,⟨Z2235,(R Z6674 u110 110),Z2235,Z2235⟩,Z3101⟩,⟨⟨(R Z254 u14 14),Z4697,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1425 96),(R Z5707 u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6958 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3471⟩,⟨⟨(R u4 Z560 4),(R Z5164 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1825 4),Z6050,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2747 117),Z7262,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3749⟩,⟨⟨Z938,(R Z5310 u126 126),Z938,Z938⟩,⟨(R u103 Z2029 103),(R (R Z6334 u80 80) u110 110),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2922 57),(R (R Z7487 u64 64) u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4180 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4420 u93 93),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1228 96),(R Z5523 u93 93),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6747 u64 64),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z346 4),Z4728,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1566,(R Z5824 u114 114),Z1566,Z1566⟩,⟨Z2659,(R Z7035 u64 64),Z2659,Z2659⟩,Z3546⟩,⟨⟨(R u78 Z683 78),(R Z5191 u86 86),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u68 Z1862 68),Z6126,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2763 53),(R Z7304 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3829⟩,⟨⟨(R u4 Z976 4),(R Z5354 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2066 103),(R Z6400 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2941 121),(R Z7577 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4238⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4598 u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1347,(R Z5561 u93 93),Z1347,Z1347⟩,⟨Z2347,(R Z6862 u64 64),Z2347,Z2347⟩,(R u112 Z3307 112)⟩,⟨⟨(R u65 Z415 65),(R (R Z5084 u86 86) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1637 96),(R Z5861 u114 114),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2681,(R Z7173 u80 80),Z2681,Z2681⟩,Z3593⟩,⟨⟨(R u15 Z717 15),(R Z5223 u93 93),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1926,Z6210,Z1926,Z1926⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7408 u80 80),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3875⟩,⟨⟨(R u68 Z1013 68),(R (R Z5407 u90 90) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2126 121),Z6486,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3003 57),(R Z7687 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4290 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4356,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,(R Z5448 u114 114),Z1160,Z1160⟩,⟨Z2207,(R Z6626 u64 64),Z2207,Z2207⟩,⟨(R Z3074 u64 64),(R Z7852 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4648,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1390,Z5676,Z1390,Z1390⟩,⟨(R u112 Z2497 112),(R Z6928 u110 110),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3378⟩,⟨⟨Z535,(R (R Z5112 u86 86) u93 93),Z535,Z535⟩,⟨(R Z1761 u114 114),Z5998,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u53 Z2732 53),Z7220,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3696⟩,⟨⟨Z871,(R Z5298 u114 114),Z871,Z871⟩,⟨(R u103 Z2010 103),Z6284,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2906,(R Z7456 u80 80),Z2906,Z2906⟩,(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4402 u93 93),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1195,(R (R Z5497 u114 114) u126 126),Z1195,Z1195⟩,⟨Z2239,(R Z6690 u110 110),Z2239,Z2239⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z281,Z4705,Z281,Z281⟩,⟨Z1430,Z5795,Z1430,Z1430⟩,⟨Z2585,(R Z6981 u64 64),Z2585,Z2585⟩,Z3489⟩,⟨⟨(R u4 Z566 4),(R (R Z5170 u86 86) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1833 4),Z6078,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2751 117),Z7280,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩,⟨⟨Z948,(R Z5324 u90 90),Z948,Z948⟩,⟨(R (R Z2051 u39 39) u48 48),(R (R Z6346 u64 64) u80 80),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u57 Z2929 57),Z7513,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4187 u86 86)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4484,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u57 Z1242 57),(R Z5528 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2284 106),(R Z6784 u80 80),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3256⟩,⟨⟨(R u4 Z353 4),(R Z4732 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u15 Z1570 15),Z5829,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2665,Z7050,Z2665,Z2665⟩,Z3563⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z5202 u90 90) u114 114),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u53 Z1879 53),Z6158,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2808 53),(R Z7331 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3837⟩,⟨⟨(R u4 Z984 4),(R Z5386 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2072,Z6426,Z2072,Z2072⟩,⟨(R u121 Z2945 121),(R Z7631 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4246 u126 126)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4610,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1363,(R Z5565 u93 93),Z1363,Z1363⟩,⟨Z2401,(R Z6883 u64 64),Z2401,Z2401⟩,Z3317⟩,⟨⟨(R u65 Z428 65),(R (R Z5088 u86 86) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u94 Z1647 94) 96),Z5865,(R u96 (R u94 Z1647 94) 96),(R u96 (R u94 Z1647 94) 96)⟩,⟨Z2709,(R Z7184 u110 110),Z2709,Z2709⟩,Z3613⟩,⟨⟨(R u15 Z721 15),(R Z5231 u93 93),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1937,Z6224,Z1937,Z1937⟩,⟨Z2869,(R Z7420 u80 80),Z2869,Z2869⟩,Z3880⟩,⟨⟨(R u53 Z1032 53),(R Z5412 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 Z2176 106),Z6506,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3013 57),(R Z7731 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4302 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4363 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1169,Z5476,Z1169,Z1169⟩,⟨Z2219,Z6646,Z2219,Z2219⟩,Z3088⟩,⟨⟨(R u65 Z218 65),(R Z4682 u114 114),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1394,Z5684,Z1394,Z1394⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),(R Z6935 u80 80),(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,Z3385⟩,⟨⟨(R Z544 u79 79),(R (R Z5132 u86 86) u114 114),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1788 u39 39),Z6018,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2738 117),Z7235,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3727⟩,⟨⟨Z888,(R Z5302 u114 114),Z888,Z888⟩,⟨(R u103 Z2021 103),(R Z6302 u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2910,(R (R Z7460 u64 64) u80 80),Z2910,Z2910⟩,(R (R Z4166 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4407 u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1207 u32 32),(R Z5501 u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2252,(R Z6708 u64 64),Z2252,Z2252⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u103 Z317 103),(R Z4714 u126 126),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R Z1469 u30 30),Z5807,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2635,Z7006,Z2635,Z2635⟩,Z3498⟩,⟨⟨(R u68 Z586 68),(R (R Z5180 u86 86) u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1838 4),(R Z6098 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2755 53),(R (R Z7289 u64 64) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3786⟩,⟨⟨Z961,(R (R Z5331 u90 90) u93 93),Z961,Z961⟩,⟨(R (R Z2055 u39 39) u48 48),Z6354,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u121 Z2933 121),Z7540,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4198 u93 93)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4499,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1277 121),(R Z5551 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2299,Z6798,Z2299,Z2299⟩,Z3261⟩,⟨⟨(R u68 Z372 68),(R (R Z5067 u86 86) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1584 96),(R Z5835 u126 126),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2669,(R Z7073 u80 80),Z2669,Z2669⟩,Z3574⟩,⟨⟨(R u15 Z709 15),(R Z5207 u90 90),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u117 Z1905 117),Z6170,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2821 53),Z7367,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3859⟩,⟨⟨(R u4 Z990 4),(R Z5393 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2095 57),(R Z6448 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2950 57),Z7657,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4616 u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1370,(R (R Z5576 u93 93) u114 114),Z1370,Z1370⟩,⟨(R u15 Z2420 15),Z6906,(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3337⟩,⟨⟨Z440,(R (R Z5096 u86 86) u114 114),Z440,Z440⟩,⟨(R u1 Z1668 1),Z5870,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2715 u114 114),(R Z7191 u80 80),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3635⟩,⟨⟨(R u15 Z725 15),Z5249,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1948,(R Z6236 u80 80),Z1948,Z1948⟩,⟨Z2882,(R Z7428 u80 80),Z2882,Z2882⟩,Z3884⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z5416 u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6526,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z3027 121),(R Z7795 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4309 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4322,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1129,(R Z5426 u93 93),Z1129,Z1129⟩,⟨(R (R u106 Z2188 106) u110 110),Z6592,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z3038 121),(R Z7832 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z174 68),Z4634,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1379,(R Z5581 u93 93),Z1379,Z1379⟩,⟨(R u112 (R u103 Z2435 103) 112),Z6914,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,Z3355⟩,⟨⟨(R u106 Z470 106),(R Z5101 u86 86),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1712,Z5962,Z1712,Z1712⟩,⟨(R u53 Z2722 53),(R (R Z7198 u80 80) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3649⟩,⟨⟨Z833,(R Z5283 u126 126),Z833,Z833⟩,⟨(R Z1971 u110 110),Z6258,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2895,(R Z7439 u80 80),Z2895,Z2895⟩,Z3943⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4368,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1179,Z5484,Z1179,Z1179⟩,⟨Z2230,Z6666,Z2230,Z2230⟩,Z3098⟩,⟨⟨(R Z250 u14 14),(R Z4692 u114 114),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1415 u32 32),(R Z5695 u114 114),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6943 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3418⟩,⟨⟨(R u4 Z554 4),(R Z5161 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1815,Z6038,Z1815,Z1815⟩,⟨(R u117 Z2743 117),Z7245,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3739⟩,⟨⟨Z917,Z5307,Z917,Z917⟩,⟨(R u103 Z2026 103),(R Z6322 u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2918 57),(R (R Z7484 u80 80) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4176 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4417 u93 93),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1217 96),(R Z5506 u126 126),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2272 106),Z6719,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u4 Z340 4),(R Z4722 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1553,Z5813,Z1553,Z1553⟩,⟨Z2647,Z7029,Z2647,Z2647⟩,Z3530⟩,⟨⟨(R u78 Z632 78),(R (R Z5188 u86 86) u126 126),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u68 Z1857 68),Z6114,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2760 53),(R Z7299 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3806⟩,⟨⟨Z969,(R (R Z5337 u90 90) u93 93),Z969,Z969⟩,⟨(R u112 (R u103 Z2061 103) 112),Z6382,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u121 Z2938 121),(R Z7556 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4512,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1314 u30 30),(R (R Z5557 u93 93) u126 126),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2344 u110 110),Z6823,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u112 Z3298 112)⟩,⟨⟨(R u1 Z389 1),(R (R Z5073 u86 86) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5856 u114 114),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2677,Z7142,Z2677,Z2677⟩,Z3586⟩,⟨⟨(R u15 Z714 15),Z5219,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u117 Z1914 117),Z6190,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),(R Z7396 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3868⟩,⟨⟨(R u68 Z1008 68),(R (R Z5404 u90 90) u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6474,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3000 57),(R Z7681 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4280 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1146,(R Z5430 u93 93),Z1146,Z1146⟩,⟨Z2194,Z6606,Z2194,Z2194⟩,⟨Z3052,(R Z7847 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z202 65),(R Z4642 u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1387,(R Z5585 u93 93),Z1387,Z1387⟩,⟨(R u112 Z2485 112),Z6923,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3373⟩,⟨⟨(R u15 Z500 15),(R (R (R Z5109 u86 86) u93 93) u114 114),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1736 u42 42),Z5978,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2728 53),Z7212,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3691⟩,⟨⟨(R u65 Z851 65),Z5289,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z2005 103),Z6270,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2902,(R Z7453 u80 80),Z2902,Z2902⟩,(R (R Z4126 u86 86) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4390 u93 93),Z35,Z35⟩,⟨Z1186,(R Z5494 u114 114),Z1186,Z1186⟩,⟨Z2236,Z6682,Z2236,Z2236⟩,Z3102⟩,⟨⟨(R u78 Z263 78),Z4700,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1426 96),(R Z5790 u114 114),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2576,(R Z6970 u64 64),Z2576,Z2576⟩,Z3472⟩,⟨⟨(R u4 Z561 4),(R (R Z5166 u86 86) u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1827 4),Z6054,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2748 117),(R Z7264 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3756⟩,⟨⟨Z940,Z5311,Z940,Z940⟩,⟨Z2030,(R Z6338 u80 80),Z2030,Z2030⟩,⟨(R u57 Z2926 57),(R (R Z7488 u64 64) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4182 u86 86) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4478,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1231 u86 86),(R Z5524 u93 93),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6761,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z347 4),(R Z4729 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u15 Z1567 15),(R Z5825 u114 114),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2660,(R Z7036 u64 64),Z2660,Z2660⟩,Z3547⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z5192 u86 86) u126 126),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u68 Z1863 68),Z6138,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2782 117),(R (R Z7306 u64 64) u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3830⟩,⟨⟨(R u4 Z978 4),(R Z5355 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u112 Z2067 112),Z6402,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2942 121),(R Z7587 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4239⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4606,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1349,(R Z5562 u93 93),Z1349,Z1349⟩,⟨Z2356,(R Z6873 u64 64),Z2356,Z2356⟩,(R u96 Z3308 96)⟩,⟨⟨(R u65 Z418 65),(R (R Z5085 u86 86) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1639 96),(R (R Z5862 u114 114) u126 126),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2691,Z7179,Z2691,Z2691⟩,Z3594⟩,⟨⟨(R u15 Z718 15),(R Z5226 u93 93),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1929,Z6214,Z1929,Z1929⟩,⟨(R u117 Z2847 117),(R (R Z7410 u64 64) u80 80),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3876⟩,⟨⟨(R u68 Z1015 68),(R Z5408 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2128 121),(R Z6490 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),Z7702,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4291 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4357,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,Z5450,Z1161,Z1161⟩,⟨Z2210,(R Z6628 u64 64),Z2210,Z2210⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z212 65),(R Z4674 u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1391,(R Z5678 u126 126),Z1391,Z1391⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6929,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,Z3380⟩,⟨⟨(R Z540 u79 79),(R (R (R Z5113 u86 86) u93 93) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1765,Z6002,Z1765,Z1765⟩,⟨(R u53 Z2735 53),Z7224,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3716⟩,⟨⟨Z882,(R Z5299 u114 114),Z882,Z882⟩,⟨(R u103 Z2012 103),Z6286,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2907,(R (R Z7457 u80 80) u110 110),Z2907,Z2907⟩,(R Z4143 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4403 u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1198,(R Z5498 u114 114),Z1198,Z1198⟩,⟨Z2240,(R Z6694 u110 110),Z2240,Z2240⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z304 u39 39),Z4706,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u96 Z1438 96),(R Z5802 u114 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2613,Z6989,Z2613,Z2613⟩,Z3491⟩,⟨⟨(R u68 Z574 68),(R Z5171 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1834 4),Z6082,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2752 117),(R Z7282 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩,⟨⟨Z954,(R (R Z5325 u90 90) u126 126),Z954,Z954⟩,⟨(R (R Z2052 u39 39) u48 48),(R (R Z6348 u64 64) u80 80),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u121 Z2930 121),(R Z7521 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4490 u114 114),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u57 Z1248 57),(R Z5529 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2285 112),(R Z6787 u80 80),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3258⟩,⟨⟨(R u68 Z361 68),(R Z5058 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1571,Z5832,Z1571,Z1571⟩,⟨Z2666,(R Z7052 u64 64),Z2666,Z2666⟩,Z3566⟩,⟨⟨(R u15 Z706 15),(R Z5204 u90 90),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u53 Z1888 53),Z6162,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2810 53),Z7341,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3841⟩,⟨⟨(R u4 Z986 4),(R Z5387 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u112 Z2073 112),Z6430,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,(R Z7632 u64 64),Z2946,Z2946⟩,(R Z4248 u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4611,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1364,(R (R Z5572 u93 93) u114 114),Z1364,Z1364⟩,⟨Z2413,(R Z6900 u64 64),Z2413,Z2413⟩,Z3319⟩,⟨⟨(R u65 Z430 65),(R Z5090 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1650 96),(R Z5866 u126 126),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2710,Z7185,Z2710,Z2710⟩,Z3620⟩,⟨⟨(R u15 Z722 15),(R Z5232 u93 93),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1939,Z6226,Z1939,Z1939⟩,⟨Z2878,(R Z7421 u80 80),Z2878,Z2878⟩,Z3881⟩,⟨⟨(R u53 Z1038 53),(R (R Z5413 u90 90) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u106 Z2177 106),Z6510,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3014 57),(R Z7732 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4303 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4364 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1172,Z5477,Z1172,Z1172⟩,⟨Z2220,(R Z6652 u64 64),Z2220,Z2220⟩,Z3090⟩,⟨⟨(R u65 Z219 65),(R Z4683 u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1396,(R Z5685 u126 126),Z1396,Z1396⟩,⟨(R u112 (R Z2505 u80 80) 112),(R Z6937 u80 80),(R u112 (R Z2505 u80 80) 112),(R u112 (R Z2505 u80 80) 112)⟩,Z3412⟩,⟨⟨(R Z545 u79 79),(R Z5135 u86 86),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1790 u39 39),Z6022,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2739 117),Z7236,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3729⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z5303,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u103 Z2022 103),(R Z6306 u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2911,(R Z7471 u80 80),Z2911,Z2911⟩,(R (R Z4167 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4410 u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1208 u32 32),Z5502,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6709 u64 64),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z328 u79 79),(R Z4716 u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1470 u30 30),Z5808,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2637,(R Z7008 u64 64),Z2637,Z2637⟩,Z3500⟩,⟨⟨(R u68 Z587 68),(R (R Z5182 u86 86) u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1848 68),(R Z6100 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2756 53),Z7290,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3787⟩,⟨⟨Z964,(R (R Z5332 u90 90) u93 93),Z964,Z964⟩,⟨(R Z2056 u48 48),Z6358,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2934 121),(R Z7542 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4206⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4502,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1302,(R (R Z5553 u93 93) u114 114),Z1302,Z1302⟩,⟨Z2316,Z6800,Z2316,Z2316⟩,Z3263⟩,⟨⟨(R u68 Z373 68),(R Z5069 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1586 96),Z5836,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2671,(R Z7079 u80 80),Z2671,Z2671⟩,Z3575⟩,⟨⟨(R u15 Z710 15),(R Z5208 u93 93),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u117 Z1907 117),(R Z6174 u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2833 117),(R Z7369 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3860⟩,⟨⟨(R u68 Z999 68),(R Z5394 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2100 57),Z6450,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2951 57),(R Z7659 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4618,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1372,(R Z5577 u93 93),Z1372,Z1372⟩,⟨(R u112 Z2428 112),Z6908,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3341⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5097 u86 86),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u65 Z1689 65),(R Z5871 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2716 u114 114),(R Z7193 u80 80),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3641⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z5250,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1957,Z6238,Z1957,Z1957⟩,⟨(R Z2883 u64 64),(R Z7431 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3886⟩,⟨⟨Z1088,(R (R Z5417 u90 90) u126 126),Z1088,Z1088⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6530 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z3028 121),(R Z7796 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R Z4310 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4324,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1130,(R Z5427 u93 93),Z1130,Z1130⟩,⟨Z2189,Z6594,Z2189,Z2189⟩,⟨(R u121 Z3039 121),(R Z7836 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z175,Z4636,Z175,Z175⟩,⟨Z1381,(R (R Z5582 u93 93) u126 126),Z1381,Z1381⟩,⟨(R u103 Z2438 103),Z6915,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3357⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z5103 u86 86) u93 93),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1715,Z5966,Z1715,Z1715⟩,⟨(R u53 Z2724 53),(R Z7199 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3671⟩,⟨⟨(R u65 Z840 65),Z5284,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1972 u110 110),Z6260,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2897,(R Z7441 u80 80),Z2897,Z2897⟩,Z3963⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4374 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1180,Z5485,Z1180,Z1180⟩,⟨Z2233,(R Z6670 u64 64),Z2233,Z2233⟩,Z3099⟩,⟨⟨Z251,Z4694,Z251,Z251⟩,⟨Z1418,Z5698,Z1418,Z1418⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6944 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3420⟩,⟨⟨(R u4 Z555 4),(R Z5162 u86 86),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1818,(R Z6042 u80 80),Z1818,Z1818⟩,⟨(R u117 Z2744 117),Z7246,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3741⟩,⟨⟨Z924,(R Z5308 u126 126),Z924,Z924⟩,⟨(R u103 Z2027 103),(R Z6326 u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2920 57),(R (R (R Z7485 u64 64) u80 80) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4178 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4418 u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1218,Z5507,Z1218,Z1218⟩,⟨(R u112 Z2274 112),(R Z6730 u64 64),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3211⟩,⟨⟨(R u4 Z341 4),(R Z4724 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1564,(R Z5814 u126 126),Z1564,Z1564⟩,⟨Z2649,(R Z7030 u64 64),Z2649,Z2649⟩,Z3531⟩,⟨⟨(R u78 Z634 78),(R Z5189 u86 86),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1859 68),Z6118,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2761 53),(R Z7301 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3823⟩,⟨⟨Z970,(R (R (R Z5338 u90 90) u93 93) u126 126),Z970,Z970⟩,⟨(R u112 (R u103 Z2064 103) 112),Z6394,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u121 Z2939 121),(R Z7561 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4234⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4590,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1341,(R Z5558 u93 93),Z1341,Z1341⟩,⟨(R Z2345 u110 110),(R Z6828 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u96 Z3299 96)⟩,⟨⟨(R u1 Z392 1),(R (R Z5076 u86 86) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5859 u114 114),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2678,(R Z7162 u64 64),Z2678,Z2678⟩,Z3589⟩,⟨⟨(R u15 Z715 15),(R Z5220 u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u117 Z1917 117),Z6202,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7397 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3873⟩,⟨⟨(R u68 Z1010 68),(R (R Z5405 u90 90) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u121 Z2121 121),(R Z6478 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3001 57),(R (R Z7684 u64 64) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4282 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4354,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1151,Z5445,Z1151,Z1151⟩,⟨Z2196,(R Z6614 u110 110),Z2196,Z2196⟩,⟨Z3072,(R Z7848 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z206 65),Z4646,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1388,(R (R Z5586 u93 93) u126 126),Z1388,Z1388⟩,⟨(R u112 Z2486 112),Z6924,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3375⟩,⟨⟨(R u15 Z512 15),(R (R Z5110 u86 86) u93 93),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u106 Z1743 106),Z5982,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2729 53),(R Z7214 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3692⟩,⟨⟨(R u65 Z854 65),(R Z5290 u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z2007 103),Z6274,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2903,(R Z7454 u80 80),Z2903,Z2903⟩,(R Z4130 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4398 u93 93) u114 114),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1189,(R Z5495 u114 114),Z1189,Z1189⟩,⟨Z2237,(R Z6686 u64 64),Z2237,Z2237⟩,Z3103⟩,⟨⟨(R u78 Z269 78),(R Z4702 u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1427 96),Z5792,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2581,Z6976,Z2581,Z2581⟩,Z3475⟩,⟨⟨(R u4 Z563 4),(R Z5167 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1828 4),Z6058,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2749 117),Z7269,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3775⟩,⟨⟨Z941,(R Z5312 u126 126),Z941,Z941⟩,⟨Z2042,(R Z6340 u80 80),Z2042,Z2042⟩,⟨(R u57 Z2927 57),(R Z7500 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4185 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4480,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,(R (R Z5526 u93 93) u114 114),Z1235,Z1235⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6763 u64 64),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z351 4),(R Z4730 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1568,(R (R Z5826 u114 114) u126 126),Z1568,Z1568⟩,⟨Z2661,(R Z7038 u80 80),Z2661,Z2661⟩,Z3548⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z5194 u90 90) u93 93),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u68 Z1864 68),Z6142,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R (R Z2805 u86 86) u114 114) u126 126),Z7317,(R (R (R Z2805 u86 86) u114 114) u126 126),(R (R (R Z2805 u86 86) u114 114) u126 126)⟩,Z3833⟩,⟨⟨(R u4 Z980 4),(R Z5362 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u112 Z2070 112),Z6406,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2943 121),Z7602,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4240⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4607,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1353,(R Z5563 u93 93),Z1353,Z1353⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6876,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5086 u86 86) u90 90) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5863,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2697,Z7180,Z2697,Z2697⟩,Z3595⟩,⟨⟨(R u15 Z719 15),(R Z5227 u93 93),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1931,(R Z6218 u110 110),Z1931,Z1931⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7412 u80 80),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3877⟩,⟨⟨(R u68 Z1016 68),(R Z5409 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 Z2164 106),(R Z6492 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3011 57),(R Z7717 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4359,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1163,Z5451,Z1163,Z1163⟩,⟨Z2212,Z6630,Z2212,Z2212⟩,Z3076⟩,⟨⟨(R u65 Z213 65),(R Z4676 u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1392,Z5679,Z1392,Z1392⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R Z6931 u64 64),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,Z3382⟩,⟨⟨(R Z541 u79 79),(R (R Z5114 u86 86) u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1773,Z6006,Z1773,Z1773⟩,⟨(R u53 Z2736 53),Z7225,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3719⟩,⟨⟨Z885,(R Z5300 u114 114),Z885,Z885⟩,⟨(R u103 Z2013 103),(R Z6294 u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2908,(R Z7458 u80 80),Z2908,Z2908⟩,(R Z4154 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4404 u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1203 u32 32),Z5499,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2241,(R (R Z6698 u64 64) u110 110),Z2241,Z2241⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z310,Z4707,Z310,Z310⟩,⟨(R u96 Z1439 96),(R Z5804 u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2623,Z6990,Z2623,Z2623⟩,Z3493⟩,⟨⟨(R u68 Z580 68),(R (R Z5178 u86 86) u114 114),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1836 4),Z6090,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2753,Z7285,Z2753,Z2753⟩,Z3783⟩,⟨⟨Z956,(R Z5326 u90 90),Z956,Z956⟩,⟨(R Z2053 u39 39),Z6350,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2931 121),Z7536,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4194⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4491 u114 114),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u57 Z1254 57),(R (R Z5530 u93 93) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2287 112),(R Z6790 u80 80),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3259⟩,⟨⟨(R u68 Z366 68),(R (R Z5059 u86 86) u93 93),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u15 Z1572 15),(R Z5833 u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2667,Z7065,Z2667,Z2667⟩,Z3568⟩,⟨⟨(R u15 Z707 15),(R Z5205 u90 90),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u53 Z1891 53),(R Z6166 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2817 53),(R Z7342 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3854⟩,⟨⟨(R u4 Z987 4),(R (R Z5388 u90 90) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u112 Z2076 112),Z6442,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2947 57),Z7641,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4250⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4614 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1365,(R (R Z5573 u93 93) u114 114),Z1365,Z1365⟩,⟨(R u15 Z2414 15),Z6901,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3321⟩,⟨⟨(R u65 Z431 65),(R Z5093 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R Z1657 u80 80) 96),Z5867,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R Z2713 u114 114),(R Z7187 u64 64),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3632⟩,⟨⟨(R u15 Z723 15),(R (R Z5233 u93 93) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1942,(R Z6232 u64 64),Z1942,Z1942⟩,⟨(R Z2880 u64 64),(R (R Z7422 u64 64) u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3882⟩,⟨⟨(R u117 Z1062 117),(R Z5414 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u106 Z2178 106),Z6514,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3015 57),Z7779,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4306 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4365,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1176,(R Z5479 u126 126),Z1176,Z1176⟩,⟨Z2222,Z6654,Z2222,Z2222⟩,Z3094⟩,⟨⟨Z225,(R Z4684 u114 114),Z225,Z225⟩,⟨Z1398,Z5686,Z1398,Z1398⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),(R Z6938 u80 80),(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩,Z3413⟩,⟨⟨Z546,(R Z5137 u86 86),Z546,Z546⟩,⟨(R u103 Z1803 103),(R Z6026 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2740 117),(R Z7237 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3733⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z5304,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u103 Z2023 103),(R Z6314 u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2914 57),(R Z7476 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4171 u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z4413 u93 93) u126 126),Z88,Z88⟩,⟨(R u96 Z1213 96),Z5503,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6710 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R Z3179 u64 64)⟩,⟨⟨Z334,Z4718,Z334,Z334⟩,⟨(R Z1471 u30 30),(R Z5809 u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2639,(R Z7015 u64 64),Z2639,Z2639⟩,Z3501⟩,⟨⟨(R u68 Z592 68),(R Z5183 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1851 68),Z6102,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),(R Z7291 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3789⟩,⟨⟨Z966,(R (R (R Z5334 u90 90) u93 93) u114 114),Z966,Z966⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6366,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u121 Z2935 121),Z7543,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4218⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4504,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R Z1310 u30 30),(R Z5554 u93 93),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2320,(R Z6802 u110 110),Z2320,Z2320⟩,Z3295⟩,⟨⟨(R u68 Z379 68),(R Z5070 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1588 96),(R Z5837 u126 126),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2672,(R (R Z7081 u64 64) u80 80),Z2672,Z2672⟩,Z3577⟩,⟨⟨(R u15 Z711 15),Z5213,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6178,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2834 117),Z7380,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3861⟩,⟨⟨(R u68 Z1002 68),(R (R Z5395 u90 90) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6458,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),(R Z7666 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4620,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1373,(R Z5578 u93 93),Z1373,Z1373⟩,⟨(R u112 (R u103 Z2429 103) 112),Z6909,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,Z3351⟩,⟨⟨(R Z464 u42 42),(R Z5098 u86 86),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u65 Z1698 65),(R Z5872 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2717,(R Z7194 u80 80),Z2717,Z2717⟩,Z3642⟩,⟨⟨Z811,Z5277,Z811,Z811⟩,⟨Z1962,Z6242,Z1962,Z1962⟩,⟨(R Z2884 u64 64),(R Z7432 u80 80),(R Z2884 u64 64),(R Z2884 u64 64)⟩,Z3907⟩,⟨⟨(R Z1098 u30 30),(R Z5419 u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6532 u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z3029 121),(R Z7807 u64 64),(R u121 Z3029 121),(R u121 Z3029 121)⟩,(R Z4311 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4340,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1134,(R Z5428 u93 93),Z1134,Z1134⟩,⟨Z2191,(R Z6598 u64 64),Z2191,Z2191⟩,⟨(R u121 Z3040 121),(R (R Z7839 u64 64) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4638,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1384,(R Z5583 u93 93),Z1384,Z1384⟩,⟨(R u103 Z2441 103),(R Z6916 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3359⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z5106 u86 86) u93 93),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1724,(R Z5970 u80 80),Z1724,Z1724⟩,⟨(R u53 Z2725 53),(R Z7200 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3675⟩,⟨⟨(R u65 Z845 65),(R Z5286 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1974 u110 110),Z6262,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2898,(R Z7442 u80 80),Z2898,Z2898⟩,Z3970⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4376 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R Z5486 u126 126),Z1182,Z1182⟩,⟨Z2234,(R Z6672 u64 64),Z2234,Z2234⟩,Z3100⟩,⟨⟨(R Z253 u14 14),Z4696,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1419 u32 32),Z5699,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6945 u64 64) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3470⟩,⟨⟨(R u4 Z557 4),(R (R Z5163 u86 86) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1822 4),Z6046,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2745 117),(R Z7247 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3743⟩,⟨⟨Z935,Z5309,Z935,Z935⟩,⟨(R u103 Z2028 103),(R Z6330 u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2921 57),(R Z7486 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4179 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4419 u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1226 96),(R Z5508 u126 126),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2278,Z6734,Z2278,Z2278⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z345 4),Z4726,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u15 Z1565 15),(R Z5816 u126 126),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2658,(R (R Z7033 u64 64) u110 110),Z2658,Z2658⟩,Z3540⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5190 u86 86) u126 126),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u68 Z1860 68),Z6122,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2762 53),(R (R Z7303 u80 80) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3828⟩,⟨⟨(R u4 Z973 4),(R (R Z5339 u90 90) u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z6398 u64 64),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u121 Z2940 121),Z7576,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4592,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1346,(R (R Z5560 u93 93) u114 114),Z1346,Z1346⟩,⟨(R Z2346 u110 110),(R Z6838 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u1 Z398 1),(R (R Z5080 u86 86) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u94 Z1636 94) 96),(R (R Z5860 u114 114) u126 126),(R u96 (R u94 Z1636 94) 96),(R u96 (R u94 Z1636 94) 96)⟩,⟨Z2679,(R Z7172 u64 64),Z2679,Z2679⟩,Z3591⟩,⟨⟨(R u15 Z716 15),Z5221,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1924,Z6206,Z1924,Z1924⟩,⟨(R u117 Z2845 117),(R Z7402 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3874⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5406 u90 90) u114 114) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2125 121),Z6482,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),(R Z7686 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4355,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1155,Z5446,Z1155,Z1155⟩,⟨Z2198,Z6622,Z2198,Z2198⟩,⟨(R Z3073 u64 64),(R (R Z7850 u64 64) u110 110),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4647,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1389,Z5672,Z1389,Z1389⟩,⟨(R u112 Z2488 112),Z6926,(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3376⟩,⟨⟨Z529,(R (R Z5111 u86 86) u93 93),Z529,Z529⟩,⟨(R u106 Z1749 106),Z5986,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2731 53),Z7215,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3694⟩,⟨⟨Z859,Z5291,Z859,Z859⟩,⟨(R u103 Z2008 103),Z6282,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2904,(R Z7455 u80 80),Z2904,Z2904⟩,(R (R Z4134 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4401 u93 93),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1192,(R Z5496 u114 114),Z1192,Z1192⟩,⟨Z2238,(R Z6688 u64 64),Z2238,Z2238⟩,Z3104⟩,⟨⟨(R Z277 u86 86),(R Z4704 u126 126),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1429,(R Z5794 u126 126),Z1429,Z1429⟩,⟨Z2582,Z6980,Z2582,Z2582⟩,Z3483⟩,⟨⟨(R u4 Z564 4),(R Z5169 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1831 4),Z6074,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2750 117),Z7275,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3776⟩,⟨⟨Z942,(R Z5323 u90 90),Z942,Z942⟩,⟨Z2046,(R Z6342 u80 80),Z2046,Z2046⟩,⟨(R u57 Z2928 57),(R Z7511 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4482,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u57 Z1239 57),(R Z5527 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2282 106),(R Z6781 u80 80),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3237⟩,⟨⟨(R u4 Z352 4),(R Z4731 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u15 Z1569 15),(R Z5827 u114 114),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2662,Z7042,Z2662,Z2662⟩,Z3550⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z5196 u90 90),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1871,Z6146,Z1871,Z1871⟩,⟨(R u53 Z2807 53),Z7329,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3835⟩,⟨⟨(R u4 Z982 4),(R Z5382 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u112 Z2071 112),Z6414,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2944 121),(R Z7622 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4242⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4608,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1358,(R (R Z5564 u93 93) u126 126),Z1358,Z1358⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R Z6880 u64 64) u110 110),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u65 Z427 65),(R (R Z5087 u86 86) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u94 Z1645 94) 96),(R Z5864 u126 126),(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨Z2700,Z7182,Z2700,Z2700⟩,Z3596⟩,⟨⟨(R u15 Z720 15),(R (R Z5229 u93 93) u114 114),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1935,Z6222,Z1935,Z1935⟩,⟨Z2859,(R Z7414 u80 80),Z2859,Z2859⟩,Z3879⟩,⟨⟨(R u53 Z1027 53),(R Z5411 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2166 106),Z6498,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3012 57),(R Z7722 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4298 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4362 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R Z5475 u114 114),Z1167,Z1167⟩,⟨Z2215,Z6634,Z2215,Z2215⟩,Z3084⟩,⟨⟨(R u65 Z214 65),(R Z4679 u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1393,(R Z5681 u114 114),Z1393,Z1393⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),(R Z6934 u80 80),(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,Z3384⟩,⟨⟨Z543,(R Z5129 u86 86),Z543,Z543⟩,⟨(R Z1787 u39 39),Z6010,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2737 117),(R Z7226 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3726⟩,⟨⟨Z887,(R (R Z5301 u114 114) u126 126),Z887,Z887⟩,⟨(R u103 Z2016 103),(R Z6298 u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2909,(R Z7459 u80 80),Z2909,Z2909⟩,(R Z4158 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4406 u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1205,Z5500,Z1205,Z1205⟩,⟨Z2242,Z6702,Z2242,Z2242⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u103 Z311 103),Z4708,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨(R Z1444 u90 90),(R (R Z5805 u114 114) u126 126),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2634,(R Z6991 u64 64),Z2634,Z2634⟩,Z3495⟩,⟨⟨(R u68 Z581 68),(R (R Z5179 u86 86) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1837 4),Z6094,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2754 53),(R Z7288 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3784⟩,⟨⟨Z958,(R (R Z5328 u90 90) u93 93),Z958,Z958⟩,⟨(R (R Z2054 u39 39) u48 48),Z6351,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u121 Z2932 121),(R Z7538 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4196⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4494,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1276 121),(R Z5531 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2296,(R (R Z6792 u64 64) u80 80),Z2296,Z2296⟩,Z3260⟩,⟨⟨(R u68 Z367 68),(R Z5065 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u15 Z1573 15),Z5834,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2668,(R Z7071 u80 80),Z2668,Z2668⟩,Z3572⟩,⟨⟨(R u15 Z708 15),(R (R Z5206 u90 90) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6168 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2819 53),Z7350,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3858⟩,⟨⟨(R u4 Z989 4),(R Z5389 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2083,(R Z6446 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2948 57),(R Z7642 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4252⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4615 u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1367,(R (R (R Z5575 u93 93) u114 114) u126 126),Z1367,Z1367⟩,⟨(R u15 Z2417 15),(R Z6902 u80 80),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3331⟩,⟨⟨Z436,(R Z5094 u86 86),Z436,Z436⟩,⟨(R u1 Z1663 1),(R Z5868 u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2714 u114 114),(R Z7190 u80 80),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3633⟩,⟨⟨(R u15 Z724 15),(R Z5234 u93 93),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1945,(R Z6234 u80 80),Z1945,Z1945⟩,⟨(R Z2881 u64 64),(R Z7425 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3883⟩,⟨⟨(R u117 Z1065 117),(R (R Z5415 u90 90) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u106 Z2182 106),(R Z6518 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3026 121),Z7789,(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R (R Z4308 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4366,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1177,Z5480,Z1177,Z1177⟩,⟨Z2224,(R Z6658 u110 110),Z2224,Z2224⟩,Z3095⟩,⟨⟨Z228,(R (R Z4686 u114 114) u126 126),Z228,Z228⟩,⟨Z1409,(R Z5693 u114 114),Z1409,Z1409⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6940 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3415⟩,⟨⟨(R u4 Z548 4),(R Z5157 u86 86),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1805,Z6030,Z1805,Z1805⟩,⟨(R u117 Z2741 117),Z7239,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3735⟩,⟨⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z5305 u126 126),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u103 Z2024 103),(R Z6316 u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2916 57),(R (R Z7478 u64 64) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4174 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4414 u93 93) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1215,(R Z5504 u126 126),Z1215,Z1215⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z6712 u64 64),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u4 Z335 4),Z4719,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1472 u30 30),Z5811,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2645,(R Z7021 u64 64),Z2645,Z2645⟩,Z3505⟩,⟨⟨Z599,(R (R Z5185 u86 86) u126 126),Z599,Z599⟩,⟨(R u68 Z1853 68),Z6106,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2758 53),(R Z7292 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3795⟩,⟨⟨Z967,(R (R Z5335 u90 90) u93 93),Z967,Z967⟩,⟨(R u103 Z2059 103),Z6374,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2936 121),(R Z7551 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4220⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4506 u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1311 u30 30),(R Z5555 u93 93),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2321,Z6803,Z2321,Z2321⟩,(R u112 Z3296 112)⟩,⟨⟨(R Z384 u80 80),(R (R Z5071 u86 86) u126 126),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1597,(R Z5853 u114 114),Z1597,Z1597⟩,⟨Z2673,(R Z7106 u64 64),Z2673,Z2673⟩,Z3583⟩,⟨⟨(R u15 Z712 15),Z5217,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6182,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7387 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3862⟩,⟨⟨(R u68 Z1004 68),(R Z5396 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6466,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2955 57),(R Z7672 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4268 u90 90)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4626 u114 114),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1375,(R (R Z5579 u93 93) u126 126),Z1375,Z1375⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6911,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,Z3352⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z5099 u86 86),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u65 Z1700 65),Z5954,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2718 u114 114),(R Z7196 u80 80),(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3644⟩,⟨⟨(R u1 Z814 1),Z5280,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,Z6246,Z1963,Z1963⟩,⟨(R Z2885 u64 64),(R (R Z7433 u64 64) u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3915⟩,⟨⟨(R Z1100 u30 30),(R Z5423 u93 93),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u106 Z2186 106),Z6574,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3036 121),(R (R Z7814 u64 64) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4312 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22301 ok22301)
